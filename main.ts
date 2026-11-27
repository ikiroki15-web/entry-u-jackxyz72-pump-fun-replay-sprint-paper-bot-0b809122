// makefun anchor 60096111aae767b00f7006c856425cb566fa29e2 round 34231346
// Paper bot for the pump.fun replay sprint.
// Strategy, in plain words: only buy a coin shortly after its real SOL
// reserves cross the graduation band, once per coin, and leave with a wide
// trailing stop. Every decision comes from the replay itself: no clock, no
// randomness, no network, so two grading runs produce identical action logs.
import { runBot, LAMPORTS_PER_SOL } from './vendor/makefun-bot.ts';
import type { BotState, Batch, Done, OrderInput } from './vendor/makefun-bot.ts';

// ---------------------------------------------------------------- tuning
const BPS_DENOM = 10000n;
const CURVE_FEE_BPS = 125n;
const STAKE_LAMPORTS = (LAMPORTS_PER_SOL * 30n) / 100n; // 0.30 SOL
const MIN_BUY_LAMPORTS = (LAMPORTS_PER_SOL * 5n) / 100n; // 0.05 SOL
const GRAD_SOL = 50n * LAMPORTS_PER_SOL;
const WINDOW_SLOTS = 120;
const MIN_WINDOW_TRADES = 3;
const MIN_WINDOW_BUYS = 3;
const MAX_AGE_AFTER_CROSS = 300;
const TAKE_PROFIT_BPS = 2500;
const STOP_LOSS_BPS = -1500;
const TRAIL_ARM_BPS = 2500;
const TRAIL_DROP_BPS = 1000;
const MAX_HOLD_SLOTS = 600;
const STALE_SLOTS = 2400;
const STALE_GAIN_CAP_BPS = 200;
const COOLDOWN_SLOTS = 300;
const BUY_SLIPPAGE_BPS = 1500;
const SELL_SLIPPAGE_BPS = 3000;
const MAX_TICKS = 400;
const MAX_COINS = 12000;
const EVICT_STALE_SLOTS = 20000;

// ---------------------------------------------------------------- per-coin state
interface Tick {
  slot: number;
  price: number;
  isBuy: boolean;
  sol: bigint;
  user: string;
}

interface CoinInfo {
  mint: string;
  createdSlot: number | null;
  firstPrice: number;
  ticks: Tick[];
  lastTradeSlot: number;
  everBought: boolean;
  cooldownUntil: number;
  crossSlot: number | null;
}

interface HeldPos {
  entrySlot: number;
  entryPrice: number;
  peakBps: number;
  costLamports: bigint;
}

interface PendingSell {
  reason: string;
  costLamports: bigint;
}

const coins = new Map<string, CoinInfo>();
const held = new Map<string, HeldPos>();
const pendingSell = new Map<string, PendingSell>();
const modeByMint = new Map<string, string>();

// ---------------------------------------------------------------- diagnostics (stderr only)
let fills = 0;
let buysFilled = 0;
let sellsFilled = 0;
let rejected = 0;
let realizedPnl = 0n;
const entriesByMode = new Map<string, number>();
const pnlByMode = new Map<string, bigint>();
const exitsByReason = new Map<string, number>();
const pnlByReason = new Map<string, bigint>();

function bump(map: Map<string, number>, key: string): void {
  map.set(key, (map.get(key) ?? 0) + 1);
}

function addPnl(map: Map<string, bigint>, key: string, amount: bigint): void {
  map.set(key, (map.get(key) ?? 0n) + amount);
}

function solString(lamports: bigint): string {
  const neg = lamports < 0n;
  const abs = neg ? -lamports : lamports;
  const whole = abs / LAMPORTS_PER_SOL;
  const frac = abs % LAMPORTS_PER_SOL;
  const fracText = frac.toString().padStart(9, '0').replace(/0+$/, '') || '0';
  return `${neg ? '-' : ''}${whole.toString()}.${fracText}`;
}

function mapText(map: Map<string, number>): string {
  return [...map.entries()].map(([k, v]) => `${k}=${v}`).join(',') || 'none';
}

function mapPnlText(map: Map<string, bigint>): string {
  return [...map.entries()].map(([k, v]) => `${k}=${solString(v)}`).join(',') || 'none';
}

// ---------------------------------------------------------------- helpers
function curvePrice(virtualQuote: bigint, virtualToken: bigint): number {
  if (virtualToken === 0n) return 0;
  return Number(virtualQuote) / Number(virtualToken);
}

function sellValueLamports(tokens: bigint, virtualQuote: bigint, virtualToken: bigint): bigint {
  if (tokens <= 0n || virtualToken === 0n) return 0n;
  const gross = (tokens * virtualQuote) / (virtualToken + tokens);
  const fee = (gross * CURVE_FEE_BPS) / BPS_DENOM;
  return gross - fee;
}

function gainBps(value: bigint, cost: bigint): number {
  if (cost <= 0n) return 0;
  return Number(((value - cost) * BPS_DENOM) / cost);
}

interface WindowStats {
  count: number;
  firstPrice: number;
  lastPrice: number;
  high: number;
  low: number;
  netSol: bigint;
  buyCount: number;
  buyers: Set<string>;
}

function windowStats(coin: CoinInfo, nowSlot: number): WindowStats {
  const start = nowSlot - WINDOW_SLOTS;
  let firstPrice = 0;
  let lastPrice = 0;
  let high = 0;
  let low = 0;
  let netSol = 0n;
  let buyCount = 0;
  let count = 0;
  const buyers = new Set<string>();
  for (const tick of coin.ticks) {
    if (tick.slot <= start) continue;
    if (count === 0) {
      firstPrice = tick.price;
      high = tick.price;
      low = tick.price;
    }
    lastPrice = tick.price;
    if (tick.price > high) high = tick.price;
    if (tick.price < low) low = tick.price;
    if (tick.isBuy) {
      netSol += tick.sol;
      buyCount += 1;
      buyers.add(tick.user);
    } else {
      netSol -= tick.sol;
    }
    count += 1;
  }
  return { count, firstPrice, lastPrice, high, low, netSol, buyCount, buyers };
}

function gradOk(coin: CoinInfo, nowSlot: number, realSol: bigint): boolean {
  if (realSol < GRAD_SOL) return false;
  if (coin.crossSlot === null) return false;
  if (nowSlot - coin.crossSlot > MAX_AGE_AFTER_CROSS) return false;
  const w = windowStats(coin, nowSlot);
  if (w.count < MIN_WINDOW_TRADES) return false;
  if (w.firstPrice <= 0 || w.lastPrice <= 0) return false;
  if (w.lastPrice < 0.9 * w.high) return false;
  if (w.netSol < 0n) return false;
  if (w.buyCount < MIN_WINDOW_BUYS) return false;
  return true;
}

// Exit reasons in priority order: tp, sl, trail, hold, stale. Kept as one
// helper so the exit loop only decides, never re-derives the ordering.
function exitReason(gain: number, peakBps: number, ageSlots: number, idleSlots: number): string | null {
  if (gain >= TAKE_PROFIT_BPS) return 'tp';
  if (gain <= STOP_LOSS_BPS) return 'sl';
  if (peakBps >= TRAIL_ARM_BPS && gain <= peakBps - TRAIL_DROP_BPS) return 'trail';
  if (ageSlots > MAX_HOLD_SLOTS) return 'hold';
  if (idleSlots > STALE_SLOTS && gain < STALE_GAIN_CAP_BPS) return 'stale';
  return null;
}

function getOrCreateCoin(mint: string): CoinInfo {
  let coin = coins.get(mint);
  if (coin !== undefined) return coin;
  coin = {
    mint,
    createdSlot: null,
    firstPrice: 0,
    ticks: [],
    lastTradeSlot: -1,
    everBought: false,
    cooldownUntil: 0,
    crossSlot: null,
  };
  coins.set(mint, coin);
  return coin;
}

function makeRoom(nowSlot: number): void {
  if (coins.size < MAX_COINS) return;
  let victim: CoinInfo | null = null;
  for (const coin of coins.values()) {
    if (held.has(coin.mint)) continue;
    if (coin.everBought) continue;
    if (nowSlot - coin.lastTradeSlot <= EVICT_STALE_SLOTS) continue;
    if (victim === null || coin.lastTradeSlot < victim.lastTradeSlot) victim = coin;
  }
  if (victim !== null) coins.delete(victim.mint);
}

// ---------------------------------------------------------------- callbacks
function onHello(state: BotState): void {
  const caps = state.hello.caps;
  console.error(
    `hello capital=${solString(BigInt(state.hello.capital.lamports))} SOL ` +
      `max_open_positions=${caps.max_open_positions} ` +
      `max_orders_per_batch=${caps.max_orders_per_batch} ` +
      `max_order_bps_of_real_reserve=${caps.max_order_bps_of_real_reserve} ` +
      `latency_slots=${state.hello.latency_slots}`,
  );
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const orders: OrderInput[] = [];
  const nowSlot = batch.slot;
  const txFee = state.txFeeLamports();
  const maxOrders = state.hello.caps.max_orders_per_batch;

  // (1) Fold fills.
  for (const fill of batch.fills) {
    if (fill.status === 'rejected') {
      rejected += 1;
      continue;
    }
    if (fill.status !== 'filled') continue; // failed: tx fee paid, nothing traded
    fills += 1;
    const coin = getOrCreateCoin(fill.mint);
    if (fill.side === 'buy') {
      buysFilled += 1;
      coin.everBought = true;
      const curve = state.curves.get(fill.mint);
      const entryPrice = curve === undefined ? 0 : curvePrice(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      held.set(fill.mint, {
        entrySlot: nowSlot,
        entryPrice,
        peakBps: 0,
        costLamports: BigInt(fill.quote_lamports),
      });
      const mode = modeByMint.get(fill.mint) ?? 'grad';
      bump(entriesByMode, mode);
    } else {
      sellsFilled += 1;
      const pending = pendingSell.get(fill.mint);
      const pos = held.get(fill.mint);
      const cost = pending !== undefined ? pending.costLamports : pos !== undefined ? pos.costLamports : 0n;
      const pnl = BigInt(fill.quote_lamports) - cost;
      realizedPnl += pnl;
      const reason = pending !== undefined ? pending.reason : 'harness';
      bump(exitsByReason, reason);
      addPnl(pnlByReason, reason, pnl);
      const mode = modeByMint.get(fill.mint) ?? 'grad';
      addPnl(pnlByMode, mode, pnl);
      pendingSell.delete(fill.mint);
      held.delete(fill.mint);
      coin.cooldownUntil = nowSlot + COOLDOWN_SLOTS;
    }
  }

  // (2) Fold batch events.
  const moved = new Set<string>();
  for (const event of batch.events) {
    if (event.event === 'CreateEvent') {
      makeRoom(nowSlot);
      const coin = getOrCreateCoin(event.mint);
      coin.createdSlot = event.slot;
      coin.firstPrice = curvePrice(BigInt(event.virtual_quote_reserves), BigInt(event.virtual_token_reserves));
      moved.add(event.mint);
    } else if (event.event === 'TradeEvent') {
      makeRoom(nowSlot);
      const coin = getOrCreateCoin(event.mint);
      const price = curvePrice(BigInt(event.virtual_quote_reserves), BigInt(event.virtual_token_reserves));
      coin.ticks.push({
        slot: event.slot,
        price,
        isBuy: event.is_buy,
        sol: BigInt(event.sol_amount),
        user: event.user,
      });
      if (coin.ticks.length > MAX_TICKS) coin.ticks.splice(0, coin.ticks.length - MAX_TICKS);
      coin.lastTradeSlot = event.slot;
      if (coin.crossSlot === null && BigInt(event.real_quote_reserves) >= GRAD_SOL) {
        coin.crossSlot = event.slot;
      }
      moved.add(event.mint);
    } else {
      // CompleteEvent: the curve is done, drop any held tracking for it.
      held.delete(event.mint);
      moved.add(event.mint);
    }
  }

  // (3) Exits first.
  let freeCash = state.freeCashLamports();
  for (const [mint, holding] of state.positions) {
    if (orders.length >= maxOrders) break;
    if (pendingSell.has(mint)) continue;
    let awaitingSell = false;
    for (const p of state.pending.values()) {
      if (p.order.side === 'sell' && p.order.mint === mint) {
        awaitingSell = true;
        break;
      }
    }
    if (awaitingSell) continue;
    const curve = state.curves.get(mint);
    if (curve === undefined || curve.complete) continue;
    const value = sellValueLamports(holding.token_amount, curve.virtual_quote_reserves, curve.virtual_token_reserves);
    const cost = holding.cost_lamports;
    const gain = gainBps(value, cost);
    let pos = held.get(mint);
    if (pos === undefined) {
      pos = {
        entrySlot: curve.created_slot ?? nowSlot,
        entryPrice: curvePrice(curve.virtual_quote_reserves, curve.virtual_token_reserves),
        peakBps: gain,
        costLamports: cost,
      };
      held.set(mint, pos);
    }
    if (gain > pos.peakBps) pos.peakBps = gain;
    const coin = coins.get(mint);
    const lastTrade = coin !== undefined ? coin.lastTradeSlot : nowSlot;
    const reason = exitReason(gain, pos.peakBps, nowSlot - pos.entrySlot, nowSlot - lastTrade);
    if (reason === null) continue;
    const price = curvePrice(curve.virtual_quote_reserves, curve.virtual_token_reserves);
    console.error(
      `sell mint=${mint.slice(0, 8)} reason=${reason} gain_bps=${gain} slot=${nowSlot} price=${price}`,
    );
    orders.push({ side: 'sell', mint, token_amount: holding.token_amount, max_slippage_bps: SELL_SLIPPAGE_BPS });
    pendingSell.set(mint, { reason, costLamports: cost });
    freeCash -= txFee;
  }

  // (4) Entries: only coins that moved in this batch.
  let openSlots = state.hello.caps.max_open_positions - state.committedPositionCount();
  for (const mint of moved) {
    if (orders.length >= maxOrders) break;
    if (openSlots <= 0) break;
    const coin = coins.get(mint);
    if (coin === undefined) continue;
    if (coin.everBought) continue;
    if (nowSlot < coin.cooldownUntil) continue;
    if (state.positions.has(mint)) continue;
    let buyPending = false;
    for (const p of state.pending.values()) {
      if (p.order.side === 'buy' && p.order.mint === mint) {
        buyPending = true;
        break;
      }
    }
    if (buyPending) continue;
    const curve = state.curves.get(mint);
    if (curve === undefined || curve.complete) continue;
    if (!gradOk(coin, nowSlot, curve.real_quote_reserves)) continue;
    let size = state.maxBuyLamports(mint);
    if (size > STAKE_LAMPORTS) size = STAKE_LAMPORTS;
    if (size < MIN_BUY_LAMPORTS) continue;
    if (freeCash < size + txFee) continue;
    modeByMint.set(mint, 'grad');
    orders.push({ side: 'buy', mint, quote_lamports: size, max_slippage_bps: BUY_SLIPPAGE_BPS });
    freeCash -= size + txFee;
    openSlots -= 1;
  }

  return orders;
}

function onDone(state: BotState, _done: Done): void {
  console.error(
    `done cash=${solString(state.cash)} SOL fills=${fills} buys=${buysFilled} sells=${sellsFilled} ` +
      `rejected=${rejected} coins=${coins.size} open=${state.positions.size} ` +
      `realized_pnl=${solString(realizedPnl)} SOL`,
  );
  console.error(`diag entries mode: ${mapText(entriesByMode)} | pnl mode: ${mapPnlText(pnlByMode)}`);
  console.error(`diag exits reason: ${mapText(exitsByReason)} | pnl reason: ${mapPnlText(pnlByReason)}`);
}

await runBot({ onHello, onBatch, onDone });
