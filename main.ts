// Pump.fun Replay Sprint — paper bot.
//
// Idea: ride the two shapes that repeat on fresh pump.fun curves, and get out
// fast. A coin either (a) breaks out with real buy flow right after launch, or
// (b) pumps, pulls back hard, and starts buying again. Both entries are small
// (0.15 SOL), capped at 5 open positions, and every position carries a take
// profit, a stop loss, a trailing stop and a hard max-hold, so a bad coin can
// never sit on the book until the replay flattens it.
//
// Everything is decided from the replay itself: the hello message, each batch
// of events, the fills and the marks. No clock, no randomness, no network, so
// the two grading runs produce byte-identical action logs.
//
// Fees shape the numbers: a round trip pays ~1.25% curve fee each way plus one
// base+priority tx fee per order, so the take profit (18%) has to clear the
// stop loss (9%) by a wide margin and the bot only enters when the tape
// actually shows buyers, not on a single print.

import {
  LAMPORTS_PER_SOL,
  runBot,
  type Batch,
  type BotState,
  type BuyInput,
  type OrderInput,
  type SellInput,
} from './vendor/makefun-bot.ts';

// ------------------------------------------------------------------ tuning

const SOL = LAMPORTS_PER_SOL;

// One buy per coin, in lamports. Big enough that the guardrail round trip
// (>= 0.01 SOL) is cleared many times over, small enough that five open
// positions never risk more than ~7.5% of the 10 SOL paper bankroll.
const STAKE_LAMPORTS = (SOL * 15n) / 100n; // 0.15 SOL
const MIN_STAKE_LAMPORTS = (SOL * 5n) / 100n; // 0.05 SOL: never buy less

// Momentum entry: how the tape must look over the last FLOW_SLOTS slots.
const FLOW_SLOTS = 60;
const MOM_MIN_TRADES = 6;
const MOM_MIN_UP_BPS = 800; // +8% over the flow window
const MOM_MAX_RUNUP_BPS = 10_000; // +100% from the first price seen
const MOM_MIN_NET_SOL = (SOL * 5n) / 10n; // 0.5 SOL net buy flow
const MOM_MIN_BUYERS = 4;
const MOM_NEAR_HIGH_BPS = 9300; // price within 7% of the flow-window high
const MOM_MIN_REAL_SOL = SOL; // 1 SOL of real reserves
const MOM_MAX_REAL_SOL = SOL * 40n;
const MOM_MIN_AGE_SLOTS = 10;

// Dip entry: a strong curve that fell hard and is buying again.
const DIP_WINDOW_SLOTS = 2000;
const DIP_MIN_BPS = 5500; // price now >= 55% of the window high
const DIP_MAX_BPS = 7000; // price now <= 70% of the window high
const DIP_MIN_REAL_SOL = SOL * 3n;
const DIP_RECOVER_BPS = 200; // +2% off the recent low
const DIP_MIN_BUYS = 2;

// Exits, in basis points of the position's cost.
const TAKE_PROFIT_BPS = 1200; // +12%
const STOP_LOSS_BPS = -600; // -6%
const TRAIL_ARM_BPS = 600; // start trailing once +6%
const TRAIL_GIVEBACK_BPS = 400; // sell 4% below the peak gain
const MAX_HOLD_SLOTS = 600;
const STALE_SLOTS = 800; // no trade for this long and not in profit: exit

// After an exit, do not re-enter the same coin for a while.
const COOLDOWN_SLOTS = 300;

const BUY_SLIPPAGE_BPS = 1500;
const SELL_SLIPPAGE_BPS = 3000;

// Curve fee the harness charges on each side (protocol + creator fallback).
const CURVE_FEE_BPS = 125n;
const BPS_DEN = 10_000n;

// ------------------------------------------------------------------ tape

interface Tick {
  slot: number;
  price: number; // virtual SOL per virtual token, as a float
  buy: boolean;
  sol: bigint; // SOL moved by this trade
  user: string;
}

interface Coin {
  mint: string;
  createdSlot: number;
  firstPrice: number;
  ticks: Tick[];
  lastTradeSlot: number;
  bought: boolean;
  coolUntil: number;
}

interface Held {
  entrySlot: number;
  entryPrice: number;
  peakBps: number; // best gain seen, in bps of cost
}

const coins = new Map<string, Coin>();
const held = new Map<string, Held>();
const seenMints = new Set<string>();

let fillsSeen = 0;
let buysFilled = 0;
let sellsFilled = 0;
let realizedLamports = 0n;
let rejectedOrders = 0;

// Diagnostics only (stderr, never stdout): which entry mode and which exit
// reason actually makes or loses money, so the knobs above can be tuned on
// evidence instead of hunches.
const entriesByMode = new Map<string, number>();
const pnlByMode = new Map<string, bigint>();
const exitsByReason = new Map<string, number>();
const pnlByReason = new Map<string, bigint>();
const modeOfMint = new Map<string, string>();
const pendingSell = new Map<string, { reason: string; cost: bigint }>();

function addTo(map: Map<string, bigint>, key: string, delta: bigint): void {
  map.set(key, (map.get(key) ?? 0n) + delta);
}

function coinFor(mint: string, slot: number): Coin {
  let c = coins.get(mint);
  if (c === undefined) {
    c = {
      mint,
      createdSlot: slot,
      firstPrice: 0,
      ticks: [],
      lastTradeSlot: slot,
      bought: false,
      coolUntil: 0,
    };
    coins.set(mint, c);
    // The book is a cache, not the strategy: once it grows past a sane size,
    // drop the stalest coin that holds no position and was never bought.
    if (coins.size > 12000) {
      for (const [m, old] of coins) {
        if (old.lastTradeSlot < slot - 20000 && !held.has(m) && !old.bought) {
          coins.delete(m);
          break;
        }
      }
    }
  }
  return c;
}

function priceOf(vq: bigint, vt: bigint): number {
  if (vt === 0n) return 0;
  return Number(vq) / Number(vt);
}

/** SOL the harness would pay for selling `tokens` at the given reserves. */
function sellValueLamports(tokens: bigint, vq: bigint, vt: bigint): bigint {
  if (tokens === 0n || vt === 0n || vq === 0n) return 0n;
  const gross = (tokens * vq) / (vt + tokens);
  return (gross * (BPS_DEN - CURVE_FEE_BPS)) / BPS_DEN;
}

function gainBps(valueLamports: bigint, costLamports: bigint): number {
  if (costLamports === 0n) return 0;
  return Number(((valueLamports - costLamports) * BPS_DEN) / costLamports);
}

// ------------------------------------------------------------------ signals

interface WindowStats {
  startPrice: number;
  endPrice: number;
  netSol: bigint;
  buys: number;
  buyers: Set<string>;
  high: number;
  low: number;
  lastBuy: boolean;
}

function windowStats(c: Coin, fromSlot: number): WindowStats {
  const st: WindowStats = {
    startPrice: 0,
    endPrice: 0,
    netSol: 0n,
    buys: 0,
    buyers: new Set<string>(),
    high: 0,
    low: Number.POSITIVE_INFINITY,
    lastBuy: false,
  };
  for (const t of c.ticks) {
    if (t.slot < fromSlot) continue;
    if (st.startPrice === 0) st.startPrice = t.price;
    st.endPrice = t.price;
    if (t.price > st.high) st.high = t.price;
    if (t.price < st.low) st.low = t.price;
    if (t.buy) {
      st.netSol += t.sol;
      st.buys += 1;
      st.buyers.add(t.user);
    } else {
      st.netSol -= t.sol;
    }
    st.lastBuy = t.buy;
  }
  if (st.low === Number.POSITIVE_INFINITY) st.low = 0;
  return st;
}

function momentumOk(c: Coin, slot: number, realSol: bigint): boolean {
  if (c.ticks.length < MOM_MIN_TRADES) return false;
  if (slot - c.createdSlot < MOM_MIN_AGE_SLOTS) return false;
  if (realSol < MOM_MIN_REAL_SOL || realSol > MOM_MAX_REAL_SOL) return false;
  const st = windowStats(c, slot - FLOW_SLOTS);
  if (st.startPrice <= 0 || st.endPrice <= 0) return false;
  const upBps = Math.floor((st.endPrice / st.startPrice - 1) * 10_000);
  if (upBps < MOM_MIN_UP_BPS) return false;
  // Continuation, not a top: the price must still sit near its window high.
  if (st.high > 0 && Math.floor((st.endPrice / st.high) * 10_000) < MOM_NEAR_HIGH_BPS) return false;
  const runupBps = Math.floor((st.endPrice / c.firstPrice - 1) * 10_000);
  if (runupBps > MOM_MAX_RUNUP_BPS) return false;
  if (st.netSol < MOM_MIN_NET_SOL) return false;
  if (st.buyers.size < MOM_MIN_BUYERS) return false;
  return true;
}

function dipOk(c: Coin, slot: number, realSol: bigint): boolean {
  if (realSol < DIP_MIN_REAL_SOL) return false;
  if (c.ticks.length < MOM_MIN_TRADES) return false;
  const st = windowStats(c, slot - DIP_WINDOW_SLOTS);
  if (st.high <= 0 || st.endPrice <= 0) return false;
  const vsHighBps = Math.floor((st.endPrice / st.high) * 10_000);
  if (vsHighBps < DIP_MIN_BPS || vsHighBps > DIP_MAX_BPS) return false;
  if (st.low <= 0) return false;
  const offLowBps = Math.floor((st.endPrice / st.low - 1) * 10_000);
  if (offLowBps < DIP_RECOVER_BPS) return false;
  // The tape must be buying again, not just drifting down slower.
  const recent = windowStats(c, slot - FLOW_SLOTS);
  if (recent.buys < DIP_MIN_BUYS) return false;
  if (recent.netSol < 0n) return false;
  if (!recent.lastBuy) return false;
  return true;
}

// ------------------------------------------------------------------ bot

await runBot({
  onHello(state) {
    console.error(
      `hello: capital ${state.hello.capital.lamports} lamports, ` +
        `max ${state.hello.caps.max_open_positions} positions, ` +
        `max ${state.hello.caps.max_orders_per_batch} orders per batch, ` +
        `latency ${state.hello.latency_slots} slots`,
    );
  },

  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const slot = batch.slot;
    const caps = state.hello.caps;
    const txFee = state.txFeeLamports();
    const orders: OrderInput[] = [];
    const touched = new Set<string>();

    // --- fold the fills in: book realized PnL and free exited coins -------
    for (const f of batch.fills) {
      fillsSeen += 1;
      if (f.status === 'rejected') {
        rejectedOrders += 1;
        continue;
      }
      if (f.status !== 'filled') continue; // failed: fee paid, nothing traded
      if (f.side === 'buy') {
        buysFilled += 1;
        const c = coins.get(f.mint);
        if (c !== undefined) {
          c.bought = true;
          const curve = state.curves.get(f.mint);
          const price = curve !== undefined ? priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves) : 0;
          held.set(f.mint, { entrySlot: slot, entryPrice: price, peakBps: 0 });
        }
      } else {
        sellsFilled += 1;
        const h = held.get(f.mint);
        const ps = pendingSell.get(f.mint);
        if (ps !== undefined) {
          const pnl = BigInt(f.quote_lamports) - ps.cost;
          realizedLamports += pnl;
          addTo(pnlByReason, ps.reason, pnl);
          exitsByReason.set(ps.reason, (exitsByReason.get(ps.reason) ?? 0) + 1);
          const mode = modeOfMint.get(f.mint) ?? '?';
          addTo(pnlByMode, mode, pnl);
          pendingSell.delete(f.mint);
          modeOfMint.delete(f.mint);
        }
        if (h !== undefined) {
          held.delete(f.mint);
          const c = coins.get(f.mint);
          if (c !== undefined) c.coolUntil = slot + COOLDOWN_SLOTS;
        }
      }
    }

    // --- fold this batch's events into the tapes ---------------------------
    for (const e of batch.events) {
      touched.add(e.mint);
      const c = coinFor(e.mint, slot);
      if (e.event === 'CreateEvent') {
        c.createdSlot = e.slot;
        const p = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
        if (c.firstPrice === 0) c.firstPrice = p;
      } else if (e.event === 'TradeEvent') {
        const p = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
        if (c.firstPrice === 0) c.firstPrice = p;
        c.ticks.push({ slot: e.slot, price: p, buy: e.is_buy, sol: BigInt(e.sol_amount), user: e.user });
        if (c.ticks.length > 400) c.ticks.splice(0, c.ticks.length - 400);
        c.lastTradeSlot = e.slot;
      } else {
        // CompleteEvent: the curve is done; a held position is closed by the
        // harness itself, so forget the book entry's exit state.
        held.delete(e.mint);
      }
    }

    // --- exits first: free a slot before deciding new entries --------------
    const pendingSellMints = new Set<string>();
    const pendingBuy = new Set<string>();
    for (const p of state.pending.values()) {
      if (p.order.side === 'sell') pendingSellMints.add(p.order.mint);
      else pendingBuy.add(p.order.mint);
    }

    for (const [mint, pos] of state.positions) {
      if (pendingSellMints.has(mint)) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      const h = held.get(mint);
      const value = sellValueLamports(pos.token_amount, curve.virtual_quote_reserves, curve.virtual_token_reserves);
      const g = gainBps(value, pos.cost_lamports);
      if (h !== undefined && g > h.peakBps) h.peakBps = g;
      const price = priceOf(curve.virtual_quote_reserves, curve.virtual_token_reserves);
      const coin = coins.get(mint);
      const stale = coin !== undefined && slot - coin.lastTradeSlot > STALE_SLOTS;
      const tooLong = h !== undefined && slot - h.entrySlot > MAX_HOLD_SLOTS;
      const trailing =
        h !== undefined && h.peakBps >= TRAIL_ARM_BPS && g <= h.peakBps - TRAIL_GIVEBACK_BPS;
      const takeProfit = g >= TAKE_PROFIT_BPS;
      const stopLoss = g <= STOP_LOSS_BPS;
      const deadMoney = stale && g < 200;
      if (takeProfit || stopLoss || trailing || tooLong || deadMoney) {
        const reason = takeProfit
          ? 'tp'
          : stopLoss
            ? 'sl'
            : trailing
              ? 'trail'
              : tooLong
                ? 'hold'
                : 'stale';
        console.error(`sell ${mint.slice(0, 8)} ${reason} gain=${g}bps slot=${slot} price=${price}`);
        pendingSell.set(mint, { reason, cost: pos.cost_lamports });
        orders.push({
          side: 'sell',
          mint,
          token_amount: pos.token_amount,
          max_slippage_bps: SELL_SLIPPAGE_BPS,
        } satisfies SellInput);
      }
    }

    // --- entries: only coins that moved in this batch -----------------------
    let free = state.freeCashLamports();
    let room = caps.max_open_positions - state.committedPositionCount();
    for (const mint of touched) {
      if (orders.length >= caps.max_orders_per_batch) break;
      if (room <= 0) break;
      if (free < MIN_STAKE_LAMPORTS + txFee) break;
      const c = coins.get(mint);
      if (c === undefined) continue;
      if (c.bought || c.coolUntil > slot) continue;
      if (state.positions.has(mint) || pendingBuy.has(mint)) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (!momentumOk(c, slot, curve.real_quote_reserves) && !dipOk(c, slot, curve.real_quote_reserves)) {
        continue;
      }
      const cap = state.maxBuyLamports(mint);
      if (cap < MIN_STAKE_LAMPORTS) continue;
      const amount = cap < STAKE_LAMPORTS ? cap : STAKE_LAMPORTS;
      if (free < amount + txFee) continue;
      const mode = momentumOk(c, slot, curve.real_quote_reserves) ? 'mom' : 'dip';
      entriesByMode.set(mode, (entriesByMode.get(mode) ?? 0) + 1);
      modeOfMint.set(mint, mode);
      seenMints.add(mint);
      orders.push({
        side: 'buy',
        mint,
        quote_lamports: amount,
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      } satisfies BuyInput);
      free -= amount + txFee;
      room -= 1;
    }

    return orders;
  },

  onDone(state) {
    const cashSol = Number(state.cash) / 1e9;
    const fmt = (m: Map<string, bigint>): string =>
      [...m.entries()].map(([k, v]) => `${k}=${(Number(v) / 1e9).toFixed(4)}`).join(' ');
    console.error(
      `done: cash=${cashSol.toFixed(4)} SOL fills=${fillsSeen} buys=${buysFilled} ` +
        `sells=${sellsFilled} rejected=${rejectedOrders} coins_touched=${seenMints.size} ` +
        `open=${state.positions.size} realized=${(Number(realizedLamports) / 1e9).toFixed(4)} SOL`,
    );
    console.error(
      `diag entries=${JSON.stringify(Object.fromEntries(entriesByMode))} ` +
        `pnl_by_mode SOL: ${fmt(pnlByMode)}`,
    );
    console.error(
      `diag exits=${JSON.stringify(Object.fromEntries(exitsByReason))} ` +
        `pnl_by_reason SOL: ${fmt(pnlByReason)}`,
    );
  },
});
