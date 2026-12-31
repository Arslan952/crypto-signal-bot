"""Replay past 5m candles through the bot's own signal and tracking functions.

Only price and volume signals can be replayed. News, funding, open interest and
the event calendar have no history here.
"""

import time as real_time
from datetime import datetime as real_datetime, timezone

import pandas as pd

import news_bot as bot

COLUMNS = ["time", "open", "high", "low", "close", "volume"]
FIVE_MIN_MS = 300_000
HOUR_MS = 3_600_000


def fetch_history(symbol, timeframe, days):
    """Closed candles for the last `days` days, oldest first."""
    step = bot.tf_seconds(timeframe) * 1000
    now = int(real_time.time() * 1000)
    since = now - days * 86_400_000
    rows = {}
    while since < now:
        for attempt in range(4):
            try:
                raw = bot.exchange.fetch_ohlcv(symbol, timeframe, since=since, limit=100)
                break
            except Exception:
                if attempt == 3:
                    raise
                real_time.sleep(2 * (attempt + 1))
        for row in raw:
            if row[0] + step <= now:
                rows[row[0]] = row
        since = max(raw[-1][0] + step, since + step) if raw else since + 100 * step
    return pd.DataFrame([rows[k] for k in sorted(rows)], columns=COLUMNS)


def load_data(days):
    """Candles and indicators for every watched coin."""
    data = {}
    expected = days * 288
    for coin in bot.COINS:
        try:
            five = fetch_history(f"{coin}/USDT", "5m", days)
            hour = fetch_history(f"{coin}/USDT", "1h", days + 7)
        except Exception as e:
            print(f"History {coin} failed:", str(e)[:120])
            continue
        if len(five) < expected * 0.9:
            print(f"History {coin} skipped: only {len(five)} of about {expected} candles")
            continue
        data[coin] = prepare(five, hour)
        print(f"History {coin}: {len(five)} candles")
    if len(data) < len(bot.COINS) / 2 or "BTC" not in data:
        raise RuntimeError("Not enough price history to judge a change.")
    return data


def prepare(five, hour):
    five = bot.add_indicators(five.reset_index(drop=True))
    hour = bot.add_indicators(hour.reset_index(drop=True))
    volume_ratio = five["volume"] / five["volume"].rolling(24).mean().shift(1)
    change_15m = (five["close"] / five["close"].shift(3) - 1) * 100
    # The bot's gate for a signal without news: volume 2.5x and a 1.5% move in 15 minutes.
    candidates = (volume_ratio >= 2.5) & (change_15m.abs() >= 1.5)
    candidates.iloc[:60] = False
    return {
        "five": five,
        "index": {int(t): i for i, t in enumerate(five["time"])},
        "candidates": {int(t) for t in five.loc[candidates, "time"]},
        "change_1h": ((five["close"] / five["close"].shift(12) - 1) * 100).tolist(),
        "close": five["close"].tolist(),
        "hour_end": (hour["time"] + HOUR_MS).to_numpy(),
        "hour": hour,
    }


def _live_window(five, i):
    """The last 60 rows as the bot sees them just after candle i closes."""
    window = five.iloc[i - 58:i + 1]
    live = window.iloc[[-1]].copy()
    price = live["close"].iloc[0]
    live[["open", "high", "low", "close"]] = price
    live["volume"] = 0.0
    return pd.concat([window, live], ignore_index=True)


def _hour_trend(data, close_ms, price):
    j = int(data["hour_end"].searchsorted(close_ms, side="right")) - 1
    if j < 50:
        return None
    candle = data["hour"].iloc[j]
    if candle["ema21"] > candle["ema50"] and price > candle["ema21"]:
        trend = "UP"
    elif candle["ema21"] < candle["ema50"] and price < candle["ema21"]:
        trend = "DOWN"
    else:
        trend = "MIXED"
    return {"trend": trend, "rsi": float(candle["rsi"])}


class _Clock:
    now = 0.0

    def time(self):
        return self.now

    def sleep(self, seconds):
        pass


def run_replay(all_data):
    """Return one record per closed signal: open time, side, coin and R after fees."""
    clock = _Clock()

    class ReplayDateTime(real_datetime):
        @classmethod
        def now(cls, tz=None):
            return real_datetime.fromtimestamp(clock.now, tz or timezone.utc)

    trades = []
    prices = {}
    original_close = bot.close_signal

    def record_close(state, signal, reason):
        direction = 1 if signal["side"] == "LONG" else -1
        entry = signal["entry"]
        risk = abs(entry - signal["sl"])
        tp1_r, tp2_r = signal["tp1_r"], signal["tp2_r"]
        if reason == "SL":
            gross = -1.0
        elif reason == "BE":
            gross = 0.5 * tp1_r
        elif reason == "TP2":
            gross = 0.5 * tp1_r + 0.5 * tp2_r
        else:                                   # expired: value it at the current price
            open_r = (prices[signal["coin"]] - entry) * direction / risk
            gross = 0.5 * tp1_r + 0.5 * open_r if signal["tp1_hit"] else open_r
        trades.append({
            "opened": signal["opened_ts"], "coin": signal["coin"], "side": signal["side"],
            "r": gross - 2 * bot.FEE_RATE * entry / risk,
        })
        original_close(state, signal, reason)

    replaced = {
        "time": clock, "datetime": ReplayDateTime, "close_signal": record_close,
        "send": lambda *a, **k: None, "send_alert": lambda *a, **k: None,
    }
    saved = {name: getattr(bot, name) for name in replaced}
    saved_events, saved_htf = list(bot.EVENTS), dict(bot.HTF)
    saved_news, saved_deriv = dict(bot.NEWS_ITEMS), dict(bot.DERIV)
    saved_fng = dict(bot.FNG)
    try:
        for name, value in replaced.items():
            setattr(bot, name, value)
        bot.EVENTS.clear(), bot.HTF.clear(), bot.NEWS_ITEMS.clear(), bot.DERIV.clear()
        bot.FNG.update({"value": None, "label": None})

        times = sorted({t for d in all_data.values() for t in d["index"]})
        clock.now = times[0] / 1000
        state = bot.default_state()

        for t in times:
            clock.now = (t + FIVE_MIN_MS) / 1000
            for coin, d in all_data.items():
                if t in d["index"]:
                    prices[coin] = d["close"][d["index"][t]]

            frames = {}
            for signal in state["active"]:
                d = all_data[signal["coin"]]
                if t in d["index"]:
                    i = d["index"][t]
                    frames[signal["coin"]] = d["five"].iloc[[i, i]]   # check_active skips the last row
            bot.check_active(state, frames)

            waiting = [c for c, d in all_data.items() if t in d["candidates"]]
            if not waiting:
                continue
            btc = all_data["BTC"]
            btc_1h = btc["change_1h"][btc["index"][t]] if t in btc["index"] else None
            for coin in waiting:
                d = all_data[coin]
                i = d["index"][t]
                window = _live_window(d["five"], i)
                metrics = bot.coin_metrics(window)
                if not metrics:
                    continue
                trend = _hour_trend(d, t + FIVE_MIN_MS, metrics["price"])
                if trend:
                    bot.HTF[coin] = trend
                else:
                    bot.HTF.pop(coin, None)
                bot.evaluate_coin(state, coin, metrics, window, btc_1h)
    finally:
        for name, value in saved.items():
            setattr(bot, name, value)
        bot.EVENTS[:] = saved_events
        for target, old in ((bot.HTF, saved_htf), (bot.NEWS_ITEMS, saved_news),
                            (bot.DERIV, saved_deriv), (bot.FNG, saved_fng)):
            target.clear()
            target.update(old)
    return trades
