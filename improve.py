"""Try one small change to the signal settings. Keep it only if past data says it is better.

The AI (Gemini) only suggests numbers. It never writes or runs code.
"""

import json
import os
import random
import time
from datetime import datetime, timezone

import requests

import news_bot as bot
from replay import load_data, run_replay
from strategy import LIMITS, STRATEGY_FILE, is_valid, load_strategy

DAYS = 120
CHECK_DAYS = 30                 # newest days, used only to confirm the best candidate
MODEL = os.environ.get("GEMINI_MODEL", "gemini-3.8-flash")
HISTORY_FILE = "improve_history.json"
LOG_FILE = "IMPROVEMENTS.md"


def stats(trades):
    total = equity_peak = drawdown = 0.0
    for trade in sorted(trades, key=lambda x: x["opened"]):
        total += trade["r"]
        equity_peak = max(equity_peak, total)
        drawdown = max(drawdown, equity_peak - total)
    n = len(trades)
    return {
        "trades": n,
        "total_r": round(total, 2),
        "avg_r": round(total / n, 3) if n else 0.0,
        "win_pct": round(sum(t["r"] > 0 for t in trades) / n * 100, 1) if n else 0.0,
        "max_drawdown_r": round(drawdown, 2),
    }


def evaluate(settings, data, split_time):
    """Replay with these settings and report the older and newer parts separately."""
    saved = {name: getattr(bot, name) for name in settings}
    try:
        for name, value in settings.items():
            setattr(bot, name, value)
        trades = run_replay(data)
    finally:
        for name, value in saved.items():
            setattr(bot, name, value)
    train = [t for t in trades if t["opened"] < split_time]
    return {
        "train": stats(train),
        "check": stats([t for t in trades if t["opened"] >= split_time]),
        "train_long": stats([t for t in train if t["side"] == "LONG"]),
        "train_short": stats([t for t in train if t["side"] == "SHORT"]),
    }


def is_one_step(current, name, value):
    """True if `value` is a small, allowed change from the current settings."""
    if not is_valid(name, value):
        return False
    step = LIMITS[name][2]
    if not 0 < abs(value - current[name]) <= step + 1e-9:
        return False
    new = {**current, name: value}
    return new["TP2_R"] > new["TP1_R"] and new["MAX_STOP_PCT"] > new["MIN_STOP_PCT"]


def neighbours(current):
    options = []
    for name, (_, _, step) in LIMITS.items():
        for direction in (-1, 1):
            value = current[name] + direction * step
            value = int(value) if isinstance(step, int) else round(value, 4)
            if is_one_step(current, name, value):
                options.append({"setting": name, "value": value, "reason": "random small step"})
    return options


def ask_gemini(current, train_report, history):
    """Return up to 3 suggested changes, or [] if Gemini is not available."""
    key = os.environ.get("GEMINI_API_KEY")
    if not key:
        return []
    prompt = (
        "You tune a crypto signal bot. Suggest 3 different changes. Each changes ONE setting "
        "by at most one step and stays inside its limits.\n"
        f"Current settings: {json.dumps(current)}\n"
        f"Limits as [low, high, step]: {json.dumps(LIMITS)}\n"
        f"Results on the older data (R after fees): {json.dumps(train_report)}\n"
        f"Earlier tries: {json.dumps(history[-15:])}\n"
        'Answer with a JSON list: [{"setting": "NAME", "value": 0, "reason": "short"}]'
    )
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{MODEL}:generateContent"
    for attempt in range(3):
        try:
            response = requests.post(
                url,
                headers={"x-goog-api-key": key},
                json={"contents": [{"parts": [{"text": prompt}]}],
                      "generationConfig": {"responseMimeType": "application/json"}},
                timeout=120,
            )
            response.raise_for_status()
            parts = response.json()["candidates"][0]["content"]["parts"]
            answer = json.loads("".join(p.get("text", "") for p in parts))
            return [item for item in answer if isinstance(item, dict)][:3]
        except Exception as e:
            print("Gemini not available:", type(e).__name__, str(e)[:150])
            time.sleep(30 * (attempt + 1))
    return []


def choose_candidates(current, suggestions, history):
    good = [s for s in suggestions
            if s.get("setting") in LIMITS and is_one_step(current, s["setting"], s.get("value"))]
    if good:
        return good, "Gemini"
    recent = {(h["setting"], h["value"]) for h in history[-15:]}
    options = [o for o in neighbours(current) if (o["setting"], o["value"]) not in recent]
    options = options or neighbours(current)
    return random.sample(options, min(3, len(options))), "random"


def is_better(base, new):
    """Better on both periods, with enough signals and no clearly deeper losing run."""
    return (
        new["train"]["trades"] >= 30
        and new["check"]["trades"] >= 15
        and new["train"]["total_r"] >= base["train"]["total_r"] + 2
        and new["check"]["total_r"] >= base["check"]["total_r"] + 1
        and new["check"]["max_drawdown_r"] <= base["check"]["max_drawdown_r"] + 1
    )


def send_telegram(text):
    if bot.TOKEN and bot.CHAT_ID:
        bot.tg("sendMessage", {"chat_id": bot.CHAT_ID, "text": text})


def main():
    current = {name: getattr(bot, name) for name in LIMITS}
    history = []
    if os.path.exists(HISTORY_FILE):
        with open(HISTORY_FILE, encoding="utf-8") as f:
            history = json.load(f)

    data = load_data(DAYS)
    split_time = time.time() - CHECK_DAYS * 86400
    base = evaluate(current, data, split_time)
    print("Current:", json.dumps(base))

    # The AI sees only the older data, so the newest days stay a fair check.
    train_report = {k: base[k] for k in ("train", "train_long", "train_short")}
    suggestions = ask_gemini(current, train_report, history)
    candidates, source = choose_candidates(current, suggestions, history)

    results = []
    for item in candidates:
        settings = {**current, item["setting"]: item["value"]}
        report = evaluate(settings, data, split_time)
        print(item["setting"], item["value"], json.dumps(report["train"]))
        results.append((report["train"]["total_r"], item, settings, report))
    _, item, settings, report = max(results, key=lambda x: x[0])
    accepted = is_better(base, report)

    today = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    if accepted:
        saved = {**load_strategy(), **settings}
        with open(STRATEGY_FILE, "w", encoding="utf-8") as f:
            json.dump(saved, f, indent=2)
            f.write("\n")

    name, value = item["setting"], item["value"]
    history.append({"date": today, "setting": name, "old": current[name],
                    "value": value, "accepted": accepted})
    with open(HISTORY_FILE, "w", encoding="utf-8") as f:
        json.dump(history[-200:], f, indent=2)

    def line(label, part):
        a, b = base[part], report[part]
        return (f"{label}: {a['total_r']:+.1f}R ({a['trades']} signals) -> "
                f"{b['total_r']:+.1f}R ({b['trades']} signals)")

    summary = (
        f"{'ACCEPTED' if accepted else 'REJECTED'}: {name} {current[name]} -> {value} ({source})\n"
        f"{line('Older data', 'train')}\n"
        f"{line(f'Newest {CHECK_DAYS} days', 'check')}\n"
        f"Reason given: {str(item.get('reason', ''))[:200]}"
    )
    if not os.path.exists(LOG_FILE):
        with open(LOG_FILE, "w", encoding="utf-8") as f:
            f.write("# Daily improvement log\n\nResults are replayed price/volume signals, "
                    "in R after fees. They are not a promise about future signals.\n")
    with open(LOG_FILE, "a", encoding="utf-8") as f:
        f.write(f"\n## {today}\n\n```\n{summary}\n```\n")
    print(summary)
    send_telegram(f"🔧 Daily self-improvement\n{summary}")


if __name__ == "__main__":
    main()
