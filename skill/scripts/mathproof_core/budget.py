"""Investigation budgets, attempt accounting, and recorded stops (IF-budget-v0)."""

from datetime import datetime, timezone
import os

from .events import validate_event


class BudgetExhausted(Exception):
    """The investigation has no budget left for another attempt."""


def _actor():
    return {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"),
            "role": "cli", "kind": "self-declared"}


def set_budget(ledger, attempts, wall_seconds=None, stop_after_no_progress=None,
               progress_metric="a new passing check"):
    if attempts < 1:
        raise ValueError("attempts must be >= 1")
    return ledger.append("budget", None, {
        "attempts": attempts, "wall_seconds": wall_seconds,
        "stop_after_no_progress": stop_after_no_progress, "progress_metric": progress_metric,
    }, _actor())


def _passed(event):
    return event["kind"] == "check" and event["data"]["result"] == "pass"


def state(ledger):
    """Usage against the latest budget. Progress is a new passing check of any polarity.

    With the runner, an agent's checks are recorded before its own `agent_run` event, so an attempt
    made progress when a passing check lies between the previous run and its own.
    """
    events = [e for e in ledger.read() if not validate_event(e)]
    budgets = [e for e in events if e["kind"] == "budget"]
    current = budgets[-1]["data"] if budgets else None
    runs = [e for e in events if e["kind"] == "agent_run"]
    attempts_used = no_progress = 0
    progressed = False
    for event in events:
        if runs:
            progressed = progressed or _passed(event)
            if event["kind"] == "agent_run":
                attempts_used += 1
                no_progress = 0 if progressed else no_progress + 1
                progressed = False
        elif event["kind"] == "check":
            attempts_used += 1
            no_progress = 0 if _passed(event) else no_progress + 1
    if progressed:  # a passing check since the last run
        no_progress = 0
    seconds_used = sum(e["data"].get("seconds") or 0 for e in runs)
    if not runs and budgets:
        started = datetime.fromisoformat(budgets[0]["ts"].replace("Z", "+00:00"))
        seconds_used = (datetime.now(timezone.utc) - started).total_seconds()
    exhausted = None
    if current:
        for reason, used, limit in (
                ("attempts", attempts_used, current.get("attempts")),
                ("wall_seconds", seconds_used, current.get("wall_seconds")),
                ("no_progress", no_progress, current.get("stop_after_no_progress"))):
            if limit is not None and used >= limit:
                exhausted = reason
                break
    return {"budget": current, "enforced": "runner" if runs else "advisory",
            "attempts_used": attempts_used, "seconds_used": seconds_used,
            "no_progress": no_progress, "exhausted": exhausted}


def open_items(ledger):
    events = [e for e in ledger.read() if not validate_event(e)]
    closed = {e["claim"] for e in events if e["kind"] == "check"
              and e["data"]["result"] == "pass" and e["data"]["polarity"] in ("claim", "negation")}
    return {e["claim"]: [f"{e['claim']}: no passing check of the claim or its negation."]
            for e in events if e["kind"] == "claim_created" and e["claim"] not in closed}


def refuse_if_exhausted(ledger):
    reason = state(ledger)["exhausted"]
    if reason:
        items = [item for items in open_items(ledger).values() for item in items]
        raise BudgetExhausted("\n".join([f"budget exhausted: {reason}", *items]))


def stop(ledger, reason):
    snapshot = state(ledger)
    items = open_items(ledger)
    early = (snapshot["budget"] is not None and snapshot["exhausted"] is None
             and snapshot["attempts_used"] > 0 and snapshot["no_progress"] == 0)
    for claim, unresolved in items.items():
        ledger.append("budget_stop", claim, {"reason": reason, "open_items": unresolved,
                                            "early": early, "budget": snapshot}, _actor())
    return {"claims": list(items), "open_items": items, "early": early}
