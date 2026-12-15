"""Investigation budgets, attempt accounting, and recorded stops (IF-budget-v0)."""

from datetime import datetime, timezone
import math
import os

from . import failed_routes, obligations
from .events import validate_event
from .status import derive_status


class BudgetExhausted(Exception):
    """The investigation has no budget left for another attempt."""


def _actor():
    return {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"),
            "role": "cli", "kind": "self-declared"}


def set_budget(ledger, attempts, wall_seconds=None, stop_after_no_progress=None,
               progress_metric="a new passing check"):
    if attempts < 1:
        raise ValueError("attempts must be >= 1")
    if wall_seconds is not None and (not math.isfinite(wall_seconds) or wall_seconds < 0):
        raise ValueError("wall_seconds must be nonnegative and finite")
    return ledger.append("budget", None, {
        "attempts": attempts, "wall_seconds": wall_seconds,
        "stop_after_no_progress": stop_after_no_progress, "progress_metric": progress_metric,
    }, _actor())


def _passed(event):
    return event["kind"] == "check" and event["data"]["result"] == "pass"


def state(ledger, *, seconds_floor=0.0):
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
    seconds_used = 0.0
    for event in events:
        if event["kind"] == "agent_run":
            seconds_used += event["data"].get("seconds") or 0
        elif event["kind"] == "budget_stop":
            # A loop also spends wall time reading evidence and asking its policy.
            elapsed = event["data"].get("wall_floor")
            if type(elapsed) in (float, int) and 0 < elapsed < math.inf:
                seconds_used = max(seconds_used, elapsed)
    if not runs and budgets:
        started = datetime.fromisoformat(budgets[0]["ts"].replace("Z", "+00:00"))
        seconds_used = max(seconds_used, (datetime.now(timezone.utc) - started).total_seconds())
    if current and current.get("wall_seconds") is not None:
        seconds_used = max(seconds_floor, seconds_used)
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


def open_items(ledger, *, only_claim=None, env=None):
    """Manual stops cover open searches. A loop also owes review of a local candidate."""
    events = [e for e in ledger.read() if not validate_event(e)]
    items = {}
    for event in events:
        claim = event["claim"]
        if event["kind"] != "claim_created" or (only_claim is not None and only_claim != claim):
            continue
        status = derive_status(events, claim, env or {})
        headline = status["headline"]
        if headline in ("established", "established(partial)", "conditional", "refuted-certified"):
            continue
        patches = obligations.open_patches(ledger, events, claim)
        if patches:
            items[claim] = [obligations.describe(p) for p in patches]
        if headline in ("conflict", "judge-rejected"):
            message = f"resolve {headline} before review."
        elif status["blocked"]:
            message = "review " + ", ".join(status["blocked"]) + "."
        elif status["axes"]["kernel"] in ("passed-local", "judged"):
            if only_claim is None:
                continue
            message = "review the frozen target and challenge the current proof."
        else:
            message = "no passing check of the claim or its negation."
        items.setdefault(claim, []).insert(0, f"{claim}: {message}")
        routes = failed_routes.active(ledger, events, claim)
        if routes:
            last = routes[-1]
            items[claim].append(f"{claim}: inspect failed {last['polarity']} route at event {last['seq']} "
                                f"(fragment {last['fragment']}). Change the attempt before retrying.")
    return items


def refuse_if_exhausted(ledger):
    reason = state(ledger)["exhausted"]
    if reason:
        items = [item for items in open_items(ledger).values() for item in items]
        raise BudgetExhausted("\n".join([f"budget exhausted: {reason}", *items]))


def stop(ledger, reason, *, only_claim=None, env=None, snapshot=None):
    snapshot = snapshot if snapshot is not None else state(ledger)
    items = open_items(ledger, only_claim=only_claim, env=env)
    early = (snapshot["budget"] is not None and snapshot["exhausted"] is None
             and snapshot["attempts_used"] > 0 and snapshot["no_progress"] == 0)
    for claim, unresolved in items.items():
        data = {"reason": reason, "open_items": unresolved, "early": early, "budget": snapshot}
        if only_claim and (snapshot["budget"] or {}).get("wall_seconds") is not None:
            data["wall_floor"] = snapshot["seconds_used"]
        ledger.append("budget_stop", claim, data, _actor())
    return {"claims": list(items), "open_items": items, "early": early}
