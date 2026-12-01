"""Direct checks for budget timing, negation closure, and CLI option forwarding."""

from datetime import datetime, timedelta
from unittest.mock import patch

from test_budget import BudgetCase
from mathproof_core import budget
from mathproof_core.cli import main


class BudgetEdgeTests(BudgetCase):
    def test_advisory_wall_time_starts_at_the_first_budget(self):
        first = budget.set_budget(self.ledger, attempts=10, wall_seconds=100)
        budget.set_budget(self.ledger, attempts=10, wall_seconds=10)
        now = datetime.fromisoformat(first["ts"].replace("Z", "+00:00")) + timedelta(seconds=20)
        with patch("mathproof_core.budget.datetime", wraps=datetime) as clock:
            clock.now.return_value = now
            state = budget.state(self.ledger)
        self.assertEqual((state["seconds_used"], state["exhausted"]), (20, "wall_seconds"))

    def test_passing_negation_closes_a_claim_but_a_step_does_not(self):
        self.check("inv/a", result="pass", polarity="negation")
        self.check("inv/b", result="pass", polarity="step")
        items = budget.open_items(self.ledger)
        self.assertEqual(list(items), ["inv/b"])
        self.assertTrue(items["inv/b"])
        self.assertTrue(all(item.startswith("inv/b") for item in items["inv/b"]))

    def test_cli_set_records_all_budget_options(self):
        code = main(["budget", "set", "--dir", str(self.ledger.directory), "--attempts", "7",
                     "--wall-seconds", "60.5", "--stop-after-no-progress", "3",
                     "--progress-metric", "a new lemma"])
        self.assertEqual(code, 0)
        self.assertEqual(budget.state(self.ledger)["budget"], {
            "attempts": 7, "wall_seconds": 60.5, "stop_after_no_progress": 3,
            "progress_metric": "a new lemma",
        })
