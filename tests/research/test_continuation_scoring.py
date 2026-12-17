"""Synthetic assignment and paired scoring for the continuation experiment."""
import unittest
from unittest.mock import Mock, patch

from test_preservation import key, report, trial
from test_proof_floor import ITEM, floor


class AssignmentTests(unittest.TestCase):
    def setUp(self):
        items = []
        self.expected = {}
        for group in floor.source.GROUPS:
            names = [f"{group}sample_{i}" for i in range(4)]
            first = sorted(names, key=lambda n: key("BM-003/continue/v1/" + n))[:2]
            for name in names:
                theorem = ITEM["theorem"].replace("synthetic", name)
                items.append(dict(ITEM, name=name, theorem=theorem, stratum=group))
                arms = ["continue", "restart"]
                self.expected[name] = arms if name in first else arms[::-1]
        self.enterContext(patch.object(floor.source, "sample", return_value=items))
        self.enterContext(patch.object(floor.pilot, "manifest",
                                       side_effect=lambda *a, **kw: {"sha256": {}}))
        self.plan, _, self.jobs, _ = floor.design(b"synthetic", floor.HERE, experiment="continuation")

    def test_plan_pins_hash_ranked_pairs_within_each_stratum(self):
        self.assertEqual(self.plan["experiment"], "continuation")
        order = [[case["id"], seed, arm] for case, seed, arm in self.jobs]
        self.assertEqual(len(order), 24)
        self.assertEqual(self.plan["order"], order)
        actual = {}
        for name, _, arm in order:
            actual.setdefault(name, []).append(arm)
        self.assertEqual(actual, self.expected)

    def test_pinned_plan_rejects_a_switch_to_review(self):
        args = Mock(project=floor.HERE, block=0, experiment="continuation")
        args.data.read_bytes.return_value = b"synthetic"
        raw = (floor.pilot.encode(self.plan) + "\n").encode()
        args.plan.read_bytes.return_value = raw
        pin = floor.pilot.digest(raw)
        self.assertEqual(floor.pinned(args, pin)[0], self.plan)
        args.experiment = "review"
        with self.assertRaises(ValueError):
            floor.pinned(args, pin)


def row(arm, *, partial=None, prefix=None, **fields):
    return dict(trial(arm, **fields), partial=partial, prefix=prefix)


def matched_pair(name="synthetic"):
    return [row("restart", name=name, partial="simp_all"),
            row("continue", name=name, partial="simp_all", prefix="simp_all", revision=key(name))]


def score(rows, checks):
    return floor.preservation(rows, checks, experiment="continuation")


class ContinuationScoringTests(unittest.TestCase):
    def setUp(self):
        self.restart, self.cont = matched_pair()
        self.checks = {key("synthetic"): report(True)}

    def test_one_verified_matched_win_is_sufficient(self):
        result = score([self.cont, self.restart], self.checks)
        self.assertEqual(result["comparison"]["successes"], {"restart": 0, "continue": 1})
        self.assertEqual(result["comparison"]["wins"], 1)
        self.assertIs(result["continuation_met"], True)
        self.assertNotIn("retention_met", result)

    def test_unmatched_or_unused_partial_wins_without_meeting_criterion(self):
        for a, b in [(dict(self.restart, partial="ring"), self.cont),
                     (self.restart, dict(self.cont, prefix=None)),
                     (row("restart"), row("continue", revision=key("synthetic")))]:
            with self.subTest(restart=a, cont=b):
                result = score([a, b], self.checks)
                self.assertEqual(result["comparison"]["wins"], 1)
                self.assertIs(result["continuation_met"], False)

    def test_failed_prefixed_revision_gets_no_credit(self):
        result = score(matched_pair(), {key("synthetic"): report(False)})
        self.assertEqual(result["comparison"]["wins"], 0)
        self.assertIs(result["continuation_met"], False)

    def test_tied_prefix_cannot_qualify_a_draft_win_on_another_target(self):
        rows = [dict(self.restart, candidate=key("restart")), self.cont,
                row("restart", name="other"), row("continue", name="other", draft=key("draft"))]
        checks = {**self.checks, key("restart"): report(True),
                  key("draft"): dict(report(True), name="other")}
        result = score(rows, checks)
        self.assertEqual(result["comparison"]["wins"], 1)
        self.assertEqual(result["final_only"]["successes"], {"restart": 1, "continue": 1})
        self.assertEqual(result["recovered"], {"restart": 0, "continue": 1})
        self.assertIs(result["continuation_met"], False)

    def test_one_restart_only_recovery_vetoes_two_matched_wins(self):
        rows = [*matched_pair("a"), *matched_pair("b"),
                row("restart", name="c", draft=key("c")), row("continue", name="c")]
        result = score(rows, {key(n): dict(report(True), name=n) for n in ("a", "b", "c")})
        self.assertEqual(result["comparison"]["wins"], 2)
        self.assertEqual(result["comparison"]["losses"], 1)
        self.assertEqual(result["recovered"], {"restart": 1, "continue": 0})
        self.assertIs(result["continuation_met"], False)

    def test_rejects_invalid_pairs_and_unexpected_sources(self):
        a, b = self.restart, self.cont
        for rows in ([b], [a, b, a], [dict(a, arm="baseline"), b],
                     [a, dict(b, prefix="omega")], [dict(a, prefix="simp_all"), b],
                     [dict(a, partial="sorry"), b], [dict(a, draft=key("synthetic")), b]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                score(rows, self.checks)
        with self.assertRaises(ValueError):
            score([a, b], {**self.checks, key("extra"): report(False)})
