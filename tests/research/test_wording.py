"""Both opening requests must match except for the pinned instruction."""
from collections import Counter
from copy import deepcopy
from itertools import permutations
from pathlib import Path
import unittest
from unittest.mock import patch

import test_formal_pilot as fixture
from test_continuation import GOAL, REPORT, pilot, pilot_verify
from test_menu_order import CANON, REV, design, floor, key, report, row
from mathproof_core import lean_try


FIRST = "Choose the first tactic."
GOAL_TEXT = "Select the tactic most likely to solve this goal. List order carries no information."


class WordingTests(unittest.TestCase):
    def test_paired_design_uses_a_separate_order_salt_and_the_same_williams_rows(self):
        menus = {g: [] for g in floor.source.GROUPS}
        for block in (9, 10):
            control, _, _, items = design(block)
            with patch.object(floor.source, "sample", return_value=list(items.values())), \
                    patch.object(pilot, "manifest", return_value=dict(sha256={})):
                plan, _, jobs, _ = floor.design(b"synthetic", floor.HERE, block, "wording")
            self.assertEqual(plan["instructions"], {"first": FIRST, "goal": GOAL_TEXT})
            self.assertEqual(plan["menus"], control["menus"])
            self.assertEqual(plan["experiment"], "wording")
            self.assertEqual(plan["continuation"], control["continuation"])
            self.assertEqual(plan["success"], control["success"])
            self.assertEqual(plan["selection"], "latest-verified")
            self.assertEqual(plan["order"], [[c["id"], 58, a] for c, _, a in jobs])
            for g in menus:
                names = [n for n, item in items.items() if item["stratum"] == g]
                goal_first = sorted(names, key=lambda n: key("BM-003/wording/v1/" + n))[:2]
                for n in names:
                    arms = [a for c, _, a in jobs if c["id"] == n]
                    self.assertEqual(arms, ["goal", "first"] if n in goal_first else ["first", "goal"])
                    menus[g].append(plan["menus"][n])
            for c, seed, arm in jobs:
                self.assertEqual(seed, 58)
                self.assertEqual(list(pilot.tactic_menu(c, arm, 0)), plan["menus"][c["id"]])
        for group in menus.values():
            for column in zip(*group, strict=True):
                self.assertCountEqual(column, CANON)
            edges = Counter(pair for menu in group for pair in zip(menu, menu[1:]))
            self.assertEqual(edges, Counter(permutations(CANON, 2)))

    def test_only_instruction_changes_and_replay_detects_a_different_instruction(self):
        case = dict(fixture.CASE, opening_menu=REV)
        with fixture.FormalPilotTests().workers() as (tmp, cfg, requests, _), \
                patch.object(fixture, "FINAL", dict(fixture.FINAL, route="linarith")):
            partial = dict(REPORT, errors=[dict(GOAL, message="⊢ 3 = 3")])
            lean_try.try_file.side_effect = [partial, dict(REPORT, errors=[])] * 2
            for arm in ("first", "goal"):
                args = Path(tmp)/arm, case, fixture.TARGET, arm, 58, cfg
                recorded = pilot.trajectory(*args, pilot.WALL)
                self.assertEqual(recorded["menu"], REV)
                self.assertEqual(recorded["opening"], "linarith")
                self.assertEqual(recorded["choice"], dict(proposed="linarith", route="nlinarith", rule="fixed"))
                pilot_verify.verify_row(*args, recorded, set())
                with patch.dict(pilot.WORDING, {arm: "Changed instruction."}), \
                        self.assertRaisesRegex(ValueError, "prompt mismatch"):
                    pilot_verify.verify_row(*args, recorded, set())
            expected = deepcopy(requests[0])
            self.assertIn(", ".join(REV), expected["prompt"])
            self.assertEqual(expected["schema"]["properties"]["route"]["enum"], REV)
            self.assertEqual(expected["prompt"].count(FIRST), 1)
            expected["prompt"] = expected["prompt"].replace(FIRST, GOAL_TEXT)
            self.assertEqual(requests[3], expected)
            self.assertEqual(requests[1:3], requests[4:6])
            for req in requests[1:3]:
                self.assertIn(", ".join(CANON), req["prompt"])
                self.assertNotIn(GOAL_TEXT, req["prompt"])
                self.assertNotIn(FIRST, req["prompt"])
            self.assertEqual(requests[2]["schema"]["properties"]["route"]["enum"], CANON)

    def test_reject_crossed_prompt_even_when_the_menu_is_identical(self):
        for arm, other in (("first", "goal"), ("goal", "first")):
            for menu in (CANON, REV):
                case = dict(fixture.CASE, opening_menu=menu)
                trial = pilot.Trial(case, fixture.TARGET, arm, 58, None, {"digest": "a"*64})
                crossed = pilot.prompt(case, fixture.TARGET, other, 0, [])
                with self.assertRaisesRegex(ValueError, "opening prompt"):
                    trial.model_request(crossed, "mock", 0)
            with self.assertRaises(ValueError):
                pilot.tactic_menu(fixture.CASE, arm, 0)
            with self.assertRaises(ValueError):
                pilot.tactic_menu(dict(fixture.CASE, opening_menu=CANON[:-1]), arm, 0)

    def test_ordinary_revision_preserves_the_same_draft_and_restores_the_menu(self):
        with fixture.FormalPilotTests().workers(bad_tactic="omega") as (tmp, cfg, requests, _):
            for arm in ("first", "goal"):
                args = Path(tmp)/arm, dict(fixture.CASE, opening_menu=REV), fixture.TARGET, arm, 58, cfg
                r = pilot.trajectory(*args, pilot.WALL)
                pilot_verify.verify_row(*args, r, set())
                self.assertEqual(r["draft"], fixture.DRAFT)
                self.assertIsNone(r["choice"])
                self.assertFalse(r["candidate"])
            self.assertEqual(requests[1:3], requests[4:6])
            self.assertEqual(requests[2]["schema"]["properties"]["route"]["enum"], CANON)

    def test_signed_direction_positions_and_retention(self):
        proof = key("proof")
        for left, right, field in (("ring", "norm_num", "to_first"), ("norm_num", "ring", "from_first")):
            rows = [row("first", left), row("goal", right, draft=proof)]
            r = floor.preservation(rows[::-1], {proof: report(True)}, "wording")
            self.assertEqual(r["changed_openings"], ["synthetic"])
            self.assertEqual(r[field], ["synthetic"])
            self.assertEqual(r["positions"]["goal"][REV.index(right)], 1)
            self.assertEqual(r["positions"]["first"][REV.index(left)], 1)
            self.assertEqual(r["comparison"]["wins"], 1)
            self.assertEqual(r["final_only"]["ties"], 1)
            self.assertEqual(r["recovered"], {"goal": 1, "first": 0})
            self.assertFalse(r["comparison"]["margin_met"])

    def test_same_choice_nonfront_switch_and_missing_choice(self):
        for a, b in (("omega","omega"), ("omega","grind"), (None,"ring"), ("norm_num",None)):
            r = floor.preservation([row("first",a), row("goal",b)], {}, "wording")
            self.assertEqual(r["changed_openings"], ["synthetic"] if b=="grind" else [])
            self.assertEqual(bool(r["missing_openings"]), None in (a,b))
            self.assertEqual(r["to_first"] + r["from_first"], [])
            self.assertEqual(r["comparison"]["ties"], 1)

    def test_mismatched_menu_and_untrusted_choice_rejected(self):
        first = row("first", "omega")
        for bad in (row("goal","omega",menu=CANON), row("goal","omega",menu=REV[:-1]),
                    row("goal","sorry"), row("goal",None,draft=key("proof")),
                    row("goal","omega",partial="omega",prefix="omega",
                        choice=dict(proposed="omega",route="grind",rule="fixed"))):
            checks = {key("proof"): report(True)} if bad["draft"] else {}
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                floor.preservation([first, bad], checks, "wording")
