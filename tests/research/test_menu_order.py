"""Counterbalancing can affect only the two menu lists in the first model call."""
from collections import Counter
from copy import deepcopy
from itertools import permutations
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import test_formal_pilot as fixture
from test_continuation import GOAL, REPORT, pilot, pilot_verify
from test_preservation import key, report
from test_proof_floor import floor, ITEM
from mathproof_core import lean_try


CANON = list(pilot.TACTICS)
REV = CANON[::-1]


def design(block):
    items = []
    for i, group in enumerate(floor.source.GROUPS):
        for j in range(4):
            name = f"toy{i}_{block}_{j}"
            items.append(dict(ITEM, name=name, stratum=group,
                              theorem=ITEM["theorem"].replace("synthetic", name)))
    with patch.object(floor.source, "sample", return_value=items), \
            patch.object(pilot, "manifest", return_value=dict(sha256={})):
        return floor.design(b"synthetic", floor.HERE, block, "menu")


class MenuTests(unittest.TestCase):
    def test_balance_position_neighbors_strata_and_first_arm(self):
        groups = {g: [] for g in floor.source.GROUPS}
        for block in [7, 8]:
            plan, _, jobs, items = design(block)
            self.assertEqual(plan["experiment"], "menu")
            self.assertEqual(plan["tactics"], CANON)
            self.assertEqual(plan["selection"], "latest-verified")
            self.assertIn("nlinarith", plan["continuation"])
            self.assertEqual(plan["order"], [[c["id"], seed, a] for c, seed, a in jobs])
            for case, _, _ in jobs:
                self.assertEqual(case["opening_menu"], plan["menus"][case["id"]])
            for g in groups:
                names = [n for n, r in items.items() if r["stratum"] == g]
                first = sorted(names, key=lambda n: key("BM-003/menu/v1/" + n))[:2]
                for name in names:
                    arms = [a for c, _, a in jobs if c["id"] == name]
                    self.assertEqual(arms, ["balanced", "fixed"] if name in first else ["fixed", "balanced"])
                    groups[g].append(plan["menus"][name])
        for menus in groups.values():
            self.assertEqual(menus.count(CANON), 1)
            for column in zip(*menus, strict=True):
                self.assertCountEqual(column, CANON)
            neighbors = Counter(pair for menu in menus for pair in zip(menu, menu[1:]))
            self.assertEqual(neighbors, Counter(permutations(CANON, 2)))

    def test_assignment_is_independent_of_input_order(self):
        plan, _, _, items = design(7)
        self.assertEqual(plan["menus"], floor.opening_menus(list(reversed(items.values())), 7))
        for i, g in enumerate(floor.source.GROUPS):
            names = sorted((n for n in items if items[n]["stratum"] == g),
                           key=lambda n: key("BM-003/menu-row/v1/" + n))
            first = [CANON.index(plan["menus"][n][0]) for n in names]
            self.assertEqual(first, [[7, 6, 4, 2], [4, 2, 0, 1], [0, 1, 3, 5]][i])

    def test_reject_arbitrary_duplicated_and_missing_tactics(self):
        for menu in (None, [], CANON[:-1], CANON + ["omega"], ["ring"]*8,
                     [None] + CANON[1:], ["sorry"] + CANON[1:], [True] + CANON[1:]):
            case = dict(fixture.CASE, opening_menu=menu)
            with self.subTest(menu=menu), self.assertRaises(ValueError):
                pilot.prompt(case, fixture.TARGET, "balanced", 0, [])

    def test_crossed_opening_prompts_are_rejected_before_inference(self):
        case = dict(fixture.CASE, opening_menu=REV)
        for arm, other in (("balanced", "fixed"), ("fixed", "balanced")):
            trial = pilot.Trial(case, fixture.TARGET, arm, 58, None, {"digest": "a"*64})
            wrong = pilot.prompt(case, fixture.TARGET, other, 0, [])
            with self.assertRaisesRegex(ValueError, "opening prompt"):
                trial.model_request(wrong, "mock", 0)

    def test_only_first_request_changes_and_both_menus_match(self):
        with fixture.FormalPilotTests().workers() as (tmp, cfg, requests, _), \
                patch.object(fixture, "FINAL", dict(fixture.FINAL, route="linarith")):
            case = dict(fixture.CASE, claim=fixture.CASE["claim"]+" := by", opening_menu=REV)
            target = floor.source.proposition("toy", case["claim"])
            jobs = [(case, 58, a) for a in ("fixed", "balanced")]
            item = dict(name="toy", theorem=case["claim"], prop=target, stratum="other")
            args = SimpleNamespace(run=Path(tmp), pin=key("plan"))
            fb = dict(REPORT, errors=[dict(GOAL, message="⊢ 3 = 3")])
            lean_try.try_file.side_effect = [fb, dict(REPORT, errors=[])] * 2
            rows = []
            for _, seed, arm in jobs:
                folder = args.run / f"toy-58-{arm}"
                trial = folder, case, target, arm, seed, cfg
                row = pilot.trajectory(*trial, pilot.WALL)
                rows.append(row)
                self.assertEqual(row["opening"], "linarith")
                self.assertEqual(row["menu"], REV if arm == "balanced" else CANON)
                self.assertEqual(row["choice"], dict(proposed="linarith", route="nlinarith", rule="fixed"))
                floor.write_new(folder/"row.json", row)
                for change in (dict(menu=row["menu"][::-1]), dict(opening="aesop")):
                    with self.assertRaisesRegex(ValueError, "row mismatch"):
                        pilot_verify.verify_row(*trial, dict(row, **change), set())
                if arm == "balanced":
                    # Retain the assigned prompt but replay with the old JSON
                    # enum. A prompt-only verifier would accept this change.
                    request = pilot.Trial.model_request

                    def stale_schema(trial, text, model, stage):
                        result = request(trial, text, model, stage)
                        if stage == 0:
                            result["schema"]["properties"]["route"]["enum"] = CANON
                        return result

                    with patch.object(pilot.Trial, "model_request", stale_schema), \
                            self.assertRaisesRegex(ValueError, "formal generation settings mismatch"):
                        pilot_verify.verify_row(*trial, row, set())
                    with self.assertRaisesRegex(ValueError, "prompt mismatch"):
                        pilot_verify.verify_row(folder, dict(case, opening_menu=CANON), target,
                                               arm, seed, cfg, row, set())
            expected = deepcopy(requests[0])
            self.assertEqual(expected["schema"]["properties"]["route"]["enum"], CANON)
            self.assertIn(", ".join(CANON), expected["prompt"])
            expected["prompt"] = expected["prompt"].replace(", ".join(CANON), ", ".join(REV))
            expected["schema"]["properties"]["route"]["enum"] = REV
            self.assertEqual(requests[3], expected)
            self.assertEqual(requests[1:3], requests[4:6])
            self.assertIn(", ".join(CANON), requests[5]["prompt"])
            self.assertEqual(requests[5]["schema"]["properties"]["route"]["enum"], CANON)
            file = args.run/"complete.json"
            floor.write_new(file, dict(plan=args.pin, rows=rows, seconds=sum(r["seconds"] for r in rows)))
            args.receipt = pilot.digest(file.read_bytes())
            with patch.object(floor, "pinned", return_value=({"experiment":"menu"}, cfg, jobs, {"toy":item})):
                _, proofs, attempts = floor.replay(args)
            self.assertEqual(len(proofs), 1)
            self.assertEqual([t["menu"] for t in attempts], [CANON, REV])
            self.assertEqual([t["opening"] for t in attempts], ["linarith"] * 2)

    def test_ordinary_revision_restores_canonical_menu_and_keeps_a_good_draft(self):
        with fixture.FormalPilotTests().workers(bad_tactic="omega") as (tmp, cfg, requests, _):
            case = dict(fixture.CASE, opening_menu=REV)
            args = Path(tmp)/"balanced", case, fixture.TARGET, "balanced", 58, cfg
            row = pilot.trajectory(*args, pilot.WALL)
            pilot_verify.verify_row(*args, row, set())
            self.assertEqual(row["draft"], fixture.DRAFT)
            self.assertEqual(row["opening"], "linarith")
            self.assertEqual(row["answer"]["route"], "omega")
            self.assertIsNone(row["choice"])
            self.assertIn(", ".join(CANON), requests[2]["prompt"])
            self.assertEqual(requests[2]["schema"]["properties"]["route"]["enum"], CANON)

    def test_incomplete_first_call_has_no_first_tactic(self):
        with fixture.FormalPilotTests().workers(failed_stage=0) as (tmp, cfg, _, _):
            args = Path(tmp)/"balanced", dict(fixture.CASE, opening_menu=REV), fixture.TARGET, "balanced", 58, cfg
            row = pilot.trajectory(*args, pilot.WALL)
            pilot_verify.verify_row(*args, row, set())
            self.assertIsNone(row["opening"])
            self.assertFalse(row["candidate"])


def row(arm, tactic, **kwargs):
    base = dict(id="synthetic", arm=arm, menu=CANON if arm=="fixed" else REV, opening=tactic,
                draft=None, candidate=None, partial=None, prefix=None, choice=None, pair_key=None)
    return dict(base, **kwargs)


class MenuScores(unittest.TestCase):
    def test_position_switch_and_gate_credit_are_independent(self):
        rows = [row("fixed", "simp_all"), row("balanced", "ring", draft=key("proof"))]
        for ok in (True, False):
            result = floor.preservation(rows, {key("proof"): report(ok)}, "menu")
            self.assertEqual(result["positions"], {"fixed":[1,0,0,0,0,0,0,0], "balanced":[0,1,0,0,0,0,0,0]})
            self.assertEqual(result["reordered"], ["synthetic"])
            self.assertEqual(result["changed_openings"], ["synthetic"])
            self.assertEqual(result["comparison"]["wins"], int(ok))
            self.assertEqual(result["recovered"]["balanced"], int(ok))
            self.assertFalse(result["comparison"]["margin_met"])

    def test_controls_missing_and_identical_openings_remain_in_the_denominator(self):
        for balanced, reordered, missing in [(row("balanced", "ring", menu=CANON), False, False),
                                             (row("balanced", "simp_all"), True, False),
                                             (row("balanced", None), True, True)]:
            result = floor.preservation([row("fixed","simp_all"),balanced], {}, "menu")
            self.assertEqual(bool(result["reordered"]), reordered)
            self.assertEqual(bool(result["missing_openings"]), missing)
            self.assertFalse(result["changed_openings"])
            self.assertEqual(result["comparison"]["ties"], 1)

    def test_malformed_evidence_is_rejected(self):
        fixed, other = row("fixed", "omega"), row("balanced", "omega")
        for change in (dict(menu=CANON[:-1]), dict(opening="sorry"), dict(prefix="omega"),
                       dict(partial="ring"), dict(pair_key=key("elsewhere")),
                       dict(partial="omega", prefix="omega",
                            choice=dict(proposed="omega", route="grind", rule="fixed"))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                floor.preservation([fixed,dict(other,**change)], {}, "menu")
        with self.assertRaises(ValueError):
            floor.preservation([dict(fixed,menu=REV),other], {}, "menu")
        with self.assertRaises(ValueError):
            floor.preservation([fixed,other], {key("extra"):report(True)}, "menu")
