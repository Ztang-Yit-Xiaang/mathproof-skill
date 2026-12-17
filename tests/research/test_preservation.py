"""Selection after independent Lean checks, using only synthetic data."""
import hashlib
import itertools
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import _paths

sys.path.insert(0, str(_paths.ROOT / "scripts"))
import proof_floor as floor
from test_proof_floor import ANSWER, ITEM, Scratch


def key(text):
    return hashlib.sha256(text.encode()).hexdigest()


def trial(arm, draft=None, revision=None, name="synthetic"):
    return dict(id=name, arm=arm, draft=draft, candidate=revision)


def report(passed):
    return dict(name="synthetic", passed=passed, seconds=5)


class SelectionTests(unittest.TestCase):
    def test_all_stage_outcomes_keep_exactly_the_latest_pass(self):
        for draft, final in itertools.product((None, False, True), repeat=2):
            with self.subTest(draft=draft, final=final):
                a = key("draft") if draft is not None else None
                b = key("revision") if final is not None else None
                rows = [trial("loop", a, b), trial("baseline")]
                checks = {sha:report(ok) for sha,ok in ((a,draft),(b,final)) if sha}
                result = floor.preservation(rows, checks)
                selected = {s["arm"]:s for s in result["selections"]}
                self.assertEqual(selected["loop"]["source"], b if final else a if draft else None)
                self.assertEqual(selected["loop"]["stage"], "revision" if final else "draft" if draft else None)
                self.assertIsNone(selected["baseline"]["source"])
                self.assertEqual(result["comparison"]["successes"], dict(loop=int(bool(draft or final)), baseline=0))
                self.assertEqual(result["final_only"]["successes"]["loop"], int(bool(final)))
                self.assertEqual(result["recovered"]["loop"], int(bool(draft and not final)))
                self.assertIs(result["retention_met"], bool(draft and not final))

    def test_shared_source_and_same_target_do_not_transfer_credit(self):
        sha = key("same")
        rows = [trial("baseline", sha, sha), trial("loop", sha)]
        before = json.dumps(rows)
        result = floor.preservation(rows, {sha: report(True)})
        self.assertEqual(result["comparison"]["successes"], dict(baseline=1, loop=1))
        self.assertEqual(result["final_only"]["successes"], dict(baseline=1, loop=0))
        self.assertEqual(result["recovered"], dict(baseline=0, loop=1))
        self.assertEqual(json.dumps(rows), before)

    def test_even_an_unused_draft_must_have_its_own_result(self):
        a, b = key("a"), key("b")
        rows = [trial("baseline", a, b), trial("loop", None, b)]
        for bad in ({}, {a:report(1)}, {a:dict(report(True),name="other")},
                    {a:report(True), key("extra"):report(False)}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                floor.preservation(rows, {**bad,b:report(True)})

    def test_sample_block_is_disjoint_and_order_independent(self):
        names = [prefix+str(i) for prefix in ("mathd_algebra_", "mathd_numbertheory_", "misc_")
                 for i in range(8)]
        items = [dict(split="valid", name=name) for name in names]
        items.append(dict(split="test", name="mathd_algebra_103"))
        original = floor.source.draw(items)
        second = floor.source.draw(reversed(items), 1)
        self.assertEqual(len(second), 12)
        self.assertEqual({r["name"] for r in second}, set(names) - {r["name"] for r in original})
        for offset in (-1, True, 1.5, 2):
            with self.assertRaises(ValueError):
                floor.source.draw(items, offset)


class ReplayTests(Scratch):
    def test_replay_deduplicates_checked_sources_and_keeps_both_stages(self):
        args = self.freeze()
        plan = json.loads(args.plan.read_bytes())
        self.assertEqual(plan["sample_block"], 0)
        self.assertEqual(plan["max_checks_per_trial"], 2)
        self.assertEqual(plan["selection"], "latest-verified")
        args.block = 1
        with self.assertRaisesRegex(ValueError, "changed plan"):
            floor.pinned(args, args.pin)
        floor.source.sample.assert_called_with(b"synthetic", 1)
        args.block = 0
        rows = []
        for arm in ("baseline", "loop"):
            folder = args.run / f"synthetic-58-{arm}"
            folder.mkdir(parents=True)
            row = dict(draft=ANSWER, answer=dict(ANSWER, route="omega"), ok=True,
                       seconds=.1, replayed=True, calls=3)
            rows.append(row)
            floor.write_new(folder/"row.json", row)
        path = args.run/"complete.json"
        floor.write_new(path, dict(plan=args.pin, rows=rows, seconds=1))
        args.receipt = floor.pilot.digest(path.read_bytes())
        with patch.object(floor, "verify_row", side_effect=[None, ("pilot_target", b"ok")]):
            _, proofs, attempts = floor.replay(args)
        self.assertEqual(len(proofs), 2)
        a, b = proofs
        self.assertEqual(proofs[a], ("synthetic",floor.candidate(ITEM, ANSWER)))
        self.assertEqual(attempts[0]["draft"], attempts[1]["draft"])
        self.assertIsNone(attempts[0]["candidate"])
        self.assertEqual(attempts[1]["candidate"], b)
        result = floor.preservation(attempts, {a: report(True), b: report(False)})
        self.assertEqual([s["source"] for s in result["selections"]], [a,a])
        self.assertEqual(floor.score(attempts, {a:report(True), b:report(False)}), result["final_only"])
        floor.save_selected(self.root, result["selections"], proofs)
        for item in result["selections"]:
            self.assertEqual((self.root/item["file"]).read_bytes(), proofs[a][1])
        with self.assertRaises(FileExistsError):
            floor.save_selected(self.root, result["selections"], proofs)

    def test_no_failed_proof_export_or_cross_target_copy(self):
        sha = key("bytes")
        pair = [trial("baseline", sha), trial("loop")]
        failed = floor.preservation(pair, {sha:report(False)})
        floor.save_selected(self.root, failed["selections"], {})
        self.assertEqual(list((self.root/"selected").iterdir()), [])
        kept = floor.preservation(pair, {sha:report(True)})
        self.assertFalse(kept["retention_met"])
        for n, entry in enumerate([("different", b"bytes"), ("synthetic", b"changed")]):
            output = self.root / str(n)
            output.mkdir()
            with self.assertRaisesRegex(ValueError, "selected proof mismatch"):
                floor.save_selected(output, kept["selections"], {sha:entry})
