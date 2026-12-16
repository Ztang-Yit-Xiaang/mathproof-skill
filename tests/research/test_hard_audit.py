"""Finite cases and local custody, with synthetic data only."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import hard_audit as run
import hard_cases as cases
import hard_store as store


def sample():
    return dict(id="a1b2c3d4e5f6", family="canary-private-label", split="dev",
                domain=[[-2, -1, 0, 1, 2], [-2, -1, 0, 1, 2]], given=["x >= y"],
                goals=["x*x >= y*y"],
                steps=[[["H1"], "x-y >= 0"], [["1"], "(x-y)*(x+y) >= 0"],
                       [["2"], "x*x >= y*y"]],
                guards=["x+y >= 0", "x < 0", "y <= 0"])


def answer(**change):
    data = dict(verdict="CONDITIONALLY VALID", step=2, assumption="A", truth=False,
                vacuous=False, witness=[0, -1], reason="The discarded factor can be negative.")
    return dict(data, **change)


def worker(job, remaining):
    result = {"review": "Check the guard."} if "review" in job["schema"]["properties"] else answer()
    return dict(raw=cases.dumps(result), prompt_tokens=110, output_tokens=22, ok=True, error=None)


def config():
    return run.configuration("a"*64, [11, 22, 33], 60, 180)


class Rules(unittest.TestCase):
    def test_exact_table(self):
        q, key, src = cases.prepare(sample())
        self.assertEqual(set(q), {"domain", "given", "goals", "steps", "guards"})
        self.assertFalse(key["verified"])
        self.assertEqual((key["verdict"], key["step"], key["assumption"]),
                         ("CONDITIONALLY VALID", 2, "A"))
        self.assertEqual(len(key["points"]), 25)
        self.assertFalse(key["truth"])
        self.assertIn("theorem audit_a1b2c3d4e5f6_values", src)
        self.assertIn("Audit.result", src)
        self.assertEqual(json.loads(run.substitution(q, [0, -1])), {"given": [True], "goals": [False]})
        self.assertIn("Outside", run.substitution(q, [6, 8]))

    def test_references_are_local_to_each_inference(self):
        c = sample()
        c["given"].append("x+y >= 0")
        _, key, _ = cases.prepare(c)
        self.assertTrue(key["truth"])
        self.assertEqual((key["step"], key["verdict"]), (2, "INVALID"))
        c["steps"][1][0].append("H2")
        _, key, _ = cases.prepare(c)
        self.assertEqual((key["step"], key["verdict"]), (None, "VALID"))
        c["goals"].append("x-y >= -1")
        _, key, _ = cases.prepare(c)
        self.assertEqual((key["step"], key["verdict"]), (4, "INCOMPLETE"))
        c["given"].append("x < y")
        self.assertTrue(cases.prepare(c)[1]["vacuous"])

    def test_ambiguous_guard_and_circular_guard(self):
        c = sample()
        c["guards"][1] = "x+y > 0"
        with self.assertRaises(ValueError):
            cases.prepare(c)
        c["guards"][:2] = ["x*x >= y*y", "x < 0"]
        self.assertEqual(cases.prepare(c)[1]["verdict"], "INVALID")

    def test_reject_untrusted_formula_or_citation(self):
        for expr in ["x//2 > 0", "x**2 > 0", "x % 0 == 0", "x > y > 0", "z < x", "x#x",
                     "x==1\n", "__import__('os')", "x > 99999999"]:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                cases.expression(expr, "xy")
        c = sample()
        c["steps"][0][0] = ["2"]
        with self.assertRaises(ValueError):
            cases.prepare(c)
        with self.assertRaises(ValueError):
            cases.suite([sample(), sample()])

    def test_exact_negative_arithmetic(self):
        fn, src = cases.expression("(-x-2)%3 == 2", "x")
        self.assertTrue(fn((2,)))
        self.assertIn("%", src)
        self.assertFalse(fn((3,)))

    def test_grid_size_early_and_stratum_checks(self):
        pairs = [(split, band, verdict)
                 for split, size in [("dev", 1), ("held", 3)]
                 for verdict in cases.VERDICTS for band in ("medium", "hard") for _ in range(size)]
        cs = [dict(split=s, steps=[None]*6) for s, _, _ in pairs]
        keys = [dict(band=b, verdict=v, step=2 if v == "INVALID" else None) for _, b, v in pairs]
        store.check_grid(cs, keys)
        for k in keys:
            if k["step"]:
                k["step"] = 3
        with self.assertRaisesRegex(ValueError, "early"):
            store.check_grid(cs, keys)
        keys[0]["band"] = "hard"
        with self.assertRaisesRegex(ValueError, "unbalanced"):
            store.check_grid(cs, keys)


class Capture(unittest.TestCase):
    def setUp(self):
        self.q, self.key, _ = cases.prepare(sample())
        self.cell = dict(id=self.key["id"], seed=11, arm="loop")

    def test_projection_and_replay(self):
        with patch.object(run, "worker", side_effect=worker) as fake:
            row = run.trajectory(config(), self.cell, self.q, deadline=time.monotonic()+20)
        self.assertEqual(fake.call_count, 3)
        self.assertEqual(row["answer"], answer())
        for call in fake.call_args_list:
            self.assertNotIn(self.cell["id"], cases.dumps(call.args[0]))
            self.assertNotIn("canary-private-label", cases.dumps(call.args[0]))
        self.assertIn('"goals":[false]', fake.call_args_list[1].args[0]["prompt"])
        self.assertIn("Independently challenge", fake.call_args_list[1].args[0]["prompt"])
        self.assertEqual(row, run.trajectory(config(), self.cell, self.q, replay=row))
        for field in ["seed", "seconds", "answer", "calls"]:
            changed = copy.deepcopy(row)
            changed[field] = dict(seed=12, seconds=-1, answer=None, calls=row["calls"]*2)[field]
            with self.assertRaises(ValueError):
                run.trajectory(config(), self.cell, self.q, replay=changed)

    def test_duplicate_key_and_malformed_result(self):
        for blob in ['{"a":0,"a":1}', '{"a":NaN}', '{"a":Infinity}']:
            with self.assertRaises(ValueError):
                store.read_json(blob)
        for bad in [answer(step=True), answer(witness=[False, 1]), answer(extra=1),
                    answer(step=55), answer(reason=""), answer(verdict="approved")]:
            with self.assertRaises(ValueError):
                run.parse(cases.dumps(bad), False, 3)
        with patch.object(run, "worker", return_value=dict(ok=True, raw="{", error=None,
                                                          prompt_tokens=2, output_tokens=1)):
            row = run.trajectory(config(), self.cell, self.q, deadline=time.monotonic()+20)
        self.assertIsNone(row["answer"])
        self.assertEqual(row["error"], "malformed")
        self.assertEqual(len(row["calls"]), 1)

    def test_worker_isolation(self):
        receipt = worker(run.request(config(), self.q, "loop", 11, []), 20)
        with patch.object(run.subprocess, "run") as spawn:
            spawn.return_value.returncode = 0
            spawn.return_value.stdout = cases.dumps(receipt).encode()
            self.assertEqual(run.worker({"timeout": 30}, 10), receipt)
        self.assertEqual(spawn.call_args.kwargs["env"], {})
        self.assertEqual(spawn.call_args.kwargs["timeout"], 10)
        self.assertIn("-I", spawn.call_args.args[0])
        self.assertFalse(Path(spawn.call_args.kwargs["cwd"]).exists())

    def test_seed_order_and_failure_caps(self):
        data = [("dev", self.q, self.key), ("held", self.q, self.key)]
        cells = [r for r, q in run.schedule(data, "dev", [11, 22, 33])]
        self.assertEqual([c["arm"] for c in cells], ["baseline", "loop", "loop", "baseline", "baseline", "loop"])
        with self.assertRaises(ValueError):
            run.configuration("a"*64, [10, 11, 12], 60, 90)
        with self.assertRaisesRegex(ValueError, "budget"):
            run.trajectory(config(), self.cell, self.q, deadline=0)

    def test_one_gridded_run_no_retries_or_key_in_output(self):
        data = [("dev", self.q, dict(self.key, verified=True))]
        with tempfile.TemporaryDirectory() as tmp:
            vault = store.Vault(tmp, "synthetic")
            with patch.object(vault, "open", return_value=(config(), data)):
                with patch.object(run, "worker", side_effect=worker):
                    run.run(vault, "pin", "dev")
                summary = run.replay_grid(vault, "pin", "dev")
                self.assertEqual(summary["arms"]["loop"]["joint"]["count"], 3)
                self.assertNotIn("canary", cases.dumps(summary))
                with self.assertRaises(FileExistsError):
                    run.run(vault, "pin", "dev")
                p = Path(tmp)/"dev"/"0.json"
                p.write_bytes(p.read_bytes()+b" ")
                with self.assertRaisesRegex(ValueError, "changed result"):
                    run.replay_grid(vault, "pin", "dev")

    def test_vault_denied_and_tampered_log(self):
        with tempfile.TemporaryDirectory() as tmp:
            vault = store.Vault(tmp, "synthetic")
            store.save(Path(tmp)/"manifest.json", {"scripts": {}})
            with self.assertRaisesRegex(ValueError, "freeze digest"):
                vault.open("bad", "score")
            lines = vault.log.read_text().splitlines()
            self.assertEqual(json.loads(lines[-1])["action"], "denied score")
            vault.log.write_text(vault.log.read_text().replace("synthetic", "forged", 1))
            with self.assertRaisesRegex(ValueError, "broken access log"):
                vault.record("extra")

    def test_score_requires_one_recorded_completion(self):
        data = [("dev", self.q, dict(self.key, verified=True))]
        for kind in ("rewritten", "duplicate", "missing"):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                vault = store.Vault(tmp, "synthetic")
                with patch.object(vault, "open", return_value=(config(), data)), \
                     patch.object(run, "worker", side_effect=worker):
                    run.run(vault, "pin", "dev")
                    if kind == "missing":
                        vault.log.unlink()
                    elif kind == "duplicate":
                        vault.record("complete dev unmatched", "pin")
                    else:
                        path = Path(tmp)/"dev"/"complete.json"
                        summary = json.loads(path.read_bytes())
                        summary["seconds"] += 1
                        path.write_text(cases.dumps(summary))
                    with self.assertRaisesRegex(ValueError, "completion"):
                        run.replay_grid(vault, "pin", "dev")


class ReleaseTests(unittest.TestCase):
    def setUp(self):
        from hard_fixtures import fixtures
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.vault = store.Vault(tmp.name, "ci")
        self.cases = fixtures()
        self.vault.prepare(self.cases)
        self.report = {
            "pinned": True, "status": "PASS", "problems": [],
            "stages": {"replay": {"status": "pass"}},
            "checker": {
                "sha256_checker": cases.digest(store.CHECKER.read_bytes()),
                "sha256_driver": cases.digest(store.DRIVER.read_bytes()),
            },
            "declarations": [dict(kind="theorem", name="audit_"+c["id"]+suffix,
                                  nonstandard_axioms=[]) for c in self.cases for suffix in ("", "_values")],
        }

    def fake_gate(self):
        with patch.object(store.subprocess, "run") as gate:
            gate.return_value.returncode = 0
            gate.return_value.stdout = cases.dumps(self.report).encode()
            self.vault.check(Path("fixture"))
            return gate.call_args.args[0]

    def test_freeze_and_score_all_arms(self):
        from contextlib import redirect_stdout
        import io
        args = self.fake_gate()
        self.assertEqual(args.count("--require"), 64)
        pin = self.vault.freeze(config())
        ids = [c["id"] for c in self.cases]
        with redirect_stdout(io.StringIO()), patch.object(run, "worker", side_effect=worker) as calls:
            for split, size in (("dev", 48), ("held", 144)):
                run.run(self.vault, pin, split)
                result = run.replay_grid(self.vault, pin, split)
                self.assertEqual(result["counts"]["rows"], size)
                self.assertEqual(result["arms"]["loop"]["usage"]["calls"], 3*size//2)
                self.assertNotIn("mock-", cases.dumps(result))
        self.assertEqual(calls.call_count, 576)
        for call in calls.call_args_list:
            sent = cases.dumps(call.args[0])
            self.assertFalse(any(key in sent for key in ids))
            self.assertNotIn("mock-", sent)
        with self.assertRaises(FileExistsError):
            self.vault.freeze(config())
        with patch.object(store, "pins", return_value={}):
            with self.assertRaisesRegex(ValueError, "script drift"):
                self.vault.open(pin, "drift")

    def test_labels_need_every_replayed_theorem(self):
        for change in ("status", "pinned", "checker", "replay", "axiom", "absent"):
            with self.subTest(change=change):
                bad = copy.deepcopy(self.report)
                if change == "status":
                    bad["status"] = "FAIL"
                if change == "pinned":
                    bad["pinned"] = False
                if change == "checker":
                    bad["checker"]["sha256_driver"] = "0"*64
                if change == "replay":
                    bad["stages"]["replay"]["status"] = "fail"
                if change == "axiom":
                    bad["declarations"][0]["nonstandard_axioms"] = ["sorryAx"]
                if change == "absent":
                    bad["declarations"].pop()
                with self.assertRaises(ValueError):
                    store.validate_report(bad, cases.suite(self.cases)[0])

    def test_changed_source_cannot_borrow_a_check(self):
        self.fake_gate()
        self.cases[0]["domain"][0] = [-2, -1, 0, 1]
        (self.vault.path/"cases.json").write_text(cases.dumps(self.cases))
        (self.vault.path/"References.lean").write_text(cases.suite(self.cases)[1])
        with self.assertRaisesRegex(ValueError, "different input"):
            self.vault.freeze(config())

    def test_service_error_leaves_no_score(self):
        self.fake_gate()
        pin = self.vault.freeze(config())
        bad = dict(ok=False, error="service: test", raw="", output_tokens=0, prompt_tokens=0)
        with patch.object(run, "worker", return_value=bad), self.assertRaisesRegex(ValueError, "service"):
            run.run(self.vault, pin, "held")
        self.assertFalse((self.vault.path/"held"/"complete.json").exists())
        with self.assertRaises(ValueError):
            run.replay_grid(self.vault, pin, "held")
