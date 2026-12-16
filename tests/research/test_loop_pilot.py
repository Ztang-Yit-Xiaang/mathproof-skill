"""Synthetic pilot contract tests. No inference, network or Lean process needed."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import _paths
sys.path.insert(0, str(_paths.ROOT / "scripts"))
import loop_pilot as pilot
import pilot_verify
from mathproof_core import agent_runner

CASE = {"id": "test-1", "claim": "An input", "proof_steps": ["one", "two"]}
ANSWER = dict(verdict="INCOMPLETE", step=1, vacuous=False, reason="text only",
              polarity="claim", route="linarith", values=[])
TARGET = "True"
CONFIG = dict(model="local", digest="a" * 64, project="/project", scripts="/runtime")
REVIEW = dict(result="flaw", problem="gap", repair="fill it", step=1)


class InputTests(unittest.TestCase):
    def test_publish_only_complete_campaign_with_stable_pins_and_time_left(self):
        for drift, end, expected in ((False, 2, 0), (False, 5.1, 2), (True, 2, None)):
            with self.subTest(drift=drift, end=end), tempfile.TemporaryDirectory() as d:
                root = Path(d)
                runtime = root / "skill" / "scripts" / "mathproof_core"
                runtime.mkdir(parents=True)
                (runtime / "failed_routes.py").touch()
                pilot.save(root / "cases", CASE)
                pilot.save(root / "targets", {CASE["id"]: TARGET})
                out = root / "trial"
                argv = ["pilot", "--runtime", d, "--project", d, "--cases", str(root / "cases"),
                        "--targets", str(root / "targets"), "--out", str(out), "--seeds", "1",
                        "--digest", CONFIG["digest"], "--model", "local", "--campaign-seconds", "5"]
                with (patch.object(sys, "argv", argv), patch.object(sys, "path", sys.path.copy()),
                      patch.object(pilot, "manifest", side_effect=[{}, {"drift": True} if drift else {}]),
                      patch.object(pilot, "trajectory", return_value={"ok": True, "seconds": 0}),
                      patch.object(pilot.time, "monotonic", side_effect=[0, .1, 1, end]), patch("builtins.print")):
                    if drift:
                        with self.assertRaisesRegex(RuntimeError, "changed"):
                            pilot.main()
                    else:
                        self.assertEqual(pilot.main(), expected)
                self.assertEqual((out / "rows.json").exists(), expected == 0)

    def test_accepts_only_unlabelled_distinct_inputs(self):
        cases = [json.dumps(CASE)]
        targets = {CASE["id"]: TARGET}
        self.assertEqual(pilot.inputs(cases, targets), [CASE])
        for bad in (dict(argument="VALID"), dict(first_bad_step=1), dict(id="../outside"),
                    dict(id="A"), dict(claim=" "), dict(proof_steps=[]), dict(proof_steps=[True])):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pilot.inputs([json.dumps({**CASE, **bad})], targets)
        with self.assertRaises(ValueError):
            pilot.inputs(cases * 2, targets)
        for broken in ({}, {**targets, "hint": "BAD"}, {CASE["id"]: []}):
            with self.assertRaises(ValueError):
                pilot.inputs(cases, broken)

    def test_design_is_complete_alternating_and_paired(self):
        cases = [CASE, dict(CASE, id="test-2")]
        jobs = pilot.design(cases, [4, 7, 10])
        self.assertEqual(len(jobs), 12)
        self.assertEqual([a for _, _, a in jobs[::2]], ["baseline", "loop", "loop", "baseline", "baseline", "loop"])
        self.assertEqual({(c["id"], s, a) for c, s, a in jobs},
                         {(c["id"], s, a) for c in cases for s in [4, 7, 10] for a in ("baseline", "loop")})
        for seeds in ([], [4, 4], [True], [-1]):
            with self.assertRaises(ValueError):
                pilot.design(cases, seeds)

    def test_strict_model_schema(self):
        spec = pilot.schema(2, False)
        pilot.validate(ANSWER, spec)
        pilot.validate(dict(ANSWER, step=None), spec)
        for bad in (dict(verdict="somewhat"), dict(step=True), dict(step=0), dict(step=3),
                    dict(vacuous=0), dict(reason=""), dict(reason="a" * 261), dict(values=[True]),
                    dict(values=[-13]), dict(values=[2] * 9), dict(extra="anything"), dict(route="sorry")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pilot.validate({**ANSWER, **bad}, spec)
        with self.assertRaises(ValueError):
            pilot.validate(REVIEW, spec)
        pilot.validate(REVIEW, pilot.schema(2, True))

    def test_only_typed_tactics_reach_source(self):
        self.assertEqual(pilot.proof(dict(ANSWER, reason="sorry\naxiom X : False")), "  try intros\n  linarith\n")
        for bad in (dict(route="simp_all\n  sorry"), dict(route="witness", values=[True]),
                    dict(route="witness", values=["0, ?_⟩\n  sorry"]), dict(route="witness", values=[13])):
            with self.assertRaises(ValueError):
                pilot.proof({**ANSWER, **bad})
        self.assertEqual(pilot.proof(dict(ANSWER, route="witness", values=[0, -1])),
                         "  push Not\n  refine ⟨0, -1, ?_⟩\n  norm_num\n")


def trial(arm="loop"):
    return pilot.Trial(CASE, TARGET, arm, 58, SimpleNamespace(directory="/ledger"), CONFIG)


def result(n):
    data = dict(ok=True, answer=REVIEW if n == 1 else ANSWER, prompt_tokens=11, output_tokens=7)
    if n != 1:
        data.update(source=str(n), feedback=dict(outcome="clean", detail=""))
    return data


def receipts():
    return [dict(outcome="completed", context_id=str(n)) for n in range(3)]


class TrialTests(unittest.TestCase):
    def test_worker_arguments_are_isolated_and_seeds_paired(self):
        for arm in ("baseline", "loop"):
            t = trial(arm)
            for i in range(3):
                step = t.next_step({"runs": receipts()[:i], "failed_routes": [{"cause": "failed marker"}],
                                    "obligations": [{"obligation": "gap marker"}], "secret": "no-leak"})
                review = arm == "loop" and i == 1
                self.assertEqual(step["action"], "challenge" if review else "prove")
                self.assertEqual(step["tools"], [])
                argv, stdin = t.command(step["prompt"], CONFIG["model"], [])
                self.assertEqual(argv[1:3], ["-I", "-B"])
                self.assertEqual(argv[-1], "--worker")
                self.assertNotIn("no-leak", stdin)
                req = json.loads(stdin)
                self.assertEqual(req["model"]["seed"], 58 + i)
                self.assertEqual(req["model"]["schema"], pilot.schema(2, i == 1))
                self.assertNotIn("/ledger", str(req["model"]))
                for marker in ("failed marker", "gap marker"):
                    self.assertEqual(marker in req["model"]["prompt"], arm == "loop" and i == 2)
                t.parse(json.dumps(result(i)), 0)
            self.assertEqual(t.next_step({"runs": receipts()})["action"], "stop")

    def test_worker_failure_stops_before_next_generation(self):
        for stdout in ("", "[]", "null", "{}", '{"ok":"true"}'):
            t = trial()
            self.assertEqual(t.parse(stdout, 1)["outcome"], "error")
            self.assertEqual(t.next_step({"runs": [dict(outcome="error")]})["action"], "stop")

    def test_candidate_has_no_status_authority(self):
        t = trial()
        t.outputs = [result(i) for i in range(3)]
        status = dict(headline="unresolved", steps=receipts(), reason="stopped")
        row = pilot.summarize(t, status, True, 1, 4.5)
        self.assertEqual(row["headline"], "unresolved")
        self.assertTrue(row["candidate"] and row["changed"] and row["ok"])
        self.assertEqual((row["prompt_tokens"], row["output_tokens"], row["open_patches"]), (33, 21, 1))
        t.outputs[-1]["feedback"]["outcome"] = "reused"
        self.assertFalse(pilot.summarize(t, status, True, 1, 4.5)["candidate"])

    def test_missing_receipts_or_bad_replay_never_count(self):
        for replayed, steps in [(False, receipts()), (True, receipts()[:2]), (True, receipts()[:1] * 3)]:
            t = trial()
            t.outputs = [result(i) for i in range(3)]
            row = pilot.summarize(t, dict(headline="unresolved", steps=steps, reason="stop"), replayed, 0, 1)
            self.assertFalse(row["ok"] or row["candidate"] or row["changed"])
            self.assertIsNone(row["answer"])

    def test_timeout_never_reuses_draft(self):
        t = trial()
        t.outputs = [result(0), result(1)]
        steps = receipts()
        steps[-1]["outcome"] = "timeout"
        row = pilot.summarize(t, dict(headline="unresolved", steps=steps, reason="timeout"), True, 1, 9)
        self.assertFalse(row["ok"])
        self.assertIsNone(row["source"])
        self.assertEqual((row["prompt_tokens"], row["output_tokens"]), (22, 14))
        self.assertTrue(row["partial_tokens"])

    def test_scheduler_consumes_three_distinct_receipts_and_replays(self):
        """Use a test double only for the worker process, with real scheduler, store and replay."""
        import mathproof_core
        from mathproof_core import scheduler, statement
        count = 0

        def run(ledger, prompt, role, tools, *, adapter, model, claim, timeout):
            nonlocal count
            agent = agent_runner.ADAPTERS[adapter]
            response = dict(result(count), digest=CONFIG["digest"])
            if count != 1:
                record = statement.load(ledger, claim)
                _, source = pilot_verify.source_for(record, ANSWER, 2)
                response["source"] = ledger.put_artifact(source)
            if count == 2:
                # A finding while a worker is running cannot influence its input.
                ledger.append("note", claim, {"proof_obligation_patches": [{
                    "obligation": "during run", "location": "step 1", "repair_hint": "hint",
                    "next_action": "review"}]}, {"kind": "agent", "context_id": "c", "role": "prover"})
            out = json.dumps(response)
            agent.parse(out, 0)
            ctx = f"fresh-{count}"
            count += 1
            data = dict(context_id=ctx, role=role, adapter=adapter, model=model,
                        prompt_hash=ledger.put_artifact(prompt.encode()),
                        transcript_ref=ledger.put_artifact(out.encode()), tools=tools,
                        outcome="completed", seconds=0.0001, authority="none")
            ledger.append("agent_run", claim, data, dict(context_id=ctx, kind="runner", role="runner"))
            return data

        real_run = scheduler.run
        with tempfile.TemporaryDirectory() as d, patch.dict(agent_runner.ADAPTERS), \
                patch.object(scheduler, "run", side_effect=lambda *a, **kw: real_run(*a, runner=run, **kw)):
            row = pilot.trajectory(Path(d), CASE, TARGET, "loop", 58, CONFIG, 45)
            self.assertTrue(row["ok"], row)
            self.assertEqual(row["headline"], "unresolved")
            self.assertTrue(row["replayed"])
            self.assertEqual(count, 3)
            self.assertEqual(row["open_patches"], 1)
            args = (Path(d), CASE, TARGET, "loop", 58, CONFIG)
            # No failed routes were recorded in this synthetic investigation.
            routes = SimpleNamespace(active=lambda *args: [])
            with patch.object(mathproof_core, "failed_routes", routes, create=True):
                seen = set()
                try:
                    decl, source = pilot_verify.verify_row(*args, row, seen)
                except ValueError as error:
                    self.fail(f"honest replay failed at a receipt boundary: {error}")
                self.assertEqual(decl, "pilot_target")
                self.assertTrue(source.endswith(b"  linarith\n"))
                self.assertEqual(len(seen), 3)
                with self.assertRaisesRegex(ValueError, "invalid duration"):
                    pilot_verify.verify_row(*args, dict(row, seconds=-1), set())
                with self.assertRaisesRegex(ValueError, "repeated context"):
                    pilot_verify.verify_row(*args, row, seen)
                for bad in (dict(candidate=False), dict(open_patches=0), dict(prompt_tokens=999)):
                    with self.assertRaisesRegex(ValueError, "row mismatch"):
                        pilot_verify.verify_row(*args, {**row, **bad}, set())
                with self.assertRaisesRegex(ValueError, "prompt mismatch"):
                    pilot_verify.verify_row(Path(d), dict(CASE, claim="changed"), *args[2:], row, set())
                with self.assertRaisesRegex(ValueError, "target mismatch"):
                    pilot_verify.verify_row(Path(d), CASE, "False", *args[3:], row, set())
                raw = Path(d) / "raw.json"
                data = json.loads(raw.read_text())
                data["outputs"][-1]["answer"]["step"] = 2
                raw.write_text(json.dumps(data))
                with self.assertRaisesRegex(ValueError, "transcript mismatch"):
                    pilot_verify.verify_row(*args, row, set())

    def test_final_candidate_is_rechecked_and_can_fail(self):
        from mathproof_core import gate
        with tempfile.TemporaryDirectory() as d, patch.object(gate, "run_checker", return_value={
                "status": "FAIL", "problems": ["bad proof"]}) as runner, patch("builtins.print"):
            out = Path(d) / "checked"
            self.assertFalse(pilot_verify.check({"proof": ("target", b"source")}, d, out))
            runner.assert_called_once_with(b"source", "target", d)
            self.assertEqual(json.loads((out / "results.json").read_text())["proof"]["result"], "fail")
            with self.assertRaises(FileExistsError):
                pilot_verify.check({}, d, out)
