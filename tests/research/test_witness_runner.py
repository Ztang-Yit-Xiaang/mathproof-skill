"""Fast witness runner and CLI contracts, without starting Lean."""

import io
import json
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch

import _paths  # noqa: F401
from mathproof_core import cli, statement, witness
from mathproof_core.budget import set_budget
from mathproof_core.ledger import Ledger


class RunnerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.project = Path(self.tmp.name).resolve()
        self.record = statement.build("inv/c1", "foo", "∀ n : Nat, n = n")
        self.source = b"import Challenge\ntheorem foo_witness : True := trivial\n"
        self.report = {"result": "pass", "problem": None, "goal": "g", "axioms": []}
        self.calls = []
        self.prefix = self.project / "toolchain"
        (self.prefix / "bin").mkdir(parents=True)
        (self.prefix / "bin" / "leanchecker").write_text("", encoding="utf-8")
        self.replay = (0, "")

    def lean(self, cmd, cwd, env, timeout):
        self.calls.append((cmd, cwd, env, timeout))
        if "--print-prefix" in cmd:
            return 0, str(self.prefix) + "\n"
        if cmd[-1] == "Witness":
            return self.replay
        if cmd[-1].endswith("Challenge.lean"):
            self.assertEqual(Path(cmd[-1]).read_bytes(), statement.challenge(self.record))
        if cmd[-1].endswith("Witness.lean"):
            self.assertEqual(Path(cmd[-1]).read_bytes(), self.source)
        if str(witness.DRIVER) in cmd and self.report is not None:
            Path(cmd[-1]).write_text(json.dumps(self.report), encoding="utf-8")
        return 0, ""

    def test_goal_compiles_and_checks_bindings_before_running_the_driver(self):
        self.report = {"goal": "g", "binders": []}
        with patch.object(statement, "_run", self.lean):
            self.assertEqual(witness.run_goal(self.record, self.project, timeout=17), self.report)
        compile_cmd, binding_cmd, goal_cmd = [call[0] for call in self.calls]
        tmp = Path(compile_cmd[-1]).parent
        self.assertEqual(compile_cmd, ["lake", "env", "lean", f"--root={tmp}", "-o", str(tmp / "Challenge.olean"),
                                       "-i", str(tmp / "Challenge.ilean"), str(tmp / "Challenge.lean")])
        self.assertEqual(binding_cmd, statement.binding_command(self.record))
        self.assertEqual(goal_cmd, ["lake", "env", "lean", "--run", str(witness.DRIVER), "goal", "foo", goal_cmd[-1]])
        self.assertTrue(all(cwd == self.project and timeout == 17 for _, cwd, _, timeout in self.calls))
        self.assertTrue(all(env["LEAN_PATH"] == str(tmp) for _, _, env, _ in self.calls[1:]))
        self.assertFalse(tmp.exists())

    def test_check_compiles_the_witness_and_targets_the_mode_declaration(self):
        for mode, decl in (("satisfiable", "foo_witness"), ("vacuous", "foo_vacuous")):
            self.calls.clear()
            with self.subTest(mode=mode), patch.object(statement, "_run", self.lean):
                self.assertEqual(witness.run_check(self.record, self.source, mode, self.project), self.report)
            compile_cmd, _, env, _ = self.calls[2]
            tmp = Path(env["LEAN_PATH"])
            self.assertEqual(compile_cmd, ["lake", "env", "lean", f"--root={tmp}", "-o", str(tmp / "Witness.olean"),
                                           str(tmp / "Witness.lean")])
            self.assertEqual(self.calls[4][0], ["lake", "env", str(self.prefix / "bin" / "leanchecker"), "Witness"])
            self.assertEqual(self.calls[4][2]["LEAN_PATH"], str(tmp))
            self.assertEqual(self.calls[5][0][5:-1], ["check", "foo", decl, mode])
            self.assertEqual(self.calls[5][2]["LEAN_PATH"], str(tmp))
            self.assertFalse(tmp.exists())

    def test_a_kernel_replay_rejection_is_a_failure_and_the_driver_never_runs(self):
        self.replay = (1, "kernel rejected false_thm\n")
        with patch.object(statement, "_run", self.lean):
            report = witness.run_check(self.record, self.source, "satisfiable", self.project)
        self.assertEqual(report["result"], "fail")
        self.assertIn("kernel replay rejected the witness", report["problem"])
        self.assertFalse(any(str(witness.DRIVER) in cmd for cmd, _, _, _ in self.calls))

    def test_no_leanchecker_is_an_environment_error(self):
        (self.prefix / "bin" / "leanchecker").unlink()
        with patch.object(statement, "_run", self.lean), self.assertRaisesRegex(witness.WitnessError, "leanchecker"):
            witness.run_check(self.record, self.source, "satisfiable", self.project)

    def test_a_witness_compile_failure_is_a_report_with_no_temporary_path(self):
        def lean(cmd, cwd, env, timeout):
            if cmd[-1].endswith("Witness.lean"):
                return 1, f"{cmd[-1]}: bad proof\n"
            return self.lean(cmd, cwd, env, timeout)

        with patch.object(statement, "_run", lean):
            report = witness.run_check(self.record, self.source, "satisfiable", self.project)
        self.assertEqual(report, {"result": "fail", "problem": "the witness does not compile: <tmp>/Witness.lean: bad proof",
                                  "goal": "", "axioms": []})
        self.assertFalse(any(str(witness.DRIVER) in cmd for cmd, _, _, _ in self.calls))

    def test_challenge_and_binding_failures_are_environment_errors(self):
        for responses, message in (([(1, "bad")], "Challenge does not compile"),
                                   ([(0, ""), (1, "bad")], "binding check failed")):
            with self.subTest(message=message), patch.object(statement, "_run", side_effect=responses), \
                    self.assertRaisesRegex(witness.WitnessError, message):
                witness.run_goal(self.record, self.project)
        with self.assertRaisesRegex(witness.WitnessError, "project not found"):
            witness.run_goal(self.record, self.project / "missing")

    def test_lean_start_and_timeout_errors_are_witness_errors(self):
        for error in (FileNotFoundError("lake"), subprocess.TimeoutExpired(["lake"], 1)):
            with self.subTest(error=error), patch.object(statement.subprocess, "run", side_effect=error), \
                    self.assertRaisesRegex(witness.WitnessError, "Lean could not run"):
                witness.run_goal(self.record, self.project)

    def test_driver_failure_or_missing_or_invalid_json_is_an_environment_error(self):
        for rc, payload in ((1, b"{}"), (0, None), (0, b"{"), (0, b"[]")):
            def lean(cmd, cwd, env, timeout):
                if str(witness.DRIVER) in cmd:
                    if payload is not None:
                        Path(cmd[-1]).write_bytes(payload)
                    return rc, "driver error"
                return self.lean(cmd, cwd, env, timeout)

            with self.subTest(rc=rc, payload=payload), patch.object(statement, "_run", lean), \
                    self.assertRaises(witness.WitnessError):
                witness.run_check(self.record, self.source, "satisfiable", self.project)


class CliTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.ledger = Ledger.init(Path(self.tmp.name) / "ledger")
        self.args = ["--dir", str(self.ledger.directory), "--claim", "inv/c1", "--project", self.tmp.name]

    def test_goal_requires_a_readable_statement_before_calling_the_runner(self):
        runner = Mock()
        with self.assertRaisesRegex(witness.WitnessError, "statement"):
            witness.goal(self.ledger, "inv/c1", self.tmp.name, runner=runner)
        with patch.object(statement, "load", side_effect=statement.StatementError("broken")), \
                self.assertRaisesRegex(witness.WitnessError, "statement"):
            witness.goal(self.ledger, "inv/c1", self.tmp.name, runner=runner)
        runner.assert_not_called()

    def test_goal_cli_prints_goal_and_binders_or_json(self):
        report = {"goal": "∃ n : Nat, True", "binders": [{"name": "n", "type": "Nat", "binder": "explicit"}]}
        for flags in ([], ["--json"]):
            output = io.StringIO()
            with self.subTest(flags=flags), patch.object(cli, "witness_goal", return_value=report), redirect_stdout(output):
                self.assertEqual(cli.main(["witness", "goal", *self.args, *flags]), 0)
            if flags:
                self.assertEqual(json.loads(output.getvalue()), report)
            else:
                self.assertEqual(output.getvalue(), "∃ n : Nat, True\nn : Nat (explicit)\n")

    def test_check_cli_prints_a_json_summary_and_uses_the_result_exit_code(self):
        for result, rc in (("pass", 0), ("fail", 1)):
            event = {"seq": 2, "data": {"mode": "satisfiable", "decl": "foo_witness", "result": result,
                                        "problem": None, "goal": "g", "axioms": []}}
            output = io.StringIO()
            with self.subTest(result=result), patch.object(cli, "record_witness", return_value=event), redirect_stdout(output):
                self.assertEqual(cli.main(["witness", "check", *self.args, "--mode", "satisfiable", "W.lean"]), rc)
            self.assertEqual(json.loads(output.getvalue()), {"claim": "inv/c1", "seq": 2, **event["data"]})

    def test_binders_cli_prints_binders_or_json(self):
        binders = [{"name": "h", "type": "P", "binder": "implicit", "prop": True, "local_head": False}]
        event = {"data": {"binders": binders}}
        for flags in ([], ["--json"]):
            output = io.StringIO()
            with self.subTest(flags=flags), patch.object(cli, "record_binders", return_value=event) as record, \
                    redirect_stdout(output):
                self.assertEqual(cli.main(["binders", *self.args, *flags]), 0)
            self.assertEqual(record.call_args.args[1:], ("inv/c1", self.tmp.name))
            if flags:
                self.assertEqual(json.loads(output.getvalue()), binders)
            else:
                self.assertEqual(output.getvalue(), "h : P (implicit)\n")

    def test_binders_cli_reports_environment_errors(self):
        for target, error in (("record_binders", witness.WitnessError("bad report")),
                              ("record_binders", OSError("cannot write")),
                              ("_require_initialized_ledger", OSError("cannot read"))):
            with self.subTest(target=target, error=error), patch.object(cli, target, side_effect=error), \
                    redirect_stderr(io.StringIO()) as errors:
                self.assertEqual(cli.main(["binders", *self.args]), 2)
                self.assertIn(f"environment error, nothing recorded: {error}", errors.getvalue())

    def test_exhausted_budget_refuses_a_check_before_the_runner(self):
        """`witness goal` records nothing and is not an attempt, so only `check` is refused."""
        set_budget(self.ledger, attempts=1, wall_seconds=0)
        for command in (["check", "--mode", "satisfiable", "W.lean"],):
            with self.subTest(command=command), patch.object(cli, "witness_goal") as goal, \
                    patch.object(cli, "record_witness") as check, redirect_stderr(io.StringIO()) as errors:
                self.assertEqual(cli.main(["witness", *command, *self.args]), 3)
                self.assertIn("budget exhausted", errors.getvalue())
                goal.assert_not_called()
                check.assert_not_called()


class BinderRecordTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.project = Path(self.tmp.name).resolve()
        self.ledger = Ledger.init(self.project / "ledger")
        actor = {"context_id": "t", "role": "cli", "kind": "self-declared"}
        self.ledger.append("claim_created", "inv/c1", {"text": "A claim.", "kind": "theorem"}, actor)
        statement.record_statement(self.ledger, "inv/c1", "foo", "True", project=self.project, actor=actor,
                                   compiler=lambda record, project: {"type": "True", "defined_in_statement": []})
        self.binder = {"name": "h", "type": "P", "binder": "explicit", "prop": True, "local_head": False}

    def test_recording_keeps_only_the_five_binder_fields(self):
        binders = [{**self.binder, "binder": kind, "extra": "discard"}
                   for kind in ("explicit", "implicit", "strict-implicit", "instance")]
        event = witness.record_binders(self.ledger, "inv/c1", self.project,
                                       runner=lambda record, project: {"binders": binders})
        self.assertEqual(event["data"]["binders"], [{k: v for k, v in b.items() if k != "extra"} for b in binders])
        self.assertTrue(all(b["extra"] == "discard" for b in binders))

    def test_malformed_reports_never_append_an_event(self):
        before = self.ledger.read()
        bad_reports = [None, [], {}, {"binders": None}, {"binders": [None]}]
        for key, value in (("name", 0), ("type", 0), ("binder", []), ("prop", 1), ("local_head", 0)):
            bad_reports.append({"binders": [{**self.binder, key: value}]})
        for report in bad_reports:
            with self.subTest(report=report), self.assertRaises(witness.WitnessError):
                witness.record_binders(self.ledger, "inv/c1", self.project, runner=lambda record, project: report)
        self.assertEqual(self.ledger.read(), before)


if __name__ == "__main__":
    unittest.main()
