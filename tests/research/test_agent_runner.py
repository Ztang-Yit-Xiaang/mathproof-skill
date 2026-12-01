"""S5.3.T3: the fresh-context agent runner (IF-agent-runner-v0).

`start` launches one agent session through an adapter, with a prompt and no shared history, and the
runner itself records the context id, model, prompt hash, and transcript. That record is labeled
`runner` and is not authority: it carries no status. The contract tests run a fake `claude` that
replays recorded output in the format of a real `claude -p --output-format json` result.
"""

import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from _paths import ROOT, SCRIPTS
from mathproof_core import agent_runner
from mathproof_core.events import STATUS_BEARING_KINDS, validate_event
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"

# A real result object from `claude -p --output-format json` (fields trimmed), with the reply and model
# filled in. FAKE_ERROR is the real object returned when the CLI could not authenticate.
RECORDED_OK = {
    "type": "result", "subtype": "success", "is_error": False, "num_turns": 1, "duration_ms": 1830,
    "result": "ready", "session_id": "b7afb866-6f7b-4703-9c92-ef4bf82774ad", "stop_reason": "end_turn",
    "total_cost_usd": 0.0004, "usage": {"input_tokens": 12, "output_tokens": 3},
    "modelUsage": {"claude-haiku-4-5-20251001": {"inputTokens": 12, "outputTokens": 3}},
    "permission_denials": [], "uuid": "9937d711-e5b7-408b-a1ef-e2136efa9b4b",
}
RECORDED_ERROR = {
    "type": "result", "subtype": "success", "is_error": True, "num_turns": 1, "duration_ms": 201,
    "result": "Failed to authenticate: OAuth session expired and could not be refreshed",
    "session_id": "b7afb866-6f7b-4703-9c92-ef4bf82774ad", "terminal_reason": "api_error", "modelUsage": {},
    "usage": {}, "permission_denials": [], "uuid": "9937d711-e5b7-408b-a1ef-e2136efa9b4b",
}

# The fake CLI writes what it received (argv, stdin, the context id it was given) to $FAKE_LOG, one JSON
# line per call, then prints $FAKE_OUTPUT and exits with $FAKE_EXIT, after sleeping $FAKE_SLEEP seconds.
FAKE = """#!{python}
import json, os, sys, time
log = {{"argv": sys.argv[1:], "stdin": sys.stdin.read() if not sys.stdin.isatty() else "",
        "context": os.environ.get("MATHPROOF_CONTEXT_ID"), "cwd": os.getcwd()}}
with open(os.environ["FAKE_LOG"], "a", encoding="utf-8") as handle:
    handle.write(json.dumps(log) + "\\n")
time.sleep(float(os.environ.get("FAKE_SLEEP", "0")))
sys.stdout.write(open(os.environ["FAKE_OUTPUT"], encoding="utf-8").read())
sys.exit(int(os.environ.get("FAKE_EXIT", "0")))
"""


class RunnerCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        fake = self.bin / "claude"
        fake.write_text(FAKE.format(python=sys.executable), encoding="utf-8")
        fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
        self.log = self.root / "calls.jsonl"
        self.output = self.root / "output.json"
        self.output.write_text(json.dumps(RECORDED_OK), encoding="utf-8")
        self.ledger = Ledger.init(self.root / "inv")
        self.env = {"PATH": f"{self.bin}{os.pathsep}{os.environ.get('PATH', '')}", "FAKE_LOG": str(self.log),
                    "FAKE_OUTPUT": str(self.output)}
        self.patch_env(self.env)

    def patch_env(self, values):
        saved = {key: os.environ.get(key) for key in values}
        os.environ.update(values)

        def restore():
            for key, value in saved.items():
                if value is None:
                    os.environ.pop(key, None)
                else:
                    os.environ[key] = value
        self.addCleanup(restore)

    def calls(self):
        return [json.loads(line) for line in self.log.read_text(encoding="utf-8").splitlines()]

    def runs(self):
        return [e for e in self.ledger.read() if e["kind"] == "agent_run"]


class ContextIdTests(RunnerCase):
    def test_two_runs_get_different_runner_written_context_ids(self):
        first = agent_runner.start(self.ledger, "Prove the lemma.", "prover")
        second = agent_runner.start(self.ledger, "Prove the lemma.", "prover")
        self.assertNotEqual(first["context_id"], second["context_id"])
        events = self.runs()
        self.assertEqual([e["data"]["context_id"] for e in events], [first["context_id"], second["context_id"]])
        for event in events:
            self.assertEqual(event["actor"], {"context_id": event["data"]["context_id"], "role": "runner",
                                              "kind": "runner"})
            self.assertEqual(validate_event(event), [])
        self.assertTrue(self.ledger.verify().ok)

    def test_the_agent_is_told_its_context_id(self):
        record = agent_runner.start(self.ledger, "Audit the proof.", "auditor")
        self.assertEqual(self.calls()[0]["context"], record["context_id"])

    def test_context_id_is_not_taken_from_the_environment(self):
        self.patch_env({"MATHPROOF_CONTEXT_ID": "chosen-by-the-caller"})
        record = agent_runner.start(self.ledger, "Audit the proof.", "auditor")
        self.assertNotEqual(record["context_id"], "chosen-by-the-caller")
        self.assertEqual(self.calls()[0]["context"], record["context_id"])


class RecordTests(RunnerCase):
    def test_record_has_model_prompt_hash_and_transcript(self):
        prompt = "Find a counterexample to the claim."
        record = agent_runner.start(self.ledger, prompt, "challenger", model="haiku")
        digest = hashlib.sha256(prompt.encode("utf-8")).hexdigest()
        self.assertEqual(record["prompt_hash"], digest)
        self.assertEqual(self.ledger.get_artifact(digest).decode("utf-8"), prompt)
        self.assertEqual(json.loads(self.ledger.get_artifact(record["transcript_ref"])), RECORDED_OK)
        self.assertEqual(record["model"], "claude-haiku-4-5-20251001")  # reported by the CLI, not the request
        data = self.runs()[0]["data"]
        for key in ("context_id", "model", "prompt_hash", "transcript_ref"):
            self.assertEqual(data[key], record[key])
        self.assertEqual((data["role"], data["adapter"], data["outcome"], data["authority"]),
                         ("challenger", "claude", "completed", "none"))

    def test_requested_model_stands_when_the_cli_reports_none(self):
        self.output.write_text(json.dumps(RECORDED_OK | {"modelUsage": {}}), encoding="utf-8")
        self.assertEqual(agent_runner.start(self.ledger, "p", "prover", model="sonnet")["model"], "sonnet")

    def test_claim_is_attached_when_given(self):
        self.ledger.append("claim_created", "inv/c1", {"text": "A claim.", "kind": "theorem"},
                           {"context_id": "a", "role": "cli", "kind": "self-declared"})
        agent_runner.start(self.ledger, "p", "prover", claim="inv/c1")
        self.assertEqual(self.runs()[0]["claim"], "inv/c1")

    def test_unknown_claim_launches_nothing(self):
        with self.assertRaises(agent_runner.RunnerError):
            agent_runner.start(self.ledger, "p", "prover", claim="inv/nope")
        self.assertFalse(self.log.exists())
        self.assertEqual(self.runs(), [])


class ClaudeAdapterTests(RunnerCase):
    def test_session_is_isolated_and_tools_are_explicit(self):
        agent_runner.start(self.ledger, "Do it.", "prover", tools=())
        agent_runner.start(self.ledger, "Do it.", "prover", tools=("Read", "Grep"), model="haiku")
        none, some = (call["argv"] for call in self.calls())
        for argv in (none, some):
            self.assertIn("-p", argv)
            self.assertEqual(argv[argv.index("--setting-sources") + 1], "")
            self.assertIn("--strict-mcp-config", argv)
            self.assertIn("--no-session-persistence", argv)
            self.assertEqual(argv[argv.index("--output-format") + 1], "json")
        self.assertEqual(none[none.index("--tools") + 1], "")
        self.assertEqual(some[some.index("--tools") + 1], "Read,Grep")
        self.assertEqual(some[some.index("--model") + 1], "haiku")

    def test_prompt_reaches_the_agent_and_no_shared_directory(self):
        agent_runner.start(self.ledger, "Exactly this prompt.", "prover")
        agent_runner.start(self.ledger, "Exactly this prompt.", "prover")
        first, second = self.calls()
        self.assertIn("Exactly this prompt.", first["argv"] + [first["stdin"]])
        self.assertNotEqual(first["cwd"], second["cwd"])


class FailureTests(RunnerCase):
    def test_error_result_is_recorded_as_error(self):
        self.output.write_text(json.dumps(RECORDED_ERROR), encoding="utf-8")
        self.patch_env({"FAKE_EXIT": "1"})
        record = agent_runner.start(self.ledger, "p", "prover")
        self.assertEqual(record["outcome"], "error")
        self.assertEqual(self.runs()[0]["data"]["outcome"], "error")

    def test_unparseable_output_is_an_error_with_the_raw_transcript(self):
        self.output.write_text("not json", encoding="utf-8")
        record = agent_runner.start(self.ledger, "p", "prover")
        self.assertEqual(record["outcome"], "error")
        self.assertEqual(self.ledger.get_artifact(record["transcript_ref"]), b"not json")

    def test_timeout_is_recorded(self):
        self.patch_env({"FAKE_SLEEP": "5"})
        record = agent_runner.start(self.ledger, "p", "prover", timeout=1)
        self.assertEqual(record["outcome"], "timeout")

    def test_missing_cli_records_nothing(self):
        self.patch_env({"PATH": str(self.root / "empty")})
        before = self.ledger.read()
        with self.assertRaises(agent_runner.RunnerError):
            agent_runner.start(self.ledger, "p", "prover")
        self.assertEqual(self.ledger.read(), before)

    def test_unknown_adapter(self):
        with self.assertRaises(agent_runner.RunnerError):
            agent_runner.start(self.ledger, "p", "prover", adapter="nope")


class EchoAdapter:
    """A second agent CLI, defined here only: adding it touches no other module."""

    name = "echo"

    def command(self, prompt, model, tools):
        return [sys.executable, "-c", "import sys; print(sys.stdin.read().upper())"], prompt

    def parse(self, stdout, returncode):
        return {"model": "echo-1", "outcome": "completed" if returncode == 0 else "error"}


class SecondAdapterTests(RunnerCase):
    def test_a_second_cli_plugs_in_behind_the_adapter(self):
        agent_runner.register(EchoAdapter())
        self.addCleanup(agent_runner.ADAPTERS.pop, "echo", None)
        record = agent_runner.start(self.ledger, "hello", "prover", adapter="echo")
        self.assertEqual((record["model"], record["outcome"]), ("echo-1", "completed"))
        self.assertEqual(self.ledger.get_artifact(record["transcript_ref"]).strip(), b"HELLO")
        self.assertEqual(self.runs()[0]["data"]["adapter"], "echo")

    def test_gate_and_status_do_not_know_about_adapters(self):
        for name in ("gate.py", "status.py", "replay.py", "authority.py", "events.py"):
            source = Path(SCRIPTS, "mathproof_core", name).read_text(encoding="utf-8")
            self.assertNotIn("agent_runner", source, name)


class NotAuthorityTests(RunnerCase):
    def test_runner_record_carries_no_status(self):
        self.assertNotIn("agent_run", STATUS_BEARING_KINDS)
        self.ledger.append("claim_created", "inv/c1", {"text": "A claim.", "kind": "theorem"},
                           {"context_id": "a", "role": "cli", "kind": "self-declared"})
        before = derive_status(self.ledger.read(), "inv/c1", {})
        agent_runner.start(self.ledger, "p", "prover", claim="inv/c1")
        agent_runner.start(self.ledger, "p", "auditor", claim="inv/c1")
        self.assertEqual(derive_status(self.ledger.read(), "inv/c1", {}), before)

    def test_cli_cannot_write_runner_records(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "event", "add", "--dir", str(self.root / "inv"),
                              "--kind", "agent_run", "--data", json.dumps({"context_id": "forged"})],
                             capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertEqual(self.runs(), [])


class CliTests(RunnerCase):
    def run_cli(self, *args):
        return subprocess.run([sys.executable, str(LAUNCHER), "agent", "run", "--dir", str(self.root / "inv"), *args],
                              capture_output=True, text=True, env=os.environ.copy())

    def test_run_prints_the_record(self):
        prompt = self.root / "prompt.txt"
        prompt.write_text("Prove it.", encoding="utf-8")
        run = self.run_cli("--role", "prover", "--prompt-file", str(prompt), "--tools", "Read,Grep", "--json")
        self.assertEqual(run.returncode, 0, run.stderr)
        record = json.loads(run.stdout)
        self.assertEqual(record["context_id"], self.runs()[0]["data"]["context_id"])
        self.assertEqual(self.calls()[0]["argv"][self.calls()[0]["argv"].index("--tools") + 1], "Read,Grep")

    def test_failed_agent_exits_one(self):
        self.output.write_text(json.dumps(RECORDED_ERROR), encoding="utf-8")
        run = self.run_cli("--role", "prover", "--prompt", "p")
        self.assertEqual(run.returncode, 1, run.stderr)

    def test_unreadable_prompt_file_exits_two(self):
        run = self.run_cli("--role", "prover", "--prompt-file", str(self.root / "missing.txt"))
        self.assertEqual(run.returncode, 2)
        self.assertNotIn("Traceback", run.stderr)

    def test_missing_cli_exits_two(self):
        self.patch_env({"PATH": str(self.root / "empty")})
        run = subprocess.run([sys.executable, str(LAUNCHER), "agent", "run", "--dir", str(self.root / "inv"),
                              "--role", "prover", "--prompt", "p"], capture_output=True, text=True,
                             env=os.environ.copy())
        self.assertEqual(run.returncode, 2)
        self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
