"""Direct checks for adapter errors and timeout transcript preservation."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

import _paths  # noqa: F401  (puts the scripts on sys.path)
from mathproof_core import agent_runner
from mathproof_core.ledger import Ledger


class ClaudeParseTests(unittest.TestCase):
    def test_nonzero_exit_overrides_a_success_result(self):
        result = agent_runner.ClaudeAdapter().parse(
            json.dumps({"is_error": False, "modelUsage": {"reported-model": {}}}), 1)
        self.assertEqual(result, {"model": "reported-model", "outcome": "error"})

    def test_error_flag_overrides_a_zero_exit(self):
        result = agent_runner.ClaudeAdapter().parse(json.dumps({"is_error": True}), 0)
        self.assertEqual(result["outcome"], "error")

    def test_json_values_that_are_not_result_objects_are_errors(self):
        for value in (None, [], "text", 42):
            with self.subTest(value=value):
                result = agent_runner.ClaudeAdapter().parse(json.dumps(value), 0)
                self.assertEqual(result["outcome"], "error")


class ProcessTreeAdapter:
    name = "process-tree-test"

    def command(self, prompt, model, tools):
        code = (
            "import subprocess, sys, time\n"
            "subprocess.Popen([sys.executable, '-c', "
            "\"import time; time.sleep(1); print('survived', flush=True)\"])\n"
            "sys.stdout.buffer.write(b'\\xff\\r\\nready\\n'); sys.stdout.flush()\n"
            "time.sleep(5)\n"
        )
        return [sys.executable, "-c", code], prompt

    def parse(self, stdout, returncode):
        raise AssertionError("a timeout must not be parsed as a completed run")


class TimeoutTests(unittest.TestCase):
    def test_timeout_preserves_raw_partial_stdout(self):
        adapter = ProcessTreeAdapter()
        agent_runner.register(adapter)
        self.addCleanup(agent_runner.ADAPTERS.pop, adapter.name)
        with tempfile.TemporaryDirectory() as directory:
            ledger = Ledger.init(Path(directory) / "inv")
            record = agent_runner.start(ledger, "p", "prover", adapter=adapter.name, model="requested", timeout=0.5)
            self.assertEqual(record["outcome"], "timeout")
            self.assertEqual(record["model"], "requested")
            self.assertEqual(ledger.get_artifact(record["transcript_ref"]), b"\xff\r\nready\n")


if __name__ == "__main__":
    unittest.main()
