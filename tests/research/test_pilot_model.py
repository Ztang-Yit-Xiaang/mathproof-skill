"""Exercise the isolated worker's stdin/stdout contract with synthetic HTTP replies."""

import io
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import Mock, call, patch


WORKER = str(Path(__file__).resolve().parents[2] / "scripts" / "pilot_model.py")
MODEL = "llama3.2:latest"
DIGEST = "ab" * 32
JOB = dict(model=MODEL, digest=DIGEST, seed=7, prompt="Choose a shape.",
           schema={"type": "object"}, limit=512, temperature=0.25, ctx=8192, timeout=300)
TAG = dict(name=MODEL, model=MODEL, digest=DIGEST)
TAGS = {"models": [TAG]}
REPLY = dict(model=MODEL, done=True, done_reason="stop", prompt_eval_count=12,
             eval_count=5, response='{"shape":"circle"}')


def response(data, status=200):
    reply = Mock(status=status)
    reply.read.return_value = json.dumps(data).encode()
    return reply


class PilotModelTests(unittest.TestCase):
    def cli(self, *responses, job=JOB, listing=False, status=0):
        raw = job if isinstance(job, str) else json.dumps(job)
        argv = [WORKER, "--tags"] if listing else [WORKER]
        with (patch("http.client.HTTPConnection") as self.http,
              patch.object(sys, "argv", argv),
              patch.object(sys, "stdin", io.StringIO(raw)),
              patch.object(sys, "stdout", io.StringIO()) as out,
              patch.object(sys, "stderr", io.StringIO()) as err,
              self.assertRaises(SystemExit) as exit_info):
            self.conn = self.http.return_value
            self.conn.getresponse.side_effect = responses
            runpy.run_path(WORKER, run_name="__main__")
        self.assertEqual(exit_info.exception.code, status)
        self.assertEqual(len(out.getvalue().splitlines()), 1)
        value = json.loads(out.getvalue())
        self.assertNotIn(JOB["prompt"], out.getvalue() + err.getvalue())
        if not listing:
            self.assertEqual(err.getvalue(), "")
            self.assertIs(value["ok"], status == 0)
            if status:
                self.assertIsNone(value["answer"])
                self.assertTrue(value["error"])
        return value

    def test_pinned_generation(self):
        result = self.cli(response(TAGS), response(REPLY), response(TAGS))
        self.assertEqual(result, dict(ok=True, answer={"shape": "circle"}, prompt_tokens=12,
                                      output_tokens=5, digest=DIGEST, done_reason="stop", error=None))
        self.assertEqual(self.http.call_args_list, [call("127.0.0.1", 11434, timeout=300)] * 3)
        get, post, recheck = self.conn.request.call_args_list
        self.assertEqual(recheck, get)
        self.assertEqual(get, call("GET", "/api/tags"))
        self.assertEqual(post.args[:2], ("POST", "/api/generate"))
        self.assertEqual(post.args[3], {"Content-Type": "application/json"})
        self.assertEqual(json.loads(post.args[2]), {
            "model": MODEL, "prompt": JOB["prompt"], "format": JOB["schema"],
            "stream": False, "keep_alive": "5m",
            "options": {"seed": 7, "num_predict": 512, "temperature": 0.25, "num_ctx": 8192},
        })
        self.assertEqual(self.conn.close.call_count, 3)

    def test_changed_model_preserves_usage_but_rejects_answer(self):
        for reply, tags in [(dict(REPLY, digest="0" * 64), TAGS), (REPLY, {"models": []})]:
            out = self.cli(response(TAGS), response(reply), response(tags), status=1)
            self.assertEqual(out["output_tokens"], 5)

    def test_invalid_input_never_connects(self):
        for job in ("{", [], {}, dict(JOB, prompt=" "), dict(JOB, schema=[]),
                    dict(JOB, seed=True), dict(JOB, digest="z" * 64), dict(JOB, digest="a"),
                    dict(JOB, temperature=float("nan")), dict(JOB, temperature=-1),
                    dict(JOB, model="sample:cloud"), dict(JOB, model="sample:7b-cloud"),
                    dict(JOB, limit=513), dict(JOB, limit=0), dict(JOB, ctx=8193),
                    dict(JOB, ctx=True), dict(JOB, timeout=301), dict(JOB, timeout=1.5)):
            with self.subTest(job=job):
                self.cli(job=job, status=1)
                self.http.assert_not_called()

    def test_tags_only_lists_local_models(self):
        rows = [TAG, dict(TAG, remote_host="example.invalid"), dict(TAG, remote_model="sample"),
                dict(name="sample:7b-cloud", digest=DIGEST), dict(TAG, digest="bad"), None]
        self.assertEqual(self.cli(response({"models": rows}), job="", listing=True),
                         [{"model": MODEL, "digest": DIGEST}])
        self.conn.request.assert_called_once_with("GET", "/api/tags")
        self.assertEqual(self.cli(TimeoutError(), listing=True, status=1), [])

    def test_no_generation_without_exact_local_match(self):
        for row in (dict(TAG, digest=DIGEST.upper()), dict(TAG, name="other", model="other"),
                    dict(TAG, remote_host="example.invalid"), dict(TAG, remote_model="sample")):
            with self.subTest(row=row):
                result = self.cli(response({"models": [row]}), status=1)
                self.assertIn("mismatch", result["error"])
                self.conn.request.assert_called_once_with("GET", "/api/tags")

    def test_failed_answer_keeps_usage(self):
        for change in (dict(done=False), dict(done=1), dict(done_reason="length"),
                       dict(model="other"), dict(response=" "), dict(response="[]"),
                       dict(response="{"), dict(error=JOB["prompt"])):
            with self.subTest(change=change):
                result = self.cli(response(TAGS), response(REPLY | change), response(TAGS), status=1)
                self.assertEqual((result["prompt_tokens"], result["output_tokens"]), (12, 5))
                self.assertEqual(result["done_reason"], change.get("done_reason", "stop"))
                self.assertEqual(result["digest"], DIGEST)

    def test_counts_are_independent(self):
        result = self.cli(response(TAGS), response(dict(REPLY, eval_count=True, response="{")), status=1)
        self.assertEqual((result["prompt_tokens"], result["output_tokens"]), (12, None))
        reply = dict(model=MODEL, done=True, response="{}", eval_count=0)
        result = self.cli(response(TAGS), response(reply), response(TAGS))
        self.assertEqual((result["prompt_tokens"], result["output_tokens"]), (None, 0))
        self.assertIsNone(result["done_reason"])

    def test_http_failures_are_bounded_and_redacted(self):
        result = self.cli(response(JOB["prompt"], 302), status=1)
        self.assertIn("302", result["error"])
        self.conn.request.assert_called_once_with("GET", "/api/tags")
        for failure in (TimeoutError(JOB["prompt"]), OSError(JOB["prompt"]),
                        response(JOB["prompt"], 500), response([])):
            with self.subTest(failure=failure):
                self.cli(response(TAGS), failure, status=1)
                self.assertEqual(self.conn.request.call_count, 2)
                self.assertEqual(self.conn.close.call_count, 2)


if __name__ == "__main__":
    unittest.main()
