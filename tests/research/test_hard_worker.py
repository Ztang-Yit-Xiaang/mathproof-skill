"""Offline tests for the isolated hard worker, including its HTTP wire format."""

import importlib.util
import io
import json
from pathlib import Path
import socket
import sys
import unittest
from unittest import mock


SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "hard_worker.py"
SPEC = importlib.util.spec_from_file_location("hard_worker", SCRIPT)
worker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(worker)

NAME = "llama3.2:latest"
DIGEST = "ab" * 32
TAG = {"name": NAME, "model": NAME, "digest": DIGEST}
INSTALLED = {"models": [TAG]}
REQUEST = {
    "model": NAME, "digest": DIGEST, "seed": -7, "prompt": "prompt-marker \u2603\n",
    "timeout": 19, "limit": 32, "schema": {"type": "object", "required": ["x"]},
}
ANSWER = {
    "model": NAME, "done": True, "done_reason": "stop", "response": "  answer-marker\n",
    "prompt_eval_count": 13, "eval_count": 5,
}
GET = b"GET /api/tags HTTP/1.1"
POST = b"POST /api/generate HTTP/1.1"


def http_response(body):
    return b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % len(body) + body


class HardWorkerTests(unittest.TestCase):
    def invoke(self, *responses, request=REQUEST, args=(), timeout=None):
        """Use real http.client framing, with every connection replaced in memory."""
        sockets = []

        def fake_socket(reply):
            if isinstance(reply, Exception):
                return reply
            if not isinstance(reply, bytes):
                reply = http_response(json.dumps(reply).encode())
            sock = mock.Mock()
            sock.makefile.return_value = io.BytesIO(reply)
            sockets.append(sock)
            return sock

        if isinstance(request, bytes):
            stdin = io.TextIOWrapper(io.BytesIO(request), encoding="utf-8", errors="surrogateescape")
        else:
            stdin = io.StringIO(request if isinstance(request, str) else json.dumps(request))
        stdout, stderr = io.StringIO(), io.StringIO()
        proxy = "http://proxy.invalid:9999"
        environ = {"HTTP_PROXY": proxy, "http_proxy": proxy, "OLLAMA_HOST": proxy}
        with (
            mock.patch.object(socket, "socket", side_effect=AssertionError("network disabled")),
            mock.patch.object(socket, "create_connection",
                              side_effect=[fake_socket(r) for r in responses]) as connect,
            mock.patch("os.environ", environ),
            mock.patch.object(sys, "argv", [str(SCRIPT), *args]),
            mock.patch.object(sys, "stdin", stdin),
            mock.patch.object(sys, "stdout", stdout),
            mock.patch.object(sys, "stderr", stderr),
        ):
            code = worker.main()

        self.assertEqual(connect.call_count, len(responses))
        for call in connect.call_args_list:
            self.assertEqual(call.args[0], ("127.0.0.1", 11434))
            self.assertEqual(call.args[1], timeout if timeout is not None else REQUEST["timeout"])
        self.requests = []
        for sock in sockets:
            wire = b"".join(c.args[0] for c in sock.sendall.call_args_list)
            headers, body = wire.split(b"\r\n\r\n", 1)
            self.assertIn(b"Host: 127.0.0.1:11434", headers.split(b"\r\n"))
            self.requests.append((headers, body))
            sock.close.assert_called()

        self.assertEqual(stderr.getvalue(), "")
        self.assertEqual(len(stdout.getvalue().splitlines()), 1)
        output = json.loads(stdout.getvalue())
        if args == ("--tags",) and code == 0:
            self.assertIsInstance(output, list)
            return output
        self.assertEqual(set(output), {"ok", "raw", "prompt_tokens", "output_tokens", "error"})
        self.assertIs(type(output["ok"]), bool)
        self.assertEqual(code, 0 if output["ok"] else 1)
        if output["ok"]:
            self.assertIsNone(output["error"])
        else:
            self.assertEqual(output["raw"], "")
            self.assertIsInstance(output["error"], str)
            self.assertTrue(output["error"])
            for marker in ("prompt-marker", "answer-marker", "private-marker"):
                self.assertNotIn(marker, stdout.getvalue())
        return output

    def assert_service(self, result):
        self.assertFalse(result["ok"])
        self.assertTrue(result["error"].startswith("service:"), result)

    def assert_usage(self, result, prompt=13, output=5):
        self.assertEqual((result["prompt_tokens"], result["output_tokens"]), (prompt, output))

    def test_fixed_destination_order_and_exact_generation_body(self):
        for timeout, limit in ((1, 1), (150, 256)):
            with self.subTest(timeout=timeout, limit=limit):
                req = dict(REQUEST, timeout=timeout, limit=limit)
                reply = dict(ANSWER, eval_count=min(5, limit))
                result = self.invoke(INSTALLED, reply, INSTALLED, request=req, timeout=timeout)
                self.assertTrue(result["ok"])
                self.assert_usage(result, output=min(5, limit))
                # Validation of the answer, including JSON parsing, belongs to the parent.
                self.assertEqual(result["raw"], ANSWER["response"])
                self.assertEqual([h.splitlines()[0] for h, _ in self.requests], [GET, POST, GET])
                self.assertEqual([self.requests[i][1] for i in (0, 2)], [b"", b""])
                headers, body = self.requests[1]
                self.assertIn(b"Content-Type: application/json", headers.split(b"\r\n"))
                self.assertEqual(json.loads(body), {
                    "model": NAME, "prompt": REQUEST["prompt"], "stream": False,
                    "format": REQUEST["schema"],
                    "options": {"num_ctx": 4096, "temperature": 0.35,
                                "num_predict": limit, "seed": REQUEST["seed"]},
                })

    def test_invalid_input_never_connects(self):
        invalid = [
            "", "null", "[]", "{", json.dumps(REQUEST) + "{}",
            '{"seed":1,' + json.dumps(REQUEST)[1:],
            dict(REQUEST, schema={"number": float("nan")}),
            json.dumps(REQUEST).encode().replace(b"prompt-marker", b"\xff"),
        ]
        invalid.extend({k: v for k, v in REQUEST.items() if k != key} for key in REQUEST)
        for key, values in {
            "model": ["llama3.2", NAME + "-cloud", "https://example.invalid", NAME + "\n", None],
            "digest": [DIGEST.upper(), DIGEST + "\n", DIGEST[:-1], "g" * 64, 42],
            "prompt": [False, [], None], "schema": [None, [], "json"],
            "seed": [True, 1.0, "1"], "timeout": [0, 151, True, 1.5],
            "limit": [0, 257, False, 1.0], "tools": [[]], "url": ["http://example.invalid"],
        }.items():
            invalid.extend(dict(REQUEST, **{key: value}) for value in values)
        for index, req in enumerate(invalid):
            with self.subTest(index=index):
                result = self.invoke(request=req)
                self.assertFalse(result["ok"])
                self.assert_usage(result, None, None)
        self.assertFalse(self.invoke(args=("--url", "http://example.invalid"))["ok"])

    def test_tags_lists_only_supported_local_name_and_digest(self):
        other = dict(TAG, name="other:cloud", model="other:cloud")
        result = self.invoke({"models": [other, TAG]}, args=("--tags",), timeout=10)
        self.assertEqual(result, [{"name": NAME, "digest": DIGEST}])
        self.assertEqual(self.requests[0][0].splitlines()[0], GET)
        for extra in ({"remote_host": "https://example.invalid"}, {"remote_model": NAME},
                      {"model": "other:cloud"}, {"cloud": True},
                      {"details": {"remote_model": NAME}}, {"is_remote": True}):
            with self.subTest(extra=extra):
                remote = {"models": [dict(TAG, **extra)]}
                self.assertEqual(self.invoke(remote, args=("--tags",), timeout=10), [])
                self.assert_service(self.invoke(remote))

    def test_requires_unambiguous_installation_before_and_after(self):
        for listing in (
            {"models": []}, {"models": [dict(TAG, digest="0" * 64)]},
            {"models": [dict(TAG, name="other:latest")]}, {"models": [TAG, TAG]},
            {"models": [dict(TAG, remote_model="other:cloud")]},
            {"models": [dict(TAG, digest=DIGEST.upper())]},
            {"models": [None]}, {"models": {}}, {}, [],
        ):
            with self.subTest(listing=listing):
                before = self.invoke(listing)
                self.assert_service(before)
                self.assert_usage(before, None, None)
                after = self.invoke(INSTALLED, ANSWER, listing)
                self.assert_service(after)
                self.assert_usage(after)

    def test_model_failures_keep_usage_and_still_check_tags(self):
        for change in (
            {"done_reason": "length"}, {"done": False}, {"done": False, "done_reason": None},
            {"response": " \n"}, {"response": ""}, {"response": None},
        ):
            with self.subTest(change=change):
                reply = dict(ANSWER, **change)
                result = self.invoke(INSTALLED, reply, INSTALLED)
                self.assertFalse(result["ok"])
                self.assertFalse(result["error"].startswith("service:"))
                self.assert_usage(result)
                changed = self.invoke(INSTALLED, reply, {"models": []})
                self.assert_service(changed)
                self.assert_usage(changed)

    def test_missing_and_invalid_counts_are_nullable(self):
        for prompt, output, expected in ((0, 0, (0, 0)), (True, -1, (None, None)),
                                         ("3", 4.5, (None, None)), (None, 1, (None, 1))):
            reply = dict(ANSWER, prompt_eval_count=prompt, eval_count=output)
            self.assert_usage(self.invoke(INSTALLED, reply, INSTALLED), *expected)
        self.assert_service(self.invoke(INSTALLED, {"done": True, "response": "{}"}, INSTALLED))
        result = self.invoke(INSTALLED, {"done": True, "model": NAME}, INSTALLED)
        self.assert_usage(result, None, None)
        self.assertFalse(result["ok"])
        self.assertFalse(result["error"].startswith("service:"))

    def test_malformed_or_untrusted_generation_is_service_failure(self):
        for change in ({"error": "private-marker"}, {"response": ["answer-marker"]},
                       {"model": "other:cloud"}, {"remote_host": "https://example.invalid"},
                       {"digest": "0" * 64}, {"name": "other:latest"},
                       {"done": 1}, {"done_reason": []}):
            with self.subTest(change=change):
                result = self.invoke(INSTALLED, dict(ANSWER, **change), INSTALLED)
                self.assert_service(result)
                self.assert_usage(result)
        for reply in ([], {}, http_response(b"private-marker"), http_response(b"\xff"),
                      http_response(b'{"done":true,"done":false}'),
                      b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\n{}"):
            with self.subTest(reply=reply):
                self.assert_service(self.invoke(INSTALLED, reply, INSTALLED))

    def test_invalid_usage_and_termination_cannot_score(self):
        for fields in ({"eval_count": 33}, {"eval_count": 33.0}, {"eval_count": True},
                       {"prompt_eval_count": -1}, {"done_reason": "error"}):
            with self.subTest(fields=fields):
                self.assert_service(self.invoke(INSTALLED, dict(ANSWER, **fields), INSTALLED))
        malformed = self.invoke(INSTALLED, dict(ANSWER, response="\ud800"), INSTALLED)
        self.assertFalse(malformed["ok"])
        self.assertEqual(malformed["raw"], "")
        self.assert_usage(malformed)

    def test_redirect_http_error_and_timeout_at_each_stage(self):
        for failure in (
            b"HTTP/1.1 307 Temporary Redirect\r\nLocation: https://example.invalid/\r\n\r\n",
            b"HTTP/1.1 500 private-marker\r\n\r\n",
            TimeoutError("private-marker"), ConnectionRefusedError("private-marker"),
        ):
            with self.subTest(failure=failure):
                self.assert_service(self.invoke(failure))
                self.assert_service(self.invoke(INSTALLED, failure, INSTALLED))
                after = self.invoke(INSTALLED, ANSWER, failure)
                self.assert_service(after)
                self.assert_usage(after)


if __name__ == "__main__":
    unittest.main()
