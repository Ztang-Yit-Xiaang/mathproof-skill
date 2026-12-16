"""One pinned, local Ollama generation from stdin, or --tags to list local models."""

import http.client
import json
import math
import re
import sys
from contextlib import closing


class Failure(Exception):
    """Safe diagnostic for the caller."""


def require(condition, message):
    if not condition:
        raise Failure(message)


def finite(text):
    value = float(text)
    if not math.isfinite(value):
        raise ValueError
    return value


def parse_object(raw, source):
    try:
        value = json.loads(raw, parse_float=finite, parse_constant=finite)
    except (ValueError, RecursionError):
        raise Failure(f"invalid {source} JSON") from None
    require(isinstance(value, dict), f"{source} must be a JSON object")
    return value


def request(path, timeout, payload=None):
    with closing(http.client.HTTPConnection("127.0.0.1", 11434, timeout=timeout)) as conn:
        if payload is None:
            conn.request("GET", path)
        else:
            conn.request("POST", path, json.dumps(payload).encode(), {"Content-Type": "application/json"})
        response = conn.getresponse()
        require(response.status == 200, f"{path} returned HTTP {response.status}")
        return parse_object(response.read(), path)


def local_name(name):
    return (isinstance(name, str)
            and re.fullmatch(r"[\w.-]+(?:/[\w.-]+)*(?::[\w.-]+)?", name, re.ASCII)
            and not re.search(r"(^|[-:._/])cloud($|[-:._/])", name, re.I))


def valid_digest(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-fA-F]{64}", value)


def local_tags(timeout):
    rows = request("/api/tags", timeout).get("models")
    require(isinstance(rows, list), "invalid /api/tags model list")
    tags = []
    for row in rows:
        if not isinstance(row, dict) or any(row.get(k) for k in ("remote_host", "remote_model", "remote", "cloud")):
            continue
        name, digest = row.get("name"), row.get("digest")
        if local_name(name) and row.get("model", name) == name and valid_digest(digest):
            tags.append({"model": name, "digest": digest})
    return tags


def generate(job, result):
    name, digest = job.get("model"), job.get("digest")
    require(local_name(name), "invalid or cloud model name")
    require(valid_digest(digest), "digest must be 64 hex digits")
    for key, cap in (("limit", 512), ("ctx", 8192), ("timeout", 300)):
        require(type(job.get(key)) is int and 1 <= job[key] <= cap, f"{key} must be an integer in 1..{cap}")
    require(type(job.get("seed")) is int, "seed must be an integer")
    require(type(job.get("temperature")) in (int, float) and job["temperature"] >= 0, "invalid temperature")
    require(isinstance(job.get("prompt"), str) and job["prompt"].strip(), "expected a nonempty prompt")
    require(isinstance(job.get("schema"), dict), "schema must be an object")

    require({"model": name, "digest": digest} in local_tags(job["timeout"]), "local model name or digest mismatch")
    result["digest"] = digest
    reply = request("/api/generate", job["timeout"], {
        "model": name, "prompt": job["prompt"], "format": job["schema"],
        "stream": False, "keep_alive": "5m",
        "options": {"seed": job["seed"], "num_predict": job["limit"],
                    "temperature": job["temperature"], "num_ctx": job["ctx"]},
    })

    # A failed generation can still contribute to the evaluation's token totals.
    for key, field in (("prompt_tokens", "prompt_eval_count"), ("output_tokens", "eval_count")):
        count = reply.get(field)
        if type(count) is int and count >= 0:
            result[key] = count
    reason = reply.get("done_reason")
    if isinstance(reason, str):
        result["done_reason"] = reason
    require("error" not in reply, "Ollama generation error")
    require(reply.get("model") == name, "generated model name mismatch")
    require(reason != "length", "generation cut off at length limit")
    require(reply.get("done") is True, "incomplete generation")
    answer = reply.get("response")
    require(isinstance(answer, str) and answer.strip(), "missing or empty response")
    parsed = parse_object(answer, "answer")
    require(reply.get("digest", digest) == digest, "generation digest mismatch")
    require({"model": name, "digest": digest} in local_tags(job["timeout"]), "model changed during generation")
    return parsed


def main():
    listing = sys.argv[1:] == ["--tags"]
    result = dict(ok=False, answer=None, prompt_tokens=None, output_tokens=None,
                  digest="", done_reason=None, error=None)
    try:
        if listing:
            print(json.dumps(local_tags(10)))
            return 0
        require(len(sys.argv) == 1, "expected no arguments or --tags")
        result["answer"] = generate(parse_object(sys.stdin.read(), "input"), result)
        result["ok"] = True
    except Failure as exc:
        result["error"] = str(exc)
    except TimeoutError:
        result["error"] = "local Ollama request timed out"
    except (OSError, http.client.HTTPException):
        result["error"] = "local Ollama HTTP request failed"
    if listing:
        print(result["error"], file=sys.stderr)
    print(json.dumps([] if listing else result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
