"""One isolated, digest-pinned Ollama request over loopback. No project imports."""

import http.client
import json
import re
import sys


_MODEL = "llama3.2:latest"
_FIELDS = {"model", "digest", "seed", "prompt", "timeout", "limit", "schema"}


class ServiceError(Exception):
    """Only fixed, public diagnostics may be passed to this exception."""


def _unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def _invalid_constant(_):
    raise ValueError("invalid JSON number")


def _decode(data):
    if isinstance(data, bytes):
        data = data.decode("utf-8")
    return json.loads(data, object_pairs_hook=_unique_object, parse_constant=_invalid_constant)


def _digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def _timeout(value):
    return type(value) is int and 1 <= value <= 150


def _payload(request):
    if not isinstance(request, dict) or request.keys() != _FIELDS:
        raise ValueError("invalid fields")
    if request["model"] != _MODEL or not _digest(request["digest"]):
        raise ServiceError("unsupported model or digest")
    if not (
        type(request["seed"]) is int
        and isinstance(request["prompt"], str)
        and _timeout(request["timeout"])
        and type(request["limit"]) is int and 1 <= request["limit"] <= 256
        and isinstance(request["schema"], dict)
    ):
        raise ValueError("invalid parameters")
    return json.dumps({
        "model": _MODEL,
        "prompt": request["prompt"],
        "stream": False,
        "format": request["schema"],
        "options": {
            "num_ctx": 4096,
            "temperature": 0.35,
            "num_predict": request["limit"],
            "seed": request["seed"],
        },
    }, allow_nan=False).encode("ascii")


def _request(timeout, body=None):
    # Direct HTTPConnection has no proxy discovery or redirect handling. The
    # parent enforces the process deadline separately from this socket timeout.
    path = "/api/tags" if body is None else "/api/generate"
    conn = http.client.HTTPConnection("127.0.0.1", 11434, timeout=timeout)
    try:
        if body is None:
            conn.request("GET", path)
        else:
            conn.request("POST", path, body, {"Content-Type": "application/json"})
        response = conn.getresponse()
        if response.status != 200:
            raise ServiceError(f"{path} returned HTTP {response.status}")
        data = _decode(response.read())
        if not isinstance(data, dict):
            raise ServiceError(f"invalid {path} response")
        return data
    except (OSError, http.client.HTTPException, ValueError, OverflowError, RecursionError):
        raise ServiceError(f"{path} request failed") from None
    finally:
        conn.close()


def _local(entry):
    # A locally registered tag may itself refer to a remote model.
    if entry.get("model", _MODEL) != _MODEL or entry.get("name", _MODEL) != _MODEL:
        return False
    details = entry.get("details", {})
    if not isinstance(details, dict):
        return False
    flags = ("remote_host", "remote_model", "cloud", "remote", "is_cloud", "is_remote")
    return not any(source.get(key) for source in (entry, details) for key in flags)


def tags(timeout: int) -> list[dict[str, str]]:
    """List the supported installed local name and digest, if available."""
    if not _timeout(timeout):
        raise ValueError("invalid timeout")
    data = _request(timeout)
    models = data.get("models")
    if "error" in data or not isinstance(models, list):
        raise ServiceError("invalid model listing")
    matches = []
    for entry in models:
        if not isinstance(entry, dict) or not isinstance(entry.get("name"), str):
            raise ServiceError("invalid model entry")
        if entry["name"] == _MODEL:
            matches.append(entry)
    if len(matches) > 1:
        raise ServiceError("ambiguous model listing")
    if not matches or not _local(matches[0]):
        return []
    digest = matches[0].get("digest")
    if not _digest(digest):
        raise ServiceError("invalid installed digest")
    return [{"name": _MODEL, "digest": digest}]


def _check_installation(request):
    if tags(request["timeout"]) != [{"name": _MODEL, "digest": request["digest"]}]:
        raise ServiceError("installed model or digest mismatch")


def _count(value):
    return value if type(value) is int and value >= 0 else None


def _receipt(error, reply=None):
    if reply is None:
        reply = {}
    return {
        "ok": error is None,
        "raw": reply["response"] if error is None else "",
        "prompt_tokens": _count(reply.get("prompt_eval_count")),
        "output_tokens": _count(reply.get("eval_count")),
        "error": error,
    }


def run(request):
    """Return one receipt. Only the parent interprets the generated text."""
    reply = None
    try:
        body = _payload(request)
        _check_installation(request)
        try:
            reply = _request(request["timeout"], body)
        finally:
            # Even a failed attempt must detect a changed installation.
            _check_installation(request)
        if "error" in reply:
            raise ServiceError("generation endpoint reported an error")
        if any(k in reply and _count(reply[k]) is None for k in ("eval_count", "prompt_eval_count")):
            raise ServiceError("malformed token count")
        if reply.get("eval_count", 0) > request["limit"]:
            raise ServiceError("generation exceeded limit")
        if (reply.get("model") != _MODEL or not _local(reply)
                or reply.get("digest", request["digest"]) != request["digest"]):
            raise ServiceError("generation model or digest mismatch")
        if type(reply.get("done")) is not bool:
            raise ServiceError("invalid generation status")
        if not reply["done"]:
            return _receipt("generation incomplete", reply)
        reason = reply.get("done_reason")
        if reason is not None and not isinstance(reason, str):
            raise ServiceError("invalid generation reason")
        if reason == "length":
            return _receipt("generation truncated", reply)
        if reason not in (None, "stop"):
            raise ServiceError("unrecognized termination")
        answer = reply.get("response")
        if answer is not None and not isinstance(answer, str):
            raise ServiceError("invalid generation response")
        if not answer or not answer.strip():
            return _receipt("empty response", reply)
        try:
            answer.encode("utf-8")
        except UnicodeEncodeError:
            return _receipt("malformed response", reply)
        return _receipt(None, reply)
    except ServiceError as exc:
        return _receipt(f"service: {exc}", reply)
    except (ValueError, TypeError, OverflowError, RecursionError):
        return _receipt("invalid request", reply)


def main():
    try:
        if sys.argv[1:] == ["--tags"]:
            print(json.dumps(tags(10)))
            return 0
        if sys.argv[1:]:
            receipt = _receipt("invalid arguments")
        else:
            # Avoid accepting malformed bytes through stdin's surrogateescape.
            stream = getattr(sys.stdin, "buffer", sys.stdin)
            receipt = run(_decode(stream.read()))
    except ServiceError as exc:
        receipt = _receipt(f"service: {exc}")
    except (ValueError, RecursionError, OverflowError):
        receipt = _receipt("invalid request")
    except Exception:
        # Never print a traceback, an HTTP reason phrase, or untrusted text.
        receipt = _receipt("service: worker failure")
    print(json.dumps(receipt))
    return 0 if receipt["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
