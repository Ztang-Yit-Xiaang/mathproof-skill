"""Fresh-context agent runs (IF-agent-runner-v0), recorded without status authority."""

from __future__ import annotations

import json
import os
import signal
import subprocess
import tempfile
import time
import uuid

from .budget import refuse_if_exhausted
from .ledger import Ledger


class RunnerError(Exception):
    """The requested agent could not be launched."""


ADAPTERS = {}


def register(adapter) -> None:
    """Register an agent CLI by name."""
    ADAPTERS[adapter.name] = adapter


class ClaudeAdapter:
    """Run Claude with explicit tools and no shared session or project settings."""

    name = "claude"

    def command(self, prompt, model, tools):
        argv = ["claude", "-p", "--output-format", "json", "--setting-sources", "",
                "--strict-mcp-config", "--tools", ",".join(tools), "--no-session-persistence"]
        if model:
            argv += ["--model", model]
        return argv, prompt

    def parse(self, stdout, returncode):
        try:
            result = json.loads(stdout)
        except (ValueError, TypeError):
            result = None
        if not isinstance(result, dict):
            return {"model": None, "outcome": "error"}
        usage = result.get("modelUsage")
        model = next(iter(usage), None) if isinstance(usage, dict) else None
        outcome = "error" if returncode != 0 or result.get("is_error") else "completed"
        return {"model": model, "outcome": outcome}


register(ClaudeAdapter())


def start(ledger: Ledger, prompt: str, role: str, tools=(), *, adapter="claude", model=None,
          claim=None, timeout=600) -> dict:
    """Launch one fresh session, store its inputs/output, and append one runner event."""
    if adapter not in ADAPTERS:
        raise RunnerError(f"unknown adapter: {adapter}")
    if claim is not None and not any(e.get("kind") == "claim_created" and e.get("claim") == claim
                                     for e in ledger.read()):
        raise RunnerError(f"unknown claim: {claim}")
    refuse_if_exhausted(ledger)
    implementation = ADAPTERS[adapter]
    tools = list(tools)
    argv, stdin_text = implementation.command(prompt, model, tools)
    context_id = str(uuid.uuid4())
    env = dict(os.environ, MATHPROOF_CONTEXT_ID=context_id)
    started = time.monotonic()
    timed_out = False
    with tempfile.TemporaryDirectory(prefix="mathproof_agent_") as cwd:
        try:
            proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.PIPE,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        except OSError as error:
            raise RunnerError(str(error)) from None
        with proc:
            try:
                stdout, _ = proc.communicate(input=stdin_text.encode("utf-8") if stdin_text is not None else None,
                                             timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                stdout, _ = proc.communicate()
    seconds = round(time.monotonic() - started, 6)
    parsed = {"model": None, "outcome": "timeout"} if timed_out else implementation.parse(
        stdout.decode("utf-8", errors="replace"), proc.returncode)
    record = {
        "context_id": context_id,
        "role": role,
        "adapter": adapter,
        "model": parsed["model"] or model,
        "prompt_hash": ledger.put_artifact(prompt.encode("utf-8")),
        "transcript_ref": ledger.put_artifact(stdout),
        "tools": tools,
        "outcome": parsed["outcome"],
        "seconds": seconds,
        "authority": "none",
    }
    ledger.append("agent_run", claim, record, {"context_id": context_id, "role": "runner", "kind": "runner"})
    return record
