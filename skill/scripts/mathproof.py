#!/usr/bin/env python3
"""Launcher script for the mathproof CLI."""

import sys
from pathlib import Path

if sys.argv[1:2] == ["doctor"]:
    sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from mathproof_core.cli import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main())
