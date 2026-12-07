#!/usr/bin/env python3
"""Compatibility entry point for the unified documentation build."""
import os
from pathlib import Path

command = Path(__file__).with_name("docs")
os.execv(command, [str(command), "build"])
