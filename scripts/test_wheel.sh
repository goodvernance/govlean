#!/bin/sh
# Installs a built package as a user would, without Lean, and runs the tests that ask it questions.
#   scripts/test_wheel.sh python3.12 dist/govlean-0.1.0-….whl
# The tests ask .lake/build/bin/check, so it replaces that program by the one in the package.
set -eu
cd "$(dirname "$0")/.."
env=$(mktemp -d)
trap 'rm -rf "$env"' EXIT

"$1" -m venv "$env"
"$env/bin/pip" install -q "$2[mcp]"
mkdir -p .lake/build/bin
cp "$("$env/bin/python" -c 'import govlean, pathlib; print(pathlib.Path(govlean.__file__).parent / "bin/check")')" .lake/build/bin/check
cd Tests/Integration
PYTHONPATH=../../scripts "$env/bin/python" -m unittest test_python_package test_mcp_server test_question_bank test_trap_cases test_decided_cases
