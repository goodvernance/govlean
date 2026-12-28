#!/bin/sh
# Everything that can be checked by machine, in three groups that do not depend on each other. Stops at the first group that fails.
#   scripts/verify.sh                # all three
#   scripts/verify.sh unit           # one of them: unit, integration or statute
# Only "statute" needs the text of the law, and downloads it if it is not there.
# Slower, so run it by hand:
#   python3 scripts/mutate.py --changed   # after changing a rule or a test: every deliberately wrong version of it fails the build
#   python3 scripts/mutate.py             # the same for all rules (about an hour), before a release or after a change to GovLean/Core
set -eu
cd "$(dirname "$0")/.."

python_tests() { PYTHONPATH=scripts:python GOVLEAN_CHECK="$PWD/.lake/build/bin/check" python3 -m unittest discover -s "Tests/$1"; }

unit() {
  lake build --wfail GovLean GovLean.Checks Tests   # every proof and every test of a rule; warnings fail
  lake env lean scripts/Axioms.lean     # no sorry, no native_decide, standard axioms only
}

integration() {
  lake build --wfail audit check compare corporate-questions
  python_tests Integration
}

statute() {
  [ -d sources/raw/us-de/sections ] || python3 scripts/fetch_sources.py
  lake build --wfail audit
  python_tests Statute
}

case "${1:-all}" in
  unit | integration | statute) "$1" ;;
  all) unit; integration; statute ;;
  *) echo "usage: scripts/verify.sh [unit | integration | statute]" >&2; exit 2 ;;
esac
