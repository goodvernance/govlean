"""Our copy of the statute is the version that the rules were written from, and COVERAGE.md follows it."""
import subprocess, sys, unittest
import coverage
from questions import ROOT


class Sources(unittest.TestCase):
    def test_text_is_the_version_in_the_manifest(self):
        out = subprocess.run([sys.executable, ROOT / "scripts/fetch_sources.py", "--offline"], capture_output=True, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)

    def test_coverage_is_up_to_date(self):
        self.assertEqual((ROOT / "COVERAGE.md").read_text(), coverage.text(), "run python3 scripts/coverage.py")


if __name__ == "__main__":
    unittest.main()
