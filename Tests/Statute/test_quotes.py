"""Every quote stands word for word in the official text. Needs the text: scripts/fetch_sources.py."""
import subprocess, unittest
from questions import ROOT, bank, case_questions, quote_problems


class Quotes(unittest.TestCase):
    def test_rules(self):
        out = subprocess.run([ROOT / ".lake/build/bin/audit"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)

    def test_question_bank(self):
        self.assertEqual(list(quote_problems(bank())), [])

    def test_trap_cases(self):
        self.assertEqual(list(quote_problems(case_questions())), [])


if __name__ == "__main__":
    unittest.main()
