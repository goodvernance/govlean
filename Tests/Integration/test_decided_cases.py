"""The questions that courts decided in 2026: the files are complete, and every answer is the court's or has a reason on file."""
import unittest
from questions import answer_problems, ask, entry_problems, form_problems, load


class DecidedCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.questions, cls.forms = load("cases/decided_2026.jsonl"), load("cases/decided_2026_forms.jsonl")
        cls.got, cls.refused = ask(cls.forms)

    def test_questions_are_complete(self):
        self.assertEqual(list(entry_problems(self.questions, ("story", "question", "why", "section", "quote", "source", "decided"))), [])

    def test_every_question_has_a_form_or_a_reason(self):
        self.assertEqual(list(form_problems(self.questions, self.forms)), [])

    def test_answers(self):
        self.assertEqual(self.refused, [])
        self.assertEqual(list(answer_problems(self.questions, self.forms, self.got)), [])


if __name__ == "__main__":
    unittest.main()
