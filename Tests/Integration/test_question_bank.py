"""The question bank (bank/): the files are complete, and every answer is the expected one or has a reason on file."""
import unittest
from questions import answer_problems, ask, bank, entry_problems, form_problems, load


class QuestionBank(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.questions, cls.forms = bank(), load("bank/forms.jsonl")
        cls.got, cls.refused = ask(cls.forms)

    def test_questions_are_complete(self):
        fields = ("id", "topic", "question", "facts", "answer", "why", "section", "quote")
        self.assertEqual(list(entry_problems(self.questions, fields)), [])

    def test_every_question_has_a_form_or_a_reason(self):
        self.assertEqual(list(form_problems(self.questions, self.forms)), [])

    def test_no_form_is_refused(self):
        self.assertEqual(self.refused, [])

    def test_answers(self):
        self.assertEqual(list(answer_problems(self.questions, self.forms, self.got)), [])


if __name__ == "__main__":
    unittest.main()
