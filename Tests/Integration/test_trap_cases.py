"""The trap cases (cases/): the files are complete, and every answer is the expected one or has a reason on file."""
import unittest
from questions import CASE_SETS, answer_problems, ask, case_questions, entry_problems, form_problems, load


class TrapCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = [c for path in CASE_SETS.values() for c in load(path)]
        cls.questions, cls.forms = case_questions(), load("cases/forms.jsonl")
        cls.got, cls.refused = ask(cls.forms)

    def test_cases_are_complete(self):
        self.assertEqual([c.get("id") for c in self.cases if not all(c.get(k) for k in ("id", "title", "story", "questions"))], [])

    def test_questions_are_complete(self):
        self.assertEqual(list(entry_problems(self.questions, ("question", "why", "section", "quote"))), [])

    def test_ids_name_their_case(self):
        self.assertEqual([q["id"] for c in self.cases for q in c["questions"] if not q["id"].startswith(c["id"] + ".")], [])

    def test_a_trap_tempts_with_a_wrong_answer(self):
        self.assertEqual([q["id"] for q in self.questions if q.get("tempting") and (q["tempting"] == q["answer"] or not q.get("trap"))], [])

    def test_every_question_has_a_form_or_a_reason(self):
        self.assertEqual(list(form_problems(self.questions, self.forms)), [])

    def test_no_form_is_refused(self):
        self.assertEqual(self.refused, [])

    def test_answers(self):
        self.assertEqual(list(answer_problems(self.questions, self.forms, self.got)), [])

    def test_answers_found_online(self):
        forms = load("cases/online_forms.jsonl")
        self.assertEqual(ask(forms), ({f["id"]: f["answer"] for f in forms}, []))


if __name__ == "__main__":
    unittest.main()
