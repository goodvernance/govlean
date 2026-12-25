# The cases

Two sets: [67 questions that courts decided in 2026](#questions-that-courts-decided-in-2026), and the trap cases.

The trap cases are 68 short stories about a Delaware corporation, with 171 questions. The stories contain facts that do not matter, and most questions have an answer that looks right and is wrong.

| File | What is in it |
|---|---|
| `decided_2026.jsonl` | 67 questions from court decisions of April to December 2026, with the court's answer, a quote and a link |
| `decided_2026_forms.jsonl` | Their facts as JSON, or why no check covers the question. If the program's answer differs from the court's, why (`differs`) |
| `synthetic.jsonl` | 36 made-up cases, 127 questions |
| `rulings.jsonl` | 32 cases built on real Delaware court rulings, 44 questions. Names, dates and amounts are changed, and nothing says which ruling it is. The expected answer is what the court held |
| `forms.jsonl` | The facts of each question as JSON for `lake exe check`, and what had to be assumed; or why no check covers the question. If the program's answer differs from the expected one, why (`differs`) |
| `online_questions.jsonl` | 11 more questions. See [below](#questions-checked-online) |
| `online_forms.jsonl` | Their forms, and the answer found online, with its source |
| `unanswered_questions.jsonl` | 50 questions that nobody has answered yet. See [below](#questions-still-without-an-answer) |

Each question has the expected `answer` (`yes`, `no` or `open`), `why`, the `section` and `quote` that decide it, the `trap` and the `tempting` wrong answer. An open question also says
what is `missing`.

**An AI wrote the trap cases and their answers.** A second reader answered the made-up cases without seeing the expected answers, and agreed on all 127.

## Questions that courts decided in 2026

The rules were not written with these cases in view: the program was frozen before anybody read one.

- **The cases** are the newest decisions of the Court of Chancery, and of the Supreme Court on appeal from it, that turn on the corporation statute, from 23 December 2026 back to April. We did not pick them by topic,
  and whoever chose them did not know what GovLean covers. At most ten questions are on the same section, and cases that this repository already used are left out.
- **The answer is the court's**, with its words and a link. An AI wrote the stories from the decisions and changed names, dates and amounts. A second reader, who did not see the answers, agreed on all of them.
- **The facts** were entered by a language model that saw neither the answers nor the program's.

| GovLean's answer | Questions, of 67 |
|---|---|
| The same as the court's | 49 |
| Open, where the court decided | 3 |
| Not the court's | 2 |
| No check for the question | 13 |

**Where there is a check, 49 of 54 answers are the court's (91%).** Each of the other five has a reason in `decided_2026_forms.jsonl`.

What this shows, and what it does not:

- One question in five has no check. Among them: forum clauses in contracts, the value of shares in an appraisal, a claim that comes too late.
- The answer depends on the facts that somebody enters. In some cases the form asks for the very point that the court had to decide.
- Each story has all the facts that the court needed, and no paper to read. Real life is harder.
- These are disputes that reached a court. They say little about everyday questions, and 67 questions are few.

## Test your own tool, or yourself

```
python3 scripts/score_cases.py --questions > questions.jsonl    # stories and questions, without the answers
python3 scripts/score_cases.py --answers my_answers.jsonl       # one {"id": "s-01.1", "answer": "yes"} per line
```

To run this program on the cases: `lake build check`, then `python3 scripts/score_cases.py`.

## Results on the trap cases

A language model that did not see the answers turned each question into a form. For 121 of the 171 questions there is one, and the program answers it:

| | Questions | Right | Yes for no, or no for yes | Sure where the answer is open | Open where the answer is sure | Fell for the trap |
|---|---|---|---|---|---|---|
| Made up | 98 | 89 (91%) | 1 | 0 | 8 | 1 |
| From rulings | 23 | 18 (78%) | 0 | 0 | 5 | 0 |

**In all, 107 of 121 are right (88%).** Each of the other 14 has a reason in `forms.jsonl`. `python3 scripts/score_cases.py` prints the figures.

What this shows, and what it does not:

- **It is not a blind test.** The rules and forms were worked on with these questions in view.
- The program is only as good as the form. In some cases from rulings, the form asks for the very point that the court had to decide. The program then says "open".
- The one answer that is the wrong way round is a mismatch: asked whether a kind of deal gives appraisal rights at all, the program says no because the claims in the story are too small to go on.

The other 50 questions have no form. The library has checks for some of their topics, but these questions are not matched to them yet. Among others: the resignation of directors and officers, notice of
board meetings, bylaws that go against the charter, meetings and quorums ordered by a court, receivers, the effect of a merger or a revival on debts and contracts, and exculpation clauses.

## Questions checked online

An AI that writes both the question and the answer mostly tests itself. So for these 11 questions the answers come from outside: court rulings, the statute and law firm notes, found online by an AI.
`online_forms.jsonl` names the source of each. **The program gives the same answer on all 11.** This is not a blind test either, and eleven questions are too few for a rate.

## Questions still without an answer

`unanswered_questions.jsonl` has 50 questions: 25 that startups and other companies, their directors and their stockholders often ask, and 25 hard ones. Each line has an `id`, a `kind` and the `question`.

They are there to test the program. Whoever wrote them did not look for the answers, and nothing in the file hints at one. The answers come later, from sources outside, after the program has answered.
