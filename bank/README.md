# The question bank

309 questions about Delaware corporate law in plain English, on 111 sections of the statute, with the expected answer: 121 yes, 129 no, 59 open.

| File | One line per question |
|---|---|
| `questions.jsonl` | The question, the facts, the expected answer, why, the section and the words of the statute that decide it. For an open question, the fact or judgment that is missing |
| `forms.jsonl` | The same facts as JSON for `lake exe check`, and what had to be assumed. If the program's answer differs from the expected one, why (`differs`) |

```
lake build check
python3 scripts/score_bank.py    # run all of it, and compare
scripts/verify.sh statute        # every quote is in the statute, word for word
```

You do not need the rest of the library to use the questions, for example to test your own tool.

**An AI wrote the questions and the expected answers from the statute.** The writers were least sure of a-030, a-033, a-037, a-039,
a-061, a-072, a-077, b-005, b-015, b-018, b-024, b-028 and b-065.

A second reader answered 149 of them, those starting with c or d, from the statute alone and without seeing the expected answers. The two agreed on all 149.

## Results

A language model that did not see the answers filled in the forms. 279 questions have one:

| Expected | Program: yes | no | open | No form |
|---|---|---|---|---|
| yes | 96 | 0 | 14 | 11 |
| no | 0 | 113 | 8 | 8 |
| open | 1 | 5 | 42 | 11 |

**251 of 279 come out as expected (90%), and a "yes" is never opposed to a "no".** Of the other 28, 22 times the program is more cautious than expected, and six times more certain. Each has a reason in
`forms.jsonl`.

What this shows, and what it does not:

- **It is not a blind test.** The rules and forms were worked on with these questions in view. On new questions, expect less.
- Writer, reader and program come from the same kind of AI, so they can share a misreading of the statute. The figures show that the rules follow from the text, not that a court would agree.
- 30 questions have no form. They are mostly about lawsuits, courts and creditors.

New questions are welcome, above all from people who know the law. Write the answer before you look at what the program says.
