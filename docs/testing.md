# How it is checked

Three words are easy to confuse. *Coverage* is how much of the statute is encoded; it is our own judgment. *Soundness* means that the checker never contradicts the rules; it is proved.
*Faithfulness* means that a rule says what the law says; it can only be reviewed. The last row of the table is about that.

| Question | How it is checked |
|---|---|
| Is the source text the real statute? | `scripts/fetch_sources.py` downloads all 204 sections from delcode.delaware.gov and compares each with the checksum in [`sources/manifest.json`](../sources/manifest.json), which also links to the official page: see [below](testing.md#running-the-checks). |
| Does each rule quote it accurately? | `lake exe audit` finds every quote in the official text, or in the text of the ruling, word for word. No quote is longer than one sentence. |
| Does the checker agree with the rules? | Proved: `check_sound`, `check_defective`, `check_complete` in `GovLean/Core/Rule.lean`. |
| Is a firm answer right if a fact is unknown? | Proved for numbers, days, names, lists and records: `check_blur_valid`, `check_blur_defective` in `GovLean/Unknown.lean`. A yes/no fact is tried both ways. `test_unknown_facts.py` also makes each fact of our forms unknown, one at a time, and compares each firm answer with the answers for other values. |
| Are the rules neither too strict nor too lax? | Lawful controls that must pass, and one-fact changes that must trip the right rule (`Tests/Unit/Controls.lean`). For every limit, the last value that passes and the first that fails (`Tests/Unit/Boundaries.lean`). |
| Would the tests notice a wrong rule? | `scripts/mutate.py` makes one small error at a time in a copy of the rules (a limit off by one, a condition dropped) and expects the build to fail. Every rule has at least one such error, and all are caught. This measures the tests, not the law: a misreading that the tests repeat still passes. |
| Do they flag the defects that were litigated? | Replays of real disputes (`Tests/Unit/Delaware.lean`, `Tests/Unit/Documents.lean`). |
| Do they raise false alarms on real meetings? | The record-date, notice, quorum and vote rules were run on 2,328 real stockholder meetings, with 4,971 proposals, taken from public SEC filings. They disagreed with the filings 39 times, and each was read by hand: 12 appear to be real record-date defects under §213(a), 9 lacked a fact, 9 were errors in the filing, 7 were right after all, and 2 stay unexplained. No proposal reported as passed was rejected. The meetings are not published, because the set names companies. |
| Is it right on questions that nobody used to write the rules? | [Questions that courts decided in 2026](#the-questions-that-courts-decided): 49 of 67 right, 2 wrong, the others open or without a check. |
| **Does each rule mean what the statute means?** | **No machine can check this.** AI readers compared the rules with the statute: see [the reviews](#the-reviews). `SPEC.md` sets rule and text side by side, so that anyone can check. |

## The reviews

An AI wrote most of the rules. Other AI readers compared them with the statute: does each rule say what the text says, no more and no less? A reader never reviews its own rules.

This is the weakest of our checks. An AI reader can miss what another AI got wrong, so **expect that some rules are still wrong**. A few rules were changed after the last reading, and nobody new has read
them. Where a reading can be argued, [the known limits](limits.md#readings-that-can-be-argued) name it.

## Running the checks

```
scripts/verify.sh                # all the machine checks
scripts/verify.sh unit           # the proofs, and the tests of each rule
scripts/verify.sh integration    # the programs, the question bank and the cases
scripts/verify.sh statute        # every quote against the official text
```

Statute text is not included in this repository (8 Del. C. § 397). Only the last group needs it: it downloads about 1 MB from the official Delaware Code site into `sources/raw/`, which git
ignores. GitHub runs all three groups on every pull request. [What is in each, and where to add a test](../Tests/README.md).

If the statute was amended since our version, `fetch_sources.py` warns and names the sections whose rules need a review. After changing a rule or a test, run `python3 scripts/mutate.py --changed` as
well. It plants errors only in the rules that the change affects since the last commit, directly or through a definition they use. Without `--changed` it takes about an hour with `-j 7`: do that before a
release, or after a change to `GovLean/Core`, on which every rule rests. `-k Capital` runs one file.

## The questions that courts decided

67 questions from the newest Delaware court decisions that turn on the statute, April to December 2026. The program was frozen before anybody read the cases, and the expected answers are the courts'.
GovLean has a check for 54 of them, and gives the court's answer on 49 (91%). Three answers are open, two are not the court's. The other 13 questions have no check.
[How it was done, and what it does not show](../cases/README.md#questions-that-courts-decided-in-2026).

## The question bank

[`bank/`](../bank/README.md) has 309 questions in plain English with expected answers, each with the words of the statute that decide it. Use it to test this
library, or your own rules and tools. `python3 scripts/score_bank.py` runs it.

Of the 279 questions that have a form, 251 (90%) come out as expected. The program never says "yes" where "no" is expected, or the reverse; 22 times it is more cautious than expected, six times more certain.
This is not a blind test: the rules were worked on with these questions in view.

## The trap cases

[`cases/`](../cases/README.md) has 68 short stories with 171 questions, most with an answer that looks right and is wrong. 32 of the stories are built on real court rulings, with names, dates and
amounts changed. `python3 scripts/score_cases.py --questions` prints them without the answers, so you can test your own tool, and `--answers` scores what it says.

The program has a form for 121 of the questions and gets 107 right (88%), with one "no" where "yes" is expected. This is not a blind test.
[`cases/README.md`](../cases/README.md) has the figures and what they do not show.

For eleven more questions the answers come from court rulings and law firm notes, and the program agrees on all of them. [Each has its source](../cases/README.md#questions-checked-online).

## Case replays

| Case | Rule that catches it | Result |
|---|---|---|
| *In re Teleflex* (2023) | §213(a): record date 63 days ahead, limit 60 | defective, whatever the unknown dates |
| *TS Falcon v. Golden Mountain* (2024) | §213(a): record date before the resolution | defective |
| *Applied Energetics v. Farley* (2020) | `case.consent-quorum`: one director left out of three signed alone. The rule comes from this very ruling | defective |
| *AGR Halifax v. Fiscina* (1999) | §141(f): the people who signed were not the board | defective |
| *Garfield v. Boxed* (2022) | §242(b)(2): first proposal had no Class A vote | defective |
| *In re Lordstown* (2023) | §242(b)(2): about 40% of Class A, if all of Class B voted for | defective under §242(b); the court validated without deciding |
| *Blades v. Wisehart* (2010) | §242(b)(1): no resolution | defective |
| *Sjunde AP-Fonden v. Activision* (2024) | §147: was the draft final enough? | defer to counsel; the court ruled only on the pleadings |
| *In re Fox/Snap* (2024) | §242(b)(2): no class vote needed | class rule satisfied |

Cases run against **today's** statute, not the text in force at the time. Each fact is
graded in the file: `[read]` in the opinion or the filing, or `[inferred]`, with the reason.
