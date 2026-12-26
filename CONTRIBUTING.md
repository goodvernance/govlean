# Contributing

We want this library to be correct first, then complete. A wrong rule does more harm than a missing one. So the best contribution is often to show us that we are wrong.

| You want to | You need |
|---|---|
| [Report a wrong answer](#report-a-wrong-answer) | The facts and the words of the law. No Lean |
| [Review a rule](#review-a-rule) | To read a section of the statute. No Lean |
| [Add a court ruling](#add-a-court-ruling) | The opinion, and a little Lean |
| [Fix or add a rule](#fix-or-add-a-rule) | The section, and a little Lean |
| [Add another state, another kind of document, or a theorem](docs/extend.md) | Lean. Please open an issue first, so that we agree on the design |

## Report a wrong answer

Open an issue with:

1. the facts, or the JSON that you entered;
2. the answer you got, and the answer you expected;
3. the source: the section, the ruling, or the words that you read differently.

Leave out names and confidential facts. If you are not sure that the answer is wrong, open the issue anyway and say so.

## Review a rule

[`SPEC.md`](SPEC.md) puts every rule next to the words it comes from, with a link to the official text. Pick a section you know, read it in full, and compare. What usually goes wrong:

- the rule has a condition that the text does not have;
- an exception is missing;
- the answer is certain where the text is not;
- the limit is off by one, or "or" was read as "and".

## One principle: the text first, then the courts

The core is a faithful mapping of the statute. We never add a rule because an answer looked wrong. When something is off, read the section again, and ask what settles the point:

| What settles it | What to do |
|---|---|
| The text of the statute | Fix the rule on that section |
| A court, by explaining the words of the text | Fix the rule on that section, and name the ruling in a comment |
| A court, by adding a condition that the text does not have | [Add a rule for that ruling](#add-a-court-ruling), apart from the statute |
| Something else (contracts, tax, directors' duties), or nothing | The answer is "open". Say why in a comment |

And one more: **never certain and wrong**. If a fact is missing, or a judge has to decide, the answer is "open".

## Add a court ruling

This is where the library is the least complete. A good candidate is a ruling that adds a clear condition, one that you can answer with yes or no: "a creditor can sue only if the company was insolvent when the suit began".
A ruling that weighs all the facts of a case, for example on fairness, is usually not a good candidate.

1. **Read the opinion itself**, not a summary of it. Find the sentence where the court decides. A remark that was not needed for the decision, a dissent, or the argument of one side is not a rule.
2. **Check that the statute does not already say it.** If it does, see the table above.
3. **Check that the ruling still stands.** Look for later decisions that overrule or limit it, and for a change in the statute since. Say in the pull request how you checked.
4. **Save the source.** The text of the opinion goes to `sources/rulings/Name v. Name (Court Year).txt`. Its link, court and date go to `sources/rulings.json`.
5. **Write the rule** in `GovLean/US/DE/Rulings.lean`. Its id starts with `case.`, and it quotes the opinion with the page:

   ```lean
   .attested "case.creditor-insolvent" (ruling "Quadrant v. Vertin (Del. Ch. 2015)" "556"
       "the creditor-plaintiff must plead and later prove that the corporation was insolvent at the time suit was filed")
     "The company was insolvent on the day of the suit." (·.insolventWhenSued)
   ```

   Go no further than the court did. If it left a question open, the rule leaves it open too, and a comment says so.
6. **Connect it.** Add the list to `rulingGroups` in the same file, and to the check it belongs to in `GovLean/Checks.lean`: `(mergerRules ++ mergerRulings)`.
7. **Add a line** to the table in [`docs/rulings.md`](docs/rulings.md). Then follow the [steps for tests](#test-it) below.

## Fix or add a rule

Take §125, a short one: a corporation can run a trade school only if the Department of Education approved its charter before it was filed. Read the whole section first, with its exceptions.

**The facts** are a structure. The comment on a field is the question that the user sees, so write it in plain words. `Option Bool` means that the user may not know:

```lean
/-- May a corporation run a private business or trade school? -/
structure TradeSchool where
  /-- Before the charter, or an amendment of it, was filed, the Department of Education put its approval for the school on it. -/
  approvedBeforeFiling : Option Bool
deriving DecidableEq, Repr
```

**The rule** has an id, a quote of one sentence at most, a summary, and a test:

```lean
def tradeSchoolRules : List (Rule TradeSchool) := [
  .attested "125.trade-school" (dgcl "125" "" "no corporation shall have the power to conduct a private business or trade school unless ...")
    "The Department of Education approved the document before it was filed." (·.approvedBeforeFiling)
]
```

Pick the first kind that fits, from [`Core/Rule.lean`](GovLean/Core/Rule.lean):

| Kind | When |
|---|---|
| `.dec` | The facts decide it: a date, a number, a count of votes |
| `.attested` | A person has to confirm it, and "no" breaks the rule |
| `.confirmed` | A person has to confirm it, and "no" only means that counsel should look |
| `.split` | Surely met in some cases, surely broken in others, open in between |
| `(…).when`, `(…).whenKnown` | The rule applies only in some cases |

You do not need to prove that the test matches the condition: these constructors carry the proof.

**A new check** also needs a line in `GovLean/Registry.lean`, its structure in `json_forms` and a line in `GovLean/Checks.lean`:

```lean
.of "trade-school" "Running a private business or trade school" .act tradeSchoolRules (form% TradeSchool),
```

### Test it

Keep tests few and useful:

- **In `Tests/Unit/`**: one lawful case, one broken case, and the two values on each side of a limit.

  ```lean
  example : check tradeSchoolRules ⟨some true⟩ = .valid := by decide
  example : check tradeSchoolRules ⟨some false⟩ = .defective ["125.trade-school"] := by decide
  ```

- **In `scripts/mutants/`**: at least one planted error, a wrong version of your rule that the tests must catch. It has the id, what is wrong, the file, the right code and the wrong code:

  ```python
  ("case.fair-removal", "no hearing is needed", "GovLean/US/DE/Rulings.lean", "(·.fairProcess)", "(fun _ => some true)"),
  ```

Please do not send questions together with answers written by an AI: they mostly test the AI. Write the question, run the program, then look for the answer in a source.

### Before you open a pull request

```
lake build --wfail                      # every proof and every unit test
python3 scripts/fetch_sources.py        # once: downloads the statute, to check the quotes
lake exe audit --write                  # writes SPEC.md from the rules, and checks each quote
python3 scripts/coverage.py             # writes COVERAGE.md; edit scripts/coverage.tsv first if a section is better covered now
python3 scripts/mutate.py --changed     # plants the errors of the rules you changed
scripts/verify.sh                       # everything that GitHub will run
```

If the number of rules or checks changed, update it in the README too.

In the pull request, name the section or the ruling, and say what you checked and what you did not. Working with an AI is fine, most of this library was written that way. But read the law yourself: the quote
proves that the words exist, not that the rule understood them.

## House rules

- **Simple first.** Write the simplest thing that works. Make an invalid state impossible to write down: if two cases exclude each other, use an `inductive`, not two `Bool`s.
- **One change per pull request.** If you notice another problem, open an issue.
- **Never commit the text of the statute** (8 Del. C. § 397). A quote is one sentence at most. `sources/raw/` is ignored by git for this reason.
- **No names and no confidential facts** in tests, examples or issues. Invent a company.
- **Never `sorry`, never `native_decide`.** The build rejects both: they would let a proof pass without being checked.

By contributing, you agree that your work is under the [Apache 2.0 licence](LICENSE), like the rest.

## Release a version

For maintainers.

1. In a pull request, set the version in `lakefile.toml` and in `Check.lean`. A test compares them. While it starts with 0, names of checks and facts can change in any `0.x.0`.
2. Run `scripts/verify.sh` and all planted errors: `python3 scripts/mutate.py -j 7`, about an hour.
3. Try it: on GitHub, **Actions → Release → Run workflow** builds the package, tests it without Lean and puts it on TestPyPI.
4. On `main`, after the merge: `git tag v0.1.0`, then `git push origin v0.1.0`. The same steps then publish on PyPI and create the release on GitHub.

PyPI and TestPyPI never accept the same version twice, not even after deleting it.
