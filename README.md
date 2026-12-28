# GovLean

Delaware corporate law, as code.

Founders, executives and their lawyers regularly take corporate decisions: they grant options, remove a director, change the charter, sell the company. For many of these, the law requires certain steps, in a certain order.
GovLean aims to check whether a decision meets them. You enter the facts, and it answers **yes**, **no** or **open**, with the words of the law behind every "no" and every open point.

<p align="center">
  <img src="docs/images/board-approval.svg" alt="Two of our three directors said yes. Did the board approve? They signed by email: no, because section 141(f) asks for the consent of all members of the board. They signed by email, and perhaps the third director did too: open. They held a meeting, and both voted yes: yes, 6 rules checked, all met.">
</p>

*The output of [`board_approval.py`](examples/board_approval.py). This check covers the vote and the signatures. Whether the third director was told about the meeting is another check, `board-meeting-call`.*

**This is not legal advice.** "Yes" means that the encoded rules are met, not that the act is safe.

**Work in progress, built in public.** You can use the rules and the tests today. Names of checks and fields can still change, and some rules are missing or wrong: see the [known limits](#known-limits).
If you find one, [tell us](CONTRIBUTING.md).

## Why GovLean

In the example above, the question cannot be answered as it is asked. The answer depends on how the two directors said yes. To check a corporate act, somebody has to know which facts matter, then read the law and interpret it.
GovLean aims to do a part of this work once, in the open, and in one standard form.

- **Defined facts.** Each check lists the facts that it uses, whoever asks the question.
- **Reproducible answers.** With the same version of the rules, the same facts give the same answer.
- **Evidence.** Every "no" quotes the statute or a court ruling, so that you can compare the rule with its source.
- **Explicit gaps.** If the answer depends on a fact that is unknown, or on a point that the rules leave to a person, it is "open".

### Together with an AI assistant

An AI assistant can also answer such a question. Its answer is generated, and it can depend on the facts that you gave, on how you asked, and on whether the assistant searched the web or answered from memory. It may differ from one chat to the next.

GovLean is meant to complement the assistant. It tells the assistant which facts to look for, and returns an answer computed from the rules, with the evidence.
This does not remove every source of error: the assistant can still pick the wrong check or enter a wrong fact. But the facts are then a list that you can read and correct.

### The law as code, for everybody

The statute is public, but not in a form that a program can apply. GovLean aims to provide this form as an open library, which today covers most of the Delaware General Corporation Law. Developers, lawyers and researchers can use it to:

- **Build on it.** A program that handles stock grants, board consents or closings can call the rules, instead of encoding them again.
- **Review it.** Each rule stands next to the sentence it comes from. A correction then benefits everybody who uses the library.
- **Follow the law as it changes.** When the statute is amended, the project's scripts name the sections whose rules need a new review.
- **Test other tools.** Our [questions and cases](docs/testing.md) are public, and can be used with any tool that answers legal questions.
- **Study its consequences.** Some statements can be proved from the rules for every company at once. For example, under the rules as encoded, a board split in half can pass nothing, whatever its size. [What we proved so far](docs/theorems.md).

**Our mission.** The team behind GovLean is building the open-source foundation for a world where software can automatically check any corporate decision against the law and the company's own governance rules.

## Another example: 1% for the new VP

A company hires a VP and promises 1% in options. The offer letter is dated 2 February. All three directors sign the grant on 2 March.

| The facts | Answer | Why |
|---|---|---|
| The options are dated 2 March, the day the board signed | **Yes** | 17 rules checked, all met |
| The options are dated 2 February, like the offer letter | **No** | The board has to approve first. §157(b): options are issued "as set forth in a resolution of the board of directors" |
| Nobody checked whether the investors have a veto in the charter | **Open** | Somebody has to read the charter. §157(a): "Subject to any provisions in the certificate of incorporation" |

The three cases differ by one fact. This is how GovLean is meant to be used: enter what you know, look at the answer, and see which fact it depends on.

More questions, answered in the same way:

- [One of our three directors is not answering. Can the other two approve something by email?](docs/corporate-questions.md#3-one-of-our-three-directors-is-not-answering-can-the-other-two-approve-something-by-email) No, but the same two can at a meeting.
- [Can I vote my co-founder off the board?](docs/corporate-questions.md#8-can-i-vote-my-co-founder-off-the-board) With 60% of the votes, yes. With exactly 50%, no.
- [Can we sell the company if 60% of the stockholders agree?](docs/corporate-questions.md#10-can-we-sell-the-company-if-60-of-the-stockholders-agree) Yes, if the board approved the final agreement and not only a term sheet.
- [Do our charter and our bylaws agree?](docs/compare-documents.md) GovLean looks for a vote that passes under one and fails under the other.

[All ten questions](docs/corporate-questions.md), with what changes each answer.

## What you can do with it

- **Before you sign**, check whether the steps are complete and in the right order. There are 355 checks: stock and options, dividends, board and stockholder votes, written consents, charter amendments, mergers, dissolution and more.
- **Before a financing or a sale**, go through what the company did in the past, and see what may have to be repaired.
- **When a fact is missing**, see what you still have to find out. An open answer lists it.
- **When you hesitate between two ways**, change one fact and see if the answer changes.

## How to use it

The easiest way is through an AI assistant. You ask in plain English, for example: "Our biggest investor holds 55% and signed a consent that removes our chairman. Does it work? Use GovLean."

1. The assistant picks the checks that fit, and reads which facts they need.
2. It fills in what you said, and lists the facts that it assumed. The list can be incomplete.
3. GovLean applies the rules, and the assistant shows you the answer with the words of the law.

Always look at the facts that the assistant entered, also those that it did not list: the answer is only as good as they are. GovLean runs on your computer and sends nothing to us, but your assistant does see the facts.

Today somebody has to [install it](#install) first, which takes a few technical steps. A hosted version, with nothing to install, is coming soon.

## Known limits

- **Some common disputes have no check yet.** On questions that courts decided in 2026, that is one in five.
- **The answer is only as good as the facts you enter.** GovLean does not read plain English or documents. Somebody has to say what a clause means.
- **Not all of corporate law is in the statute.** Directors' duties, fairness and takeover defences are mostly decided by courts, case by case. We cover only a small part of that.
- **Only 22 rules from rulings.** Many rulings are missing.
- **Delaware corporate law only.** Contracts, tax and securities law are outside.
- **One version of the law**, with all acts enacted as of 1 October 2026. There is no history of earlier versions.
- **Some readings can be argued.** Where we saw it, the answer is "open".

[The full list](docs/limits.md), topic by topic.

## What comes next

1. **Improve what is there.** More court rulings, and checks for the common disputes that have none. Rulings are where help matters most, and
   [there is a method for it](CONTRIBUTING.md#add-a-court-ruling).
2. **More states.** The corporate law of other US states, beside Delaware.
3. **A hosted MCP server** (coming soon), so that you can use GovLean from an AI assistant with nothing to install.

## Contributing

We are open to criticism, and we need it. The most useful thing you can send is a wrong answer: the facts, what GovLean said, what it should say, and the words of the law that show it. You do not need to know Lean for that.

[`CONTRIBUTING.md`](CONTRIBUTING.md) explains how to report a wrong answer, fix a rule, add a ruling, or start another state.

---

# For developers

The rest of this page is technical: how to install GovLean, call it from a program, and see how it is built and tested.

## Install

```
pip install "govlean[mcp]"
```

The package is [on PyPI](https://pypi.org/project/govlean/). You need Python 3.11 or later, on a Mac with an Apple chip (macOS 15 or later) or on Linux with an Intel or AMD processor. Leave out `[mcp]` if you do not need the server for AI assistants.
On another system you can [build it yourself](python/README.md#build-it-yourself).

## Connect an AI assistant

GovLean has a server for MCP (Model Context Protocol), the way AI assistants call outside tools. Add it to the settings of your assistant:

```json
{"mcpServers": {"govlean": {"command": "/full/path/to/govlean-mcp"}}}
```

`which govlean-mcp` prints the path. The server runs on your computer. [More about the server](python/README.md#use-it-from-an-ai-assistant).

## Use it from Python

This is the example at the top of the page. A check has a name, here `board-act`, and it needs a few facts. Each line below is one of them:

```python
import govlean

facts = {
    "total": 3,                                  # the board has three seats
    "inOffice": 3,                               # all three are filled
    "consentRestricted": False,                  # the charter and bylaws do not limit approval without a meeting
    "form": {"writtenConsent": {"signed": 2}},   # there was no meeting: two directors signed
}
answer = govlean.check("board-act", facts)

answer.answer                 # "no"
answer.reasons[0].section     # "141(f)"
answer.reasons[0].quote       # "may be taken without a meeting if all members of the board or committee, ..., consent thereto ..."
```

`form` says how the board acted, and it is the only fact that changes in the example. If the two directors held a meeting instead:

```python
facts["form"] = {"meeting": {"present": 2, "yes": 2}}                      # two came, and both voted yes
govlean.check("board-act", facts).answer                                   # "yes"
```

If nobody knows a fact, enter `"unknown"`. This works for every fact. The answer stays firm only if it is the same for every value:

```python
facts["form"] = {"writtenConsent": {"signed": "unknown"}}
answer = govlean.check("board-act", facts)
answer.answer                 # "open"
answer.reasons[0].needs       # ("form.writtenConsent.signed",): what you still have to find out
```

You do not have to guess these names. `govlean.checks()` lists the checks, and `govlean.form("board-act")` lists the facts that one of them needs, with what each means. [More about the Python package](python/README.md).

Any other language: [facts go in as JSON, and the answer comes out as JSON](docs/use-from-a-program.md).

## How far you can trust it

1,381 rules, 355 checks. Four questions, and they are not the same:

| Question | Answer |
|---|---|
| **Coverage**: how much of the statute is there? | 163 of its 204 sections have something to check. All 163 have rules, and we judge each to be mostly covered. [`COVERAGE.md`](COVERAGE.md) lists what is left out, section by section. |
| **Soundness**: does the program apply its rules correctly? | Yes, and this is mathematically proved. It never says "yes" when an encoded rule is broken, and never "no" when all are met. If a fact is unknown, a "yes" or a "no" holds whatever that fact is. |
| **Faithfulness**: does each rule say what the law says? | No machine can prove this. We compare every quote with the official text, and AI readers compared the rules with the statute. They can miss things, so expect that some rules are still wrong. [`SPEC.md`](SPEC.md) puts each rule next to its quote, so that you can check for yourself. |
| **Accuracy**: is it right on questions that it never saw? | On 67 questions from court decisions of 2026: 49 right, 13 without a check, 3 open, 2 wrong. These are disputes that reached a judge, not everyday questions. |

[How we test it](docs/testing.md), with the figures and what they do not show.

## Under the hood

The rules are written in [Lean](https://lean-lang.org), a programming language made for mathematical proofs. You do not need to know it to use GovLean.

- **The statute.** The core is a faithful mapping of its text. We do not add a condition that it does not have.
- **Case law.** Sometimes a court adds a condition that is not in the statute. 22 rules come from such rulings. Their names start with `case.`, and [each one names its ruling](docs/rulings.md).
- **Proofs.** Lean can also prove something about every Delaware company at once. For example: half the votes never remove a director, unless a class elects that seat by itself.
  [What we proved so far](docs/theorems.md).

With Lean installed, `lake exe corporate-questions` answers [ten questions from startups and other companies](docs/corporate-questions.md), and `lake exe check --list` lists the checks.
To build on the rules themselves, see [`docs/extend.md`](docs/extend.md).

## Licence

[Apache 2.0](LICENSE): you can use, change and sell it, if you keep the notices. It covers our code and text, not the words of the statute or of the rulings.

The full statute is not in this repository (8 Del. C. § 397). `python3 scripts/fetch_sources.py` downloads it from the official site. You only need it to check the quotes.
