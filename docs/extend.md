# Building on it

To fix or add a rule, or a court ruling, see [`CONTRIBUTING.md`](../CONTRIBUTING.md). This page is about the larger steps.

- **Another state.** The statute rules of Delaware are in `GovLean/US/DE/DGCL`, its rulings beside them. A new state gets its own folder, its own sources and its own list of rules, and uses the same core
  (`GovLean/Core`): citations, rules, votes, dates and the checker. Nobody has done this yet. The command-line programs list Delaware's checks only, so they would need a way to choose a state.
- **Another country, or another kind of document.** [`Core/Source.lean`](../GovLean/Core/Source.lean) knows nothing about Delaware. A text is anything
  that answers yes-or-no questions, or stays silent. Give it your questions and your texts in order of rank, and you get the answer in force, the contradictions,
  and proofs: a lower text never prevails, and rank matters only where two texts clash.
  [`Tutorial.lean`](../Tests/Unit/Tutorial.lean) does it for a made-up association in 60 lines.
- **Another topic in the comparison.** Add a question and what each text answers in [`Documents.lean`](../GovLean/US/DE/DGCL/Documents.lean).
  Shareholder agreements and board committee charters are natural next texts.
- **A theorem.** The rules are ordinary Lean definitions, so you can prove facts about every corporation. [Those we have](theorems.md).
