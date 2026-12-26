# Ten corporate questions, from startups and other companies

With [Lean](https://lean-lang.org/install/) installed, `lake exe corporate-questions` answers all ten, for 31 sets of facts, in a few milliseconds once built. The full output is in
[`examples/corporate-questions.txt`](../examples/corporate-questions.txt).

| Question | Answer | What changes it |
|---|---|---|
| Can I give our new VP 1%? | Yes, once the board has approved the grant | Options dated before the board approved: no. Nobody read the charter for investor vetoes, or too few shares left: open |
| Can our CEO grant options without going back to the board each time? | Yes, within limits the board fixed | To themself: no. No maximum number: no |
| One of our three directors is not answering. Can the other two approve something by email? | No | The same two vote at a meeting: yes |
| My co-founder and I are the whole board, and we disagree. Can one of us decide? | No | One stays away: still no |
| The other two directors quit. Can I act alone until we replace them? | No | Filling an empty seat: yes, and then the two of you can act |
| Can I give an advisor shares for free? | No, if the shares have a par value | They pay par, here $2 in all: yes |
| I hold 55% of the votes. Can I authorize more shares by signing alone? | Yes, after the board resolved | Nobody told the others: no. Preferred stock is increased too, without its own vote: no |
| Can I vote my co-founder off the board? | Yes, with more than half the votes | Exactly half: no. The seat belongs to a class they control, or staggered terms without cause: no |
| We granted options last year and the board never approved them. Can we fix it? | Yes, the board can ratify | The resolution does not say what went wrong: no |
| Can we sell the company if 60% of the stockholders agree? | Yes, once the board approved the final agreement | The charter gives the preferred a vote, and it said no: no |

Each answer covers the facts written in [`CorporateQuestions.lean`](../GovLean/CorporateQuestions.lean) and nothing else. To ask about
your own company, change the numbers there. Contracts between stockholders, tax and securities law are outside, and each
question says what else it leaves out.
