# Known limits

What GovLean does not see, and the readings of the law that can be argued. What is left out of each section is in [`COVERAGE.md`](../COVERAGE.md).

## In general

- **The answer is only as good as the facts.** The program cannot know about a charter clause or a promise of shares that nobody entered. If an optional fact is left out, it often means "there is none".
  The question says so, and the answer lists these facts under `not_given`.
- **Directors' duties and fairness are covered only in small part.** Courts decide them case by case. So are takeover defences and damages.
- **Few court rulings.** 22 rules come from rulings. Many rulings are missing, and we used no professional citation service: check that a ruling still stands before you rely on it.
- **One version of the law**, with all acts enacted as of 1 October 2026 (see `sources/manifest.json`). §§144 and 220 are the texts after the changes of 2025: older deals and requests may follow the earlier ones.
- **Delaware corporate law only.** Contracts, tax and securities law are outside.
- **A day is the smallest unit.** Two steps on the same day are accepted in either order. Where the hour decides, as in §203, the answer is open.
- **Weekends and holidays are not looked at.** If the last day for a step falls on one, a court may give more time.
- **It has no check for some common disputes.** On questions that courts decided in 2026, one in five has none. Among them: a forum or arbitration clause in a contract, how shares are valued in an appraisal and when the
  money is paid, whether a claim comes too late, and what a court does with a power that it may use or not.

## By topic

**Votes and meetings**

- You enter totals. The program does not trace votes to their holders, and does not see that votes were bought. Proxies and shares that may not vote have their own checks (`proxy-vote`, `held-vote-count`), which do not
  correct the totals.
- One vote at a time. If a class votes separately, enter it as a second vote. The same goes for a class that elects its own directors.
- The 60-day maximum for notice (§222(b)) is also applied to meetings on mergers and ratifications. §§251(c) and 204(d) name only a minimum of 20 days, so this can be argued.
- How a bylaw that asks for a majority applies to cumulated votes is left to counsel.
- The rules say who was elected, not who sits on the board. A director who loses may stay until a successor is elected (§141(b)).

**Stock and options**

- The option plan and vesting are not covered.
- Too few authorized shares for a grant of options is an open question and not a "no": §161 limits issuing shares, not promising them.
- For dividends and buybacks, the answer stays open until the board has checked the figures against real values. Surplus can be more or less than the books say (*Klang*, a [ruling](rulings.md)).

**Directors**

- Whether the reasons given for removing a director amount to "cause" is left to counsel.

**Companies without stock**

- For buying back a membership, the program does not ask whether the company's capital is impaired (§160).

**Books and records**

- For a director's own inspection (`director-inspection`), the program asks for the office and the purpose, and not which records. A court can refuse emails and messages if the formal board papers are enough.

**Defective acts**

- A court can validate an act that the program calls defective (§205).

**Comparing a charter and bylaws**

- The comparison covers eight topics. A clause on something else is not seen.
- Each document is entered with one set of rules at a time. If a charter changes when somebody's stake falls below a limit, enter it once for each side of the limit.

## Readings that can be argued

On these points the statute can be read in more than one way, and we have not settled which one is right:

- whether "a majority of the directors" in §241 counts only directors in office;
- paying dividends out of profits when there is some surplus, but too little (§170);
- the rights of a parent's stockholders when its charter grants appraisal rights (§§253(c) and 262(c));
- a holder who came between an opt-in and an opt-out of §203 (§203(b));
- whether a ratification under §147 also cures a missing declaration that the deal is advisable;
- whether a charter may stop the board from calling special meetings (§211(d));
- when the first annual report of a foreign company is due (§374);
- whether "at least twice for 2 successive weeks" in §324(a) means once or twice a week. The rule takes once;
- whether a notice by email needs the warning line of §232(a) even if the stockholder agreed to email. The rule says yes.

If you know a ruling that settles one of them, [tell us](../CONTRIBUTING.md#add-a-court-ruling).
