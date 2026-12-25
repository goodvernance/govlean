# Rules from court rulings

The statute is not the whole law. Delaware courts also make law when they decide a case: this is called case law, or precedent. A ruling of the Supreme Court of Delaware binds the state's other courts.
The Court of Chancery, the trial court for company disputes, is usually followed too, but the Supreme Court can overrule it.

The rules on a section say what that section says. Courts have added some conditions that the text does not contain. Twenty-two of these are encoded. They are ordinary rules with a different
source, and they are kept apart so that each side can grow without touching the other:

- their ids start with `case.`, and only theirs: `lake exe audit` checks it;
- they are in [`Rulings.lean`](../GovLean/US/DE/Rulings.lean) and [`Rulings/Board.lean`](../GovLean/US/DE/Rulings/Board.lean), not in the files on the statute;
- each quotes the ruling, with the page. The rulings are in [`sources/rulings/`](../sources/rulings), with their links in [`rulings.json`](../sources/rulings.json).

| Rule | Ruling | What the court added |
|---|---|---|
| `case.consent-quorum` | *Applied Energetics v. Farley* (2020) | Directors too few for a quorum cannot act by written consent either |
| `case.duties-first` | *CA v. AFSCME* (2008) | A bylaw cannot force the board to act against its duties |
| `case.no-ousting` | *Crown EMAK v. Kurz* (2010) | A bylaw cannot shrink the board below the directors in office |
| `case.holders-fill-seats` | *Crown EMAK v. Kurz* (2010) | Stockholders may fill an empty seat, unless the charter or the bylaws say otherwise |
| `case.board-removes-nobody` | *Bruch v. National Guarantee* (1922) | A bylaw cannot let the board remove a director |
| `case.fair-removal` | *Superwire v. Hampton* (2002) | A director removed for cause is told the reasons first and can answer them |
| `case.special-notice` | *Klaassen v. Allegro* (2014) | Every director is told of a special board meeting |
| `case.figures-checked` | *Klang v. Smith's Food* (1997) | The board may use real values instead of the books, if it checks them in good faith |
| `case.redeem-solvent` | *SV Investment v. ThoughtWorks* (2010) | A company does not redeem stock if that leaves it unable to pay its debts |
| `case.reasonable-restriction` | *Lawson v. Household Finance* (1930) | A limit on selling shares must be reasonable |
| `case.clear-proxy` | *Daniel v. Hawkins* (2023) | An irrevocable proxy binds a buyer of the shares only if it clearly says so |
| `case.way-out` | *Omnicare v. NCS* (2003) | A merger that is locked up in advance needs a way out for the board. Only ever a question |
| `case.appraisal-waiver` | *Manti v. Authentix* (2021) | Experienced investors with lawyers can sign away appraisal rights in return for something |
| `case.costs-won` | *Stifel v. Cochran* (2002) | Who had to sue for their costs, and won, gets the cost of that suit too |
| `case.costs-promised` | *Stifel v. Cochran* (2002) | This holds where the company promised to pay as far as the law allows. It can exclude these costs |
| `case.credible-basis` | *Seinfeld v. Verizon* (2006) | To look into wrongdoing, a stockholder needs some evidence, not only a suspicion |
| `case.ask-board-first` | *UFCW v. Zuckerberg* (2021) | Who sues for the company first asks the board, unless that is pointless |
| `case.continuous-owner` | *Arkansas Teacher v. Countrywide* (2013) | Who sues for the company must stay a stockholder until the end |
| `case.creditor-for-company` | *N. Am. Catholic v. Gheewalla* (2007) | A creditor cannot sue directors for itself over their duties, only for the company |
| `case.creditor-insolvent` | *Quadrant v. Vertin* (2015) | A creditor can do so only if the company was insolvent when the suit began |
| `case.still-creditor` | *Quadrant v. Vertin* (2015) | The creditor must stay one until the end of the suit. Said in passing: only ever a question |
| `case.creditor-asks-board` | *UFCW v. Zuckerberg* (2021) | A creditor may first have to ask the board, as a stockholder does. The ruling is about stockholders: only ever a question |

A ruling that only explains the words of the statute is not a rule of its own: a comment on the rule names it. No rule is added only because an answer came out wrong: the ruling itself must state the condition. Where it does so only in passing, or about somebody else, the rule never gives a firm "no". Where neither the text nor a ruling settles a point, the answer is `open`. Twenty-two is a start: many rulings are not covered yet. Six of the 22 come from trial courts, and *Omnicare* was decided by three judges against two and is often read narrowly: it only ever raises a question. No professional citation service was used, so check that a ruling still stands before you rely on it.
