# What we proved

A check answers one question about one set of facts. A theorem says something about every company at once. These theorems follow from the rules. They add no rule and change no answer.

We chose questions that companies and their investors argue about and that no single section answers, because the answer comes from several conditions together: a quorum, a vote, an order of steps.
Proving them also tests the rules. If something that should follow cannot be proved, a rule is probably wrong or missing.

They hold for the rules as we encoded them, and each assumes what it says below. The proofs are in [`Theorems.lean`](../GovLean/Theorems.lean) and
[`Elections.lean`](../GovLean/US/DE/DGCL/Elections.lean).

## Who can block?

- **A supermajority clause cannot be removed in stages** (`supermajority_clause_is_entrenched`). Such a clause asks for more than the usual majority, for example two thirds. If the holders
  who refuse are enough to block that threshold, no sequence of §242(b) amendments, however long, removes or changes the clause.
  *Why it matters:* a minority investor relies on it. *Assumes* that the number of outstanding votes stays the same: issuing shares can dilute the blocking group. Mergers are outside.
- **Two holders with half the votes each block each other** (`fifty_fifty_blocks_amendment`). Neither can change the charter alone under the usual vote.
  *Why it matters:* two equal founders. For a listed company, one can change the number of authorized shares alone if the other stays away and the
  bylaws set a quorum that half the votes reach (§242(d)(2)).
- **An evenly split board can pass nothing**, neither a motion nor its opposite (`even_split_board_deadlocks`).
  *Why it matters:* a board with an even number of seats can get stuck.
- **Cumulative voting guarantees a minority a seat** (`cumulative_minority_elects_one`). With cumulative voting a holder may put all their votes on one candidate. Holders of more than
  1/(seats + 1) of the votes present can then always elect one director.

## How few can decide?

- **A stockholder resolution needs more than a quarter of all votes** under the default quorum and vote (`ordinary_vote_needs_a_quarter`), or more than a sixth with the lowest quorum that the
  statute allows (`ordinary_vote_needs_a_sixth`). Examples show that 26 and 18 votes of 100 are enough.
  *Why it matters:* "a majority" is often far less than half of all votes. *Assumes* that everyone present may vote. It does not concern electing directors.
  A bylaw that counts only the votes *cast* removes the floor: one vote for, none against and 50 abstaining carries.
- **By default one vote elects an unopposed nominee**, whatever the votes withheld or against (`one_vote_elects_the_unopposed`).
  *Why it matters:* it is why many companies adopt majority voting.
- **For a listed company, a change in authorized shares can pass with well under half of the outstanding votes** (§242(d)(2)), though a quorum is still needed. This one is shown by example and
  not proved for every company: 300 for and 250 against, of 1,000.

## What can never happen?

- **A board with half its seats or more empty can approve nothing** under the usual quorum, not even by unanimous written consent (`no_board_action_below_quorum`). It can still fill the seats (§223(a)).
  *Why it matters:* it happens when directors resign and nobody replaces them.
- **Nobody can grant options to themself under a delegation**, whatever the numbers (`delegate_never_grants_to_self`).
- **Half the votes never remove a director**, unless a class elects that seat by itself (`half_never_removes`). It takes more than half.
- **Stockholders cannot approve a charter amendment before the board does** (`stockholders_first_fails`), whatever the vote.
