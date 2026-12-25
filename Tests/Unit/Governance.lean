import GovLean.US.DE.DGCL.Governance

/-!
# Tests for `Governance.lean`

One lawful act for each rule list, then changes of one fact that must each trip exactly one rule. For every limit, the last
value that passes and the first that fails. All facts here are invented.
-/

namespace GovLean.Tests.Governance
open GovLean.US.DE

/-! ## §144: a contract with a founder's other company -/

def founder : DealDirector := { interested := some true, yes := true }
def outsideDirector : DealDirector := { interested := some false, yes := true }
def against : DealDirector := { outsideDirector with yes := false }
def unsettled : DealDirector := { outsideDirector with interested := none }

/-- Two founders on the board. The company signs a contract with the other company of one of them, who owns 30%. -/
def deal : InsiderDeal where
  directors := [founder, outsideDirector]
  byCommittee := false
  directorsInformed := some true
  goodFaith := some true
  holder := some { votes := 30, outstanding := 100, namesMajority := false, runsCompany := none }
  goingPrivate := some false
  vote := none
  fair := none

/-- The other founder's vote is enough: one director of two is not a majority with an interest. -/
example : check insiderDealRules deal = .valid := by decide
example : check dealBoardPath deal = .valid := by decide
/-- The vote of the interested founder does not count. -/
example : check dealBoardPath { deal with directors := [founder, against] } = .defective ["144a1.majority"] := by decide
example : check dealBoardPath { deal with directors := [{ founder with yes := false }, outsideDirector] } = .valid := by decide
/-- One yes and one no among those without an interest is no majority; two to one is. -/
example : check dealBoardPath { deal with directors := [founder, outsideDirector, against] } =
    .defective ["144a1.majority"] := by decide
example : check dealBoardPath { deal with directors := [founder, outsideDirector, outsideDirector, against] } = .valid := by decide
/-- A director whose interest is not settled: it matters only if it could change the result. -/
example : check dealBoardPath { deal with directors := [founder, outsideDirector, unsettled] } =
    .deferToCounsel ["144a1.committee"] := by decide
example : check dealBoardPath { deal with directors := [outsideDirector, unsettled] } = .valid := by decide
example : check dealBoardPath { deal with directors := [outsideDirector, { unsettled with yes := false }] } =
    .deferToCounsel ["144a1.majority"] := by decide
example : check dealBoardPath { deal with directors := [founder, unsettled, against, outsideDirector] } =
    .deferToCounsel ["144a1.majority"] := by decide

example : check dealBoardPath { deal with directorsInformed := some false } = .defective ["144a1.disclosed"] := by decide
example : check dealBoardPath { deal with directorsInformed := none } = .deferToCounsel ["144a1.disclosed"] := by decide
example : check dealBoardPath { deal with goodFaith := some false } = .defective ["144a1.good-faith"] := by decide
example : check dealBoardPath { deal with goodFaith := none } = .deferToCounsel ["144a1.good-faith"] := by decide

/-- Two of three directors have an interest: the one left cannot approve alone, and cannot form the committee. -/
example : check dealBoardPath { deal with directors := [founder, founder, outsideDirector] } =
    .defective ["144a1.committee"] := by decide
def member : DealDirector := { outsideDirector with onCommittee := true, foundDisinterested := true }
/-- Three of five have an interest, and the other two are the committee. -/
def byTwo : InsiderDeal := { deal with directors := [founder, founder, founder, member, member], byCommittee := true }
example : check dealBoardPath byTwo = .valid := by decide
example : check dealBoardPath { byTwo with byCommittee := false } = .defective ["144a1.committee"] := by decide
example : check dealBoardPath { byTwo with directors := [founder, founder, founder, member, outsideDirector] } =
    .defective ["144a1.committee"] := by decide
example : check dealBoardPath { byTwo with directors := [founder, founder, founder, member, { member with foundDisinterested := false }] } =
    .defective ["144a1.committee"] := by decide
/-- On the committee too a majority is needed: one of two is not enough. Votes of directors outside it do not count. -/
example : check dealBoardPath { byTwo with directors := [founder, founder, founder, member, { member with yes := false }] } =
    .defective ["144a1.majority"] := by decide
example : check dealBoardPath { byTwo with directors := [outsideDirector, outsideDirector, { member with yes := false }, member] } =
    .defective ["144a1.majority"] := by decide
/-- A director with five votes counts five times: two yes against five no, and two directors out of three without an interest. -/
example : check dealBoardPath { deal with directors := [{ against with votes := 5 }, outsideDirector, outsideDirector] } =
    .defective ["144a1.majority"] := by decide
example : check dealBoardPath { deal with directors := [against, outsideDirector, outsideDirector] } = .valid := by decide
example : check dealBoardPath { deal with directors := [{ founder with votes := 5 }, outsideDirector, outsideDirector] } =
    .defective ["144a1.committee"] := by decide
example : check dealBoardPath { deal with directors := [{ founder with votes := 2 }, outsideDirector, outsideDirector] } =
    .valid := by decide
example : check dealBoardPath { deal with directors := [{ unsettled with votes := 5 }, outsideDirector, outsideDirector] } =
    .deferToCounsel ["144a1.committee"] := by decide
/-- The committee needs two people, not two votes. -/
example : check dealBoardPath { byTwo with directors := [founder, founder, founder, founder, { member with votes := 2 }] } =
    .defective ["144a1.committee"] := by decide

/-- A sole director who signs with himself: no vote of the board helps, so it takes the other stockholders or a fair deal. -/
def sole : InsiderDeal := { deal with directors := [founder] }
example : check dealBoardPath sole = .defective ["144a1.majority", "144a1.committee"] := by decide
example : check insiderDealRules sole = .deferToCounsel ["144.protected"] := by decide
example : check insiderDealRules { sole with fair := some true } = .valid := by decide
example : check insiderDealRules { sole with fair := some false } = .defective ["144.protected"] := by decide
/-- An unfair deal is still protected if directors without an interest approved it with open eyes. -/
example : check insiderDealRules { deal with fair := some false } = .valid := by decide
/-- One way certainly fails, another is open. -/
example : check insiderDealRules { deal with fair := some false, goodFaith := none } = .deferToCounsel ["144.protected"] := by decide

/-- The stockholders approve instead. Only votes cast by those without an interest are counted. -/
def voted (v : OutsiderVote) : InsiderDeal := { sole with vote := some v, voteInformed := some true, voteUncoerced := some true }
example : check insiderDealRules (voted (.cast 11 10)) = .valid := by decide
example : check dealVotePath (voted (.cast 11 10)) = .valid := by decide
example : check dealVotePath (voted (.cast 10 10)) = .defective ["144a2.majority"] := by decide
example : check dealVotePath sole = .defective ["144a2.majority"] := by decide
/-- Without a vote, only the missing vote is reported. -/
example : check dealVotePath { sole with voteInformed := some false, voteUncoerced := some false } =
    .defective ["144a2.majority"] := by decide
example : check dealVotePath { voted (.cast 11 10) with voteInformed := none } = .deferToCounsel ["144a2.informed"] := by decide
example : check dealVotePath { voted (.cast 11 10) with voteInformed := some false } = .defective ["144a2.informed"] := by decide
example : check dealVotePath { voted (.cast 11 10) with voteUncoerced := none } = .deferToCounsel ["144a2.uncoerced"] := by decide
example : check dealVotePath { voted (.cast 11 10) with voteUncoerced := some false } = .defective ["144a2.uncoerced"] := by decide
/-- In a tender offer, shares not tendered count as votes against. -/
example : check dealVotePath (voted (.tendered 100 51)) = .valid := by decide
example : check dealVotePath (voted (.tendered 100 50)) = .defective ["144a2.majority"] := by decide
example : check dealVotePath (voted (.tendered 100 101)) = .defective ["144a2.majority"] := by decide

/-! ### With a controlling stockholder -/

def holding (votes : Nat) (runs : Option Bool) : DealHolder := { votes, outstanding := 99, namesMajority := false, runsCompany := runs }
/-- 50 of 99 votes is control, 49 is not by itself; 33 of 99 may be, 32 cannot. -/
example : (holding 50 (some false)).controls = some true := by decide
example : (holding 49 (some false)).controls = some false := by decide
example : (holding 33 (some true)).controls = some true := by decide
example : (holding 33 none).controls = none := by decide
example : (holding 32 (some true)).controls = some false := by decide
example : { holding 0 none with namesMajority := true }.controls = some true := by decide
/-- The class that elects most of the board counts too: 6 of its 10 votes, 5, 4 (above a third), 3. -/
example : { holding 10 none with classVotes := some (6, 10) }.controls = some true := by decide
example : { holding 10 none with classVotes := some (5, 10) }.controls = none := by decide
example : { holding 10 none with classVotes := some (4, 12) }.controls = none := by decide
example : { holding 10 none with classVotes := some (3, 10) }.controls = some false := by decide

/-- A founder with a majority of the votes contracts with the company. The board has two directors without an interest. -/
def withController : InsiderDeal := { deal with
  directors := [founder, member, member], byCommittee := true, committeeMayReject := true, holder := some (holding 50 none) }
example : check insiderDealRules withController = .valid := by decide
example : check dealBoardPath withController = .valid := by decide
/-- The full board is not enough here, although most directors have no interest. -/
example : check dealBoardPath { withController with byCommittee := false } = .defective ["144b1.committee"] := by decide
example : check dealBoardPath { withController with byCommittee := false, holder := some (holding 49 (some false)) } = .valid := by decide
example : check dealBoardPath { withController with byCommittee := false, holder := some (holding 49 none) } =
    .deferToCounsel ["144b1.committee"] := by decide
example : check dealBoardPath { withController with byCommittee := false, holder := none } = .valid := by decide
example : check dealBoardPath { withController with directors := [founder, member, outsideDirector] } =
    .defective ["144b1.committee"] := by decide
example : check dealBoardPath { withController with committeeMayReject := false } = .defective ["144b1.mandate"] := by decide
example : check dealBoardPath { withController with committeeMayReject := false, holder := some (holding 32 none) } = .valid := by decide
/-- With a controlling stockholder the rule for ordinary deals stays silent. -/
example : check dealBoardPath { withController with directors := [founder, founder, founder, member, outsideDirector] } =
    .defective ["144b1.committee"] := by decide

/-- The vote of the other stockholders must be a condition of the deal from the start. -/
def controllerVote : InsiderDeal := { voted (.cast 11 10) with holder := some (holding 50 none), conditionedOnVote := true }
example : check insiderDealRules controllerVote = .valid := by decide
example : check dealVotePath { controllerVote with conditionedOnVote := false } = .defective ["144b2.condition"] := by decide
example : check dealVotePath { controllerVote with conditionedOnVote := false, holder := some (holding 33 none) } =
    .deferToCounsel ["144b2.condition"] := by decide

/-- To take the company private, the committee and the vote are both needed. -/
def privately : InsiderDeal := { withController with goingPrivate := some true, fair := some false }
def privatelyVoted : InsiderDeal := { privately with
  vote := some (.cast 11 10), voteInformed := some true, voteUncoerced := some true, conditionedOnVote := true }
example : check insiderDealRules privately = .defective ["144.protected"] := by decide
example : check insiderDealRules { privatelyVoted with committeeMayReject := false } = .defective ["144.protected"] := by decide
example : check insiderDealRules privatelyVoted = .valid := by decide
example : check insiderDealRules { privately with fair := some true } = .valid := by decide
example : check insiderDealRules { privately with goingPrivate := some false } = .valid := by decide
example : check insiderDealRules { privately with goingPrivate := none } = .deferToCounsel ["144.protected"] := by decide
example : check dealOneWay privately = .defective ["144c1.both"] := by decide
example : check dealOneWay { privately with goingPrivate := none } = .deferToCounsel ["144c1.both"] := by decide
example : check dealOneWay { privately with holder := some (holding 33 none) } = .deferToCounsel ["144c1.both"] := by decide
example : check dealOneWay { privately with holder := some (holding 32 none) } = .valid := by decide
example : check dealFairness deal = .deferToCounsel ["144a3.fair"] := by decide
example : check dealFairness { deal with fair := some false } = .defective ["144a3.fair"] := by decide
example : check dealFairness { deal with fair := some true } = .valid := by decide

/-! ## §145: legal costs -/

/-- An investor sued a director. The case was settled, and two of three directors who are not parties approved. -/
def indemnity : Indemnity where
  becauseOfRole := some true
  companyClaim := false
  expensesPaid := 80000
  expensesIncurred := 80000
  damagesPaid := 50000
  damagesIncurred := 50000
  reasonable := some true
  goodFaith := some true
  criminal := false
  foundLiable := false
  inOffice := true
  decider := some (.directors ⟨3, 2, 1⟩)
  widerPromise := false

def decidedBy (c : ConductDecider) : Indemnity := { indemnity with decider := some c }

example : check indemnityRules indemnity = .valid := by decide
example : check indemnityRules { indemnity with becauseOfRole := some false } = .defective ["145a.role"] := by decide
example : check indemnityRules { indemnity with becauseOfRole := none } = .deferToCounsel ["145a.role"] := by decide
example : check indemnityRules { indemnity with expensesPaid := 80001 } = .defective ["145a.actual"] := by decide
example : check indemnityRules { indemnity with damagesPaid := 50001 } = .defective ["145a.actual"] := by decide
example : check indemnityRules { indemnity with reasonable := some false } = .defective ["145a.reasonable"] := by decide
example : check indemnityRules { indemnity with reasonable := none } = .deferToCounsel ["145a.reasonable"] := by decide
example : check indemnityRules { indemnity with goodFaith := some false } = .defective ["145a.good-faith"] := by decide
example : check indemnityRules { indemnity with goodFaith := none } = .deferToCounsel ["145a.good-faith"] := by decide
example : check indemnityRules { indemnity with criminal := true } = .deferToCounsel ["145a.criminal"] := by decide
example : check indemnityRules { indemnity with criminal := true, noCauseToThinkUnlawful := some true } = .valid := by decide
example : check indemnityRules { indemnity with criminal := true, noCauseToThinkUnlawful := some false } =
    .defective ["145a.criminal"] := by decide

/-- The company itself is the plaintiff, or a stockholder in its name: legal fees only. -/
def companySuit : Indemnity := { indemnity with companyClaim := true, damagesPaid := 0 }
example : check indemnityRules companySuit = .valid := by decide
example : check indemnityRules { companySuit with damagesPaid := 1 } = .defective ["145b.expenses-only"] := by decide
def lost : Indemnity := { companySuit with foundLiable := true, liableInPart := some false }
example : check indemnityRules lost = .defective ["145b.found-liable"] := by decide
example : check indemnityRules { lost with courtAllowed := 80000 } = .valid := by decide
example : check indemnityRules { lost with courtAllowed := 79999 } = .defective ["145b.found-liable"] := by decide
/-- Liable on some claims only, or perhaps so: the limit covers those claims alone. For the claims that were won there is none. -/
example : check indemnityRules { lost with liableInPart := some true } = .deferToCounsel ["145b.found-liable"] := by decide
example : check indemnityRules { lost with liableInPart := none } = .deferToCounsel ["145b.found-liable"] := by decide
example : check indemnityRules { lost with liableInPart := some true, won := some true } = .valid := by decide
/-- Liable on all claims, and yet the person won: the two do not fit together. -/
example : check indemnityRules { lost with won := some true } = .deferToCounsel ["145b.found-liable"] := by decide
/-- A court ordered the payment, and nobody says how much it allowed. -/
example : check indemnityRules { lost with ordered := true } = .deferToCounsel ["145b.found-liable"] := by decide
example : check indemnityRules { lost with ordered := true, courtAllowed := 79999 } = .defective ["145b.found-liable"] := by decide
/-- Found liable to somebody else: the good faith standard decides. -/
example : check indemnityRules { indemnity with foundLiable := true } = .valid := by decide

example : check indemnityRules { indemnity with decider := none } = .defective ["145d.decided"] := by decide
example : check indemnityRules { indemnity with decider := none, ordered := true } = .valid := by decide
/-- A CEO cannot decide for a sitting director, but may for a former one. -/
example : check indemnityRules (decidedBy .someoneElse) = .defective ["145d.decider"] := by decide
example : check indemnityRules { decidedBy .someoneElse with inOffice := false } = .valid := by decide
example : check indemnityRules { decidedBy .someoneElse with ordered := true } = .valid := by decide

/-- An employee won. The company may repay the legal fees without any decision on the conduct (§145(c)(2)). -/
def employeeWon : Indemnity := { indemnity with
  damagesPaid := 0, damagesIncurred := 0, inOffice := false, decider := none, goodFaith := none, won := some true }
example : check indemnityRules employeeWon = .valid := by decide
example : check indemnityRules { employeeWon with
    goodFaith := some false, criminal := true, noCauseToThinkUnlawful := some false,
    inOffice := true, decider := some .someoneElse } = .valid := by decide
example : check indemnityRules { employeeWon with won := some false, goodFaith := some true } = .defective ["145d.decided"] := by decide
example : check indemnityRules { employeeWon with won := some false, goodFaith := some false, decider := some .someoneElse } =
    .defective ["145a.good-faith"] := by decide
example : check indemnityRules { employeeWon with
    won := some false, goodFaith := some true, criminal := true,
    noCauseToThinkUnlawful := some false, inOffice := true, decider := some .someoneElse } =
    .defective ["145a.criminal", "145d.decider"] := by decide
/-- Nobody says who won: a missing decision may be fine. If somebody decided, it does not matter. -/
example : check indemnityRules { employeeWon with won := none, goodFaith := some true } = .deferToCounsel ["145d.decided"] := by decide
example : check indemnityRules { companySuit with won := none } = .valid := by decide
/-- With a settlement to pay as well, somebody must decide. -/
example : check indemnityRules { employeeWon with damagesPaid := 1, damagesIncurred := 1, goodFaith := some true } =
    .defective ["145d.decided"] := by decide
/-- Three directors are not parties. Two yes is a majority; one yes and one no is not; one yes alone is unclear. -/
example : check indemnityRules (decidedBy (.directors ⟨3, 2, 0⟩)) = .valid := by decide
example : check indemnityRules (decidedBy (.directors ⟨3, 1, 1⟩)) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.directors ⟨3, 1, 0⟩)) = .deferToCounsel ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.directors ⟨3, 3, 1⟩)) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.directors ⟨0, 0, 0⟩)) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.committee ⟨3, 2, 1⟩ true)) = .valid := by decide
example : check indemnityRules (decidedBy (.committee ⟨3, 2, 1⟩ false)) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.committee ⟨3, 1, 1⟩ true)) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.committee ⟨3, 1, 0⟩ true)) = .deferToCounsel ["145d.decider"] := by decide
/-- Counsel decides if every director is a party, or if the others asked for it. -/
example : check indemnityRules (decidedBy (.counsel ⟨0, 0, 0⟩ true (some true))) = .valid := by decide
example : check indemnityRules (decidedBy (.counsel ⟨3, 2, 0⟩ true (some true))) = .valid := by decide
example : check indemnityRules (decidedBy (.counsel ⟨3, 0, 0⟩ true (some true))) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.counsel ⟨3, 1, 0⟩ true (some true))) = .deferToCounsel ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.counsel ⟨0, 0, 0⟩ false (some true))) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.counsel ⟨0, 0, 0⟩ true (some false))) = .defective ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.counsel ⟨0, 0, 0⟩ true none)) = .deferToCounsel ["145d.decider"] := by decide
example : check indemnityRules (decidedBy (.stockholders { poll := ⟨100, 31, 30, 0⟩ })) = .valid := by decide
example : check indemnityRules (decidedBy (.stockholders { poll := ⟨100, 30, 30, 0⟩ })) = .defective ["145d.decider"] := by decide

/-- With a wider promise in a contract, a limit of §145 becomes a question. Without one it is a breach (above). -/
example : check indemnityRules { indemnity with
    widerPromise := true, becauseOfRole := some false, reasonable := some false, goodFaith := some false, criminal := true,
    noCauseToThinkUnlawful := some false, companyClaim := true, foundLiable := true, decider := some .someoneElse } =
    .deferToCounsel ["145a.role", "145a.reasonable", "145a.good-faith", "145a.criminal", "145b.expenses-only",
      "145b.found-liable", "145d.decider"] := by decide
example : check indemnityRules { indemnity with widerPromise := true, decider := none } = .deferToCounsel ["145d.decided"] := by decide

/-- A director won. The company must pay what the defense cost. -/
def won : DefenseWon where
  role := .director
  actedOn := .ymd 2026 3 2
  becauseOfRole := some true
  defending := some true
  won := some true
  expenses := 80000
  paid := 80000
def wonAs (r : CoveredRole) (d : Day) (served : Option Bool) : DefenseWon :=
  { won with role := r, actedOn := d, deemedServed := served, paid := 0 }
example : check defenseWonDuties won = .valid := by decide
example : check defenseWonDuties { won with paid := 79999 } = .defective ["145c1.must-pay"] := by decide
example : check defenseWonDuties { won with paid := 0, won := none } = .deferToCounsel ["145c1.must-pay"] := by decide
example : check defenseWonDuties { won with paid := 0, won := some false } = .valid := by decide
/-- A private lawsuit, and one that the director brought. -/
example : check defenseWonDuties { won with paid := 0, becauseOfRole := some false } = .valid := by decide
example : check defenseWonDuties { won with paid := 0, becauseOfRole := none } = .deferToCounsel ["145c1.must-pay"] := by decide
example : check defenseWonDuties { won with paid := 0, defending := some false } = .valid := by decide
example : check defenseWonDuties { won with paid := 0, defending := none } = .deferToCounsel ["145c1.must-pay"] := by decide
example : check defenseWonDuties { won with becauseOfRole := none, defending := none } = .valid := by decide
example : check defenseWonDuties (wonAs .other (.ymd 2026 3 2) (some true)) = .valid := by decide
/-- An officer: for conduct after 2020 only the senior ones have this right. -/
example : check defenseWonDuties (wonAs .officer (.ymd 2020 12 31) (some false)) = .defective ["145c1.must-pay"] := by decide
example : check defenseWonDuties (wonAs .officer (.ymd 2021 1 1) (some false)) = .valid := by decide
example : check defenseWonDuties (wonAs .officer (.ymd 2021 1 1) (some true)) = .defective ["145c1.must-pay"] := by decide
example : check defenseWonDuties (wonAs .officer (.ymd 2021 1 1) none) = .deferToCounsel ["145c1.must-pay"] := by decide

/-- Where a director sues for the costs. -/
example : check costsSuitCourtRules ⟨.chancery⟩ = .valid := by decide
example : check costsSuitCourtRules ⟨.otherDelawareCourt⟩ = .defective ["145k.court"] := by decide
example : check costsSuitCourtRules ⟨.elsewhere⟩ = .deferToCounsel ["145k.court"] := by decide

/-- The company pays the lawyers of a sitting director as the case goes on. -/
def advance : Advancement where
  inOffice := true
  promise := .on (.ymd 2026 3 2)
  paidOn := .ymd 2026 3 2
  ended := .never
  onlyExpenses := true
  defending := some true
  widerPromise := false

example : check advancementRules advance = .valid := by decide
example : check advancementRules { advance with promise := .on (.ymd 2026 3 3) } = .defective ["145e.promise"] := by decide
example : check advancementRules { advance with promise := .never } = .defective ["145e.promise"] := by decide
example : check advancementRules { advance with promise := .never, inOffice := false } = .valid := by decide
/-- A contract does not replace the promise to repay. -/
example : check advancementRules { advance with promise := .never, widerPromise := true } = .defective ["145e.promise"] := by decide
example : check advancementRules { advance with ended := .on (.ymd 2026 3 3) } = .valid := by decide
example : check advancementRules { advance with ended := .on (.ymd 2026 3 2) } = .deferToCounsel ["145e.before-end"] := by decide
example : check advancementRules { advance with ended := .on (.ymd 2026 3 1) } = .defective ["145e.before-end"] := by decide
example : check advancementRules { advance with onlyExpenses := false } = .defective ["145e.expenses"] := by decide
example : check advancementRules { advance with onlyExpenses := false, widerPromise := true } =
    .deferToCounsel ["145e.expenses"] := by decide
example : check advancementRules { advance with defending := some false } = .defective ["145e.defending"] := by decide
example : check advancementRules { advance with defending := none } = .deferToCounsel ["145e.defending"] := by decide
example : check advancementRules { advance with defending := some false, widerPromise := true } =
    .deferToCounsel ["145e.defending"] := by decide

/-- The board repealed an indemnity bylaw the day after the conduct, and refuses to pay. -/
def cutBack : ClauseCutBack where
  clause := .indemnity
  actedOn := .ymd 2026 3 2
  changedOn := .ymd 2026 3 3
  applied := true
  clauseAllowed := false

example : check clauseCutBackRules cutBack = .defective ["145f.kept"] := by decide
example : check clauseCutBackRules { cutBack with changedOn := .ymd 2026 3 2 } = .deferToCounsel ["145f.kept"] := by decide
example : check clauseCutBackRules { cutBack with changedOn := .ymd 2026 3 1 } = .valid := by decide
example : check clauseCutBackRules { cutBack with applied := false } = .valid := by decide
example : check clauseCutBackRules { cutBack with clauseAllowed := true } = .valid := by decide
example : check clauseCutBackRules { cutBack with clause := .exculpation } = .defective ["102b7.kept"] := by decide
example : check clauseCutBackRules { cutBack with clause := .exculpation, changedOn := .ymd 2026 3 2 } =
    .deferToCounsel ["102b7.kept"] := by decide

def policy : CaptivePolicy :=
  { excludesIllegalProfit := true, excludesDeliberateWrongs := true, independentDecision := true, noticeRequired := true }
example : check captivePolicyRules policy = .valid := by decide
example : check captivePolicyRules { policy with excludesIllegalProfit := false } = .defective ["145g1.exclusions"] := by decide
example : check captivePolicyRules { policy with excludesDeliberateWrongs := false } = .defective ["145g1.exclusions"] := by decide
example : check captivePolicyRules { policy with independentDecision := false } = .defective ["145g2.decider"] := by decide
example : check captivePolicyRules { policy with noticeRequired := false } = .defective ["145g3.notice"] := by decide

/-! ## §102: the certificate of a new company -/

/-- "Acme Robotics, Inc.": ten million shares of common stock at $0.0001, and nothing optional. -/
def charter : CharterFiling where
  nameWords := ["acme", "robotics", "inc"]
  otherCompanyWord := none
  nameFree := some true
  officeAddress := true
  agentNamed := true
  purpose := true
  purposeLawful := some true
  totalShares := some 10000000
  classes := [{ shares := 10000000, parStated := true }]
  incorporators := true
  incorporatorsLeave := false
  directorsNamed := false
  exculpation := none
  shiftsFees := false
  otherClausesLawful := some true

example : check charterFilingRules charter = .valid := by decide
example : check charterFilingRules { charter with nameWords := ["acme"], otherCompanyWord := some false } =
    .defective ["102a1.company-word"] := by decide
example : check charterFilingRules { charter with nameWords := ["acme"] } = .deferToCounsel ["102a1.company-word"] := by decide
example : check charterFilingRules { charter with nameWords := ["acme", "gmbh"], otherCompanyWord := some true } = .valid := by decide
example : check charterFilingRules { charter with nameWords := ["acme"], otherCompanyWord := some false, nameWaiver := true } =
    .valid := by decide
/-- Every word that the statute lists, and four abbreviations. -/
example : ∀ w ∈ ["association", "company", "corporation", "club", "foundation", "fund", "incorporated", "institute", "society",
    "union", "syndicate", "limited", "co", "corp", "inc", "ltd"],
    check charterFilingRules { charter with nameWords := ["acme", w], otherCompanyWord := some false } = .valid := by decide
example : check charterFilingRules { charter with nameWords := ["acme", "llc"], otherCompanyWord := some false } =
    .defective ["102a1.company-word"] := by decide
/-- "PBC" is enough for a public benefit corporation (§362(c)), and for no other. -/
def pbcName (benefit : Option Bool) : CharterFiling :=
  { charter with nameWords := ["acme", "pbc"], otherCompanyWord := some false, benefitCorporation := benefit }
example : check charterFilingRules (pbcName (some true)) = .valid := by decide
example : check charterFilingRules (pbcName (some false)) = .defective ["102a1.company-word"] := by decide
example : check charterFilingRules (pbcName none) = .deferToCounsel ["102a1.company-word"] := by decide
example : check charterFilingRules { pbcName (some true) with nameWords := ["acme"] } = .defective ["102a1.company-word"] := by decide
example : check charterFilingRules { charter with nameFree := none } = .deferToCounsel ["102a1.free"] := by decide
example : check charterFilingRules { charter with nameFree := some false } = .defective ["102a1.free"] := by decide
example : check charterFilingRules { charter with nameWords := ["trust", "corp"] } = .deferToCounsel ["102a1.trust"] := by decide
example : check charterFilingRules { charter with nameWords := ["trust", "corp"], trustAllowed := some false } =
    .defective ["102a1.trust"] := by decide
example : check charterFilingRules { charter with nameWords := ["trust", "corp"], trustAllowed := some true } = .valid := by decide
example : check charterFilingRules { charter with nameWords := ["memory", "bank", "inc"], bankAllowed := some true } = .valid := by decide
example : check charterFilingRules { charter with nameWords := ["memory", "bank", "inc"], bankAllowed := some false } =
    .defective ["102a1.bank"] := by decide
example : check charterFilingRules { charter with nameWords := ["open", "banking", "inc"] } = .deferToCounsel ["102a1.bank"] := by decide
example : check charterFilingRules { charter with nameWords := ["seedbank", "labs", "inc"] } = .deferToCounsel ["102a1.bank"] := by decide
example : check charterFilingRules { charter with nameWords := ["ban", "king", "inc"] } = .valid := by decide

example : check charterFilingRules { charter with officeAddress := false } = .defective ["102a2.registered-office"] := by decide
example : check charterFilingRules { charter with agentNamed := false } = .defective ["102a2.registered-office"] := by decide
example : check charterFilingRules { charter with purpose := false } = .defective ["102a3.purpose"] := by decide
example : check charterFilingRules { charter with incorporators := false } = .defective ["102a5.incorporator"] := by decide
example : check charterFilingRules { charter with incorporatorsLeave := true } = .defective ["102a6.first-directors"] := by decide
example : check charterFilingRules { charter with incorporatorsLeave := true, directorsNamed := true } = .valid := by decide

/-- Common and preferred stock: the total must add up. -/
def twoClasses (total : Option Nat) (preferred : CharterClass) : CharterFiling :=
  { charter with totalShares := total, classes := [{ shares := 10, parStated := true }, preferred] }
example : check charterFilingRules (twoClasses (some 15) { shares := 5, parStated := true }) = .valid := by decide
example : check charterFilingRules (twoClasses (some 14) { shares := 5, parStated := true }) = .defective ["102a4.shares"] := by decide
example : check charterFilingRules (twoClasses (some 16) { shares := 5, parStated := true }) = .defective ["102a4.shares"] := by decide
example : check charterFilingRules (twoClasses none { shares := 5, parStated := true }) = .defective ["102a4.shares"] := by decide
example : check charterFilingRules { charter with totalShares := some 0, classes := [] } = .defective ["102a4.shares"] := by decide
example : check charterFilingRules (twoClasses (some 15) { shares := 5, parStated := false }) = .defective ["102a4.par"] := by decide
example : check charterFilingRules (twoClasses (some 15) { shares := 5, parStated := true, terms := .leftToBoard }) = .valid := by decide
example : check charterFilingRules (twoClasses (some 15) { shares := 5, parStated := true, terms := .silent }) =
    .deferToCounsel ["102a4.class-terms"] := by decide
example : check charterFilingRules { charter with classes := [{ shares := 10000000, parStated := true, terms := .silent }] } =
    .valid := by decide

example : check charterFilingRules { charter with compromiseVerbatim := some true } = .valid := by decide
example : check charterFilingRules { charter with compromiseVerbatim := some false } = .defective ["102b2.verbatim"] := by decide
example : check charterFilingRules { charter with shiftsFees := true } = .defective ["102f.fees"] := by decide
/-- Selling something unlawful, or nobody asked. -/
example : check charterFilingRules { charter with purposeLawful := some false } = .defective ["101b.lawful"] := by decide
example : check charterFilingRules { charter with purposeLawful := none } = .deferToCounsel ["101b.lawful"] := by decide
/-- A clause by which no stockholder may ever see the books. -/
example : check charterFilingRules { charter with otherClausesLawful := some false } = .defective ["102b1.other-clauses"] := by decide
example : check charterFilingRules { charter with otherClausesLawful := none } = .deferToCounsel ["102b1.other-clauses"] := by decide

/-- A club with members and no stock. The rules on shares do not apply to it, nor does the one on costs (§114(b)(2)). -/
def clubCharter (saysNoStock : Bool) : CharterFiling :=
  { charter with nameWords := ["chess", "club"], saysNoStock := some saysNoStock, totalShares := none, classes := [] }
example : check charterFilingRules (clubCharter true) = .valid := by decide
example : check charterFilingRules (clubCharter false) = .defective ["102a4.no-stock"] := by decide
example : check charterFilingRules { clubCharter true with shiftsFees := true } = .valid := by decide
example : check charterFilingRules { clubCharter true with classes := [{ shares := 10, parStated := false }, { shares := 5, parStated := true, terms := .silent }] } =
    .deferToCounsel ["102a4.no-stock"] := by decide
example : check charterFilingRules { clubCharter true with totalShares := some 1000 } = .deferToCounsel ["102a4.no-stock"] := by decide
example : check charterFilingRules { charter with totalShares := none, classes := [] } = .defective ["102a4.shares"] := by decide

/-- Total assets of exactly ten million dollars, and one dollar less. -/
def bigName (assets : Option Nat) : NameWaiver := { ground := .bigCompany assets, looksLikePerson := some false }
example : check nameWaiverRules (bigName (some 10000000)) = .valid := by decide
example : check nameWaiverRules (bigName (some 9999999)) = .defective ["102a1.waiver"] := by decide
example : check nameWaiverRules (bigName none) = .deferToCounsel ["102a1.waiver"] := by decide
example : check nameWaiverRules { bigName none with ground := .professionals } = .valid := by decide
example : check nameWaiverRules { bigName none with ground := .noneOfThese } = .defective ["102a1.waiver"] := by decide
example : check nameWaiverRules { bigName (some 10000000) with looksLikePerson := some true } = .defective ["102a1.person-name"] := by decide
example : check nameWaiverRules { bigName (some 10000000) with looksLikePerson := none } = .deferToCounsel ["102a1.person-name"] := by decide

/-- A clause that lists everything the law keeps, for directors and officers. -/
def exculpation : ExculpationClause where
  directors := true
  officers := true
  asLawAllows := false
  keepsLoyalty := true
  keepsBadFaith := true
  keepsDividends := true
  keepsImproperBenefit := true
  keepsCompanyClaims := true
  onlyTopOfficers := some true
def freeing (x : ExculpationClause) : CharterFiling := { charter with exculpation := some x }
example : check charterFilingRules (freeing exculpation) = .valid := by decide
example : check charterFilingRules (freeing { exculpation with keepsLoyalty := false }) = .defective ["102b7.loyalty"] := by decide
example : check charterFilingRules (freeing { exculpation with keepsBadFaith := false }) = .defective ["102b7.bad-faith"] := by decide
example : check charterFilingRules (freeing { exculpation with keepsDividends := false }) = .defective ["102b7.dividends"] := by decide
example : check charterFilingRules (freeing { exculpation with keepsDividends := false, directors := false }) = .valid := by decide
example : check charterFilingRules (freeing { exculpation with keepsImproperBenefit := false }) =
    .defective ["102b7.improper-benefit"] := by decide
/-- The usual mistake since officers can be covered: the old clause for directors is extended to them as it is. -/
example : check charterFilingRules (freeing { exculpation with keepsCompanyClaims := false }) =
    .defective ["102b7.company-claims"] := by decide
example : check charterFilingRules (freeing { exculpation with keepsCompanyClaims := false, officers := false }) = .valid := by decide
/-- "Officers" in this clause are the top executives. A clause for every vice president is a question. -/
example : check charterFilingRules (freeing { exculpation with onlyTopOfficers := some false }) =
    .deferToCounsel ["102b7.top-officers"] := by decide
example : check charterFilingRules (freeing { exculpation with onlyTopOfficers := none }) =
    .deferToCounsel ["102b7.top-officers"] := by decide
example : check charterFilingRules (freeing { exculpation with onlyTopOfficers := none, officers := false }) = .valid := by decide
/-- "To the fullest extent permitted by law" keeps all of it. -/
example : check charterFilingRules (freeing { directors := true, officers := true, asLawAllows := true }) = .valid := by decide
example : check charterFilingRules (freeing { exculpation with reachesBack := true }) = .defective ["102b7.not-backward"] := by decide

/-- The number of authorized shares may not depend on a funding round. The rights of a class may. -/
def depends (k : CharterClause) (clear : Option Bool) : CharterFiling := { charter with outsideFacts := [⟨k, clear⟩] }
example : check charterFilingRules (depends .other (some true)) = .valid := by decide
example : check charterFilingRules (depends .authorizedStock (some true)) = .defective ["102d.fixed-clauses"] := by decide
example : check charterFilingRules (depends .duration (some true)) = .defective ["102d.fixed-clauses"] := by decide
example : check charterFilingRules (depends .other (some false)) = .defective ["102d.clear"] := by decide
example : check charterFilingRules (depends .other none) = .deferToCounsel ["102d.clear"] := by decide

/-- An investor wants part of the next round. -/
example : check preemptiveClaimRules { inCharter := true, inContract := false } = .valid := by decide
example : check preemptiveClaimRules { inCharter := false, inContract := false } = .defective ["102b3.preemptive"] := by decide
example : check preemptiveClaimRules { inCharter := false, inContract := true } = .deferToCounsel ["102b3.preemptive"] := by decide
example : check preemptiveClaimRules { inCharter := false, inContract := false, since1967 := true } = .valid := by decide

/-- A supplier asks a founder to pay the company's bill. -/
def bill : DebtClaim := { inCharter := false, ownConduct := some false, unpaidOrPaidOut := some false }
example : check debtClaimRules bill = .defective ["102b6.debts"] := by decide
example : check debtClaimRules { bill with ownConduct := none } = .deferToCounsel ["102b6.debts"] := by decide
/-- The founder never paid for the shares. -/
example : check debtClaimRules { bill with unpaidOrPaidOut := some true } = .deferToCounsel ["102b6.debts"] := by decide
example : check debtClaimRules { bill with unpaidOrPaidOut := none } = .deferToCounsel ["102b6.debts"] := by decide
example : check debtClaimRules { inCharter := false, ownConduct := some true } = .valid := by decide
example : check debtClaimRules { inCharter := true, ownConduct := some false } = .valid := by decide

/-- A name reserved on March 2, 2026: day 119 is June 29. -/
def hold (renewals : List Day) (d : Day) : NameHold :=
  { reserved := .ymd 2026 3 2, applicant := some .founder, applicationComplete := some true, renewals, renewedBySameApplicant := some true, neededOn := d }
example : check nameHoldRules (hold [] (.ymd 2026 6 29)) = .valid := by decide
example : check nameHoldRules (hold [] (.ymd 2026 6 30)) = .deferToCounsel ["102e.120-days"] := by decide
example : check nameHoldRules (hold [] (.ymd 2026 7 1)) = .defective ["102e.120-days"] := by decide
/-- The first day, and the day before. -/
example : check nameHoldRules (hold [] (.ymd 2026 3 2)) = .valid := by decide
example : check nameHoldRules (hold [] (.ymd 2026 3 1)) = .defective ["102e.120-days"] := by decide
/-- Renewed once, on the last safe day, on the doubtful day, and too late. -/
example : check nameHoldRules (hold [.ymd 2026 6 29] (.ymd 2026 10 27)) = .valid := by decide
example : check nameHoldRules (hold [.ymd 2026 6 29] (.ymd 2026 10 29)) = .defective ["102e.120-days"] := by decide
example : check nameHoldRules (hold [.ymd 2026 6 30] (.ymd 2026 7 1)) = .deferToCounsel ["102e.renewed-in-time"] := by decide
example : check nameHoldRules (hold [.ymd 2026 7 1] (.ymd 2026 7 2)) = .defective ["102e.renewed-in-time"] := by decide
/-- The second renewal has 240 days. -/
example : check nameHoldRules (hold [.ymd 2026 6 29, .ymd 2026 10 27] (.ymd 2026 10 28)) = .valid := by decide
/-- For whom the name was reserved. -/
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicant := some .changingName } = .valid := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicant := some .foreignCompany } = .valid := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicant := some .founderOfForeignCompany } = .valid := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicant := some .another } = .defective ["102e.applicant"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicant := none } = .deferToCounsel ["102e.applicant"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicationComplete := some false } = .defective ["102e.application"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with applicationComplete := none } = .deferToCounsel ["102e.application"] := by decide
/-- Who renewed it matters only if somebody did. -/
example : check nameHoldRules { hold [.ymd 2026 6 29] (.ymd 2026 7 1) with renewedBySameApplicant := some false } =
    .defective ["102e.same-applicant"] := by decide
example : check nameHoldRules { hold [.ymd 2026 6 29] (.ymd 2026 7 1) with renewedBySameApplicant := none } =
    .deferToCounsel ["102e.same-applicant"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with renewedBySameApplicant := none } = .valid := by decide
/-- Somebody else took it over. -/
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with usedBy := .transferee (some true) } = .valid := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with usedBy := .transferee (some false) } = .defective ["102e.transfer"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with usedBy := .transferee none } = .deferToCounsel ["102e.transfer"] := by decide
/-- Cancelled the day after, the same day, and the day before. -/
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with cancelled := .on (.ymd 2026 3 21) } = .valid := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with cancelled := .on (.ymd 2026 3 20) } = .deferToCounsel ["102e.cancelled"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with cancelled := .on (.ymd 2026 3 19) } = .defective ["102e.cancelled"] := by decide
example : check nameHoldRules { hold [] (.ymd 2026 3 20) with cancelled := .unknown } = .deferToCounsel ["102e.cancelled"] := by decide

/-! ## §§106 to 108: first acts -/

/-- The sole incorporator signs, on the day of filing, a paper that adopts bylaws and elects directors. -/
def firstAct : FirstAct where
  filed := .ymd 2026 3 2
  actedOn := .ymd 2026 3 2
  byIncorporators := true
  directorsNamed := false
  members := 1
  form := .consent 1
  alreadyElected := some false

example : check firstActRules firstAct = .valid := by decide
example : check firstActRules { firstAct with actedOn := .ymd 2026 3 1 } = .defective ["106.filed-first"] := by decide
/-- The certificate names directors, and the incorporator acts: only on bylaws, or on something else too? -/
example : check firstActRules { firstAct with directorsNamed := true, moreThanBylaws := some true } = .defective ["108a.who-acts"] := by decide
example : check firstActRules { firstAct with directorsNamed := true, moreThanBylaws := some false } = .deferToCounsel ["108a.who-acts"] := by decide
example : check firstActRules { firstAct with directorsNamed := true } = .deferToCounsel ["108a.who-acts"] := by decide
/-- Directors acted whom the certificate does not name: on which day were they elected? -/
example : check firstActRules { firstAct with byIncorporators := false } = .deferToCounsel ["108a.who-acts"] := by decide
example : check firstActRules { firstAct with byIncorporators := false, directorsNamed := true } = .valid := by decide
/-- The incorporator elected directors, and these act next: on the same day or later, not before. -/
def elected (d : Day) : FirstAct := { firstAct with
  byIncorporators := false, actedOn := .ymd 2026 3 3, directorsElected := .on d, members := 3, form := .consent 3 }
example : check firstActRules (elected (.ymd 2026 3 2)) = .valid := by decide
example : check firstActRules (elected (.ymd 2026 3 3)) = .valid := by decide
example : check firstActRules (elected (.ymd 2026 3 4)) = .defective ["108a.who-acts"] := by decide
example : check firstActRules { firstAct with directorsElected := .on (.ymd 2026 3 2) } = .valid := by decide
example : check firstActRules { firstAct with directorsElected := .on (.ymd 2026 3 2), actedOn := .ymd 2026 3 3, moreThanBylaws := some true } =
    .defective ["107.until-elected"] := by decide
example : check firstActRules { firstAct with directorsElected := .on (.ymd 2026 3 2), actedOn := .ymd 2026 3 3, moreThanBylaws := some false } =
    .deferToCounsel ["107.until-elected"] := by decide
/-- No day is given: had directors been elected by then? -/
example : check firstActRules { firstAct with alreadyElected := some true, moreThanBylaws := some true } = .defective ["107.until-elected"] := by decide
example : check firstActRules { firstAct with alreadyElected := none } = .deferToCounsel ["107.until-elected"] := by decide
example : check firstActRules { firstAct with alreadyElected := none, directorsElected := .on (.ymd 2026 3 2) } = .valid := by decide
example : check firstActRules { firstAct with members := 2 } = .defective ["108c.all-signed"] := by decide
example : check firstActRules { firstAct with members := 0, form := .consent 0 } = .defective ["108c.all-signed"] := by decide
/-- Officers are for the directors to choose. -/
example : check firstActRules { firstAct with electedOfficers := true } = .deferToCounsel ["108a.officers"] := by decide
example : check firstActRules { elected (.ymd 2026 3 2) with electedOfficers := true } = .valid := by decide
example : check firstActRules { firstAct with consentRestricted := true } = .defective ["108c.all-signed"] := by decide

/-- Three first directors meet. Two called the meeting, and the third was told two days before. -/
def invitee : FirstInvitee := { notified := .on (.ymd 2026 3 2), attended := false, waived := false }
def firstMeeting (callers : Nat) (others : List FirstInvitee) (complete : Bool) : FirstAct where
  filed := .ymd 2026 3 2
  actedOn := .ymd 2026 3 4
  byIncorporators := false
  directorsNamed := true
  members := 3
  form := .meeting callers others complete
example : check firstActRules (firstMeeting 2 [invitee] true) = .valid := by decide
example : check firstActRules (firstMeeting 1 [invitee, invitee] true) = .defective ["108a.call"] := by decide
example : check firstActRules (firstMeeting 4 [invitee] true) = .defective ["108a.call"] := by decide
example : check firstActRules (firstMeeting 1 [{ invitee with attended := true }, { invitee with waived := true }] true) =
    .deferToCounsel ["108a.call"] := by decide
example : check firstActRules (firstMeeting 2 [{ invitee with notified := .on (.ymd 2026 3 3) }] true) =
    .defective ["108b.notice"] := by decide
example : check firstActRules (firstMeeting 2 [{ invitee with notified := .never }] true) = .defective ["108b.notice"] := by decide
/-- The third director is not even mentioned. -/
example : check firstActRules (firstMeeting 2 [] true) = .deferToCounsel ["108b.notice"] := by decide
example : check firstActRules (firstMeeting 2 [invitee, invitee] true) = .deferToCounsel ["108b.notice"] := by decide
example : check firstActRules (firstMeeting 3 [] true) = .valid := by decide
example : check firstActRules (firstMeeting 2 [{ invitee with notified := .never, attended := true }] false) = .valid := by decide
example : check firstActRules (firstMeeting 2 [{ invitee with notified := .never, waived := true }] false) = .valid := by decide
example : check firstActRules (firstMeeting 2 [invitee] false) = .defective ["108b.content"] := by decide
/-- One of three directors calls the others at short notice, and they do not come. If the incorporators elected these directors, §108 does
not speak of their meeting, so that is a question. For directors named in the certificate, or incorporators, it breaks three rules. -/
def hasty : FirstAct := { firstMeeting 1 [{ invitee with notified := .on (.ymd 2026 3 3) }, invitee] false with
  directorsNamed := false, directorsElected := .on (.ymd 2026 3 2) }
example : check firstActRules hasty = .deferToCounsel ["108a.call", "108b.notice", "108b.content"] := by decide
example : check firstActRules { hasty with form := .meeting 2 [{ invitee with attended := true }] false } = .valid := by decide
example : check firstActRules { hasty with form := .meeting 2 [] true } = .deferToCounsel ["108b.notice"] := by decide
example : check firstActRules { hasty with directorsNamed := true } =
    .defective ["108a.call", "108b.notice", "108b.content"] := by decide
example : check firstActRules { hasty with byIncorporators := true, directorsElected := .never } =
    .defective ["108a.call", "108b.notice", "108b.content"] := by decide

/-- The client signs because the paralegal who was the incorporator has left. -/
def standIn : StandIn := { actedForThem := true, saysWhy := true, saysForWhom := true, saysAuthorized := true }
def signedBy (s : StandIn) : FirstAct := { firstAct with standIn := some s }
example : check firstActRules (signedBy standIn) = .valid := by decide
example : check firstActRules (signedBy { standIn with actedForThem := false }) = .defective ["108d.stand-in"] := by decide
example : check firstActRules (signedBy { standIn with saysWhy := false }) = .defective ["108d.stand-in"] := by decide
example : check firstActRules (signedBy { standIn with saysForWhom := false }) = .defective ["108d.stand-in"] := by decide
example : check firstActRules (signedBy { standIn with saysAuthorized := false }) = .defective ["108d.stand-in"] := by decide
/-- Somebody signs for a director. -/
example : check firstActRules { signedBy standIn with byIncorporators := false, directorsNamed := true } =
    .deferToCounsel ["108d.stand-in"] := by decide
example : check firstActRules { signedBy { standIn with saysWhy := false } with byIncorporators := false, directorsNamed := true } =
    .deferToCounsel ["108d.stand-in"] := by decide

def delayed : DelayedConsent := { givenOn := .ymd 2026 3 2, effectiveOn := .ymd 2026 5 1, inPlaceThen := true }
example : check delayedConsentRules delayed = .valid := by decide
example : check delayedConsentRules { delayed with effectiveOn := .ymd 2026 5 2 } = .defective ["108c.sixty-days"] := by decide
example : check delayedConsentRules { delayed with effectiveOn := .ymd 2026 3 1 } = .defective ["108c.sixty-days"] := by decide
example : check delayedConsentRules { delayed with inPlaceThen := false } = .defective ["108c.in-place"] := by decide
example : check delayedConsentRules { delayed with revokedOn := .on (.ymd 2026 5 2) } = .valid := by decide
example : check delayedConsentRules { delayed with revokedOn := .on (.ymd 2026 5 1) } = .deferToCounsel ["108c.not-revoked"] := by decide
example : check delayedConsentRules { delayed with revokedOn := .on (.ymd 2026 4 30) } = .defective ["108c.not-revoked"] := by decide

/-- The same three conditions for a director. -/
example : check delayedDirectorConsentRules delayed = .valid := by decide
example : check delayedDirectorConsentRules { delayed with effectiveOn := .ymd 2026 5 2 } = .defective ["141f.sixty-days"] := by decide
example : check delayedDirectorConsentRules { delayed with inPlaceThen := false } = .defective ["141f.in-place"] := by decide
example : check delayedDirectorConsentRules { delayed with revokedOn := .on (.ymd 2026 4 30) } =
    .defective ["141f.not-revoked"] := by decide

/-- What becomes of the signed paper. -/
example : check boardConsentDuties ⟨some true, some true⟩ = .valid := by decide
example : check boardConsentDuties ⟨some false, some true⟩ = .defective ["141f.filed"] := by decide
example : check boardConsentDuties ⟨some true, some false⟩ = .defective ["141f.filed"] := by decide
example : check boardConsentDuties ⟨some true, none⟩ = .deferToCounsel ["141f.filed"] := by decide
example : check boardConsentDuties ⟨none, some true⟩ = .deferToCounsel ["141f.filed"] := by decide

/-! ## §110: emergencies -/

/-- Five directors, three come, two say yes. -/
def fullBoard : BoardAct := { total := 5, inOffice := 5, form := .meeting 3 2, consentRestricted := false }

def emergency : EmergencyBylaws where
  emergency := some true
  quorumPossible := false
  board := none
  practical := some true
  present := 3
  yes := 2
  usedOn := .ymd 2026 3 2
  ended := .on (.ymd 2026 3 3)
example : check emergencyBylawRules emergency = .valid := by decide
example : check emergencyBylawRules { emergency with emergency := some false } = .defective ["110a.emergency"] := by decide
example : check emergencyBylawRules { emergency with emergency := none } = .deferToCounsel ["110a.emergency"] := by decide
example : check emergencyBylawRules { emergency with present := 4 } = .defective ["110a.vote"] := by decide
example : check emergencyBylawRules { emergency with yes := 4 } = .defective ["110a.vote"] := by decide
example : check emergencyBylawRules { emergency with present := 4, quorumPossible := true, board := some fullBoard } = .valid := by decide
example : check emergencyBylawRules { emergency with usedOn := .ymd 2026 3 3 } = .deferToCounsel ["110e.not-over"] := by decide
example : check emergencyBylawRules { emergency with usedOn := .ymd 2026 3 4 } = .defective ["110e.not-over"] := by decide
example : check emergencyBylawRules { emergency with quorumPossible := true, board := some fullBoard } = .valid := by decide
example : check emergencyBylawRules { emergency with quorumPossible := true, board := some { fullBoard with form := .meeting 3 1 } } =
    .defective ["110a.board-vote"] := by decide
example : check emergencyBylawRules { emergency with quorumPossible := true } = .deferToCounsel ["110a.board-vote"] := by decide
example : check emergencyBylawRules { emergency with practical := some false } = .defective ["110a.practical"] := by decide
example : check emergencyBylawRules { emergency with practical := none } = .deferToCounsel ["110a.practical"] := by decide

def dividendDelay : DividendDelay where
  emergency := some true
  decider := some (.board fullBoard)
  changedOn := .ymd 2026 3 2
  oldRecord := .ymd 2026 3 4
  newRecord := .ymd 2026 5 1
  oldPayment := .ymd 2026 4 1
  newPayment := .ymd 2026 6 30
  notified := .on (.ymd 2026 3 3)
  promptly := some true
  today := .ymd 2026 3 4
example : check dividendDelayRules dividendDelay = .valid := by decide
example : check dividendDelayRules { dividendDelay with emergency := none } = .deferToCounsel ["110i.emergency"] := by decide
example : check dividendDelayRules { dividendDelay with emergency := some false } = .defective ["110i.emergency"] := by decide
example : check dividendDelayRules { dividendDelay with changedOn := .ymd 2026 3 3 } = .valid := by decide
example : check (dividendDelayRules.take 3) { dividendDelay with changedOn := .ymd 2026 3 4 } =
    .deferToCounsel ["110i.record-not-passed"] := by decide
example : check (dividendDelayRules.take 3) { dividendDelay with changedOn := .ymd 2026 3 5 } =
    .defective ["110i.record-not-passed"] := by decide
example : check dividendDelayRules { dividendDelay with newPayment := .ymd 2026 7 1 } = .defective ["110i.sixty-days"] := by decide
example : check dividendDelayRules { dividendDelay with oldPayment := .ymd 2026 6 30 } = .defective ["110i.later"] := by decide
example : check dividendDelayRules { dividendDelay with newRecord := .ymd 2026 3 4, newPayment := .ymd 2026 5 3 } =
    .defective ["110i.later"] := by decide
example : check dividendDelayRules { dividendDelay with notified := .on (.ymd 2026 3 4) } = .defective ["110i.notice"] := by decide
example : check dividendDelayRules { dividendDelay with notified := .never } = .defective ["110i.notice"] := by decide
/-- The day before the old record date, there is still time. -/
example : check dividendDelayRules { dividendDelay with notified := .never, today := .ymd 2026 3 3 } = .deferToCounsel ["110i.notice"] := by decide
/-- Told before the change. So a change on the old record date always comes too late to tell anybody in time. -/
example : check dividendDelayRules { dividendDelay with notified := .on (.ymd 2026 3 1) } = .defective ["110i.notice"] := by decide
example : check dividendDelayRules { dividendDelay with changedOn := .ymd 2026 3 4 } = .defective ["110i.notice"] := by decide
/-- Told on a later day: was it as soon as was practicable? On the day of the change nobody asks. -/
example : check dividendDelayRules { dividendDelay with promptly := none } = .deferToCounsel ["110i.promptly"] := by decide
example : check dividendDelayRules { dividendDelay with promptly := some false } = .defective ["110i.promptly"] := by decide
example : check dividendDelayRules { dividendDelay with promptly := none, notified := .on (.ymd 2026 3 2) } = .valid := by decide
/-- Who changed the dates: the board, too few of it, the directors who came, half of them, the chief executive. -/
example : check dividendDelayRules { dividendDelay with decider := some (.board { fullBoard with form := .meeting 3 1 }) } =
    .defective ["110i.decider"] := by decide
example : check dividendDelayRules { dividendDelay with decider := some (.directorsPresent 2 2) } = .valid := by decide
example : check dividendDelayRules { dividendDelay with decider := some (.directorsPresent 2 1) } = .defective ["110i.decider"] := by decide
example : check dividendDelayRules { dividendDelay with decider := some (.directorsPresent 2 3) } = .defective ["110i.decider"] := by decide
example : check dividendDelayRules { dividendDelay with decider := some .someoneElse } = .defective ["110i.decider"] := by decide
example : check dividendDelayRules { dividendDelay with decider := none } = .deferToCounsel ["110i.decider"] := by decide
/-- A filing with the federal regulator instead of a notice. -/
example : check dividendDelayRules { dividendDelay with noticeBy := .onlySecFiling (some true) } = .valid := by decide
example : check dividendDelayRules { dividendDelay with noticeBy := .onlySecFiling (some false) } = .defective ["110i.sec-filing"] := by decide
example : check dividendDelayRules { dividendDelay with noticeBy := .onlySecFiling none } = .deferToCounsel ["110i.sec-filing"] := by decide

/-! ## §141: who decides, committees, staggered terms, class directors -/

/-- An investor vetoes a budget: under the charter, under a contract, under nothing. -/
def veto : BusinessDecision :=
  { byBoard := false, underBoard := false, charterGives := false, contractGives := false, chapterGives := some false }
example : check businessDecisionRules veto = .defective ["141a.board-decides"] := by decide
example : check businessDecisionRules { veto with contractGives := true } = .deferToCounsel ["141a.board-decides"] := by decide
example : check businessDecisionRules { veto with charterGives := true } = .valid := by decide
example : check businessDecisionRules { veto with byBoard := true } = .valid := by decide
example : check businessDecisionRules { veto with underBoard := true } = .valid := by decide
/-- A custodian named by the court decides. If nobody says whether another section gives the power, that is the question. -/
example : check businessDecisionRules { veto with chapterGives := some true } = .valid := by decide
example : check businessDecisionRules { veto with chapterGives := none } = .deferToCounsel ["141a.board-decides"] := by decide
example : check businessDecisionRules { veto with byBoard := true, chapterGives := none } = .valid := by decide
/-- The charter gave the decision to somebody else than the board, or than the officer who took it. -/
def moved : BusinessDecision := { veto with charterMoves := some true, chapterGives := none }
example : check businessDecisionRules { moved with byBoard := true, chapterGives := some false } =
    .defective ["141a.charter-moves"] := by decide
example : check businessDecisionRules { moved with underBoard := true, chapterGives := some false } =
    .defective ["141a.charter-moves"] := by decide
example : check businessDecisionRules { moved with byBoard := true } = .deferToCounsel ["141a.charter-moves"] := by decide
example : check businessDecisionRules { moved with byBoard := true, charterMoves := some false } = .valid := by decide
example : check businessDecisionRules { moved with chapterGives := some true } = .deferToCounsel ["141a.charter-moves"] := by decide
/-- In an emergency the board may postpone a stockholder meeting whatever the charter says (§110(i)). -/
example : check businessDecisionRules { moved with byBoard := true, chapterGives := some true } =
    .deferToCounsel ["141a.charter-moves"] := by decide
example : check businessDecisionRules moved = .deferToCounsel ["141a.board-decides", "141a.charter-moves"] := by decide
example : check businessDecisionRules { moved with chapterGives := some false } =
    .defective ["141a.board-decides", "141a.charter-moves"] := by decide

def committee (serving present yes : Nat) : CommitteeVote :=
  { onlyDirectors := some true, serving, form := .meeting present yes }
example : check committeeVoteRules (committee 3 2 2) = .valid := by decide
example : check committeeVoteRules (committee 4 2 2) = .defective ["141c4.quorum"] := by decide
example : check committeeVoteRules (committee 3 2 1) = .defective ["141c4.vote"] := by decide
example : check committeeVoteRules (committee 3 2 3) = .defective ["141c.size"] := by decide
example : check committeeVoteRules (committee 3 4 4) = .defective ["141c.size"] := by decide
/-- One member of three may be made a quorum, one of four may not. -/
example : check committeeVoteRules { committee 3 1 1 with quorum := some (.atLeast 1 3) } = .valid := by decide
example : check committeeVoteRules { committee 4 1 1 with quorum := some (.atLeast 1 4) } =
    .defective ["141c4.quorum-floor"] := by decide
/-- With three of four present, or everybody's signature, nothing turns on that clause. -/
example : check committeeVoteRules { committee 4 3 3 with quorum := some (.atLeast 1 4) } = .valid := by decide
example : check committeeVoteRules { onlyDirectors := some true, serving := 4, form := .writtenConsent 4, quorum := some (.atLeast 1 4) } = .valid := by decide
/-- Half is not a majority. -/
example : check committeeVoteRules { committee 4 2 2 with quorum := some (.atLeast 1 4) } = .defective ["141c4.quorum-floor"] := by decide
example : check committeeVoteRules { committee 3 2 2 with quorum := some (.atLeast 1 1) } = .defective ["141c4.quorum"] := by decide
example : check committeeVoteRules { committee 3 3 2 with greaterVote := some (.atLeast 1 1) } = .defective ["141c4.vote"] := by decide
example : check committeeVoteRules { committee 3 2 2 with subcommittee := some true } = .valid := by decide
example : check committeeVoteRules { committee 3 2 2 with subcommittee := some false } = .defective ["141c3.subcommittee"] := by decide
example : check committeeVoteRules { committee 3 2 2 with subcommittee := some true, subcommitteesBarred := true } =
    .defective ["141c3.subcommittee"] := by decide
example : check committeeVoteRules { committee 3 2 2 with subcommitteesBarred := true } = .valid := by decide
def committeePaper (signed : Nat) : CommitteeVote := { onlyDirectors := some true, serving := 3, form := .writtenConsent signed }
example : check committeeVoteRules (committeePaper 3) = .valid := by decide
example : check committeeVoteRules (committeePaper 2) = .defective ["141f.committee-consent"] := by decide
example : check committeeVoteRules { committeePaper 3 with consentRestricted := true } =
    .defective ["141f.committee-consent"] := by decide
example : check committeeVoteRules { committeePaper 0 with serving := 0 } = .defective ["141c.size"] := by decide
/-- An adviser who is no director votes on the committee. -/
example : check committeeVoteRules { committee 3 2 2 with onlyDirectors := some false } = .defective ["141c2.members"] := by decide
example : check committeeVoteRules { committee 3 2 2 with onlyDirectors := none } = .deferToCounsel ["141c2.members"] := by decide
/-- Somebody sits in for a missing member. For a subcommittee the law has no such rule. -/
example : check committeeVoteRules { committee 3 2 2 with substitute := some .alternate, subcommittee := some true } = .deferToCounsel ["141c2.substitute"] := by decide
example : check committeeVoteRules { committee 3 2 2 with substitute := some .alternate } = .valid := by decide
example : check committeeVoteRules { committee 3 2 2 with substitute := some (.pickedByMembers (some true) true true) } = .valid := by decide
example : check committeeVoteRules { committee 3 2 2 with substitute := some (.pickedByMembers (some false) true true) } =
    .defective ["141c2.substitute"] := by decide
example : check committeeVoteRules { committee 3 2 2 with substitute := some (.pickedByMembers none true true) } =
    .deferToCounsel ["141c2.substitute"] := by decide
example : check committeeVoteRules { committee 3 2 2 with substitute := some (.pickedByMembers (some true) false true) } =
    .defective ["141c2.substitute"] := by decide
example : check committeeVoteRules { committee 3 2 2 with substitute := some (.pickedByMembers (some true) true false) } =
    .defective ["141c2.substitute"] := by decide

/-- A company formed the day before the newer rules began. Its board has seven seats. -/
def oldCommittee (step : OlderCommitteeStep) : OlderCommittee := { incorporated := .ymd 1996 6 30, step }
example : check olderCommitteeRules (oldCommittee (.setUp 7 4)) = .valid := by decide
example : check olderCommitteeRules (oldCommittee (.setUp 7 3)) = .defective ["141c1.whole-board"] := by decide
example : check olderCommitteeRules (oldCommittee (.setUp 8 4)) = .defective ["141c1.whole-board"] := by decide
example : check olderCommitteeRules (oldCommittee (.setUp 7 8)) = .defective ["141c1.whole-board"] := by decide
example : check olderCommitteeRules (oldCommittee (.moveToNewRules 7 4)) = .valid := by decide
example : check olderCommitteeRules (oldCommittee (.moveToNewRules 7 3)) = .defective ["141c1.whole-board"] := by decide
example : check olderCommitteeRules { incorporated := .ymd 1996 7 1, step := .setUp 7 3 } = .deferToCounsel ["141c1.older"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide .ordinary (some true))) = .valid := by decide
example : check olderCommitteeRules (oldCommittee (.decide .ordinary (some false))) = .defective ["141c1.scope"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide .ordinary none)) = .deferToCounsel ["141c1.scope"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide .charterAmendment (some true))) = .defective ["141c1.reserved"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide .mergerAgreement (some true))) = .defective ["141c1.reserved"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide .recommendSaleOrDissolution (some true))) = .defective ["141c1.reserved"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide .bylaws (some true))) = .defective ["141c1.reserved"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide (.seriesTerms (some true)) (some true))) = .valid := by decide
example : check olderCommitteeRules (oldCommittee (.decide (.seriesTerms (some false)) (some true))) = .defective ["141c1.series"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide (.seriesTerms none) (some true))) = .deferToCounsel ["141c1.series"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide (.dividendStockOrShortMerger (some true)) (some true))) = .valid := by decide
example : check olderCommitteeRules (oldCommittee (.decide (.dividendStockOrShortMerger (some false)) (some true))) =
    .defective ["141c1.express"] := by decide
example : check olderCommitteeRules (oldCommittee (.decide (.dividendStockOrShortMerger none) (some true))) =
    .deferToCounsel ["141c1.express"] := by decide

/-- Eight trustees, two come, both say yes. Their charter makes two a quorum. -/
def trustees : GoverningBodyAct :=
  { act := { total := 8, inOffice := 8, quorum := some (.atLeast 1 4), form := .meeting 2 2, consentRestricted := false },
    quorumInCharter := some true }
example : check governingBodyRules trustees = .valid := by decide
example : check governingBodyRules { trustees with quorumInCharter := some false } = .defective ["141j.quorum"] := by decide
example : check governingBodyRules { trustees with quorumInCharter := none } = .deferToCounsel ["141j.quorum"] := by decide
example : check governingBodyRules { trustees with act := { trustees.act with quorum := none } } =
    .defective ["141b.quorum"] := by decide
/-- A third of all seats needs no word in the charter. -/
example : check governingBodyRules ⟨{ total := 9, inOffice := 9, quorum := some (.atLeast 1 3), form := .meeting 3 2, consentRestricted := false }, none⟩ = .valid := by decide
/-- Five of eight come: a quorum under any rule. Half of them do not. -/
example : check governingBodyRules { act := { trustees.act with form := .meeting 5 5 }, quorumInCharter := some false } = .valid := by decide
example : check governingBodyRules { act := { trustees.act with form := .meeting 4 4 }, quorumInCharter := some false } = .defective ["141j.quorum"] := by decide
/-- In a company with stock the same vote does not count. -/
example : check boardRules trustees.act = .defective ["141b.quorum-floor"] := by decide

def staggered : StaggeredBoard := { source := .stockholderBylaw, classes := 3, boardAssigned := true, assignmentAllowed := true }
example : check staggeredBoardRules staggered = .valid := by decide
example : check staggeredBoardRules { staggered with source := .charter } = .valid := by decide
example : check staggeredBoardRules { staggered with source := .initialBylaw } = .valid := by decide
example : check staggeredBoardRules { staggered with source := .boardBylaw } = .defective ["141d.source"] := by decide
example : check staggeredBoardRules { staggered with classes := 4 } = .defective ["141d.three-classes"] := by decide
example : check staggeredBoardRules { staggered with classes := 1 } = .valid := by decide
example : check staggeredBoardRules { staggered with classes := 0 } = .defective ["141d.three-classes"] := by decide
example : check staggeredBoardRules { staggered with assignmentAllowed := false } = .deferToCounsel ["141d.assignment"] := by decide

/-- Three classes: the first is up at the first and the fourth annual meeting, the third at the third. -/
example : check staggeredElectionRules { classes := 3, meeting := 1, elected := [1] } = .valid := by decide
example : check staggeredElectionRules { classes := 3, meeting := 3, elected := [3] } = .valid := by decide
example : check staggeredElectionRules { classes := 3, meeting := 4, elected := [1] } = .valid := by decide
example : check staggeredElectionRules { classes := 2, meeting := 3, elected := [1] } = .valid := by decide
example : check staggeredElectionRules { classes := 3, meeting := 1, elected := [1, 2] } = .defective ["141d.not-early"] := by decide
example : check staggeredElectionRules { classes := 3, meeting := 3, elected := [3, 1] } = .defective ["141d.not-early"] := by decide
example : check staggeredElectionRules { classes := 3, meeting := 2, elected := [] } = .defective ["141d.class-due"] := by decide
example : check staggeredElectionRules { classes := 3, meeting := 3, elected := [] } = .defective ["141d.class-due"] := by decide
/-- There is no class 0 and no class 4. -/
example : check staggeredElectionRules { classes := 3, meeting := 3, elected := [3, 0] } = .defective ["141d.not-early"] := by decide
example : check staggeredElectionRules { classes := 3, meeting := 4, elected := [1, 4] } = .defective ["141d.not-early"] := by decide

/-- The Series A investors elect a director who has two votes. -/
def special : SpecialDirector := { electedByClass := true, votes := 2, seatInCharter := true, votesInCharter := true }
example : check specialDirectorRules special = .valid := by decide
example : check specialDirectorRules { special with seatInCharter := false } = .defective ["141d.class-seat"] := by decide
example : check specialDirectorRules { special with seatInCharter := false, electedByClass := false } = .valid := by decide
example : check specialDirectorRules { special with votesInCharter := false } = .defective ["141d.votes"] := by decide
example : check specialDirectorRules { special with votesInCharter := false, votes := 0 } = .defective ["141d.votes"] := by decide
example : check specialDirectorRules { special with votesInCharter := false, votes := 1 } = .valid := by decide
/-- The director stays for three years, the others for one. -/
example : check specialDirectorRules { special with term := .different (some true) } = .valid := by decide
example : check specialDirectorRules { special with term := .different (some false) } = .defective ["141d.class-term"] := by decide
example : check specialDirectorRules { special with term := .different none } = .deferToCounsel ["141d.class-term"] := by decide
example : check specialDirectorRules { special with term := .different (some true), electedByClass := false } =
    .deferToCounsel ["141d.class-term"] := by decide

/-- A director relied on a lawyer, then on the company's own records. -/
def reliance : Reliance := { source := .outsider, goodFaith := some true, withinExpertise := some true, chosenWithCare := some true }
example : check relianceRules reliance = .valid := by decide
example : check relianceRules { reliance with goodFaith := some false } = .defective ["141e.good-faith"] := by decide
example : check relianceRules { reliance with goodFaith := none } = .deferToCounsel ["141e.good-faith"] := by decide
example : check relianceRules { reliance with withinExpertise := some false } = .defective ["141e.expertise"] := by decide
example : check relianceRules { reliance with withinExpertise := none } = .deferToCounsel ["141e.expertise"] := by decide
example : check relianceRules { reliance with chosenWithCare := some false } = .defective ["141e.chosen-with-care"] := by decide
example : check relianceRules { reliance with chosenWithCare := none } = .deferToCounsel ["141e.chosen-with-care"] := by decide
example : check relianceRules { source := .companyRecords, goodFaith := some true } = .valid := by decide
example : check relianceRules { source := .officerOrEmployee, goodFaith := some true } = .valid := by decide
example : check relianceRules { source := .boardCommittee, goodFaith := some true } = .valid := by decide

example : check directorPayRules { setByBoard := true, restricted := false } = .valid := by decide
example : check directorPayRules { setByBoard := true, restricted := true } = .defective ["141h.pay"] := by decide
example : check directorPayRules { setByBoard := false, restricted := true } = .valid := by decide

example : check remoteAttendanceRules { restricted := false, allCanHear := true } = .valid := by decide
example : check remoteAttendanceRules { restricted := true, allCanHear := true } = .defective ["141i.permitted"] := by decide
example : check remoteAttendanceRules { restricted := false, allCanHear := false } = .defective ["141i.all-can-hear"] := by decide

/-! ## §§142, 143: officers and loans -/

/-- One founder is president, treasurer and secretary. -/
def officers : OfficerSetup := { titlesStated := true, recorder := true, samePerson := true, samePersonBarred := false, canSign := some true }
example : check officerDuties officers = .valid := by decide
example : check officerDuties { officers with titlesStated := false } = .defective ["142a.titles"] := by decide
example : check officerDuties { officers with recorder := false } = .defective ["142a.recorder"] := by decide
example : check officerDuties { officers with canSign := some false } = .defective ["142a.signers"] := by decide
example : check officerDuties { officers with canSign := none } = .deferToCounsel ["142a.signers"] := by decide
example : check officerDuties { officers with samePersonBarred := true } = .defective ["142a.same-person"] := by decide
example : check officerDuties { officers with samePersonBarred := true, samePerson := false } = .valid := by decide

def chosen (vacancy : Bool) (clause : Option OfficerClause) (byBoard : Bool) : OfficerChoice := { vacancy, clause, byBoard }
example : check officerChoiceRules (chosen false (some .followed) false) = .valid := by decide
example : check officerChoiceRules (chosen false (some .silent) true) = .valid := by decide
example : check officerChoiceRules (chosen false (some .silent) false) = .defective ["142b.chosen"] := by decide
example : check officerChoiceRules (chosen false (some .notFollowed) false) = .defective ["142b.chosen"] := by decide
example : check officerChoiceRules (chosen false (some .notFollowed) true) = .deferToCounsel ["142b.chosen"] := by decide
example : check officerChoiceRules (chosen true (some .followed) false) = .valid := by decide
example : check officerChoiceRules (chosen true (some .silent) true) = .valid := by decide
example : check officerChoiceRules (chosen true (some .silent) false) = .defective ["142e.vacancy"] := by decide
example : check officerChoiceRules (chosen true (some .notFollowed) true) = .defective ["142e.vacancy"] := by decide
/-- Nobody has read the bylaws and the charter. -/
example : check officerChoiceRules (chosen false none false) = .deferToCounsel ["142b.chosen"] := by decide
example : check officerChoiceRules (chosen false none true) = .deferToCounsel ["142b.chosen"] := by decide
example : check officerChoiceRules (chosen true none true) = .deferToCounsel ["142e.vacancy"] := by decide
example : check officerChoiceRules (chosen true none false) = .deferToCounsel ["142e.vacancy"] := by decide

/-- A loan to the CTO, without security. -/
def loan : InsiderLoan where
  board := { total := 3, inOffice := 3, form := .meeting 3 2, consentRestricted := false }
  officerOrEmployee := true
  guaranty := some false
  benefitFound := some true
  secured := false
example : check insiderLoanRules loan = .valid := by decide
example : check insiderLoanRules { loan with board := { loan.board with form := .meeting 2 1 } } = .defective ["141b.vote"] := by decide
example : check insiderLoanRules { loan with officerOrEmployee := false } = .deferToCounsel ["143.borrower"] := by decide
example : check insiderLoanRules { loan with benefitFound := some false } = .defective ["143.benefit"] := by decide
example : check insiderLoanRules { loan with benefitFound := none } = .deferToCounsel ["143.benefit"] := by decide
example : check insiderLoanRules { loan with secured := true, securityApproved := some false } = .defective ["143.security"] := by decide
example : check insiderLoanRules { loan with secured := true } = .deferToCounsel ["143.security"] := by decide
example : check insiderLoanRules { loan with secured := true, securityApproved := some true } = .valid := by decide
/-- A guaranty may rest on another power of the corporation. -/
example : check insiderLoanRules { loan with benefitFound := some false, guaranty := some true } =
    .deferToCounsel ["143.benefit"] := by decide
example : check insiderLoanRules { loan with benefitFound := some false, guaranty := none } =
    .deferToCounsel ["143.benefit"] := by decide
example : check insiderLoanRules { loan with guaranty := some true } = .valid := by decide
example : check insiderLoanRules { loan with
    secured := true, securityApproved := some false, guaranty := some true } = .deferToCounsel ["143.security"] := by decide
example : check insiderLoanRules { loan with
    secured := true, securityApproved := some false, guaranty := none } = .deferToCounsel ["143.security"] := by decide
/-- A loan to a customer: §143 says nothing about its benefit or its security. -/
example : check insiderLoanRules { loan with officerOrEmployee := false, benefitFound := some false, secured := true } =
    .deferToCounsel ["143.borrower"] := by decide
/-- The board did not vote on it. For a customer, or for a guaranty, the management may have the power. -/
def unvoted : InsiderLoan := { loan with board := { loan.board with form := .meeting 0 0 } }
example : check insiderLoanRules unvoted = .defective ["141b.quorum", "141b.vote"] := by decide
example : check insiderLoanRules { unvoted with officerOrEmployee := false } =
    .deferToCounsel ["141b.quorum", "141b.vote", "143.borrower"] := by decide
example : check insiderLoanRules { unvoted with guaranty := some true } = .deferToCounsel ["141b.quorum", "141b.vote"] := by decide
example : check insiderLoanRules { unvoted with guaranty := none } = .deferToCounsel ["141b.quorum", "141b.vote"] := by decide

/-! ## Sections added to complete the chapter -/

def presumed : DisinterestPresumption := { listed := true, isParty := false, boardFoundIndependent := true, rebutted := false }
example : check disinterestPresumptionRules presumed = .valid := by decide
example : check disinterestPresumptionRules { presumed with listed := false } = .defective ["144d2.listed"] := by decide
example : check disinterestPresumptionRules { presumed with isParty := true } = .defective ["144d2.not-party"] := by decide
example : check disinterestPresumptionRules { presumed with boardFoundIndependent := false } = .defective ["144d2.independent"] := by decide
example : check disinterestPresumptionRules { presumed with rebutted := true } = .defective ["144d2.not-rebutted"] := by decide

/-- Careless, but loyal and in good faith. -/
def careless : ControllerDamages := { asController := true, moneyDamages := true, disloyal := false, badFaith := false, personalBenefit := false, dealProtected := some false }
example : check controllerDamagesRules careless = .valid := by decide
example : check controllerDamagesRules { careless with asController := false } = .defective ["144d5.scope"] := by decide
example : check controllerDamagesRules { careless with moneyDamages := false } = .defective ["144d5.scope"] := by decide
example : check controllerDamagesRules { careless with disloyal := true } = .defective ["144d5a.loyal"] := by decide
example : check controllerDamagesRules { careless with badFaith := true } = .defective ["144d5b.good-faith"] := by decide
example : check controllerDamagesRules { careless with personalBenefit := true } = .defective ["144d5c.benefit"] := by decide
/-- A court may still stop a deal that is protected, on other grounds than a breach of duty. -/
example : check controllerDamagesRules { careless with moneyDamages := false, dealProtected := some true } = .deferToCounsel ["144d5.scope"] := by decide
example : check controllerDamagesRules { careless with asController := false, dealProtected := some true } = .valid := by decide
example : check controllerDamagesRules { careless with asController := false, dealProtected := none } = .deferToCounsel ["144d5.scope"] := by decide
/-- A deal that is protected owes no damages, even after a breach of loyalty. -/
example : check controllerDamagesRules { careless with disloyal := true, dealProtected := some true } = .valid := by decide
example : check controllerDamagesRules { careless with disloyal := true, dealProtected := none } = .deferToCounsel ["144d5a.loyal"] := by decide

/-! ## §145(e), (g), (j): claiming costs, and insurance -/

def costs : AdvanceClaim := { promise := .advance, overForGood := false, promisedToRepay := true, costsCovered := true }
example : check advanceClaimRules costs = .valid := by decide
example : check advanceClaimRules { costs with promise := .indemnityOnly } = .defective ["145e.may-not-must"] := by decide
example : check advanceClaimRules { costs with promise := .nothing } = .defective ["145e.may-not-must"] := by decide
example : check advanceClaimRules { costs with overForGood := true } = .defective ["145e.not-over"] := by decide
example : check advanceClaimRules { costs with promisedToRepay := false } = .defective ["145e.repay"] := by decide
example : check advanceClaimRules { costs with promisedToRepay := none } = .deferToCounsel ["145e.repay"] := by decide
/-- Someone who left office: the clause decides whether a promise to repay is needed. -/
example : check advanceClaimRules { costs with promisedToRepay := false, leftOffice := true, clauseAsksPromise := false } = .valid := by decide
example : check advanceClaimRules { costs with promisedToRepay := false, leftOffice := true, clauseAsksPromise := true } =
    .defective ["145e.repay"] := by decide
example : check advanceClaimRules { costs with promisedToRepay := false, leftOffice := true } = .deferToCounsel ["145e.repay"] := by decide
example : check advanceClaimRules { costs with costsCovered := none } = .deferToCounsel ["145e.costs"] := by decide

example : check directorInsuranceRules ⟨true, true⟩ = .valid := by decide
example : check directorInsuranceRules ⟨false, true⟩ = .deferToCounsel ["145g.insurance"] := by decide
example : check directorInsuranceRules ⟨true, false⟩ = .deferToCounsel ["145g.insurance"] := by decide

def executor : CostsForHeirs := { personOrEstate := true, hadTheRight := true, saysItEnds := false }
example : check costsForHeirsRules executor = .valid := by decide
example : check costsForHeirsRules { executor with personOrEstate := false } = .deferToCounsel ["145j.heirs"] := by decide
example : check costsForHeirsRules { executor with hadTheRight := none } = .deferToCounsel ["145j.right"] := by decide
example : check costsForHeirsRules { executor with hadTheRight := false } = .defective ["145j.right"] := by decide
example : check costsForHeirsRules { executor with saysItEnds := true } = .defective ["145j.not-ended"] := by decide

/-! ## §146: promising a stockholder vote -/

example : check promiseToSubmitRules ⟨some true⟩ = .valid := by decide
example : check promiseToSubmitRules ⟨some false⟩ = .deferToCounsel ["146.promise"] := by decide
example : check promiseToSubmitRules ⟨none⟩ = .deferToCounsel ["146.promise"] := by decide

/-! ## §§101, 103(d), 106: who forms a corporation, and from which day it exists -/

example : check incorporatorRules ⟨[.individual]⟩ = .valid := by decide
example : check incorporatorRules ⟨[.entity, .individual]⟩ = .valid := by decide
example : check incorporatorRules ⟨[]⟩ = .defective ["101a.incorporator"] := by decide
example : check incorporatorRules ⟨[.individual, .another]⟩ = .deferToCounsel ["101a.incorporator"] := by decide

/-- Filed on 14 January. -/
def birth : CorporateBirth := { filed := .on (.ymd 2026 1 14), on := .ymd 2026 1 20 }
example : check corporateBirthRules birth = .valid := by decide
example : check corporateBirthRules { birth with on := .ymd 2026 1 14 } = .valid := by decide
example : check corporateBirthRules { birth with on := .ymd 2026 1 13 } = .defective ["106.exists"] := by decide
example : check corporateBirthRules { birth with filed := .never } = .defective ["106.exists"] := by decide
example : check corporateBirthRules { birth with effectiveLater := some (.ymd 2026 2 2) } = .defective ["103d.later"] := by decide
example : check corporateBirthRules { birth with effectiveLater := some (.ymd 2026 1 20) } = .deferToCounsel ["103d.later"] := by decide
example : check corporateBirthRules { birth with effectiveLater := some (.ymd 2026 1 19) } = .valid := by decide

example : check corporateBirthRules { birth with on := .ymd 2026 6 1, effectiveLater := some (.ymd 2026 4 14) } = .valid := by decide
/-- Day 91 is not allowed; what follows is not said. -/
example : check corporateBirthRules { birth with on := .ymd 2026 6 1, effectiveLater := some (.ymd 2026 4 15) } =
    .deferToCounsel ["103d.birth-ninety-days"] := by decide
example : check corporateBirthRules { birth with effectiveLater := some (.ymd 2026 6 1) } = .deferToCounsel ["103d.birth-ninety-days"] := by decide
/-- A company that came from elsewhere counts as existing since it was first formed there, on 5 May 2020. -/
def reborn (origin : Day → CorporateOrigin) (on : Day) : CorporateBirth := { birth with origin := origin (.ymd 2020 5 5), on }
example : check corporateBirthRules (reborn .fromAbroad (.ymd 2020 5 5)) = .valid := by decide
example : check corporateBirthRules (reborn .fromAbroad (.ymd 2020 5 4)) = .defective ["388d.existence"] := by decide
example : check corporateBirthRules (reborn .converted (.ymd 2020 5 5)) = .valid := by decide
example : check corporateBirthRules (reborn .converted (.ymd 2020 5 4)) = .defective ["265d.existence"] := by decide
example : check corporateBirthRules { reborn .converted (.ymd 2022 1 1) with filed := .never } = .defective ["106.exists"] := by decide
example : check corporateBirthRules { reborn .fromAbroad (.ymd 2022 1 1) with filed := .unknown } = .deferToCounsel ["106.exists"] := by decide
/-- Before the later day named in the certificate, only a new corporation surely does not exist yet. -/
example : check corporateBirthRules { reborn .fromAbroad (.ymd 2026 1 20) with effectiveLater := some (.ymd 2026 2 2) } =
    .deferToCounsel ["103d.later"] := by decide

/-- The charter says that the company ends on 1 June 2030. -/
def limitedLife : CorporateLife := { on := .ymd 2030 5 31, endDate := some (.ymd 2030 6 1), endedOtherwise := some false }
example : check corporateLifeRules limitedLife = .valid := by decide
example : check corporateLifeRules { limitedLife with on := .ymd 2030 6 1 } = .deferToCounsel ["102b5.end"] := by decide
example : check corporateLifeRules { limitedLife with on := .ymd 2030 6 2 } = .defective ["102b5.end"] := by decide
example : check corporateLifeRules { limitedLife with on := .ymd 2130 6 2, endDate := none } = .valid := by decide
example : check corporateLifeRules { limitedLife with endedOtherwise := some true } = .defective ["122.not-ended"] := by decide
example : check corporateLifeRules { limitedLife with endedOtherwise := none } = .deferToCounsel ["122.not-ended"] := by decide

/-! ## §§102(b)(2), 302: a compromise with creditors -/

/-- Eight of fifteen creditors, with exactly three fourths of the debt. -/
def compromise : CreditorCompromise :=
  { clauseInCharter := true, clauseCameFirst := true, courtMeeting := true, creditors := 15, inFavor := 8, owed := 100000, owedToThoseInFavor := 75000, courtApproved := true }
example : check creditorCompromiseRules compromise = .valid := by decide
example : check creditorCompromiseRules { compromise with owedToThoseInFavor := 74999 } = .defective ["102b2.majority"] := by decide
example : check creditorCompromiseRules { compromise with inFavor := 7 } = .defective ["102b2.majority"] := by decide
example : check creditorCompromiseRules { compromise with creditors := 16 } = .defective ["102b2.majority"] := by decide
example : check creditorCompromiseRules { compromise with inFavor := 16 } = .defective ["102b2.majority"] := by decide
example : check creditorCompromiseRules { compromise with owedToThoseInFavor := 100001 } = .defective ["102b2.majority"] := by decide
example : check creditorCompromiseRules { compromise with clauseInCharter := false } = .defective ["102b2.clause"] := by decide
example : check creditorCompromiseRules { compromise with clauseCameFirst := false } = .deferToCounsel ["302a.clause-first"] := by decide
example : check creditorCompromiseRules { compromise with courtMeeting := false } = .defective ["102b2.meeting"] := by decide
example : check creditorCompromiseRules { compromise with courtApproved := none } = .deferToCounsel ["102b2.approved"] := by decide

/-! ## §102(b)(7): protection from damages -/

/-- A careless decision of a director on 1 March, under a clause of 1 January. -/
def carelessDecision : ExculpationDefense :=
  { officer := false, deemedServed := none, clauseCovers := true, clauseSince := some (.ymd 2026 1 1), acted := .ymd 2026 3 1, moneyDamages := true,
    disloyal := some false, badFaith := some false, personalBenefit := some false, forCompany := true }
example : check exculpationDefenseRules carelessDecision = .valid := by decide
example : check exculpationDefenseRules { carelessDecision with clauseSince := none } = .defective ["102b7.clause"] := by decide
example : check exculpationDefenseRules { carelessDecision with clauseCovers := false } = .defective ["102b7.clause"] := by decide
example : check exculpationDefenseRules { carelessDecision with moneyDamages := false } = .defective ["102b7.clause"] := by decide
example : check exculpationDefenseRules { carelessDecision with clauseSince := some (.ymd 2026 3 2) } = .defective ["102b7.not-earlier"] := by decide
example : check exculpationDefenseRules { carelessDecision with clauseSince := some (.ymd 2026 3 1) } = .deferToCounsel ["102b7.not-earlier"] := by decide
/-- Repealed before, on and after the day in question. -/
example : check exculpationDefenseRules { carelessDecision with clauseUntil := some (.ymd 2026 2 1) } = .defective ["102b7.repealed"] := by decide
example : check exculpationDefenseRules { carelessDecision with clauseUntil := some (.ymd 2026 3 1) } = .deferToCounsel ["102b7.repealed"] := by decide
example : check exculpationDefenseRules { carelessDecision with clauseUntil := some (.ymd 2026 3 2) } = .valid := by decide
example : check exculpationDefenseRules { carelessDecision with disloyal := some true } = .defective ["102b7i.loyal"] := by decide
example : check exculpationDefenseRules { carelessDecision with badFaith := none } = .deferToCounsel ["102b7ii.good-faith"] := by decide
example : check exculpationDefenseRules { carelessDecision with badFaith := some true } = .defective ["102b7ii.good-faith"] := by decide
example : check exculpationDefenseRules { carelessDecision with personalBenefit := some true } = .defective ["102b7iv.benefit"] := by decide
example : check exculpationDefenseRules { carelessDecision with unlawfulPayout := true } = .defective ["102b7iii.payout"] := by decide
/-- A senior officer: protected against stockholders, not against the company. -/
def senior : ExculpationDefense := { carelessDecision with officer := true, deemedServed := true, forCompany := false }
example : check exculpationDefenseRules senior = .valid := by decide
example : check exculpationDefenseRules { senior with deemedServed := none } = .deferToCounsel ["102b7.senior-officer"] := by decide
example : check exculpationDefenseRules { senior with deemedServed := false } = .defective ["102b7.senior-officer"] := by decide
example : check exculpationDefenseRules { senior with forCompany := none } = .deferToCounsel ["102b7v.officer"] := by decide
example : check exculpationDefenseRules { carelessDecision with forCompany := none } = .valid := by decide
example : check exculpationDefenseRules { senior with forCompany := true } = .defective ["102b7v.officer"] := by decide
example : check exculpationDefenseRules { senior with unlawfulPayout := true } = .valid := by decide

/-! ## §141(b): how many directors, how long they stay, and how they resign -/

/-- From five seats to seven, by changing the bylaws. -/
def grows : BoardSizeChange := { fixedBy := .bylaws, changedBy := .bylawAmendment, newNumber := 7, staying := 5 }
example : check boardSizeRules grows = .valid := by decide
example : check boardSizeRules { grows with fixedBy := .charter } = .defective ["141b.charter-number"] := by decide
example : check boardSizeRules { grows with fixedBy := .charter, changedBy := .charterAmendment } = .valid := by decide
example : check boardSizeRules { grows with fixedBy := .charter, changedBy := .resolution (some true) } =
    .defective ["141b.charter-number"] := by decide
example : check boardSizeRules { grows with changedBy := .charterAmendment } = .valid := by decide
example : check boardSizeRules { grows with changedBy := .resolution (some true) } = .valid := by decide
example : check boardSizeRules { grows with changedBy := .resolution (some false) } = .defective ["141b.bylaw-number"] := by decide
example : check boardSizeRules { grows with changedBy := .resolution none } = .deferToCounsel ["141b.bylaw-number"] := by decide
example : check boardSizeRules { grows with newNumber := 1, staying := 0 } = .valid := by decide
example : check boardSizeRules { grows with newNumber := 0, staying := 0 } = .defective ["141b.at-least-one"] := by decide

example : check directorHoldoverRules ⟨some false, some false⟩ = .valid := by decide
example : check directorHoldoverRules ⟨some true, some false⟩ = .defective ["141b.successor"] := by decide
example : check directorHoldoverRules ⟨some false, some true⟩ = .defective ["141b.not-gone"] := by decide
example : check directorHoldoverRules ⟨none, some false⟩ = .deferToCounsel ["141b.successor"] := by decide
example : check directorHoldoverRules ⟨some false, none⟩ = .deferToCounsel ["141b.not-gone"] := by decide

/-- An email on 11 May, read on 20 May. -/
def quits : DirectorResignation :=
  { way := .written, delivered := .on (.ymd 2026 5 11), start := .atOnce, on := .ymd 2026 5 20 }
example : check directorResignationRules quits = .valid := by decide
example : check directorResignationRules { quits with delivered := .unknown } = .deferToCounsel ["141b.delivered"] := by decide
/-- Given before the vote, to count only if the director loses it, and final by its own words. -/
example : check directorResignationRules { quits with start := .whenEvent (.on (.ymd 2026 5 15)), takenBack := .on (.ymd 2026 5 13), irrevocableOnLostVote := true } =
    .valid := by decide
example : check directorResignationRules { quits with way := .spokenAtBoardMeeting } = .valid := by decide
example : check directorResignationRules { quits with way := .spokenElsewhere } = .deferToCounsel ["141b.resigned"] := by decide
example : check directorResignationRules { quits with delivered := .never } = .defective ["141b.delivered"] := by decide
example : check directorResignationRules { quits with on := .ymd 2026 5 11 } = .valid := by decide
example : check directorResignationRules { quits with on := .ymd 2026 5 10 } = .defective ["141b.delivered"] := by decide
example : check directorResignationRules { quits with start := .onDay (.ymd 2026 5 20) } = .valid := by decide
example : check directorResignationRules { quits with start := .onDay (.ymd 2026 5 21) } = .defective ["141b.start"] := by decide
example : check directorResignationRules { quits with start := .whenEvent .never } = .defective ["141b.start"] := by decide
example : check directorResignationRules { quits with start := .whenEvent (.on (.ymd 2026 5 20)) } = .valid := by decide
example : check directorResignationRules { quits with start := .whenEvent (.on (.ymd 2026 5 21)) } = .defective ["141b.start"] := by decide
/-- Changing one's mind: too late once the resignation is in force, not settled before. -/
example : check directorResignationRules { quits with takenBack := .on (.ymd 2026 5 12) } = .valid := by decide
example : check directorResignationRules { quits with takenBack := .on (.ymd 2026 5 11) } = .deferToCounsel ["141b.taken-back"] := by decide
example : check directorResignationRules { quits with start := .onDay (.ymd 2026 5 15), takenBack := .on (.ymd 2026 5 14) } =
    .deferToCounsel ["141b.taken-back"] := by decide
example : check directorResignationRules { quits with start := .onDay (.ymd 2026 5 15), takenBack := .on (.ymd 2026 5 15) } =
    .deferToCounsel ["141b.taken-back"] := by decide
example : check directorResignationRules { quits with start := .onDay (.ymd 2026 5 15), takenBack := .on (.ymd 2026 5 16) } =
    .valid := by decide
example : check directorResignationRules { quits with start := .whenEvent (.on (.ymd 2026 5 15)), takenBack := .on (.ymd 2026 5 15) } =
    .deferToCounsel ["141b.taken-back"] := by decide
example : check directorResignationRules { quits with start := .whenEvent (.on (.ymd 2026 5 15)), takenBack := .on (.ymd 2026 5 16) } =
    .valid := by decide

/-- The named day came before the company had the letter: it was not in force when the director took it back. -/
example : check directorResignationRules { quits with start := .onDay (.ymd 2026 5 1), takenBack := .on (.ymd 2026 5 5) } =
    .deferToCounsel ["141b.taken-back"] := by decide
example : check directorResignationRules { quits with start := .whenEvent (.on (.ymd 2026 5 1)), takenBack := .on (.ymd 2026 5 5) } =
    .deferToCounsel ["141b.taken-back"] := by decide

/-! ## §§141(g), 229: a board meeting -/

/-- The bylaws ask for notice, and one director got none. -/
def missed : BoardMeetingCall := { noticeNeeded := some true, noticeGiven := some false, cure := .nothing }
example : check boardMeetingCallRules missed = .defective ["229.director"] := by decide
example : check boardMeetingCallRules { missed with cure := .attendedToObject } = .defective ["229.director"] := by decide
example : check boardMeetingCallRules { missed with cure := .attended } = .valid := by decide
example : check boardMeetingCallRules { missed with cure := .waived } = .valid := by decide
/-- The bylaws ask that a waiver name the business. That does not matter if the notice went out, or if the director came. -/
example : check boardMeetingCallRules { missed with cure := .waived, waiverAsDocumentsAsk := some false } = .defective ["229.director-waiver"] := by decide
example : check boardMeetingCallRules { missed with cure := .waived, waiverAsDocumentsAsk := none } = .deferToCounsel ["229.director-waiver"] := by decide
example : check boardMeetingCallRules { missed with cure := .attended, waiverAsDocumentsAsk := some false } = .valid := by decide
example : check boardMeetingCallRules { missed with cure := .waived, noticeGiven := some true, waiverAsDocumentsAsk := some false } = .valid := by decide
example : check boardMeetingCallRules { missed with noticeGiven := some true } = .valid := by decide
example : check boardMeetingCallRules { missed with noticeNeeded := some false } = .valid := by decide
example : check boardMeetingCallRules { missed with noticeNeeded := none } = .deferToCounsel ["229.director"] := by decide
example : check boardMeetingCallRules { missed with noticeGiven := none } = .deferToCounsel ["229.director"] := by decide
example : check boardMeetingCallRules { missed with cure := .waived, outsideDelaware := true } = .valid := by decide
example : check boardMeetingCallRules { missed with cure := .waived, outsideDelaware := true, placeForbidden := true } =
    .defective ["141g.place"] := by decide
example : check boardMeetingCallRules { missed with cure := .waived, placeForbidden := true } = .valid := by decide

/-! ## §142(b): an officer leaves -/

example : check officerExitRules ⟨.wroteResignation true⟩ = .valid := by decide
example : check officerExitRules ⟨.wroteResignation false⟩ = .defective ["142b.written"] := by decide
example : check officerExitRules ⟨.wroteResignation none⟩ = .deferToCounsel ["142b.written"] := by decide
example : check officerExitRules ⟨.spokeResignation⟩ = .deferToCounsel ["142b.written"] := by decide
example : check officerExitRules ⟨.successor⟩ = .valid := by decide
example : check officerExitRules ⟨.removedFromOffice (some true)⟩ = .valid := by decide
example : check officerExitRules ⟨.removedFromOffice (some false)⟩ = .deferToCounsel ["142b.removed"] := by decide
example : check officerExitRules ⟨.removedFromOffice none⟩ = .deferToCounsel ["142b.removed"] := by decide
example : check officerExitRules ⟨.leftBoardOnly⟩ = .defective ["142b.term"] := by decide
example : check officerExitRules ⟨.termRanOut⟩ = .defective ["142b.term"] := by decide

/-! ## §144(e): who controls the company, and which director has no interest -/

/-- 38% of the votes, and in charge of the business. -/
def big : ControlTest := { votes := 38, outstanding := 100, picksMajority := false, runsBusiness := true, likeMajority := none }
example : check controlTestRules big = .deferToCounsel ["144e2.controls"] := by decide
example : check controlTestRules { big with likeMajority := true } = .valid := by decide
example : check controlTestRules { big with likeMajority := false } = .defective ["144e2.controls"] := by decide
example : check controlTestRules { big with likeMajority := true, runsBusiness := false } = .defective ["144e2.controls"] := by decide
example : check controlTestRules { big with likeMajority := true, runsBusiness := none } = .deferToCounsel ["144e2.controls"] := by decide
example : check controlTestRules { big with likeMajority := true, votes := 34 } = .valid := by decide
example : check controlTestRules { big with likeMajority := true, votes := 33 } = .defective ["144e2.controls"] := by decide
example : check controlTestRules { big with likeMajority := true, votes := 1, outstanding := 3 } = .valid := by decide
example : check controlTestRules { big with votes := 51, runsBusiness := false } = .valid := by decide
example : check controlTestRules { big with votes := 50, runsBusiness := false } = .defective ["144e2.controls"] := by decide
example : check controlTestRules { big with votes := 1, picksMajority := true } = .valid := by decide

def neutral : DirectorInterest := { isParty := false, materialInterest := false, impairingTie := false }
example : check directorInterestRules neutral = .valid := by decide
example : check directorInterestRules { neutral with isParty := true } = .defective ["144e4.party"] := by decide
example : check directorInterestRules { neutral with materialInterest := true } = .defective ["144e4.interest"] := by decide
example : check directorInterestRules { neutral with impairingTie := none } = .deferToCounsel ["144e8.tie"] := by decide
example : check directorInterestRules { neutral with impairingTie := true } = .defective ["144e8.tie"] := by decide

/-! ## §110: emergencies -/

/-- Decided on 2 March, a week before the record date, and announced the same day. -/
def putOff : EmergencyPostponement :=
  { emergency := some true, decider := some (.board fullBoard), foundNecessary := some true, decidedOn := .ymd 2026 3 2, firstPlanned := .ymd 2026 3 20, recordDate := .ymd 2026 3 9, notified := .on (.ymd 2026 3 2),
    today := .ymd 2026 3 20 }
example : check emergencyPostponementRules putOff = .valid := by decide
example : check emergencyPostponementRules { putOff with emergency := some false } = .deferToCounsel ["110i1.emergency"] := by decide
example : check emergencyPostponementRules { putOff with notified := .never } = .defective ["110i1.notice"] := by decide
example : check emergencyPostponementRules { putOff with notified := .never, today := .ymd 2026 3 19 } = .deferToCounsel ["110i1.notice"] := by decide
example : check emergencyPostponementRules { putOff with notified := .unknown } = .deferToCounsel ["110i1.notice"] := by decide
example : check emergencyPostponementRules { putOff with recordDate := .ymd 2026 3 2 } = .deferToCounsel ["110i1.notice"] := by decide
example : check emergencyPostponementRules { putOff with notified := .on (.ymd 2026 3 1) } = .deferToCounsel ["110i1.notice"] := by decide
example : check emergencyPostponementRules { putOff with notified := .on (.ymd 2026 3 3), promptly := some true } = .valid := by decide
example : check emergencyPostponementRules { putOff with notified := .on (.ymd 2026 3 3) } = .deferToCounsel ["110i1.promptly"] := by decide
example : check emergencyPostponementRules { putOff with notified := .on (.ymd 2026 3 3), promptly := some false } =
    .defective ["110i1.promptly"] := by decide
example : check emergencyPostponementRules { putOff with decider := some (.directorsPresent 2 2) } = .valid := by decide
example : check emergencyPostponementRules { putOff with decider := some (.directorsPresent 2 1) } = .defective ["110i1.decider"] := by decide
example : check emergencyPostponementRules { putOff with decider := some .someoneElse } = .defective ["110i1.decider"] := by decide
example : check emergencyPostponementRules { putOff with decider := none } = .deferToCounsel ["110i1.decider"] := by decide
example : check emergencyPostponementRules { putOff with foundNecessary := some false } = .defective ["110i1.necessary"] := by decide
example : check emergencyPostponementRules { putOff with foundNecessary := none } = .deferToCounsel ["110i1.necessary"] := by decide
example : check emergencyPostponementRules { putOff with noticeBy := .onlySecFiling (some true) } = .valid := by decide
example : check emergencyPostponementRules { putOff with noticeBy := .onlySecFiling (some false) } = .defective ["110i1.sec-filing"] := by decide
example : check emergencyPostponementRules { putOff with noticeBy := .onlySecFiling none } = .deferToCounsel ["110i1.sec-filing"] := by decide
/-- Without an emergency the section does not apply, so none of its conditions can be broken. -/
example : check emergencyPostponementRules { putOff with emergency := some false, decider := some .someoneElse, foundNecessary := some false, noticeBy := .onlySecFiling (some false) } =
    .deferToCounsel ["110i1.emergency"] := by decide

example : check emergencyPostponementRules { putOff with emergency := some false, notified := .never } = .deferToCounsel ["110i1.emergency"] := by decide
example : check emergencyPostponementRules { putOff with emergency := none, notified := .never } = .deferToCounsel ["110i1.emergency", "110i1.notice"] := by decide
example : check emergencyPostponementRules { putOff with emergency := none, notified := .on (.ymd 2026 3 3), promptly := some false } =
    .deferToCounsel ["110i1.emergency", "110i1.promptly"] := by decide

/-- Five are needed for a quorum. Three directors and four officers came: two officers stand in, and three of the five say yes. -/
def shortBoard : EmergencyBoardMeeting :=
  { emergency := some true, otherRulesInBylaws := false, reachableTold := some true, quorum := 5, directors := 3, officers := 4, yes := 3,
    largerVoteReached := some true }
example : check emergencyBoardMeetingRules shortBoard = .valid := by decide
example : check emergencyBoardMeetingRules { shortBoard with yes := 2 } = .defective ["110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with officers := 1 } = .defective ["110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with directors := 6, yes := 3 } = .defective ["110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with directors := 6, yes := 4 } = .valid := by decide
example : check emergencyBoardMeetingRules { shortBoard with yes := 6 } = .defective ["110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with quorum := 0, directors := 0, officers := 0, yes := 0 } =
    .defective ["110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with otherRulesInBylaws := true, reachableTold := some false } =
    .deferToCounsel ["110f.notice", "110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with reachableTold := some false, untoldWaived := some false, noticeNeeded := some true } =
    .defective ["110f.notice"] := by decide
/-- A regular meeting that needs no notice needs none in an emergency either, whatever else the emergency bylaws say. -/
example : check emergencyBoardMeetingRules { shortBoard with reachableTold := some false, untoldWaived := some false } = .deferToCounsel ["110f.notice"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with reachableTold := some false, untoldWaived := some false, noticeNeeded := some false } = .valid := by decide
example : check emergencyBoardMeetingRules { shortBoard with otherRulesInBylaws := true, reachableTold := some false, untoldWaived := some false, noticeNeeded := some false } = .deferToCounsel ["110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with otherRulesInBylaws := true, reachableTold := some false, untoldWaived := some false, noticeNeeded := some true, largerVoteReached := some false } = .deferToCounsel ["110f.notice", "110g.quorum", "110e.larger-vote"] := by decide
/-- The emergency bylaws may ask for less. -/
example : check emergencyBoardMeetingRules { shortBoard with otherRulesInBylaws := true, reachableTold := some false, untoldWaived := some false } =
    .deferToCounsel ["110f.notice", "110g.quorum"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with reachableTold := some false, untoldWaived := some true } = .valid := by decide
example : check emergencyBoardMeetingRules { shortBoard with reachableTold := some false } = .deferToCounsel ["110f.notice"] := by decide
example : check emergencyBoardMeetingRules { shortBoard with largerVoteReached := some false } = .defective ["110e.larger-vote"] := by decide
/-- Without an emergency the usual rules decide. -/
example : check emergencyBoardMeetingRules { shortBoard with emergency := some false } = .deferToCounsel ["110f.emergency"] := by decide
/-- The people on a list stand in: approved the day before the emergency, on its first day, the day after, never. -/
def withList (approved : Event) (followed : Option Bool) : EmergencyBoardMeeting :=
  { shortBoard with list := some { approved, began := .ymd 2026 3 2, followed } }
example : check emergencyBoardMeetingRules (withList (.on (.ymd 2026 3 1)) (some true)) = .valid := by decide
example : check emergencyBoardMeetingRules (withList (.on (.ymd 2026 3 2)) (some true)) = .deferToCounsel ["110a3.list-first"] := by decide
example : check emergencyBoardMeetingRules (withList (.on (.ymd 2026 3 3)) (some true)) = .defective ["110a3.list-first"] := by decide
example : check emergencyBoardMeetingRules (withList .never (some true)) = .defective ["110a3.list-first"] := by decide
example : check emergencyBoardMeetingRules (withList .unknown (some true)) = .deferToCounsel ["110a3.list-first"] := by decide
example : check emergencyBoardMeetingRules (withList (.on (.ymd 2026 3 1)) (some false)) = .defective ["110a3.list-followed"] := by decide
example : check emergencyBoardMeetingRules (withList (.on (.ymd 2026 3 1)) none) = .deferToCounsel ["110a3.list-followed"] := by decide

/-- Five directors came, so nobody had to stand in, and a faulty list does no harm. -/
example : check emergencyBoardMeetingRules { withList .never (some false) with directors := 5 } = .valid := by decide

example : check emergencyConductRules ⟨some true, some false⟩ = .valid := by decide
example : check emergencyConductRules ⟨some false, some false⟩ = .defective ["110d.under-bylaws"] := by decide
example : check emergencyConductRules ⟨some true, some true⟩ = .defective ["110d.not-wilful"] := by decide
example : check emergencyConductRules ⟨some true, none⟩ = .deferToCounsel ["110d.not-wilful"] := by decide

/-! ## §147: approving a document -/

example : check documentApprovalRules ⟨some true, some true, none⟩ = .valid := by decide
example : check documentApprovalRules ⟨some true, some false, some true⟩ = .valid := by decide
example : check documentApprovalRules ⟨some true, some false, some false⟩ = .defective ["147.document"] := by decide
example : check documentApprovalRules ⟨some true, some false, none⟩ = .deferToCounsel ["147.document"] := by decide
example : check documentApprovalRules ⟨some false, some false, some false⟩ = .valid := by decide
example : check documentApprovalRules ⟨none, some false, some false⟩ = .deferToCounsel ["147.document"] := by decide

/-! ## §141(b): the charter says who sets the number of directors -/

example : check boardSizeRules { grows with fixedBy := .charterSaysHow (some true) } = .valid := by decide
example : check boardSizeRules { grows with fixedBy := .charterSaysHow (some false) } = .defective ["141b.bylaw-number"] := by decide
example : check boardSizeRules { grows with fixedBy := .charterSaysHow none, changedBy := .resolution (some true) } =
    .deferToCounsel ["141b.bylaw-number"] := by decide
example : check boardSizeRules { grows with fixedBy := .charterSaysHow (some false), changedBy := .charterAmendment } = .valid := by decide

end GovLean.Tests.Governance
