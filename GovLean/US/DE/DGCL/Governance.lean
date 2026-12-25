import GovLean.US.DE.DGCL.Meetings
import GovLean.US.DE.DGCL.S242

/-!
# §§101 to 103, 106 to 108, 110, 141 to 146: the charter, the board, officers, insider deals and legal fees

Existing modules hold §141(b), (c)(2), (f) and (k). Outside this file: corporations without stock, federal law (such as
its ban on some loans to officers of public companies), and the duties of directors beyond what these sections say.

Several lists here do not ask whether an act is void. They ask whether a protection applies (§144, §141(e)) or whether a
claim holds (§102(b)(3) and (6)). The comment on each list says what `defective` means there.
-/

namespace GovLean

/-- Several ways to satisfy one requirement, each a list of rules. One way that is met in full is enough. It is broken
only when every way is certainly broken; anything in between is a gap. -/
def Rule.anyPath {α : Type} (id : String) (cite : Cite) (summary : String) (paths : List (List (Rule α))) : Rule α where
  id := id
  cite := cite
  summary := summary
  holds a := ∃ p ∈ paths, Lawful p a
  eval a := if ∃ p ∈ paths, check p a = .valid then .ok
    else if ∀ p ∈ paths, idsWith .broken p a ≠ [] then .broken else .gap
  sound a h := by
    split at h
    · rename_i hp
      obtain ⟨p, hm, hv⟩ := hp
      exact ⟨p, hm, check_sound hv⟩
    · split at h <;> simp at h
  refute a h := by
    rintro ⟨p, hm, hl⟩
    split at h
    · simp at h
    · split at h
      · rename_i hq
        exact hq p hm (idsWith_eq_nil.mpr fun r hr hb => r.refute a hb (hl r hr))
      · simp at h

/-- A limit of the statute that another promise may lawfully go beyond. Past the limit it is a breach only if there is no
such promise; with one, it is a question for counsel. -/
def Rule.unlessPromised {α : Type} (id : String) (cite : Cite) (summary : String) (promised : α → Bool) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (disj : ∀ a, q a → ¬ p a) : Rule α :=
  .split id cite summary p (fun a => promised a = false ∧ q a) (fun a h => disj a h.2)

end GovLean

namespace GovLean.US.DE

/-! ## §144: deals with directors, officers and controlling stockholders

The statute as amended in 2025. It does not ask whether the contract is valid. It says when a court may not undo the deal or
award damages because an insider was on both sides. There are three ways: approval by directors with no interest, approval by
stockholders with no interest, or a fair deal. -/

/-- One director in office when the deal was approved. -/
structure DealDirector where
  /-- The director is a party to the deal, or has a material interest in it, or a material relationship with someone who
  has (§144(e)(4)). `none`: nobody has decided whether the interest or the relationship is material. -/
  interested : Option Bool
  /-- Voted for the deal, on the board or on the committee that approved it. -/
  yes : Bool
  /-- Sits on the committee that approved the deal. -/
  onCommittee : Bool := false
  /-- The board determined that this director has no interest in the deal. -/
  foundDisinterested : Bool := false
  /-- Votes of this director: one, unless the certificate of incorporation says otherwise (§141(d)). -/
  votes : Nat := 1
deriving DecidableEq, Repr

/-- A stockholder on the other side of the deal, or one who gets from it a benefit that other stockholders do not get. Add
up the votes of affiliates, associates, and holders who act together under an agreement. -/
structure DealHolder where
  votes : Nat
  /-- All votes entitled to be cast in the general election of directors. -/
  outstanding : Nat
  /-- `(votes held, votes outstanding)` in the class that elects directors with most of the votes on the board, if a class
  does. -/
  classVotes : Option (Nat × Nat) := none
  /-- May choose, by contract or otherwise, directors with a majority of the votes on the board. -/
  namesMajority : Bool
  /-- Holds power equivalent to a majority holder's, including authority over how the business is managed. It matters only
  from one third of the votes. `none`: nobody has decided. -/
  runsCompany : Option Bool
deriving DecidableEq, Repr

namespace DealHolder

def Majority (h : DealHolder) : Prop :=
  h.outstanding < h.votes * 2 ∨ (∃ c ∈ h.classVotes, c.2 < c.1 * 2) ∨ h.namesMajority = true
deriving Decidable
def OneThird (h : DealHolder) : Prop := h.outstanding ≤ h.votes * 3 ∨ ∃ c ∈ h.classVotes, c.2 ≤ c.1 * 3
deriving Decidable

/-- A controlling stockholder (§144(e)(2)). Nobody else is one (§144(d)(4)). -/
def controls (h : DealHolder) : Option Bool :=
  if h.Majority then some true else if h.OneThird then h.runsCompany else some false

end DealHolder

/-- How the stockholders with no interest in the deal voted. A holder with a material interest is left out entirely, from the yes, the no and
the total (§144(e)(5)). No ruling on this way of counting was found. -/
inductive OutsiderVote where
  /-- Votes cast by these stockholders only. An abstention is not a vote cast. -/
  | cast (yes no : Nat)
  /-- An offer to buy their shares under §251(h). Shares accepted count as votes for, all others as votes against
  (§144(d)(7)). -/
  | tendered (held accepted : Nat)
deriving DecidableEq, Repr

def OutsiderVote.Carried : OutsiderVote → Prop
  | .cast yes no => (Threshold.majority : Threshold .cast).Met yes ⟨yes + no⟩
  | .tendered held accepted => accepted ≤ held ∧ (Threshold.majority : Threshold .cast).Met accepted ⟨held⟩
instance OutsiderVote.instDecidableCarried (v : OutsiderVote) : Decidable v.Carried := by cases v <;> unfold OutsiderVote.Carried <;> infer_instance

structure InsiderDeal where
  /-- Every director in office. If directors never voted, nobody voted yes. -/
  directors : List DealDirector
  /-- A committee approved the deal or recommended it, not the full board. -/
  byCommittee : Bool
  /-- The board expressly gave that committee the power to negotiate the deal, or oversee the negotiation, and to reject it. -/
  committeeMayReject : Bool := false
  /-- Every member who decided knew the material facts of the deal, of the interest, and of the insider's part in it. -/
  directorsInformed : Option Bool
  /-- They acted in good faith and without gross negligence. -/
  goodFaith : Option Bool
  /-- A stockholder on the other side of the deal, or one who gets from it a benefit that others do not get. Leave this out only
  if there is none: a deal with a controlling stockholder has stricter rules, which are then not asked. -/
  holder : Option DealHolder
  /-- The deal removes all or substantially all of the shares of the other stockholders. For a public company: it is a
  "Rule 13e-3 transaction". -/
  goingPrivate : Option Bool
  vote : Option OutsiderVote
  voteInformed : Option Bool := none
  voteUncoerced : Option Bool := none
  /-- When it went to the stockholders, the deal by its own terms required the approval of those with no interest in it. -/
  conditionedOnVote : Bool := false
  /-- The deal is fair to the corporation and its stockholders. -/
  fair : Option Bool
deriving DecidableEq, Repr

namespace InsiderDeal

/-- The directors who decided. -/
def deciders (d : InsiderDeal) : List DealDirector :=
  if d.byCommittee then d.directors.filter (·.onCommittee) else d.directors

/-- The votes of those directors on the list for whom `p` holds. -/
def votesOf (l : List DealDirector) (p : DealDirector → Bool) : Nat := ((l.filter p).map (·.votes)).sum

theorem votesOf_mono {l : List DealDirector} {p q : DealDirector → Bool} (h : ∀ x, p x = true → q x = true) :
    votesOf l p ≤ votesOf l q := by
  unfold votesOf
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- Yes votes of directors certainly without an interest, and of those possibly without. -/
def sureYes (d : InsiderDeal) : Nat := votesOf d.deciders fun x => x.yes && x.interested == some false
def maybeYes (d : InsiderDeal) : Nat := votesOf d.deciders fun x => x.yes && x.interested != some true
/-- The same for directors who did not vote yes. -/
def sureNo (d : InsiderDeal) : Nat := votesOf d.deciders fun x => !x.yes && x.interested == some false
def maybeNo (d : InsiderDeal) : Nat := votesOf d.deciders fun x => !x.yes && x.interested != some true

def Carried (yes no : Nat) : Prop := (Threshold.majority : Threshold .inOffice).Met yes ⟨yes + no⟩
deriving Decidable

/-- Two or more members, each found by the board to have no interest. -/
def CommitteeFit (d : InsiderDeal) : Prop :=
  d.byCommittee = true ∧ 2 ≤ d.deciders.length ∧ ∀ x ∈ d.deciders, x.foundDisinterested = true
instance (d : InsiderDeal) : Decidable d.CommitteeFit := by unfold CommitteeFit; infer_instance

def allVotes (d : InsiderDeal) : Nat := votesOf d.directors fun _ => true
def sureInterested (d : InsiderDeal) : Nat := votesOf d.directors (·.interested == some true)
def maybeInterested (d : InsiderDeal) : Nat := votesOf d.directors (·.interested != some false)

theorem sureInterested_le (d : InsiderDeal) : d.sureInterested ≤ d.maybeInterested :=
  votesOf_mono fun x h => by simp_all

theorem not_carried (d : InsiderDeal) (h : ¬ Carried d.maybeYes d.sureNo) : ¬ Carried d.sureYes d.maybeNo := by
  have h1 : d.sureYes ≤ d.maybeYes := votesOf_mono fun x h => by simp_all
  have h2 : d.sureNo ≤ d.maybeNo := votesOf_mono fun x h => by simp_all
  simp only [Carried, Threshold.majority_met] at *
  omega

/-- The deal is with a controlling stockholder, or benefits one alone. -/
def controlled (d : InsiderDeal) : Option Bool :=
  match d.holder with
  | none => some false
  | some h => h.controls

/-- A controlling stockholder takes the company private. -/
def buyout (d : InsiderDeal) : Option Bool :=
  match d.controlled, d.goingPrivate with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

end InsiderDeal

/-- The first way: directors with no interest approve. `defective` means that this way does not work, not that the deal is
void. -/
def dealBoardPath : List (Rule InsiderDeal) := [
  .attested "144a1.disclosed" (dgcl "144" "(a)(1)"
      "The material facts as to the director’s or officer’s relationship or interest and as to the act or transaction, including any involvement in the initiation, negotiation, or approval of the act or transaction, are disclosed or are known to all members of the board of directors or a committee of the board of directors")
    "Every director who decided knew the material facts about the deal and the insider's interest." (·.directorsInformed),
  .attested "144a1.good-faith" (dgcl "144" "(a)(1)" "the board or committee in good faith and without gross negligence authorizes the act or transaction")
    "The directors acted in good faith and without gross negligence." (·.goodFaith),
  .split "144a1.majority" (dgcl "144" "(a)(1)"
      "by the affirmative votes of a majority of the disinterested directors then serving on the board of directors or such committee (as applicable), even though the disinterested directors be less than a quorum")
    "A majority of the directors with no interest in the deal voted for it. Votes of the others do not count."
    (fun d => InsiderDeal.Carried d.sureYes d.maybeNo) (fun d => ¬ InsiderDeal.Carried d.maybeYes d.sureNo) (·.not_carried),
  -- With a controlling stockholder a committee is needed in every case, see the next two rules.
  (Rule.split "144a1.committee" (dgcl "144" "(a)(1)"
      "if a majority of the directors are not disinterested directors with respect to the act or transaction, such act or transaction shall be approved (or recommended for approval) by a committee of the board of directors that consists of 2 or more directors, each of whom the board of directors has determined to be a disinterested director")
    "If most directors have an interest, the deal went through a committee of at least two directors whom the board found to have none."
    (fun d => d.CommitteeFit ∨ d.maybeInterested * 2 ≤ d.allVotes)
    (fun d => ¬ d.CommitteeFit ∧ d.allVotes < d.sureInterested * 2)
    (fun d h h' => by have := d.sureInterested_le; rcases h' with h' | h'; exact h.1 h'; omega)).whenKnown
      (·.controlled.map (!·)),
  -- If the board was wrong about a member, the approval still counts if most of the members whom the court finds to have no interest voted for it (a remark in
  -- *Rutledge v. Clearway*, Del. 2026, note 32). No court has decided the case in which only one such member is left.
  (Rule.dec "144b1.committee" (dgcl "144" "(b)(1)"
      "provided that the committee consists of 2 or more directors, each of whom the board of directors has determined to be a disinterested director with respect to the controlling stockholder transaction")
    "A deal with a controlling stockholder went through a committee of at least two directors whom the board found to have no interest."
    (·.CommitteeFit)).whenKnown (·.controlled),
  (Rule.dec "144b1.mandate" (dgcl "144" "(b)(1)"
      "to which the board of directors has expressly delegated the authority to negotiate (or oversee the negotiation of) and to reject such controlling stockholder transaction")
    "In a deal with a controlling stockholder, the board gave that committee the power to negotiate and to say no."
    (·.committeeMayReject = true)).whenKnown (·.controlled)
]

/-- The second way: stockholders with no interest approve. `defective` means that this way does not work. -/
def dealVotePath : List (Rule InsiderDeal) := [
  .dec "144a2.majority" (dgcl "144" "(a)(2)" "affirmative vote of a majority of the votes cast by the disinterested stockholders")
    "Stockholders with no interest in the deal approved it by a majority of the votes they cast." (fun d => ∃ v ∈ d.vote, v.Carried),
  (Rule.attested "144a2.informed" (dgcl "144" "(a)(2)" "approved or ratified by an informed, uncoerced, affirmative vote")
    "These stockholders had the information they needed." (·.voteInformed)).when (·.vote.isSome = true),
  (Rule.attested "144a2.uncoerced" (dgcl "144" "(a)(2)" "informed, uncoerced, affirmative vote")
    "These stockholders were free to vote no." (·.voteUncoerced)).when (·.vote.isSome = true),
  (Rule.dec "144b2.condition" (dgcl "144" "(b)(2)"
      "is conditioned, by its terms, as in effect at the time it is submitted to stockholders for their approval or ratification, on the approval of or ratification by disinterested stockholders")
    "When a deal with a controlling stockholder went to the vote, its own terms already required the approval of the others."
    (·.conditionedOnVote = true)).whenKnown (·.controlled)
]

/-- Added to either way when it is used alone. -/
def dealOneWay : List (Rule InsiderDeal) := [
  .split "144c1.both" (dgcl "144" "(c)(1)"
      "approved (or recommended for approval) in accordance with paragraph (b)(1) of this section and approved in accordance with paragraph (b)(2) of this section")
    "The deal is not a controlling stockholder taking the company private, which needs the committee and the stockholder vote."
    (·.buyout = some false) (·.buyout = some true) (fun _ h h' => by simp [h] at h')
]

/-- The third way. -/
def dealFairness : List (Rule InsiderDeal) := [
  .attested "144a3.fair" (dgcl "144" "(a)(3)" "The act or transaction is fair as to the corporation and the corporation’s stockholders")
    "The deal is fair to the corporation and its stockholders." (·.fair)
]

/-- `defective`: none of the ways works, so a court may undo the deal or award damages. The contract is not void for that
reason alone. `valid` does not cure other defects, such as a missing board vote or a breach of the charter (§144(d)(6)). -/
def insiderDealRules : List (Rule InsiderDeal) := [
  .anyPath "144.protected" (dgcl "144" "(a)"
      "may not be the subject of equitable relief, or give rise to an award of damages, against a director or officer of the corporation because of the foregoing circumstances")
    "The deal with an insider was approved by directors or stockholders with no interest in it, as the law asks, or it is fair."
    [dealBoardPath ++ dealOneWay, dealVotePath ++ dealOneWay, dealBoardPath ++ dealVotePath, dealFairness]
]

/-- **When every director has an interest, no vote of the directors protects the deal**, whatever else is true. What is left
is a vote of the other stockholders, or a fair deal. -/
theorem all_interested_no_board_path {d : InsiderDeal} (h : ∀ x ∈ d.directors, x.interested = some true) :
    check dealBoardPath d ≠ .valid := by
  intro hv
  have hm := check_sound hv _ (show dealBoardPath[2] ∈ dealBoardPath from List.getElem_mem _)
  have h0 : d.sureYes = 0 := by
    have hf : (d.deciders.filter fun x => x.yes && x.interested == some false) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        have : x ∈ d.directors := by
          unfold InsiderDeal.deciders at hx; split at hx
          · exact (List.mem_filter.mp hx).1
          · exact hx
        simp [h x this]
    simp [InsiderDeal.sureYes, InsiderDeal.votesOf, hf]
  have hm : InsiderDeal.Carried d.sureYes d.maybeNo := hm
  simp [InsiderDeal.Carried, Threshold.majority_met, h0] at hm

/-! ## §145: paying the legal costs of directors, officers and others -/

/-- How the directors who are not parties to the case voted. All figures are votes: one for each director, unless the
certificate of incorporation says otherwise (§141(d)). -/
structure NonPartyVote where
  /-- Votes of all directors in office who are not parties to the case. -/
  nonParties : Nat
  yes : Nat
  no : Nat
deriving DecidableEq, Repr

/-- "A majority vote of the directors who are not parties" may count all of them or those who voted. A majority of all is
certainly enough, and a vote with no more yes than no certainly is not. -/
def NonPartyVote.Carried (v : NonPartyVote) : Prop :=
  v.yes + v.no ≤ v.nonParties ∧ (Threshold.majority : Threshold .inOffice).Met v.yes ⟨v.nonParties⟩
deriving Decidable
def NonPartyVote.Failed (v : NonPartyVote) : Prop := v.nonParties < v.yes + v.no ∨ v.yes ≤ v.no
deriving Decidable

theorem NonPartyVote.not_both (v : NonPartyVote) (h : v.Failed) : ¬ v.Carried := by
  simp only [NonPartyVote.Failed, NonPartyVote.Carried, Threshold.majority_met] at *; omega

/-- Who decided that the person behaved well enough to be indemnified. -/
inductive ConductDecider where
  | directors (v : NonPartyVote)
  /-- A committee named by `v`. `noParties`: none of its members is a party to the case. -/
  | committee (v : NonPartyVote) (noParties : Bool)
  /-- A lawyer's opinion. `v`: how the directors who are not parties voted on asking for it. -/
  | counsel (v : NonPartyVote) (written : Bool) (independent : Option Bool)
  | stockholders (v : OrdinaryVote)
  | someoneElse
deriving DecidableEq, Repr

namespace ConductDecider
def Fit : ConductDecider → Prop
  | .directors v => v.Carried
  | .committee v noParties => v.Carried ∧ noParties = true
  | .counsel v written independent => (v.nonParties = 0 ∨ v.Carried) ∧ written = true ∧ independent = some true
  | .stockholders v => check ordinaryVoteRules v = .valid
  | .someoneElse => False
def Unfit : ConductDecider → Prop
  | .directors v => v.Failed
  | .committee v noParties => v.Failed ∨ noParties = false
  | .counsel v written independent => (v.nonParties ≠ 0 ∧ v.Failed) ∨ written = false ∨ independent = some false
  | .stockholders v => ¬ check ordinaryVoteRules v = .valid
  | .someoneElse => True
instance (c : ConductDecider) : Decidable c.Fit := by cases c <;> unfold Fit <;> infer_instance
instance (c : ConductDecider) : Decidable c.Unfit := by cases c <;> unfold Unfit <;> infer_instance

theorem not_both (c : ConductDecider) (h : c.Unfit) : ¬ c.Fit := by
  cases c with
  | directors v => exact v.not_both h
  | committee v b => rintro ⟨h1, h2⟩; rcases h with h | h; exact v.not_both h h1; simp [h2] at h
  | counsel v w i =>
    rintro ⟨h1, h2, h3⟩
    rcases h with ⟨h0, h⟩ | h | h
    · exact h1.elim h0 (v.not_both h)
    · simp [h2] at h
    · simp [h3] at h
  | stockholders v => exact h
  | someoneElse => exact id
end ConductDecider

/-- The corporation repays what a case cost a director, officer, employee or agent. Amounts are in dollars. What it owes to a
director or officer who won the case is in `DefenseWon`. -/
structure Indemnity where
  /-- The case is against the person because of the position held at the corporation, or held elsewhere at its request. Work for an
  employee benefit plan that the position brings with it counts too (§145(i)). So does a position at a company that merged into this one (§145(h)). So does a seat on the board of a wholly owned subsidiary: the parent's vote is
  the request (*VonFeldt v. Stifel*, Del. 1998). -/
  becauseOfRole : Option Bool
  /-- The case is brought by the corporation or in its name, such as a derivative suit. -/
  companyClaim : Bool
  /-- Legal fees and other expenses: paid by the corporation, and incurred by the person. -/
  expensesPaid : Nat
  expensesIncurred : Nat
  /-- Judgments, fines and settlements: paid by the corporation, and incurred by the person. Excise taxes over an employee benefit plan count as
  fines (§145(i)). -/
  damagesPaid : Nat
  damagesIncurred : Nat
  /-- The amounts are reasonable. -/
  reasonable : Option Bool
  /-- The person acted in good faith and reasonably believed the conduct was in, or not against, the corporation's interest. For an employee
  benefit plan: in the interest of its members (§145(i)). How the case ended does not decide this by itself: not a settlement, a judgment or a
  conviction. For a failure to balance the interests at a public benefit corporation see `benefit-good-faith`. -/
  goodFaith : Option Bool
  criminal : Bool
  /-- In a criminal case: the person had no reasonable cause to believe the conduct was unlawful. A conviction does not decide this by itself. -/
  noCauseToThinkUnlawful : Option Bool := none
  /-- The person succeeded as a defendant, on the merits or otherwise, for example because the case came too late. Such expenses need
  no decision on the person's conduct (§145(c)). If other claims were lost, enter only the expenses of the claims that were won.
  `none`: not known. -/
  won : Option Bool := none
  /-- The person was found liable to the corporation, on the whole case or on a claim in it. -/
  foundLiable : Bool
  /-- Matters only if `foundLiable`: the person was found liable to the corporation on some claims, not on all.
  The limit then covers the expenses of those claims alone: to settle it, enter only these expenses and `false` here.
  `none`: not known. -/
  liableInPart : Option Bool := none
  /-- Expenses that the court allowed all the same. -/
  courtAllowed : Nat := 0
  /-- A court ordered the payment. -/
  ordered : Bool := false
  /-- The person is a director or officer on the day of the decision. -/
  inOffice : Bool
  /-- Who decided that the conduct met the standard. `none`: nobody did. -/
  decider : Option ConductDecider
  /-- A bylaw, a contract or a vote promises the person more than §145(a) and (b) do. §145(f) allows such rights, and how far
  they may go is not settled by its text. They cannot cover somebody who lost the case and acted in bad faith
  (*Hermelin v. K-V Pharmaceutical*, Del. Ch. 2012). -/
  widerPromise : Bool
deriving DecidableEq, Repr

/-- The person's conduct matters. It does not for the expenses of a defense that was won. -/
def Indemnity.conductMatters (i : Indemnity) : Option Bool :=
  if i.damagesPaid = 0 then i.won.map (!·) else some true

/-- The payment stays within what the court allowed to a person found liable to the corporation. For claims that were won
there is no limit, unless the person was found liable on all. -/
def Indemnity.WithinAllowed (i : Indemnity) : Prop :=
  i.companyClaim = true → i.foundLiable = true → (i.won ≠ some true ∨ i.liableInPart = some false) → i.expensesPaid ≤ i.courtAllowed
deriving Decidable

def indemnityRules : List (Rule Indemnity) := [
  .unlessPromised "145a.role" (dgcl "145" "(a)"
      "by reason of the fact that the person is or was a director, officer, employee or agent of the corporation")
    "The person was sued because of the position held at the corporation, or held elsewhere at its request." (·.widerPromise)
    (·.becauseOfRole = some true) (·.becauseOfRole = some false) (fun _ h h' => by simp [h] at h'),
  .dec "145a.actual" (dgcl "145" "(a)" "actually and reasonably incurred by the person in connection with such action, suit or proceeding")
    "The corporation pays no more than the case cost the person."
    (fun i => i.expensesPaid ≤ i.expensesIncurred ∧ i.damagesPaid ≤ i.damagesIncurred),
  .unlessPromised "145a.reasonable" (dgcl "145" "(a)" "actually and reasonably incurred by the person")
    "The amounts are reasonable." (·.widerPromise)
    (·.reasonable = some true) (·.reasonable = some false) (fun _ h h' => by simp [h] at h'),
  (Rule.unlessPromised "145a.good-faith" (dgcl "145" "(a)"
      "if the person acted in good faith and in a manner the person reasonably believed to be in or not opposed to the best interests of the corporation")
    "The person acted in good faith, and reasonably believed the conduct was not against the corporation's interest." (·.widerPromise)
    (·.goodFaith = some true) (·.goodFaith = some false) (fun _ h h' => by simp [h] at h')).whenKnown (·.conductMatters),
  ((Rule.unlessPromised "145a.criminal" (dgcl "145" "(a)"
      "with respect to any criminal action or proceeding, had no reasonable cause to believe the person’s conduct was unlawful")
    "In a criminal case, the person had no reasonable cause to believe the conduct was unlawful." (·.widerPromise)
    (·.noCauseToThinkUnlawful = some true) (·.noCauseToThinkUnlawful = some false) (fun _ h h' => by simp [h] at h')).when
      (·.criminal = true)).whenKnown (·.conductMatters),
  .unlessPromised "145b.expenses-only" (dgcl "145" "(b)"
      "against expenses (including attorneys’ fees) actually and reasonably incurred by the person in connection with the defense or settlement of such action or suit")
    "When the claim is the corporation's own, it pays only expenses such as legal fees, not the judgment or the settlement."
    (·.widerPromise) (fun i => i.companyClaim = true → i.damagesPaid = 0) (fun i => ¬ (i.companyClaim = true → i.damagesPaid = 0))
    (fun _ h => h),
  .unlessPromised "145b.found-liable" (dgcl "145" "(b)"
      "no indemnification shall be made in respect of any claim, issue or matter as to which such person shall have been adjudged to be liable to the corporation unless and only to the extent that the Court of Chancery or the court in which such action or suit was brought shall determine upon application")
    "A person found liable to the corporation gets only the expenses that the court allows." (·.widerPromise)
    -- A question: a court ordered the payment and nobody says how much it allowed; or the person won and yet is liable on all claims.
    (·.WithinAllowed) (fun i => ¬ i.WithinAllowed ∧ i.won ≠ some true ∧ i.liableInPart = some false ∧ (i.ordered = true → 0 < i.courtAllowed))
    (fun _ h => h.1),
  (Rule.unlessPromised "145d.decided" (dgcl "145" "(d)"
      "shall be made by the corporation only as authorized in the specific case upon a determination that indemnification of the present or former director, officer, employee or agent is proper in the circumstances because the person has met the applicable standard of conduct")
    "Someone decided, for this case, that the person's conduct met the standard, or a court ordered the payment." (·.widerPromise)
    (fun i => i.ordered = true ∨ i.decider.isSome = true) (fun i => ¬ (i.ordered = true ∨ i.decider.isSome = true))
    (fun _ h => h)).whenKnown (·.conductMatters),
  ((Rule.unlessPromised "145d.decider" (dgcl "145" "(d)(1)"
      "By a majority vote of the directors who are not parties to such action, suit or proceeding, even though less than a quorum")
    "For a sitting director or officer, the decision came from directors who are not parties, their committee, independent counsel in writing, or the stockholders."
    (·.widerPromise) (fun i => ∀ c ∈ i.decider, c.Fit) (fun i => ∃ c ∈ i.decider, c.Unfit)
    (fun _ ⟨c, hc, h⟩ h' => c.not_both h (h' c hc))).when (fun i => i.ordered = false ∧ i.inOffice = true)).whenKnown
      (·.conductMatters)
]

/-- What the person was at the time of the conduct. -/
inductive CoveredRole where
  | director | officer | other
deriving DecidableEq, Repr

/-- A person who won the case. Amounts are in dollars. -/
structure DefenseWon where
  role : CoveredRole
  /-- Day of the conduct the case is about. -/
  actedOn : Day
  /-- The officer is one of those whom the law deems to have accepted service in Delaware (10 Del. C. §3114(b)): the top
  executives, broadly. It matters only for conduct after 2020. -/
  deemedServed : Option Bool := none
  /-- The case was brought because of the position held at the corporation, or held elsewhere at its request. Work for an employee benefit plan
  that the position brings with it counts too (§145(i)). -/
  becauseOfRole : Option Bool := none
  /-- The person was defending the case, not bringing it. -/
  defending : Option Bool := none
  /-- The person succeeded, on the merits or otherwise, on the case or on a claim in it. -/
  won : Option Bool
  /-- Expenses actually and reasonably incurred for what was won. -/
  expenses : Nat
  /-- What the corporation has paid or agreed to pay of these. -/
  paid : Nat
deriving DecidableEq, Repr

/-- The right to be paid belongs to this person. -/
def DefenseWon.entitled (d : DefenseWon) : Option Bool :=
  match d.role with
  | .director => some true
  | .officer => if d.actedOn ≤ .ymd 2020 12 31 then some true else d.deemedServed
  | .other => some false

/-- A duty of the corporation: `defective` means that it owes the person money. -/
def defenseWonDuties : List (Rule DefenseWon) := [
  ((((Rule.dec "145c1.must-pay" (dgcl "145" "(c)(1)"
      "such person shall be indemnified against expenses (including attorneys’ fees) actually and reasonably incurred by such person in connection therewith")
    "A director or senior officer who won a case brought because of the position is paid back all reasonable expenses."
      (fun d => d.expenses ≤ d.paid)).whenKnown (·.entitled)).whenKnown (·.won)).whenKnown (·.defending)).whenKnown (·.becauseOfRole)
]

/-- The corporation pays legal costs while the case is still going on. -/
structure Advancement where
  /-- The person is a director or officer today. For anyone else the corporation sets the terms (§145(e)). -/
  inOffice : Bool
  /-- Day the corporation received the person's promise to repay if it turns out that no indemnity is due. -/
  promise : Event
  paidOn : Day
  /-- Day the case finally ended. -/
  ended : Event
  /-- The money pays expenses such as legal fees, not a judgment, a fine or a settlement. -/
  onlyExpenses : Bool
  /-- The person is defending a case, not bringing one. A counterclaim counts as defense if it has to be brought in that same case and is
  meant to defeat or reduce the claim (*Citadel v. Roven*, Del. 1992). -/
  defending : Option Bool
  /-- A bylaw, a contract or a vote promises more (§145(f)). -/
  widerPromise : Bool
deriving DecidableEq, Repr

/-- No decision on the person's conduct is needed at this stage: §145(d) speaks only of indemnification. -/
def advancementRules : List (Rule Advancement) := [
  -- No contract or bylaw can replace this promise (*Levy v. HLI Operating*, Del. Ch. 2007).
  ((Rule.dec "145e.promise" (dgcl "145" "(e)"
      "upon receipt of an undertaking by or on behalf of such director or officer to repay such amount if it shall ultimately be determined that such person is not entitled to be indemnified by the corporation")
    "Before the payment, the director or officer promised to repay it if no indemnity is due in the end."
    (fun a => ∃ p ∈ a.promise.day?, p ≤ a.paidOn)).dated (·.promise)).when (·.inOffice = true),
  -- Whether a payment on the very day the case ends is "in advance" is unclear.
  (Rule.split "145e.before-end" (dgcl "145" "(e)" "may be paid by the corporation in advance of the final disposition of such action, suit or proceeding")
    "The case was not over. After it ends, the rules on indemnity apply."
    (fun a => ∀ e ∈ a.ended.day?, a.paidOn < e) (fun a => ∃ e ∈ a.ended.day?, e < a.paidOn)
    (fun _ ⟨e, he, h⟩ h' => by have := h' e he; simp only [Day.lt_def] at *; omega)).dated (·.ended),
  .unlessPromised "145e.expenses" (dgcl "145" "(e)" "Expenses (including attorneys’ fees) incurred by an officer or director of the corporation")
    "The money pays expenses such as legal fees, not a judgment or a settlement." (·.widerPromise)
    (·.onlyExpenses = true) (fun a => ¬ a.onlyExpenses = true) (fun _ h => h),
  .unlessPromised "145e.defending" (dgcl "145" "(e)" "in defending any civil, criminal, administrative or investigative action, suit or proceeding")
    "The person is defending the case, not bringing it." (·.widerPromise)
    (·.defending = some true) (·.defending = some false) (fun _ h h' => by simp [h] at h')
]

inductive ProtectiveClause where
  /-- A right in the charter or bylaws to indemnity or to advances. -/
  | indemnity
  /-- A charter clause that frees directors or officers from damages (§102(b)(7)). -/
  | exculpation
deriving DecidableEq, Repr

/-- A clause that protects directors or officers was cut back, and somebody relies on the new text. -/
structure ClauseCutBack where
  clause : ProtectiveClause
  /-- Day of the conduct the claim is about. -/
  actedOn : Day
  /-- Day the change took effect. -/
  changedOn : Day
  /-- The new text is applied to that conduct. -/
  applied : Bool
  /-- On the day of the conduct, the clause itself said that it could be cut back for conduct already past. -/
  clauseAllowed : Bool
deriving DecidableEq, Repr

namespace ClauseCutBack
def Spared (c : ClauseCutBack) : Prop := c.applied = false ∨ c.clauseAllowed = true ∨ c.changedOn < c.actedOn
deriving Decidable
def Hit (c : ClauseCutBack) : Prop := c.applied = true ∧ c.clauseAllowed = false ∧ c.actedOn < c.changedOn
deriving Decidable
theorem not_both (c : ClauseCutBack) (h : c.Hit) : ¬ c.Spared := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Spared, h1, h2, Day.lt_def] at *; simp; omega
end ClauseCutBack

/-- Same day: which came first is not known, so it is a gap. -/
def clauseCutBackRules : List (Rule ClauseCutBack) := [
  (Rule.split "145f.kept" (dgcl "145" "(f)"
      "shall not be eliminated or impaired by an amendment to or repeal or elimination of the certificate of incorporation or the bylaws after the occurrence of the act or omission")
    "Rights to indemnity or advances were not taken away for conduct that came before the change."
    (·.Spared) (·.Hit) (·.not_both)).when (·.clause = .indemnity),
  (Rule.split "102b7.kept" (dgcl "102" "(b)(7)"
      "An amendment, repeal or elimination of such a provision shall not affect its application with respect to an act or omission by a director or officer occurring before such amendment, repeal or elimination")
    "Freedom from damages was not taken away for conduct that came before the change."
    (·.Spared) (·.Hit) (·.not_both)).when (·.clause = .exculpation)
]

/-- Insurance for directors and officers bought through the corporation's own insurance company. Ordinary insurance has no
such conditions. -/
structure CaptivePolicy where
  /-- What the policy refuses to cover once a final judgment establishes it. -/
  excludesIllegalProfit : Bool
  excludesDeliberateWrongs : Bool
  /-- Claims against sitting directors and officers are decided by an independent administrator or as in §145(d). -/
  independentDecision : Bool
  /-- When stockholders must be told that a suit in the corporation's name is dropped or settled, the policy requires the
  notice to mention the payment. -/
  noticeRequired : Bool
deriving DecidableEq, Repr

def captivePolicyRules : List (Rule CaptivePolicy) := [
  .dec "145g1.exclusions" (dgcl "145" "(g)(1)"
      "personal profit or other financial advantage to which such person was not legally entitled or (ii) deliberate criminal or deliberate fraudulent act of such person, or a knowing violation of law by such person")
    "The policy excludes illegal personal profit, and deliberate crime, fraud or violation of law."
    (fun p => p.excludesIllegalProfit = true ∧ p.excludesDeliberateWrongs = true),
  .dec "145g2.decider" (dgcl "145" "(g)(2)"
      "shall be made by a independent claims administrator or in accordance with the provisions of paragraphs (d)(1) through (4) of this section")
    "An independent administrator, or those who may decide on indemnity, decide claims against sitting directors and officers."
    (·.independentDecision = true),
  .dec "145g3.notice" (dgcl "145" "(g)(3)" "such corporation shall include in such notice that a payment is proposed to be made under such insurance")
    "If stockholders must be told that a suit in the corporation's name is dropped or settled, the notice must mention the payment."
    (·.noticeRequired = true)
]

/-! ## §145(e), (g), (j): claiming costs, and insurance -/

inductive CostsPromise where
  /-- The charter, a bylaw, a contract, or a vote of the board or the stockholders says that costs are paid in advance. Also a clause of
  the charter or bylaws that was in force at the time of the conduct and was repealed later, unless it said that a repeal also ends old rights (§145(f)). -/
  | advance
  /-- It promises indemnity, and says nothing of paying in advance. -/
  | indemnityOnly
  | nothing
deriving DecidableEq, Repr

/-- Must the company pay a director's or officer's legal costs now, before the case is over? Whether it *may* is the check `advancement`. -/
structure AdvanceClaim where
  promise : CostsPromise
  /-- The case has ended for good: no appeal is pending or possible. -/
  overForGood : Bool
  /-- The person signed a promise to repay if no indemnity is due in the end. -/
  promisedToRepay : Option Bool
  /-- The person has left office. The law itself then asks for no such promise: only the clause or contract can (§145(e), second sentence). -/
  leftOffice : Bool := false
  /-- Only if the person has left office: the clause or contract asks for a promise to repay. -/
  clauseAsksPromise : Option Bool := none
  /-- The costs are reasonable, and of the kind that the promise covers. That is mostly the defence of a case; some promises go further. -/
  costsCovered : Option Bool
deriving DecidableEq, Repr

def advanceClaimRules : List (Rule AdvanceClaim) := [
  -- "Indemnification rights and rights to advancement" are "legally quite distinct": *Advanced Mining Systems v. Fricke* (Del. Ch. 1992).
  .dec "145e.may-not-must" (dgcl "145" "(e)" "may be paid by the corporation in advance of the final disposition of such action, suit or proceeding")
    "The company promised to pay in advance. The law only allows it, and a promise of indemnity does not include it."
    (·.promise = .advance),
  -- "Final disposition" means "the final, non-appealable conclusion to that proceeding": *Sun-Times Media Group v. Black* (Del. Ch. 2008).
  .dec "145e.not-over" (dgcl "145" "(e)" "in advance of the final disposition of such action, suit or proceeding")
    "The case is not over for good. An appeal still counts as part of it." (·.overForGood = false),
  -- For a former officer, *Homestore v. Tafeen* (Del. 2005) looked at the bylaw, which asked for no promise.
  .split "145e.repay" (dgcl "145" "(e)"
      "upon receipt of an undertaking by or on behalf of such director or officer to repay such amount if it shall ultimately be determined that such person is not entitled to be indemnified")
    "The person promised to repay if no indemnity is due in the end. Someone who left office need not, unless the clause asks for it."
    (fun a => a.promisedToRepay = some true ∨ (a.leftOffice = true ∧ a.clauseAsksPromise = some false))
    (fun a => a.promisedToRepay = some false ∧ (a.leftOffice = false ∨ a.clauseAsksPromise = some true))
    (by rintro a ⟨h1, h2⟩ (h | ⟨h3, h4⟩) <;> simp_all),
  .attested "145e.costs" (dgcl "145" "(e)" "Expenses (including attorneys’ fees) incurred by an officer or director of the corporation in defending")
    "These are reasonable costs of the kind that the promise covers, such as those of defending the case." (·.costsCovered)
]

inductive CostsCourt where
  /-- The Delaware Court of Chancery. -/
  | chancery
  /-- Another court of the State of Delaware, such as the Superior Court. -/
  | otherDelawareCourt
  /-- A federal court, a court of another state, or arbitration. -/
  | elsewhere
deriving DecidableEq, Repr

/-- Somebody sues the company to be paid legal costs, in advance or at the end. Is this the right court? Whether the claim is good is for
`advance-claim`, `indemnity` and `defense-won-duties`. -/
structure CostsSuitCourt where
  court : CostsCourt
deriving DecidableEq, Repr

def costsSuitCourtRules : List (Rule CostsSuitCourt) := [
  -- The text does not say whether it binds the courts of others.
  .split "145k.court" (dgcl "145" "(k)"
      "The Court of Chancery is hereby vested with exclusive jurisdiction to hear and determine all actions for advancement of expenses or indemnification")
    "The suit is in the Court of Chancery. No other court of Delaware may hear it." (·.court = .chancery) (·.court = .otherDelawareCourt)
    (fun _ h h' => by simp [h] at h')
]

/-- Insurance for directors and officers. It may cover even what the company could not repay itself. For a captive see `captive-policy`. -/
structure DirectorInsurance where
  /-- Everybody covered is or was a director, officer, employee or agent, here or elsewhere at the company's request. -/
  covered : Bool
  /-- It covers claims made against them because of that role. -/
  forThatRole : Bool
deriving DecidableEq, Repr

def directorInsuranceRules : List (Rule DirectorInsurance) := [
  -- The law grants a power here and forbids nothing: other insurance is a question, not a no.
  .split "145g.insurance" (dgcl "145" "(g)"
      "whether or not the corporation would have the power to indemnify such person against such liability under this section")
    "The insurance covers the company's own people for claims about their role, even where the company could not pay them itself."
    (fun i => i.covered = true ∧ i.forThatRole = true)
]

/-- A person had a right to legal costs under §145. Can the heirs or the executor claim it, or the person after leaving office? -/
structure CostsForHeirs where
  /-- The claim is made by the person, now out of office, or by the heirs, the executor or the administrator. -/
  personOrEstate : Bool
  /-- The person would have the right if still alive and in office. See `indemnity`, `defense-won-duties` and `advance-claim`. -/
  hadTheRight : Option Bool
  /-- The clause, contract or vote that granted the right says that it ends in the case at hand: with the office, if the person claims; with
  death, if the heirs do. -/
  saysItEnds : Option Bool
deriving DecidableEq, Repr

def costsForHeirsRules : List (Rule CostsForHeirs) := [
  .attested "145j.right" (dgcl "145" "(j)" "The indemnification and advancement of expenses provided by, or granted pursuant to, this section")
    "There is a right to costs to begin with." (·.hadTheRight),
  .split "145j.heirs" (dgcl "145" "(j)"
      "continue as to a person who has ceased to be a director, officer, employee or agent and shall inure to the benefit of the heirs, executors and administrators of such a person")
    "The person or their heirs, executors or administrators claim it. The law is silent on others, such as an insurer." (·.personOrEstate = true),
  .attested "145j.not-ended" (dgcl "145" "(j)" "unless otherwise provided when authorized or ratified")
    "Nothing said, when the right was granted, that it ends with the office or with death." (·.saysItEnds.map (!·))
]

/-! ## §146: promising a stockholder vote -/

/-- Can the company promise to put a matter to its stockholders even if the board changes its mind? Whether the promise is fair to the
stockholders in other ways (duties of the directors) is not looked at. -/
structure PromiseToSubmit where
  /-- The board has approved the matter itself, or does so together with the promise. -/
  boardApproved : Option Bool
deriving DecidableEq, Repr

def promiseToSubmitRules : List (Rule PromiseToSubmit) := [
  .confirmed "146.promise" (dgcl "146" ""
      "whether or not the board of directors determines at any time subsequent to approving such matter that such matter is no longer advisable and recommends that the stockholders reject or vote against the matter")
    "The board approved the matter first. It may turn against it later, and the vote is still held." (·.boardApproved)
]

/-! ## §§101, 103(d), 106: who forms a corporation, and from which day it exists -/

inductive IncorporatorKind where
  | individual
  /-- A partnership, an association or a corporation, from anywhere. -/
  | entity
  /-- Anything else, such as a trust: whether it is a "person" is left open. -/
  | another
deriving DecidableEq, Repr

/-- Who signs the certificate of incorporation. How many sign and where they live makes no difference. -/
structure Incorporators where
  signers : List IncorporatorKind
deriving DecidableEq, Repr

def incorporatorRules : List (Rule Incorporators) := [
  .split "101a.incorporator" (dgcl "101" "(a)"
      "Any person, partnership, association or corporation, singly or jointly with others, and without regard to such person’s or entity’s residence, domicile or state of incorporation, may incorporate or organize a corporation")
    "At least one person or company forms the corporation. One is enough, from anywhere."
    (fun i => i.signers ≠ [] ∧ .another ∉ i.signers) (fun i => i.signers = []) (fun _ h h' => h'.1 h)
]

/-- Where a corporation comes from. An entity that turned into a Delaware corporation counts as existing since it was first formed. -/
inductive CorporateOrigin where
  | newlyFormed
  /-- Another entity, such as an LLC or a corporation from another state, converted into it (§265). `firstFormed`: day that entity was first formed. -/
  | converted (firstFormed : Day)
  /-- An entity from another country became a Delaware corporation (§388). `firstFormed`: day that entity was first formed. -/
  | fromAbroad (firstFormed : Day)
deriving DecidableEq, Repr

/-- Did the corporation already exist on a certain day? Whether it still did, after a dissolution or a lost charter, is not looked at. -/
structure CorporateBirth where
  /-- Day the certificate of incorporation was filed. -/
  filed : Event
  /-- The certificate itself gives a later day on which it takes effect, at most 90 days after the filing. If that day was changed before
  it came, the last one. Not for a certificate that was called off before that day. -/
  effectiveLater : Option Day := none
  /-- Left out, the answer assumes that the corporation was newly formed. -/
  origin : CorporateOrigin := .newlyFormed
  /-- The day the question is about. -/
  on : Day
deriving DecidableEq, Repr

/-- No later day, or one within 90 days after the filing. -/
def CorporateBirth.LateDayAllowed (b : CorporateBirth) : Prop := ∀ f ∈ b.filed.day?, ∀ d ∈ b.effectiveLater, f.until d ≤ 90
deriving Decidable

namespace CorporateBirth
def convertedFrom? (b : CorporateBirth) : Option Day := match b.origin with | .converted d => some d | _ => none
def abroadSince? (b : CorporateBirth) : Option Day := match b.origin with | .fromAbroad d => some d | _ => none
end CorporateBirth

def corporateBirthRules : List (Rule CorporateBirth) := [
  -- For an entity that existed before, it is enough that the filing was made at all: the next two rules look at the day.
  (Rule.dec "106.exists" (dgcl "106" "" "shall, from the date of such filing, be and constitute a body corporate")
    "The certificate of incorporation had been filed by that day."
    (fun b => ∃ d ∈ b.filed.day?, d ≤ b.on ∨ b.origin ≠ .newlyFormed)).dated (·.filed),
  .dec "265d.existence" (dgcl "265" "(d)" "the existence of the corporation shall be deemed to have commenced on the date the other entity commenced its existence")
    "If another entity converted into the corporation, that entity had been formed by that day." (fun b => ∀ d ∈ b.convertedFrom?, d ≤ b.on),
  .dec "388d.existence" (dgcl "388" "(d)"
      "the existence of the corporation shall be deemed to have commenced on the date the non-United States entity commenced its existence in the jurisdiction in which the non-United States entity was first formed")
    "If the corporation came from another country, it had been formed there by that day." (fun b => ∀ d ∈ b.abroadSince?, d ≤ b.on),
  -- On the day itself, the hour decides.
  (Rule.split "103d.later" (dgcl "103" "(d)" "Any instrument may provide that it is not to become effective until a specified time subsequent to the time it is filed")
    "If the certificate gives a later day for taking effect, that day had come."
    (fun b => ∀ d ∈ b.effectiveLater, d < b.on) (fun b => b.origin = .newlyFormed ∧ ∃ d ∈ b.effectiveLater, b.on < d)
    (fun _ ⟨_, d, hd, h⟩ h' => by have := h' d hd; simp only [Day.lt_def] at *; omega)).when (·.LateDayAllowed),
  -- What becomes of a certificate that names a day too far away is not said.
  .split "103d.birth-ninety-days" (dgcl "103" "(d)" "such time shall not be later than a time on the ninetieth day after the date of its filing")
    "The later day is within 90 days after the filing." (·.LateDayAllowed)
]

/-- Could the corporation still do business on a certain day? Whether it had been formed by then is for `corporate-birth`. A company that has
ended goes on for three years, only to settle its affairs (§278): see `winding-up-act`. -/
structure CorporateLife where
  /-- The day the question is about. -/
  on : Day
  /-- The day on which the charter says that the corporation ends. Leave it out only if somebody has read the charter and it names none. -/
  endDate : Option Day
  /-- By that day it had been dissolved, had merged into another company, had become another kind of entity (§266), had moved to another country without
  staying a Delaware corporation (§390), or had lost its charter, and this has not been undone. -/
  endedOtherwise : Option Bool
deriving DecidableEq, Repr

def corporateLifeRules : List (Rule CorporateLife) := [
  -- Whether the corporation still exists on the day named is not said.
  .split "102b5.end" (dgcl "102" "(b)(5)"
      "A provision limiting the duration of the corporation’s existence to a specified date; otherwise, the corporation shall have perpetual existence")
    "The end date in the charter had not come. Without such a date, the corporation has no end."
    (fun c => ∀ d ∈ c.endDate, c.on < d) (fun c => ∃ d ∈ c.endDate, d < c.on)
    (fun _ ⟨d, hd, h⟩ h' => by have := h' d hd; simp only [Day.lt_def] at *; omega),
  .attested "122.not-ended" (dgcl "122" "(1)" "Have perpetual succession by its corporate name")
    "It had not ended in another way: by a dissolution, a merger into another company, a conversion, a move abroad, or by losing its charter." (·.endedOtherwise.map (!·))
]

/-! ## §102: what the certificate of incorporation says -/

inductive ClassTerms where
  /-- The certificate states the rights and limits of the class. -/
  | stated
  /-- The certificate expressly lets the board fix them. -/
  | leftToBoard
  | silent
deriving DecidableEq, Repr

structure CharterClass where
  shares : Nat
  /-- The certificate gives the par value, or says that the shares have none. -/
  parStated : Bool
  terms : ClassTerms := .stated
deriving DecidableEq, Repr

/-- The clauses that §102(d) treats differently, and all others. -/
inductive CharterClause where
  | name | registeredOffice | incorporator | firstDirectors | compromise | duration | exculpation
  /-- The classes, the number of shares and their par value. -/
  | authorizedStock
  | other
deriving DecidableEq, Repr

/-- A clause whose effect depends on something outside the certificate, such as a date, a price or a decision. -/
structure OutsideFact where
  clause : CharterClause
  /-- The certificate says clearly and explicitly how that fact works on the clause. -/
  clear : Option Bool
deriving DecidableEq, Repr

/-- A clause that frees directors or officers from paying damages. The five fields on liability say what the text keeps. Whoever does the
board's work under the charter counts as a director. -/
structure ExculpationClause where
  directors : Bool
  officers : Bool
  /-- The clause goes "as far as the law allows", so it keeps what the law keeps. -/
  asLawAllows : Bool
  keepsLoyalty : Bool := false
  keepsBadFaith : Bool := false
  /-- Unlawful dividends and stock purchases, §174. -/
  keepsDividends : Bool := false
  keepsImproperBenefit : Bool := false
  /-- Claims of the corporation itself, or in its name, against officers. -/
  keepsCompanyClaims : Bool := false
  /-- Among officers, the clause covers only those whom the law deems to have accepted service in Delaware
  (10 Del. C. §3114(b)): the top executives, broadly. -/
  onlyTopOfficers : Option Bool := none
  /-- The clause also claims to cover conduct from before it took effect. -/
  reachesBack : Bool := false
deriving DecidableEq, Repr

/-- The certificate of incorporation, as it is about to be filed. For a company with stock, unless `saysNoStock` is entered. -/
structure CharterFiling where
  /-- The words of the name, in lower case and without punctuation: "Acme Robotics, Inc." is `["acme", "robotics", "inc"]`. -/
  nameWords : List String
  /-- The name has another abbreviation of the words listed in the statute, or a foreign word of the same kind (GmbH), written in roman letters. -/
  otherCompanyWord : Option Bool
  /-- If the name has "PBC": it is a public benefit corporation, and the heading of the certificate says so (see `benefit-charter`). For such a company "PBC"
  or "P.B.C." is enough. Enter it as `pbc`. -/
  benefitCorporation : Option Bool := none
  /-- The Division of Corporations waived the need for such a word. Who may ask for that: `name-waiver`. -/
  nameWaiver : Bool := false
  /-- The name can be told apart from the names on the state's records, or the state waived this, or the holder of the name agreed
  in a signed paper filed with the state. The consent of a Delaware corporation that already bears the name does not help; the consent
  of whoever only reserved it does. -/
  nameFree : Option Bool
  /-- §395 allows the word "trust" in this name. -/
  trustAllowed : Option Bool := none
  /-- The word "bank" is allowed: the company is a bank or related to one, or the word clearly does not refer to banking. -/
  bankAllowed : Option Bool := none
  /-- Street, number, city, county and postal code of the registered office, in Delaware (§131(c)). -/
  officeAddress : Bool
  agentNamed : Bool
  /-- The purpose is stated. "Any lawful act or activity" is enough. -/
  purpose : Bool
  /-- The planned business is lawful, and no other law of Delaware keeps a corporation of this kind from it. -/
  purposeLawful : Option Bool
  /-- Only for a company with members instead of stock: the certificate says that the company may not issue stock. If this is left out, the
  answer is for a company with stock. If it is entered, leave out the total number of shares and enter no classes. -/
  saysNoStock : Option Bool := none
  /-- The total number of shares that the certificate states. -/
  totalShares : Option Nat
  classes : List CharterClass
  /-- Name and mailing address of each incorporator. -/
  incorporators : Bool
  /-- The certificate ends the powers of the incorporators on filing. -/
  incorporatorsLeave : Bool
  /-- Names and mailing addresses of the first directors. -/
  directorsNamed : Bool
  outsideFacts : List OutsideFact := []
  exculpation : Option ExculpationClause
  /-- If the certificate has the clause on compromises with creditors: it copies the statute word for word. -/
  compromiseVerbatim : Option Bool := none
  /-- A clause makes a stockholder pay the costs of the corporation or of another party in an internal corporate claim (§115),
  even one against the stockholder, or in any other suit brought as a stockholder. -/
  shiftsFees : Bool
  /-- Every other clause fits Delaware law. A clause that no stockholder may ever see the books does not, for example. `documents` compares the
  most common clauses with the law. `null`: nobody has checked. -/
  otherClausesLawful : Option Bool
deriving DecidableEq, Repr

namespace CharterFiling

/-- The words in the statute, and four usual abbreviations. -/
def companyWords : List String := ["association", "company", "corporation", "club", "foundation", "fund", "incorporated",
  "institute", "society", "union", "syndicate", "limited", "co", "corp", "inc", "ltd"]

def HasCompanyWord (c : CharterFiling) : Prop := ∃ w ∈ c.nameWords, w ∈ companyWords
deriving Decidable
/-- §362(c): "PBC" is as good as a company word, for a public benefit corporation. `none`: nobody said whether it is one. -/
def pbcCounts (c : CharterFiling) : Option Bool := if "pbc" ∈ c.nameWords then c.benefitCorporation else some false
/-- "Or any variation thereof": every word with "bank" in it, such as "seedbank" or "banking". Whether it matters is `bankAllowed`. -/
def SaysBank (c : CharterFiling) : Prop := ∃ w ∈ c.nameWords, ['b', 'a', 'n', 'k'] <:+: w.toList
instance (c : CharterFiling) : Decidable c.SaysBank := by unfold SaysBank; infer_instance

end CharterFiling

def charterFilingRules : List (Rule CharterFiling) := [
  .split "102a1.company-word" (dgcl "102" "(a)(1)"
      "shall contain 1 of the words “association,” “company,” “corporation,” “club,” “foundation,” “fund,” “incorporated,” “institute,” “society,” “union,” “syndicate,” or “limited,” (or abbreviations thereof, with or without punctuation)")
    "The name has a word such as Corporation, Company, Incorporated or Limited, or its abbreviation."
    (fun c => c.HasCompanyWord ∨ c.otherCompanyWord = some true ∨ c.nameWaiver = true ∨ c.pbcCounts = some true)
    (fun c => ¬ c.HasCompanyWord ∧ c.otherCompanyWord = some false ∧ c.nameWaiver = false ∧ c.pbcCounts = some false)
    (fun _ ⟨h1, h2, h3, h4⟩ h => by simp [h1, h2, h3, h4] at h),
  .attested "102a1.free" (dgcl "102" "(a)(1)"
      "shall be such as to distinguish it upon the records in the office of the Division of Corporations in the Department of State from the names that are reserved on such records")
    "Someone checked the state's records, and the name is not taken." (·.nameFree),
  (Rule.attested "102a1.trust" (dgcl "102" "(a)(1)" "except as permitted by § 395 of this title, shall not contain the word “trust,”")
    "The name does not say \"trust\", unless §395 allows it." (·.trustAllowed)).when ("trust" ∈ ·.nameWords),
  (Rule.attested "102a1.bank" (dgcl "102" "(a)(1)" "shall not contain the word “bank,” or any variation thereof, except for the name of a bank")
    "The name does not say \"bank\", unless the company is one or the word clearly means something else." (·.bankAllowed)).when
      (·.SaysBank),
  .dec "102a2.registered-office" (dgcl "102" "(a)(2)"
      "The address (which shall be stated in accordance with § 131(c) of this title) of the corporation’s registered office in this State, and the name of its registered agent at such address")
    "It gives the full address of the registered office in Delaware and the name of the agent there."
    (fun c => c.officeAddress = true ∧ c.agentNamed = true),
  .dec "102a3.purpose" (dgcl "102" "(a)(3)" "The nature of the business or purposes to be conducted or promoted.")
    "It states a purpose. \"Any lawful act or activity\" is enough." (·.purpose = true),
  .attested "101b.lawful" (dgcl "101" "(b)"
      "to conduct or promote any lawful business or purposes, except as may otherwise be provided by the Constitution or other law of this State")
    "The planned business is lawful, and open to a corporation." (·.purposeLawful),
  -- Shares or classes of stock beside a clause that there is no stock: the two do not fit together.
  .split "102a4.no-stock" (dgcl "102" "(a)(4)"
      "In the case of nonstock corporations, the fact that they are not authorized to issue capital stock shall be stated in the certificate of incorporation.")
    "The certificate of a company without stock says that it may not issue stock."
    (fun c => c.saysNoStock = none ∨ (c.saysNoStock = some true ∧ c.classes = [] ∧ c.totalShares = none)) (·.saysNoStock = some false) (fun _ h h' => by simp [h] at h'),
  (Rule.dec "102a4.shares" (dgcl "102" "(a)(4)"
      "the total number of shares of all classes of stock which the corporation shall have authority to issue and the number of shares of each class")
    "It states the total number of shares, and the classes add up to it."
    (fun c => c.classes ≠ [] ∧ c.totalShares = some (c.classes.map (·.shares)).sum)).when (·.saysNoStock = none),
  (Rule.dec "102a4.par" (dgcl "102" "(a)(4)"
      "shall specify each class the shares of which are to be without par value and each class the shares of which are to have par value and the par value of the shares of each such class")
    "For each class it gives the par value, or says that there is none." (fun c => ∀ k ∈ c.classes, k.parStated = true)).when (·.saysNoStock = none),
  -- The certificate must state only the rights that it wants to fix, so silence is a question and not a breach.
  (Rule.split "102a4.class-terms" (dgcl "102" "(a)(4)"
      "a statement of the designations and the powers, preferences and rights, and the qualifications, limitations or restrictions thereof, which are permitted by § 151 of this title in respect of any class or classes of stock")
    "With several classes, it states the rights of each, or expressly lets the board fix them."
    (fun c => c.classes.length ≤ 1 ∨ ∀ k ∈ c.classes, k.terms ≠ .silent)).when (·.saysNoStock = none),
  .dec "102a5.incorporator" (dgcl "102" "(a)(5)" "The name and mailing address of the incorporator or incorporators")
    "It gives the name and mailing address of each incorporator." (·.incorporators = true),
  .dec "102a6.first-directors" (dgcl "102" "(a)(6)"
      "If the powers of the incorporator or incorporators are to terminate upon the filing of the certificate of incorporation, the names and mailing addresses of the persons who are to serve as directors")
    "If the incorporators step down on filing, it names the first directors and gives their addresses."
    (fun c => c.incorporatorsLeave = true → c.directorsNamed = true),
  .dec "102b2.verbatim" (dgcl "102" "(b)(2)" "The following provisions, in haec verba")
    "The clause on compromises with creditors, if there is one, copies the statute word for word."
    (·.compromiseVerbatim ≠ some false),
  .dec "102b7.loyalty" (dgcl "102" "(b)(7)(i)"
      "A director or officer for any breach of the director’s or officer’s duty of loyalty to the corporation or its stockholders")
    "Directors and officers stay liable for disloyalty."
    (fun c => ∀ x ∈ c.exculpation, x.asLawAllows = true ∨ x.keepsLoyalty = true),
  .dec "102b7.bad-faith" (dgcl "102" "(b)(7)(ii)"
      "A director or officer for acts or omissions not in good faith or which involve intentional misconduct or a knowing violation of law")
    "Directors and officers stay liable for bad faith and for knowingly breaking the law."
    (fun c => ∀ x ∈ c.exculpation, x.asLawAllows = true ∨ x.keepsBadFaith = true),
  .dec "102b7.dividends" (dgcl "102" "(b)(7)(iii)" "A director under § 174 of this title")
    "Directors stay liable for unlawful dividends and stock purchases."
    (fun c => ∀ x ∈ c.exculpation, x.directors = true → x.asLawAllows = true ∨ x.keepsDividends = true),
  .dec "102b7.improper-benefit" (dgcl "102" "(b)(7)(iv)"
      "A director or officer for any transaction from which the director or officer derived an improper personal benefit")
    "Directors and officers stay liable for improper personal benefits."
    (fun c => ∀ x ∈ c.exculpation, x.asLawAllows = true ∨ x.keepsImproperBenefit = true),
  .dec "102b7.company-claims" (dgcl "102" "(b)(7)(v)" "An officer in any action by or in the right of the corporation")
    "Officers stay liable when the claim is the corporation's own."
    (fun c => ∀ x ∈ c.exculpation, x.officers = true → x.asLawAllows = true ∨ x.keepsCompanyClaims = true),
  -- Whether a clause that names all officers is void for the others or simply does not reach them is unclear.
  .split "102b7.top-officers" (dgcl "102" "(b)(7)"
      "All references in this paragraph (b)(7) to an officer shall mean only a person who at the time of an act or omission as to which liability is asserted is deemed to have consented to service")
    "Among officers, only the top executives are freed from damages."
    (fun c => ∀ x ∈ c.exculpation, x.officers = true → x.asLawAllows = true ∨ x.onlyTopOfficers = some true),
  .dec "102b7.not-backward" (dgcl "102" "(b)(7)"
      "No such provision shall eliminate or limit the liability of a director or officer for any act or omission occurring prior to the date when such provision becomes effective.")
    "The clause does not cover conduct from before it took effect." (fun c => ∀ x ∈ c.exculpation, x.reachesBack = false),
  .dec "102d.fixed-clauses" (dgcl "102" "(d)"
      "Except for provisions included pursuant to paragraphs (a)(1), (a)(2), (a)(5), (a)(6), (b)(2), (b)(5), (b)(7) of this section, and provisions included pursuant to paragraph (a)(4) of this section specifying the classes, number of shares, and par value of shares")
    "The name, the number of shares and the other basic clauses do not depend on facts outside the certificate."
    (fun c => ∀ f ∈ c.outsideFacts, f.clause = .other),
  .split "102d.clear" (dgcl "102" "(d)" "provided that the manner in which such facts shall operate upon the provision is clearly and explicitly set forth therein")
    "Where a clause depends on an outside fact, the certificate says clearly how."
    (fun c => ∀ f ∈ c.outsideFacts, f.clear = some true) (fun c => ∃ f ∈ c.outsideFacts, f.clear = some false)
    (fun _ ⟨f, hf, h⟩ h' => by simp [h' f hf] at h),
  .attested "102b1.other-clauses" (dgcl "102" "(b)(1)" "if such provisions are not contrary to the laws of this State")
    "No other clause contradicts Delaware law." (·.otherClausesLawful),
  -- §114(b)(2): not for companies without stock.
  (Rule.dec "102f.fees" (dgcl "102" "(f)"
      "The certificate of incorporation may not contain any provision that would impose liability on a stockholder for the attorneys’ fees or expenses of the corporation or any other party in connection with an internal corporate claim")
    "It does not make stockholders pay the costs of others in internal corporate claims, or in suits they bring as stockholders." (·.shiftsFees = false)).when (·.saysNoStock = none)
]

inductive NameWaiverGround where
  /-- The company signs and files a certificate on its total assets (§503(i)). `statedAssets`: the amount in it, in dollars. -/
  | bigCompany (statedAssets : Option Nat)
  /-- A nonprofit company without stock that is also an association of professionals. -/
  | professionals
  | noneOfThese
deriving DecidableEq, Repr

def NameWaiverGround.enough : NameWaiverGround → Option Bool
  | .bigCompany statedAssets => statedAssets.map (10000000 ≤ ·)
  | .professionals => some true
  | .noneOfThese => some false

/-- May a company ask the state for a name without "Inc.", "Company" or a word like them? A yes means that it may ask. The state may still refuse. -/
structure NameWaiver where
  ground : NameWaiverGround
  /-- The name is that of a person, or could be taken for one, such as "Mary Smith". The state decides this. -/
  looksLikePerson : Option Bool
deriving DecidableEq, Repr

def nameWaiverRules : List (Rule NameWaiver) := [
  .attested "102a1.waiver" (dgcl "102" "(a)(1)" "a certificate stating that its total assets, as defined in § 503(i) of this title, are not less than $10,000,000")
    "The company certifies total assets of at least $10 million, or it is a nonprofit association of professionals without stock." (·.ground.enough),
  .attested "102a1.person-name" (dgcl "102" "(a)(1)" "unless it determines that such name is, or might otherwise appear to be, that of a natural person")
    "The name is not that of a person and cannot be taken for one." (·.looksLikePerson.map (!·))
]

/-- A stockholder claims the right to buy part of a new issue of stock, to keep the same percentage. -/
structure PreemptiveClaim where
  /-- The certificate of incorporation expressly grants the right for this issue. -/
  inCharter : Bool
  /-- The right existed on July 3, 1967, and was never ended. -/
  since1967 : Bool := false
  /-- A contract with the corporation, such as an investors' rights agreement, grants it. -/
  inContract : Bool
deriving DecidableEq, Repr

/-- `defective` means that the stockholder has no such right. The text speaks only of the certificate; whether a contract is
enough is left to counsel. -/
def preemptiveClaimRules : List (Rule PreemptiveClaim) := [
  .split "102b3.preemptive" (dgcl "102" "(b)(3)"
      "No stockholder shall have any preemptive right to subscribe to an additional issue of stock or to any security convertible into such stock unless, and except to the extent that, such right is expressly granted to such stockholder in the certificate of incorporation.")
    "The charter expressly gives the stockholder a right to buy part of a new issue."
    (fun c => c.inCharter = true ∨ c.since1967 = true)
    (fun c => c.inCharter = false ∧ c.since1967 = false ∧ c.inContract = false) (fun _ ⟨h1, h2, _⟩ h => by simp [h1, h2] at h)
]

/-- Somebody asks a stockholder to pay a debt of the corporation. -/
structure DebtClaim where
  /-- The certificate makes stockholders liable, to this extent and on these conditions. -/
  inCharter : Bool
  /-- The stockholder is liable because of personal conduct, such as a guarantee or a fraud. -/
  ownConduct : Option Bool
  /-- The stockholder's shares are not fully paid, or the corporation was dissolved and the stockholder got money from it. Creditors
  may then have a claim: see `unpaid-share-claim` (§162) and `stockholder-clawback` (§282). -/
  unpaidOrPaidOut : Option Bool := none
deriving DecidableEq, Repr

/-- `defective` means that the stockholder owes nothing. -/
def debtClaimRules : List (Rule DebtClaim) := [
  .split "102b6.debts" (dgcl "102" "(b)(6)"
      "the stockholders of a corporation shall not be personally liable for the payment of the corporation’s debts except as they may be liable by reason of their own conduct or acts")
    "The stockholder must pay the corporation's debt because the charter says so, or because of the stockholder's own acts."
    (fun c => c.inCharter = true ∨ c.ownConduct = some true)
    (fun c => c.inCharter = false ∧ c.ownConduct = some false ∧ c.unpaidOrPaidOut = some false)
    (fun _ ⟨h1, h2, _⟩ h => by simp [h1, h2] at h)
]

/-- For whom a name may be reserved. -/
inductive NameApplicant where
  /-- Somebody who plans to form a Delaware corporation with this name. -/
  | founder
  /-- A Delaware corporation, or a foreign one registered there, that plans to change its name. -/
  | changingName
  /-- A foreign corporation that plans to register in Delaware under this name. -/
  | foreignCompany
  /-- Somebody who plans to form a foreign corporation and register it in Delaware under this name. -/
  | founderOfForeignCompany
  /-- Anybody else, such as somebody who only wants to sell the name. -/
  | another
deriving DecidableEq, Repr

inductive NameUser where
  /-- Whoever reserved it, or the company for which it was reserved. -/
  | applicant
  /-- Somebody who took the reservation over. `noticeFiled`: a notice of the transfer was filed with the state. The applicant signed it, and it
  names the reservation and gives the new holder's name and address. -/
  | transferee (noticeFiled : Option Bool)
deriving DecidableEq, Repr

/-- Is a company name reserved for somebody on a certain day? For a new company, a change of name, or a foreign company that registers in Delaware. -/
structure NameHold where
  reserved : Day
  /-- For whom it was reserved. `null`: not known. -/
  applicant : Option NameApplicant
  /-- The applicant signed the application. It says which of these the applicant is, the name wanted, and the applicant's name and address. The
  same goes for each renewal. -/
  applicationComplete : Option Bool
  /-- Days on which each renewal was filed, in order. -/
  renewals : List Day := []
  /-- Only if there was a renewal: the first applicant asked for each of them. If somebody asked who had taken the name over, enter `null`: the law
  speaks only of "the same applicant". -/
  renewedBySameApplicant : Option Bool := none
  /-- Who wants to use the name. If this is left out, the answer assumes that it is the applicant. -/
  usedBy : NameUser := .applicant
  /-- Day a signed notice was filed that cancels the reservation. If this is left out, the answer assumes that there was none. -/
  cancelled : Event := .never
  /-- The day on which the name must still be held. -/
  neededOn : Day
deriving DecidableEq, Repr

namespace NameHold
/-- Whether the 120th day after the reservation is inside the period is unclear, so that day is a gap. -/
def Within (h : NameHold) (periods : Nat) (d : Day) : Prop :=
  h.reserved ≤ d ∧ h.reserved.until d < 120 * periods
deriving Decidable
def Beyond (h : NameHold) (periods : Nat) (d : Day) : Prop :=
  d < h.reserved ∨ (120 * periods : Int) < h.reserved.until d
deriving Decidable
end NameHold

def nameHoldRules : List (Rule NameHold) := [
  .split "102e.120-days" (dgcl "102" "(e)" "the Secretary shall reserve the name for the use of the applicant for a period of 120 days")
    "The day falls within 120 days of the reservation, plus 120 days for each renewal."
    (fun h => h.Within (h.renewals.length + 1) h.neededOn) (fun h => h.Beyond (h.renewals.length + 1) h.neededOn)
    (fun _ h h' => by simp only [NameHold.Within, NameHold.Beyond, Day.le_def, Day.lt_def] at *; omega),
  .split "102e.renewed-in-time" (dgcl "102" "(e)"
      "The same applicant may renew for successive 120-day periods a reservation of a specified name by filing with the Secretary of State, prior to the expiration of such reservation (or renewal thereof)")
    "Each renewal was filed before the current 120 days ran out."
    (fun h => ∀ r ∈ h.renewals.zipIdx, h.Within (r.2 + 1) r.1) (fun h => ∃ r ∈ h.renewals.zipIdx, h.Beyond (r.2 + 1) r.1)
    (fun _ ⟨r, hr, h⟩ h' => by have := h' r hr; simp only [NameHold.Within, NameHold.Beyond, Day.le_def, Day.lt_def] at *; omega),
  .split "102e.applicant" (dgcl "102" "(e)(1)" "Any person intending to incorporate or organize a corporation with that name under this chapter or contemplating such incorporation or organization")
    "The name was reserved for a company to be formed, a company that changes its name, or a foreign company that is to register."
    (fun h => ∃ a ∈ h.applicant, a ≠ .another) (·.applicant = some .another) (fun _ h ⟨a, ha, h'⟩ => by simp_all),
  .attested "102e.application" (dgcl "102" "(e)" "specifying the name to be reserved and the name and address of the applicant")
    "The signed application says for whom the name is, which name, and who applies." (·.applicationComplete),
  (Rule.attested "102e.same-applicant" (dgcl "102" "(e)" "The same applicant may renew for successive 120-day periods a reservation of a specified name")
    "The same applicant asked for each renewal." (·.renewedBySameApplicant)).when (·.renewals ≠ []),
  .split "102e.transfer" (dgcl "102" "(e)"
      "The right to the exclusive use of a reserved name may be transferred to any other person by filing in the office of the Secretary of State a notice of the transfer")
    "If somebody else uses the name, a signed notice of the transfer was filed with the state."
    (fun h => h.usedBy = .applicant ∨ h.usedBy = .transferee (some true)) (·.usedBy = .transferee (some false)) (fun _ h h' => by simp [h] at h'),
  (Rule.split "102e.cancelled" (dgcl "102" "(e)" "The reservation of a specified name may be cancelled by filing with the Secretary of State a notice of cancellation")
    "The reservation had not been cancelled by that day."
    (fun h => ∀ c ∈ h.cancelled.day?, h.neededOn < c) (fun h => ∃ c ∈ h.cancelled.day?, c < h.neededOn)
    (fun _ ⟨c, hc, h⟩ h' => by have := h' c hc; simp only [Day.lt_def] at *; omega)).dated (·.cancelled)
]

/-! ## §§102(b)(2), 302: a compromise with creditors -/

/-- Is a creditor bound by a compromise that others accepted, under the clause of §102(b)(2) in the charter? Enter one class of creditors at a
time. The same rule holds for a compromise with stockholders. Not for bankruptcy. -/
structure CreditorCompromise where
  /-- The charter contains the clause of §102(b)(2), word for word. -/
  clauseInCharter : Option Bool
  /-- The clause was in the charter when this creditor became one. A clause added later binds only later creditors (§302(a)). -/
  clauseCameFirst : Option Bool
  /-- A court ordered the meeting of the creditors. -/
  courtMeeting : Option Bool
  /-- All creditors of the class, also those who did not vote. -/
  creditors : Nat
  inFavor : Nat
  /-- What the company owes to all of them. -/
  owed : Nat
  /-- What it owes to those in favour. -/
  owedToThoseInFavor : Nat
  /-- The court approved the result. `null`: not yet. -/
  courtApproved : Option Bool
deriving DecidableEq, Repr

def creditorCompromiseRules : List (Rule CreditorCompromise) := [
  .attested "102b2.clause" (dgcl "102" "(b)(2)" "The following provisions, in haec verba")
    "The charter has the clause. Without it, nobody is bound by what the others accept." (·.clauseInCharter),
  .confirmed "302a.clause-first" (dgcl "302" "(a)"
      "all persons who become creditors or stockholders of such corporation after such amendment shall be deemed to have become such creditors or stockholders subject in all respects to that provision")
    "The clause was already in the charter when this creditor became one." (·.clauseCameFirst),
  .attested "102b2.meeting" (dgcl "102" "(b)(2)" "order a meeting of the creditors or class of creditors")
    "The court ordered the meeting." (·.courtMeeting),
  .dec "102b2.majority" (dgcl "102" "(b)(2)" "If a majority in number representing three fourths in value of the creditors or class of creditors")
    "More than half of the creditors agree, and they hold at least three fourths of the debt."
    (fun c => c.inFavor ≤ c.creditors ∧ c.owedToThoseInFavor ≤ c.owed ∧
      c.creditors < 2 * c.inFavor ∧ 3 * c.owed ≤ 4 * c.owedToThoseInFavor),
  .attested "102b2.approved" (dgcl "102" "(b)(2)" "if sanctioned by the court to which the said application has been made, be binding on all the creditors")
    "The court approved the compromise." (·.courtApproved)
]

/-! ## §102(b)(7): protection from damages -/

/-- Does a clause in the charter protect a director or officer from paying damages? Somebody to whom the charter gives powers or duties of the
board (§141(a)) counts as a director. The clause itself is checked under `charter-filing`. -/
structure ExculpationDefense where
  /-- The claim is about what the person did as an officer, not as a director. -/
  officer : Bool
  /-- For an officer: one of those whom the law deems to have accepted service in Delaware (10 Del. C. §3114(b)): president, chief executive,
  operating, financial, legal or accounting officer, controller, treasurer, those named in SEC filings as best paid, and those who agreed
  to it in writing. Only they can be protected. `null` if unsure, or for a director. -/
  deemedServed : Option Bool
  /-- The clause covers this kind of person. -/
  clauseCovers : Bool
  /-- Day the clause took effect. `null`: the charter had none when the person acted. A clause that was repealed later still counts. -/
  clauseSince : Option Day
  /-- Day the clause was repealed, or changed so that it no longer covers this kind of person or claim. This check is not for a clause that says a
  later repeal also ends the old protection. -/
  clauseUntil : Option Day := none
  /-- Day of the act or omission. -/
  acted : Day
  /-- The claim is for money, for breach of a duty as director or officer. The clause does not stop a court order. -/
  moneyDamages : Bool
  /-- A breach of the duty of loyalty, such as putting oneself first. At a public benefit corporation, a failure to balance the interests is mostly neither this nor bad
  faith: see `benefit-good-faith`. -/
  disloyal : Option Bool
  /-- Not in good faith, intentional misconduct, or breaking the law knowingly. -/
  badFaith : Option Bool
  /-- An improper personal benefit. -/
  personalBenefit : Option Bool
  /-- A claim against a director for an unlawful dividend or buyback (§174). -/
  unlawfulPayout : Bool := false
  /-- The company itself claims, or a stockholder for it. -/
  forCompany : Option Bool
deriving DecidableEq, Repr

def exculpationDefenseRules : List (Rule ExculpationDefense) := [
  .dec "102b7.clause" (dgcl "102" "(b)(7)"
      "A provision eliminating or limiting the personal liability of a director or officer to the corporation or its stockholders for monetary damages for breach of fiduciary duty as a director or officer")
    "The charter has a clause for this kind of person, and the claim is for money."
    (fun e => e.clauseSince ≠ none ∧ e.clauseCovers = true ∧ e.moneyDamages = true),
  -- On the very day, the hour decides.
  .split "102b7.not-earlier" (dgcl "102" "(b)(7)"
      "No such provision shall eliminate or limit the liability of a director or officer for any act or omission occurring prior to the date when such provision becomes effective.")
    "The clause was in force when the person acted."
    (fun e => ∀ d ∈ e.clauseSince, d < e.acted) (fun e => ∃ d ∈ e.clauseSince, e.acted < d)
    (fun _ ⟨d, hd, h⟩ h' => by have := h' d hd; simp only [Day.lt_def] at *; omega),
  .split "102b7.repealed" (dgcl "102" "(b)(7)"
      "An amendment, repeal or elimination of such a provision shall not affect its application with respect to an act or omission by a director or officer occurring before such amendment, repeal or elimination")
    "The clause had not been repealed yet when the person acted. A later repeal takes nothing away, unless the clause says so."
    (fun e => ∀ d ∈ e.clauseUntil, e.acted < d) (fun e => ∃ d ∈ e.clauseUntil, d < e.acted)
    (fun _ ⟨d, hd, h⟩ h' => by have := h' d hd; simp only [Day.lt_def] at *; omega),
  (Rule.attested "102b7.senior-officer" (dgcl "102" "(b)(7)"
      "All references in this paragraph (b)(7) to an officer shall mean only a person who at the time of an act or omission as to which liability is asserted is deemed to have consented to service by the delivery of process to the registered agent")
    "An officer is one of the senior officers whom the law lets a charter protect." (·.deemedServed)).when (·.officer = true),
  .attested "102b7i.loyal" (dgcl "102" "(b)(7)(i)" "A director or officer for any breach of the director’s or officer’s duty of loyalty to the corporation or its stockholders")
    "It was not a breach of loyalty." (·.disloyal.map (!·)),
  .attested "102b7ii.good-faith" (dgcl "102" "(b)(7)(ii)"
      "A director or officer for acts or omissions not in good faith or which involve intentional misconduct or a knowing violation of law")
    "The person acted in good faith, without intentional misconduct." (·.badFaith.map (!·)),
  .dec "102b7iii.payout" (dgcl "102" "(b)(7)(iii)" "A director under § 174 of this title")
    "The claim is not about an unlawful dividend or buyback by a director." (fun e => e.unlawfulPayout = false ∨ e.officer = true),
  .attested "102b7iv.benefit" (dgcl "102" "(b)(7)(iv)"
      "A director or officer for any transaction from which the director or officer derived an improper personal benefit")
    "The person got no improper benefit from it." (·.personalBenefit.map (!·)),
  .split "102b7v.officer" (dgcl "102" "(b)(7)(v)" "An officer in any action by or in the right of the corporation")
    "If the person is an officer, the company is not the one that claims." (fun e => e.officer = false ∨ e.forCompany = some false)
    (fun e => e.officer = true ∧ e.forCompany = some true) (by rintro _ ⟨h1, h2⟩ (h | h) <;> simp_all)
]

/-! ## §§106 to 108: the first acts after filing -/

/-- One incorporator or director other than those who called the meeting. -/
structure FirstInvitee where
  /-- Day this person was told of the meeting, on paper or electronically. A phone call does not count: enter `"never"` if there was no more. -/
  notified : Event
  attended : Bool
  waived : Bool
deriving DecidableEq, Repr

/-- Somebody signs for an incorporator who is not available, for example a client for a paralegal. -/
structure StandIn where
  /-- The incorporator was acting for this person, as employee or agent. -/
  actedForThem : Bool
  /-- The paper says that the incorporator is not available, and why. -/
  saysWhy : Bool
  /-- It says that the incorporator was acting for this person. -/
  saysForWhom : Bool
  /-- It says that the signature or the presence is otherwise authorized and not wrongful. -/
  saysAuthorized : Bool
deriving DecidableEq, Repr

def StandIn.Complete (s : StandIn) : Prop :=
  s.actedForThem = true ∧ s.saysWhy = true ∧ s.saysForWhom = true ∧ s.saysAuthorized = true
deriving Decidable

inductive FirstActForm where
  /-- `callers`: how many incorporators or directors called the meeting. `others`: every other one, also those who were not told. -/
  | meeting (callers : Nat) (others : List FirstInvitee) (noticeComplete : Bool)
  | consent (signed : Nat)
deriving DecidableEq, Repr

/-- The first decision after filing: bylaws, directors, officers. Not checked here: quorum and votes at a meeting (for directors see
`board-act`; for incorporators the law sets none), and what was decided: the incorporators elect the directors, and the directors
elect the officers (§108(a)); only officers chosen by incorporators are asked about. The rules on calling a meeting and on notice are for the organization meeting. If directors whom the
incorporators elected meet otherwise, that is a question: check the meeting with `board-act`. -/
structure FirstAct where
  /-- Day the certificate was filed, or the later day on which it says that it takes effect (§103(d)). -/
  filed : Day
  actedOn : Day
  /-- The incorporators acted. Otherwise the directors did: those named in the certificate or elected by the incorporators. -/
  byIncorporators : Bool
  /-- The certificate names the first directors. -/
  directorsNamed : Bool
  /-- Day directors were elected, before or after this act. Needed if directors acted whom the certificate does not name. -/
  directorsElected : Event := .never
  /-- Directors had already been elected when the incorporators acted. Needed if the incorporators acted and no day is given above. -/
  alreadyElected : Option Bool := none
  /-- The act dealt with something else than bylaws. Asked only if the incorporators acted although there were directors: whether they may still adopt
  bylaws then is not settled (§109(a)). -/
  moreThanBylaws : Option Bool := none
  /-- How many incorporators, or directors, there are. -/
  members : Nat
  form : FirstActForm
  /-- Officers were chosen too, such as a president. If this is left out, the answer does not cover officers. -/
  electedOfficers : Bool := false
  /-- The certificate restricts acting without a meeting. If this is left out, the answer assumes that it does not. -/
  consentRestricted : Bool := false
  /-- Somebody signed or took part in place of an incorporator. §108(d) allows this only for incorporators, not for directors. -/
  standIn : Option StandIn := none
deriving DecidableEq, Repr

namespace FirstAct

def Reached (a : FirstAct) (i : FirstInvitee) : Prop :=
  i.attended = true ∨ i.waived = true ∨ ∃ d ∈ i.notified.day?, 2 ≤ d.until a.actedOn
deriving Decidable

def others (a : FirstAct) : List FirstInvitee := match a.form with | .meeting _ o _ => o | .consent _ => []

def RightBody (a : FirstAct) : Prop :=
  a.byIncorporators = !a.directorsNamed ∨ (a.byIncorporators = false ∧ ∃ d ∈ a.directorsElected.day?, d ≤ a.actedOn)
instance (a : FirstAct) : Decidable a.RightBody := by unfold RightBody; infer_instance

/-- §108(a) and (b) speak of a meeting of the incorporators, or of directors named in the certificate. For other directors the law
sets no such call or notice, but a meeting that some of them never heard of is in doubt. -/
def organizing (a : FirstAct) : Option Bool := if a.byIncorporators = true ∨ a.directorsNamed = true then some true else none

/-- Nobody is left out of the count. -/
def EverybodyListed (a : FirstAct) : Prop :=
  match a.form with
  | .meeting callers others _ => callers + others.length = a.members
  | .consent _ => True
def CalledByMajority (a : FirstAct) : Prop :=
  match a.form with
  | .meeting callers _ _ => callers ≤ a.members ∧ (Threshold.majority : Threshold .inOffice).Met callers ⟨a.members⟩
  | .consent _ => True
def NoticeSaysAll (a : FirstAct) : Prop :=
  match a.form with
  | .meeting _ others complete => complete = true ∨ ∀ i ∈ others, i.attended = true ∨ i.waived = true
  | .consent _ => True
def AllSigned (a : FirstAct) : Prop :=
  match a.form with
  | .meeting _ _ _ => True
  | .consent signed => a.consentRestricted = false ∧ 0 < signed ∧ signed = a.members
instance (a : FirstAct) : Decidable a.EverybodyListed := by unfold EverybodyListed; split <;> infer_instance
instance (a : FirstAct) : Decidable a.CalledByMajority := by unfold CalledByMajority; split <;> infer_instance
instance (a : FirstAct) : Decidable a.NoticeSaysAll := by unfold NoticeSaysAll; split <;> infer_instance
instance (a : FirstAct) : Decidable a.AllSigned := by unfold AllSigned; split <;> infer_instance

end FirstAct

def firstActRules : List (Rule FirstAct) := [
  .dec "106.filed-first" (dgcl "106" "" "shall, from the date of such filing, be and constitute a body corporate")
    "The corporation existed: its certificate had been filed." (fun a => a.filed ≤ a.actedOn),
  .split "108a.who-acts" (dgcl "108" "(a)"
      "an organization meeting of the incorporator or incorporators, or of the board of directors if the initial directors were named in the certificate of incorporation, shall be held")
    "The first directors acted if the certificate names them; otherwise the incorporators did, or the directors they had elected."
    (·.RightBody) (fun a => ¬ a.RightBody ∧ (if a.byIncorporators then a.moreThanBylaws = some true else a.directorsElected.day? ≠ none)) (fun _ h => h.1),
  (Rule.split "107.until-elected" (dgcl "107" "" "the incorporator or incorporators, until the directors are elected, shall manage the affairs of the corporation")
    "Incorporators did not act after directors were elected."
    (fun a => (∃ d ∈ a.directorsElected.day?, a.actedOn ≤ d) ∨ (a.directorsElected.day? = none ∧ a.alreadyElected = some false))
    (fun a => a.moreThanBylaws = some true ∧
      ((∃ d ∈ a.directorsElected.day?, d < a.actedOn) ∨ (a.directorsElected.day? = none ∧ a.alreadyElected = some true)))
    (fun a h h' => by cases hd : a.directorsElected.day? <;> simp_all [Day.lt_def, Day.le_def]; omega)).when (·.byIncorporators = true),
  -- §107 lets the incorporators do what is necessary to organize the company, so officers chosen by them are a question.
  .split "108a.officers" (dgcl "108" "(a)" "electing officers if the meeting is of the directors")
    "If officers were chosen, the directors chose them, not the incorporators." (fun a => a.electedOfficers = true → a.byIncorporators = false),
  -- If everybody came or waived notice, whether a call by too few still matters is unclear.
  (Rule.split "108a.call" (dgcl "108" "(a)" "at the call of a majority of the incorporators or directors, as the case may be")
    "A majority of the incorporators, or of the first directors, called the meeting."
    (·.CalledByMajority) (fun a => ¬ a.CalledByMajority ∧ ∃ i ∈ a.others, i.attended = false ∧ i.waived = false)
    (fun _ h => h.1)).whenKnown (·.organizing),
  (Rule.split "108b.notice" (dgcl "108" "(b)" "at least 2 days’ notice thereof in writing or by electronic transmission")
    "Everyone else got two days' notice, or came, or waived notice."
    (fun a => a.EverybodyListed ∧ ∀ i ∈ a.others, a.Reached i) (fun a => ∃ i ∈ a.others, i.notified ≠ .unknown ∧ ¬ a.Reached i)
    (fun _ ⟨i, hi, _, h⟩ h' => h (h'.2 i hi))).whenKnown (·.organizing),
  (Rule.dec "108b.content" (dgcl "108" "(b)" "which notice shall state the time, place and purposes of the meeting as fixed by the persons calling it")
    "The notice gave the time, the place and the purposes, unless everyone came or waived it." (·.NoticeSaysAll)).whenKnown
      (·.organizing),
  .dec "108c.all-signed" (dgcl "108" "(c)"
      "may be taken without a meeting if each incorporator or director, where there is more than 1, or the sole incorporator or director where there is only 1, consents thereto in writing or by electronic transmission")
    "Without a meeting, every incorporator or first director signed, and the certificate does not restrict this." (·.AllSigned),
  -- §108(d) speaks only of incorporators. Whether somebody may sign for a director, at the director's wish, is left to counsel.
  .split "108d.stand-in" (dgcl "108" "(d)"
      "shall state that such incorporator is not available and the reason therefor, that such incorporator was acting directly or indirectly as employee or agent for or on behalf of such person, and that such person’s signature on such instrument or participation in such meeting is otherwise authorized and not wrongful")
    "Whoever signs for an absent incorporator is the person the incorporator worked for, and the paper says so and says why."
    (fun a => ∀ s ∈ a.standIn, a.byIncorporators = true ∧ s.Complete)
    (fun a => a.byIncorporators = true ∧ ∃ s ∈ a.standIn, ¬ s.Complete) (fun _ ⟨_, s, hs, h⟩ h' => h (h' s hs).2)
]

/-- Somebody signs now a consent that takes effect later: an incorporator or first director (§108(c)), or any director (§141(f)). -/
structure DelayedConsent where
  givenOn : Day
  effectiveOn : Day
  /-- The signer is an incorporator or a director, as the case may be, on the day it takes effect. -/
  inPlaceThen : Bool
  revokedOn : Event := .never
deriving DecidableEq, Repr

def delayedConsentRules : List (Rule DelayedConsent) := [
  .dec "108c.sixty-days" (dgcl "108" "(c)" "no later than 60 days after such instruction is given or such provision is made")
    "The consent takes effect within 60 days of being given."
    (fun c => c.givenOn ≤ c.effectiveOn ∧ c.givenOn.until c.effectiveOn ≤ 60),
  .dec "108c.in-place" (dgcl "108" "(c)" "so long as such person is then an incorporator or director, as the case may be")
    "The signer holds the position on the day the consent takes effect." (·.inPlaceThen = true),
  (Rule.split "108c.not-revoked" (dgcl "108" "(c)" "did not revoke the consent prior to such time")
    "The consent was not withdrawn before it took effect."
    (fun c => ∀ r ∈ c.revokedOn.day?, c.effectiveOn < r) (fun c => ∃ r ∈ c.revokedOn.day?, r < c.effectiveOn)
    (fun _ ⟨r, hr, h⟩ h' => by have := h' r hr; simp only [Day.lt_def] at *; omega)).dated (·.revokedOn)
]

/-- §141(f) repeats these conditions for every later consent of a director, such as one signed before joining the board. A
consent that fails them does not count towards the signatures that `boardRules` needs. -/
def delayedDirectorConsentRules : List (Rule DelayedConsent) := [
  delayedConsentRules[0].citing "141f.sixty-days"
    (dgcl "141" "(f)" "no later than 60 days after such instruction is given or such provision is made"),
  delayedConsentRules[1].citing "141f.in-place" (dgcl "141" "(f)" "so long as such person is then a director"),
  delayedConsentRules[2].citing "141f.not-revoked" (dgcl "141" "(f)" "did not revoke the consent prior to such time")
]

/-! ## §141(f): filing the consent -/

/-- The directors, or the members of a committee, decided by signing instead of meeting. What becomes of the paper? Whether the decision counts is
for `board-act` and `committee-vote`. -/
structure BoardConsentRecord where
  /-- The signed consents are kept with the minutes of the board or of the committee. -/
  withMinutes : Option Bool
  /-- They are kept as the minutes are: on paper if the minutes are on paper, electronically if the minutes are. -/
  sameForm : Option Bool
deriving DecidableEq, Repr

/-- The section does not say that the decision falls if the paper is not filed. -/
def boardConsentDuties : List (Rule BoardConsentRecord) := [
  .split "141f.filed" (dgcl "141" "(f)"
      "After an action is taken, the consent or consents relating thereto shall be filed with the minutes of the proceedings of the board of directors, or the committee thereof, in the same paper or electronic form as the minutes are maintained.")
    "The signed consents are filed with the minutes, on paper or electronically as the minutes are."
    (fun r => r.withMinutes = some true ∧ r.sameForm = some true) (fun r => r.withMinutes = some false ∨ r.sameForm = some false)
    (fun _ h h' => by simp [h'] at h)
]

/-! ## §110: emergencies -/

/-- Who took a decision that §110 leaves to the board in an emergency. -/
inductive EmergencyDecider where
  /-- The board, at a meeting with its usual quorum or by a consent that all directors signed. -/
  | board (vote : BoardAct)
  /-- No quorum could readily meet. `present`: directors who were present. `yes`: how many of them voted for it. -/
  | directorsPresent (present yes : Nat)
  /-- Neither, for example the chief executive alone. -/
  | someoneElse
deriving DecidableEq, Repr

def EmergencyDecider.Fit : EmergencyDecider → Prop
  | .board vote => check boardRules vote = .valid
  | .directorsPresent present yes => yes ≤ present ∧ (Threshold.majority : Threshold .dirPresent).Met yes ⟨present⟩
  | .someoneElse => False
instance (d : EmergencyDecider) : Decidable d.Fit := by cases d <;> unfold EmergencyDecider.Fit <;> infer_instance

def emergencyDecider : Rule (Option EmergencyDecider) :=
  .split "110i.decider" (dgcl "110" "(i)" "(or, if a quorum cannot be readily convened for a meeting, a majority of the directors present)")
    "The board decided or, if no quorum could meet, more than half of the directors present."
    (fun d => ∃ e ∈ d, e.Fit) (fun d => ∃ e ∈ d, ¬ e.Fit) (fun _ ⟨e, he, h⟩ ⟨e', he', h'⟩ => by simp_all)

/-- How stockholders were told of a change in an emergency. -/
inductive EmergencyNotice where
  /-- Each of them got a notice. -/
  | toEach
  /-- Only by a public filing with the SEC, the federal regulator of the stock market. `reportsToSEC`: the company has to file reports there (§13(a)
  or §15(d) of the Securities Exchange Act of 1934). -/
  | onlySecFiling (reportsToSEC : Option Bool)
deriving DecidableEq, Repr

def emergencyNotice : Rule EmergencyNotice :=
  .split "110i.sec-filing" (dgcl "110" "(i)" "may be given solely by a document publicly filed with the Securities and Exchange Commission")
    "Stockholders each got a notice. A filing with the SEC alone is enough only for a company that has to report there."
    (fun n => n = .toEach ∨ n = .onlySecFiling (some true)) (· = .onlySecFiling (some false)) (fun _ h h' => by simp [h] at h')

/-- The board relies on emergency bylaws. Not looked at: whether the stockholders have repealed or changed them (§110(a)). For people who stand in for
directors, also for a while after the emergency, see `emergency-board-meeting`. -/
structure EmergencyBylaws where
  /-- There is an emergency of the kind §110(a) describes: an attack, a nuclear disaster, an epidemic or another catastrophe. -/
  emergency : Option Bool
  /-- A quorum of the board could readily meet when the bylaws were adopted. -/
  quorumPossible : Bool
  /-- If a quorum could meet: how the board voted. `null`: not known, or no quorum could meet. -/
  board : Option BoardAct
  /-- What the emergency bylaws say on the point at hand is practical and necessary for this emergency. -/
  practical : Option Bool
  /-- If no quorum could meet: directors present at the adoption, and votes for it. Otherwise enter 0. -/
  present : Nat
  yes : Nat
  usedOn : Day
  /-- Day the emergency ended. -/
  ended : Event
deriving DecidableEq, Repr

def emergencyBylawRules : List (Rule EmergencyBylaws) := [
  .attested "110a.emergency" (dgcl "110" "(a)" "shall be operative during any emergency resulting from an attack on the United States")
    "There is an emergency of the kind the law describes." (·.emergency),
  (Rule.dec "110a.vote" (dgcl "110" "(a)" "if a quorum cannot be readily convened for a meeting, by a majority of the directors present")
    "If no quorum could meet, a majority of the directors present adopted the emergency bylaws."
    (fun e => e.yes ≤ e.present ∧ (Threshold.majority : Threshold .dirPresent).Met e.yes ⟨e.present⟩)).when (·.quorumPossible = false),
  (Rule.split "110a.board-vote" (dgcl "110" "(a)" "The emergency bylaws contemplated by this section may be adopted by the board of directors")
    "If a quorum could meet, the board adopted them by its usual vote. Which condition failed: `board-act`."
    (fun e => ∃ b ∈ e.board, check boardRules b = .valid) (fun e => ∃ b ∈ e.board, ¬ check boardRules b = .valid)
    (fun _ ⟨b, hb, h⟩ ⟨b', hb', h'⟩ => by simp_all)).when (·.quorumPossible = true),
  .attested "110a.practical" (dgcl "110" "(a)" "The emergency bylaws may make any provision that may be practical and necessary for the circumstances of the emergency")
    "What they say is practical and necessary for this emergency." (·.practical),
  -- On the last day it depends on the hour.
  (Rule.split "110e.not-over" (dgcl "110" "(e)" "upon its termination the emergency bylaws shall cease to be operative")
    "The emergency was not over." (fun e => ∀ d ∈ e.ended.day?, e.usedOn < d) (fun e => ∃ d ∈ e.ended.day?, d < e.usedOn)
    (fun _ ⟨d, hd, h⟩ h' => by have := h' d hd; simp only [Day.lt_def] at *; omega)).dated (·.ended)
]

/-- In an emergency, the board moves the dates of a dividend it has declared. -/
structure DividendDelay where
  emergency : Option Bool
  /-- Who made the change. For a committee to which the board gave this power, enter `null`. -/
  decider : Option EmergencyDecider
  changedOn : Day
  oldRecord : Day
  newRecord : Day
  oldPayment : Day
  newPayment : Day
  /-- Day the stockholders were told. For a company that reports to the SEC, a public filing there is enough. -/
  notified : Event
  /-- How they were told. If this is left out, the answer assumes that each of them got a notice. -/
  noticeBy : EmergencyNotice := .toEach
  /-- They were told as soon as was practicable after the change. Asked only if they were told on a later day. -/
  promptly : Option Bool := none
  today : Day
deriving DecidableEq, Repr

def DividendDelay.ToldInTime (d : DividendDelay) : Prop := ∃ n ∈ d.notified.day?, d.changedOn ≤ n ∧ n < d.oldRecord
deriving Decidable

def dividendDelayRules : List (Rule DividendDelay) := [
  .attested "110i.emergency" (dgcl "110" "(i)" "During any emergency condition of a type described in subsection (a) of this section")
    "There is an emergency of the kind the law describes." (·.emergency),
  emergencyDecider.on (·.decider),
  .split "110i.record-not-passed" (dgcl "110" "(i)" "with respect to any dividend that has been declared as to which the record date has not occurred")
    "The old record date had not passed when the board made the change."
    (fun d => d.changedOn < d.oldRecord) (fun d => d.oldRecord < d.changedOn)
    (fun _ h h' => by simp only [Day.lt_def] at *; omega),
  .dec "110i.later" (dgcl "110" "(i)" "change each of the record date and payment date to a later date or dates")
    "Both the record date and the payment date moved to a later day." (fun d => d.oldRecord < d.newRecord ∧ d.oldPayment < d.newPayment),
  .dec "110i.sixty-days" (dgcl "110" "(i)" "provided the payment date as so changed is not more than 60 days after the record date as so changed")
    "The new payment date is at most 60 days after the new record date." (fun d => d.newRecord.until d.newPayment ≤ 60),
  (Rule.split "110i.notice" (dgcl "110" "(i)" "in any event before the record date theretofore in effect")
    "Stockholders were told after the change and before the old record date."
    (·.ToldInTime) (fun d => ¬ d.ToldInTime ∧ (d.notified = .never → d.oldRecord ≤ d.today)) (fun _ h => h.1)).dated (·.notified),
  (Rule.attested "110i.promptly" (dgcl "110" "(i)" "the corporation gives notice of such change to stockholders as promptly as practicable thereafter")
    "Stockholders were told as soon as was practicable." (·.promptly)).when (fun d => ∃ n ∈ d.notified.day?, d.changedOn < n),
  emergencyNotice.on (·.noticeBy)
]

/-- In an emergency, the board moves a stockholder meeting to a later day, to another place, or online only (§110(i)). A meeting that has begun and is continued later is
something else, see `adjourned-meeting`. Without an emergency, this chapter has no rule on moving a meeting: open. -/
structure EmergencyPostponement where
  /-- An attack, a nuclear disaster, a catastrophe such as an epidemic, a national emergency declared by the government, or something of that kind
  (§110(a)). An ordinary storm or a shortage of money is not one. -/
  emergency : Option Bool
  /-- Who decided. For a committee to which the board gave this power, enter `null`. -/
  decider : Option EmergencyDecider
  /-- They decided that the change is practical and necessary because of the emergency. -/
  foundNecessary : Option Bool
  decidedOn : Day
  /-- The day on which the meeting was to be held at first. -/
  firstPlanned : Day
  /-- The record date of the meeting. It goes on to count for a new day. -/
  recordDate : Day
  /-- Day the stockholders were told. For a company that reports to the SEC, a public filing there is enough. -/
  notified : Event
  /-- How they were told. If this is left out, the answer assumes that each of them got a notice. -/
  noticeBy : EmergencyNotice := .toEach
  /-- They were told as soon as was practicable. Asked only if they were told on a later day. -/
  promptly : Option Bool := none
  today : Day
deriving DecidableEq, Repr

def emergencyPostponementRules : List (Rule EmergencyPostponement) := [
  .split "110i1.emergency" (dgcl "110" "(i)" "to postpone any such meeting to a later time or date")
    "There is an emergency of the kind the law describes." (·.emergency = some true),
  ((emergencyDecider.on (·.decider)).citing "110i1.decider" (dgcl "110" "(i)"
      "the board of directors (or, if a quorum cannot be readily convened for a meeting, a majority of the directors present) may")).whenKnown (·.emergency),
  (Rule.attested "110i1.necessary" (dgcl "110" "(i)" "take any action that it determines to be practical and necessary to address the circumstances of such emergency condition")
    "Those who decided found the change practical and necessary because of the emergency." (·.foundNecessary)).whenKnown (·.emergency),
  -- For a meeting, the record date has often passed when the emergency comes. What the words ask for then is not settled. Nor is, before the first date of
  -- the meeting, how long the company may take.
  (Rule.split "110i1.notice" (dgcl "110" "(i)" "in either case, the corporation gives notice of such change to stockholders as promptly as practicable thereafter")
    "Stockholders were told of the change, before the record date."
    (fun p => ∃ n ∈ p.notified.day?, p.decidedOn ≤ n ∧ n < p.recordDate) (fun p => p.notified.day? = none ∧ p.firstPlanned ≤ p.today)
    (by rintro p ⟨h, _⟩ ⟨n, hn, _⟩; simp [h] at hn)).dated (·.notified) |>.whenKnown (·.emergency),
  (Rule.attested "110i1.promptly" (dgcl "110" "(i)" "the corporation gives notice of such change to stockholders as promptly as practicable thereafter")
    "Stockholders were told as soon as was practicable." (·.promptly)).when (fun p => ∃ n ∈ p.notified.day?, p.decidedOn < n) |>.whenKnown
    (·.emergency),
  ((emergencyNotice.on (·.noticeBy)).citing "110i1.sec-filing" (dgcl "110" "(i)"
      "to notify stockholders of any postponement or a change of the place of the meeting (or a change to hold the meeting solely by means of remote communication) solely by a document publicly filed by the corporation with the Securities and Exchange Commission")).whenKnown
    (·.emergency)
]

/-- Emergency bylaws can name people who sit on the board when directors are missing (§110(a)(3)). -/
structure SubstituteList where
  /-- Day the board approved the list. -/
  approved : Event
  /-- Day the emergency began. -/
  began : Day
  /-- The people on it sat in the order that the list gives, on its conditions, and no longer than was reasonably needed after the emergency. -/
  followed : Option Bool
deriving DecidableEq, Repr

/-- The board meets during an emergency (§110(f) and (g)). -/
structure EmergencyBoardMeeting where
  /-- An attack, a nuclear disaster, a catastrophe such as an epidemic, a national emergency declared by the government, or something of that kind
  (§110(a)). Without one the usual rules decide: see `board-meeting-call` and `board-act`. -/
  emergency : Option Bool
  /-- Emergency bylaws set other rules on notice, on the quorum, on the vote or on officers who stand in for directors. Those come first. Not for a list of
  people who stand in: enter that below. -/
  otherRulesInBylaws : Bool
  /-- Emergency bylaws have a list of people who stand in for missing directors, and some of them did. Leave it out if not. -/
  list : Option SubstituteList := none
  /-- Every director who could be reached was told, by whatever means were possible. -/
  reachableTold : Option Bool
  /-- The charter, the bylaws or a board rule ask for notice of this meeting, or it is a special meeting, one called for the occasion: that needs notice even if
  they say nothing. For a regular meeting they often ask for none. Asked only if somebody who could be reached was not told. -/
  noticeNeeded : Option Bool := none
  /-- Those who were not told came all the same, not only to object, or gave up the notice in writing (§229). Asked only if somebody was not told. -/
  untoldWaived : Option Bool := none
  /-- Directors needed for a quorum: more than half of all seats, unless the charter or the bylaws say otherwise, and never less than a third. -/
  quorum : Nat
  directors : Nat
  /-- Officers present who are not directors. If directors are missing for a quorum, officers stand in for them, the highest in rank first and
  then the longest in office. With a list: the people on it who were present, instead of the officers. -/
  officers : Nat
  /-- Votes in favor, of the directors present and those who stand in. If the directors alone make a quorum, nobody stands in: count only them. -/
  yes : Nat
  /-- The charter or the bylaws ask for more than a majority of those present, and that was reached. True if they ask for no more. -/
  largerVoteReached : Option Bool
deriving DecidableEq, Repr

namespace EmergencyBoardMeeting
/-- Officers count only as far as they are needed for the quorum. -/
def counted (m : EmergencyBoardMeeting) : Nat := max m.directors (min m.quorum (m.directors + m.officers))
/-- The people on a list sit "to the extent required to provide a quorum" (§110(a)(3)). -/
def ListNeeded (m : EmergencyBoardMeeting) : Prop := m.list.isSome = true ∧ m.directors < m.quorum
deriving Decidable
/-- Emergency bylaws with rules of their own come first, and are not looked at here. -/
def usualRules (m : EmergencyBoardMeeting) : Option Bool := if m.otherRulesInBylaws then none else some true
/-- §110(f) makes a notice easier to give. It does not ask for one. For special meetings the courts do, see `case.special-notice`. -/
def noticeCounts (m : EmergencyBoardMeeting) : Option Bool := if m.noticeNeeded = some false then some false else m.usualRules.bind fun _ => m.noticeNeeded
def Decided (m : EmergencyBoardMeeting) : Prop :=
  0 < m.quorum ∧ m.quorum ≤ m.counted ∧ m.yes ≤ m.counted ∧ (Threshold.majority : Threshold .dirPresent).Met m.yes ⟨m.counted⟩
deriving Decidable
end EmergencyBoardMeeting

def emergencyBoardMeetingRules : List (Rule EmergencyBoardMeeting) := [
  -- Without an emergency the meeting can still be good under the usual rules.
  .confirmed "110f.emergency" (dgcl "110" "(f)" "notice of any meeting of the board of directors during such an emergency")
    "There is an emergency of the kind the law describes." (·.emergency),
  (Rule.split "110f.notice" (dgcl "110" "(f)" "may be given only to such of the directors as it may be feasible to reach at the time")
    "Every director who could be reached was told, or came all the same."
    (fun m => m.reachableTold = some true ∨ m.untoldWaived = some true) (fun m => m.reachableTold = some false ∧ m.untoldWaived = some false)
    (fun _ h h' => by simp [h.1, h.2] at h')).whenKnown
    (·.noticeCounts),
  .split "110g.quorum" (dgcl "110" "(g)" "the officers of the corporation who are present shall, unless otherwise provided in emergency bylaws, be deemed, in order of rank")
    "Directors and, where needed, officers or the people on the list made up a quorum, and more than half of them voted yes."
    (fun m => m.otherRulesInBylaws = false ∧ m.Decided) (fun m => m.otherRulesInBylaws = false ∧ ¬ m.Decided) (fun _ h h' => h.2 h'.2),
  -- Approved on the day the emergency began: the hour decides.
  ((Rule.split "110a3.list-first" (dgcl "110" "(a)(3)" "The officers or other persons designated on a list approved by the board of directors before the emergency")
    "The board had approved the list before the emergency."
    (fun m => ∀ l ∈ m.list, ∃ d ∈ l.approved.day?, d < l.began) (fun m => ∃ l ∈ m.list, ∀ d ∈ l.approved.day?, l.began < d)
    (fun _ ⟨l, hl, h⟩ h' => by obtain ⟨d, hd, hlt⟩ := h' l hl; have := h d hd; simp only [Day.lt_def] at *; omega)).dated
      (fun m => (m.list.map (·.approved)).getD .never)).when (·.ListNeeded),
  (Rule.attested "110a3.list-followed" (dgcl "110" "(a)(3)"
      "all in such order of priority and subject to such conditions and for such period of time (not longer than reasonably necessary after the termination of the emergency) as may be provided in the emergency bylaws or in the resolution approving the list")
    "They stood in as the list says, and no longer than was reasonably needed after the emergency." (·.list.bind (·.followed))).when (·.ListNeeded),
  (Rule.attested "110e.larger-vote" (dgcl "110" "(e)" "To the extent not inconsistent with any emergency bylaws so adopted, the bylaws of the corporation shall remain in effect during any emergency")
    "A larger vote that the charter or the bylaws ask for was reached." (·.largerVoteReached)).whenKnown (·.usualRules)
]

/-- §110(d): is a director, officer or employee safe from claims over what they did under emergency bylaws? -/
structure EmergencyConduct where
  /-- They acted as the emergency bylaws provide, while these were in force. -/
  underEmergencyBylaws : Option Bool
  /-- They did wrong on purpose. -/
  wilful : Option Bool
deriving DecidableEq, Repr

def emergencyConductRules : List (Rule EmergencyConduct) := [
  .attested "110d.under-bylaws" (dgcl "110" "(d)" "No officer, director or employee acting in accordance with any emergency bylaws shall be liable")
    "The person acted as the emergency bylaws provide." (·.underEmergencyBylaws),
  .attested "110d.not-wilful" (dgcl "110" "(d)" "except for wilful misconduct")
    "There was no wilful misconduct." (·.wilful.map (!·))
]

/-! ## §147: approving a document that is not yet final -/

/-- The board approved a contract or another document that this chapter tells it to approve. Mergers and conversions ask this themselves. A ratification under
§147 is not the only cure: see also `ratification` (§204). -/
structure DocumentApproval where
  /-- This chapter expressly asks the board to approve this document, or to act on it in another way. -/
  boardMustApprove : Option Bool
  /-- It was final or substantially final then. The statute does not define "substantially final". -/
  wasFinal : Option Bool
  /-- Only for a document that is filed with the state or named in a filing: the board ratified it later, before the filing took effect. -/
  ratifiedBeforeEffective : Option Bool := none
deriving DecidableEq, Repr

def documentApprovalRules : List (Rule DocumentApproval) := [
  (Rule.split "147.document" (dgcl "147" "" "such agreement, instrument or document may be approved by the board of directors in final form or in substantially final form")
    "The document was final or substantially final when the board approved it, or the board ratified it in time."
    (fun d => d.wasFinal = some true ∨ d.ratifiedBeforeEffective = some true)
    (fun d => d.wasFinal = some false ∧ d.ratifiedBeforeEffective = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)).whenKnown (·.boardMustApprove)
]

/-! ## §141: who decides, committees, staggered terms, class directors -/

/-- Somebody took a decision on the business of the corporation. -/
structure BusinessDecision where
  byBoard : Bool
  /-- An officer or another person decided under the direction of the board. -/
  underBoard : Bool
  /-- The certificate of incorporation gives that person this power. -/
  charterGives : Bool
  /-- A contract with the corporation, such as a stockholder agreement, gives that person a say in it. -/
  contractGives : Bool
  /-- Another section of this chapter gives this power to whoever decided: for example a custodian named by the court (§226), the
  incorporators before there are directors (§107), the stockholders on the bylaws (§109), or the board in an emergency (§110). -/
  chapterGives : Option Bool := none
  /-- The certificate of incorporation takes this decision away from the board and gives it to somebody other than the one who
  decided. If this is left out, the answer does not cover it: nobody looked at the charter. -/
  charterMoves : Option Bool := none
deriving DecidableEq, Repr

/-- §122(18) deals with contracts with stockholders, so a contract is a gap. -/
def businessDecisionRules : List (Rule BusinessDecision) := [
  .split "141a.board-decides" (dgcl "141" "(a)"
      "The business and affairs of every corporation organized under this chapter shall be managed by or under the direction of a board of directors, except as may be otherwise provided in this chapter or in its certificate of incorporation.")
    "The board decided, or someone under its direction, or someone to whom the charter or another section gives this power."
    (fun d => d.byBoard = true ∨ d.underBoard = true ∨ d.charterGives = true ∨ d.chapterGives = some true)
    (fun d => d.byBoard = false ∧ d.underBoard = false ∧ d.charterGives = false ∧ d.contractGives = false ∧
      d.chapterGives = some false)
    (fun _ ⟨h1, h2, h3, _, h4⟩ h => by simp [h1, h2, h3, h4] at h),
  -- Another section may give the power whatever the charter says, such as §110 in an emergency.
  .split "141a.charter-moves" (dgcl "141" "(a)"
      "the powers and duties conferred or imposed upon the board of directors by this chapter shall be exercised or performed to such extent and by such person or persons as shall be provided in the certificate of incorporation")
    "The charter does not give this decision to somebody else." (·.charterMoves ≠ some true)
    (fun d => d.charterMoves = some true ∧ d.chapterGives = some false) (fun _ h h' => h' h.1)
]

/-- A director who replaces a member of the committee at one meeting. The member is absent or may not vote on the matter. -/
inductive CommitteeSubstitute where
  /-- The board had named this director as an alternate member. -/
  | alternate
  /-- The members who came picked the replacement. `bylawsAllow`: the bylaws allow this. `unanimous`: all members present who may vote agreed.
  `isDirector`: the person sits on the board. -/
  | pickedByMembers (bylawsAllow : Option Bool) (unanimous isDirector : Bool)
deriving DecidableEq, Repr

def CommitteeSubstitute.proper : CommitteeSubstitute → Option Bool
  | .alternate => some true
  | .pickedByMembers bylawsAllow unanimous isDirector => if unanimous && isDirector then bylawsAllow else some false

/-- A vote inside a committee or subcommittee. What it may decide is a separate question, see `committee-act`. -/
structure CommitteeVote where
  /-- Everybody who sits and votes on it is a director. A group of advisers without any power of the board is not a committee in this sense. -/
  onlyDirectors : Option Bool
  /-- Votes of the directors serving on it at the time: one each, unless the charter says otherwise (§141(d)). -/
  serving : Nat
  form : BoardForm
  /-- A quorum set by the charter, the bylaws or the resolution that created it. -/
  quorum : Option (Threshold .inOffice) := none
  /-- A greater vote set in the same way. -/
  greaterVote : Option (Threshold .dirPresent) := none
  /-- The charter or bylaws restrict acting without a meeting. -/
  consentRestricted : Bool := false
  /-- For a subcommittee: whether all its members sit on the committee that created it. -/
  subcommittee : Option Bool := none
  /-- The charter, the bylaws or the board's resolution bar subcommittees. -/
  subcommitteesBarred : Bool := false
  /-- Somebody replaced a missing member at this meeting. Leave it out if nobody did. -/
  substitute : Option CommitteeSubstitute := none
deriving DecidableEq, Repr

namespace CommitteeVote

def Counts (c : CommitteeVote) : Prop :=
  0 < c.serving ∧ match c.form with
    | .meeting present yes => present ≤ c.serving ∧ yes ≤ present
    | .writtenConsent signed => signed ≤ c.serving
def QuorumMet (c : CommitteeVote) : Prop :=
  match c.form with
  | .meeting present _ => (c.quorum.getD .majority).Met present ⟨c.serving⟩
  | .writtenConsent _ => True
/-- See `BoardAct.QuorumWithoutClause`. -/
def QuorumWithoutClause (c : CommitteeVote) : Prop :=
  match c.form with
  | .meeting present _ => (Threshold.majority : Threshold .inOffice).Met present ⟨c.serving⟩
  | .writtenConsent _ => True
def VoteMet (c : CommitteeVote) : Prop :=
  match c.form with
  | .meeting present yes => (Threshold.majority : Threshold .dirPresent).Met yes ⟨present⟩ ∧ AlsoMeets c.greaterVote yes ⟨present⟩
  | .writtenConsent _ => True
def ConsentOk (c : CommitteeVote) : Prop :=
  match c.form with
  | .meeting _ _ => True
  | .writtenConsent signed => c.consentRestricted = false ∧ signed = c.serving
instance (c : CommitteeVote) : Decidable c.Counts := by unfold Counts; split <;> infer_instance
instance (c : CommitteeVote) : Decidable c.QuorumMet := by unfold QuorumMet; split <;> infer_instance
instance (c : CommitteeVote) : Decidable c.QuorumWithoutClause := by unfold QuorumWithoutClause; split <;> infer_instance
instance (c : CommitteeVote) : Decidable c.VoteMet := by unfold VoteMet; split <;> infer_instance
instance (c : CommitteeVote) : Decidable c.ConsentOk := by unfold ConsentOk; split <;> infer_instance

end CommitteeVote

def committeeVoteRules : List (Rule CommitteeVote) := [
  .dec "141c.size" (dgcl "141" "(c)(2)" "each committee to consist of 1 or more of the directors of the corporation")
    "The committee has at least one member and the figures are consistent." (·.Counts),
  .attested "141c2.members" (dgcl "141" "(c)(2)" "The board of directors may designate 1 or more committees, each committee to consist of 1 or more of the directors of the corporation.")
    "Only directors sit and vote on the committee." (·.onlyDirectors),
  -- §141(c)(3): what subsection (c) says of a committee does not reach a subcommittee.
  (Rule.attested "141c2.substitute" (dgcl "141" "(c)(2)"
      "the member or members present at any meeting and not disqualified from voting, whether or not such member or members constitute a quorum, may unanimously appoint another member of the board of directors to act at the meeting in the place of any such absent or disqualified member")
    "Whoever replaced a missing member is an alternate named by the board or, if the bylaws allow it, a director picked by all members present."
    (fun c => if c.subcommittee.isSome then none else c.substitute.bind (·.proper))).when (·.substitute.isSome = true),
  .dec "141c3.subcommittee" (dgcl "141" "(c)(3)"
      "a committee may create 1 or more subcommittees, each subcommittee to consist of 1 or more members of the committee")
    "A subcommittee is made only of members of the committee, and nothing bars subcommittees."
    (fun c => ∀ s ∈ c.subcommittee, s = true ∧ c.subcommitteesBarred = false),
  (Rule.dec "141c4.quorum-floor" (dgcl "141" "(c)(4)" "in no case shall a quorum be less than ⅓ of the directors then serving on the committee or subcommittee")
    "A lower quorum for the committee, if the decision needs it, is at least one third of its members."
    (fun c => ∀ t ∈ c.quorum, 0 < t.den ∧ t.den ≤ 3 * t.num)).when (¬ ·.QuorumWithoutClause),
  .dec "141c4.quorum" (dgcl "141" "(c)(4)" "A majority of the directors then serving on a committee of the board of directors or on a subcommittee of a committee shall constitute a quorum")
    "Enough members of the committee were present." (·.QuorumMet),
  .dec "141c4.vote" (dgcl "141" "(c)(4)" "The vote of the majority of the members of a committee or subcommittee present at a meeting at which a quorum is present shall be the act of the committee or subcommittee")
    "A majority of the members present voted yes, and any greater vote required was reached." (·.VoteMet),
  .dec "141f.committee-consent" (dgcl "141" "(f)" "if all members of the board or committee, as the case may be, consent thereto in writing, or by electronic transmission")
    "Without a meeting, every member of the committee consented, and nothing restricts this." (·.ConsentOk)
]

/-- What a committee of an older company is asked to do. -/
inductive OlderCommitteeMatter where
  /-- Nothing that is listed below. -/
  | ordinary
  | charterAmendment
  /-- Fixing the name of a series of stock, its number of shares, or its terms on dividends, redemption, dissolution, assets, conversion or exchange. For other terms,
  such as voting rights, enter `charterAmendment`. `allowed`: the board resolution to issue the shares lets the committee do it. -/
  | seriesTerms (allowed : Option Bool)
  /-- Adopting a merger agreement. -/
  | mergerAgreement
  /-- Recommending to stockholders that they sell all the assets, dissolve the company, or take back a dissolution. -/
  | recommendSaleOrDissolution
  | bylaws
  /-- A dividend, an issue of stock, or a merger with a 90% subsidiary (§253). `expressly`: the resolution, the bylaws or the charter expressly give the
  committee this power. -/
  | dividendStockOrShortMerger (expressly : Option Bool)
deriving DecidableEq, Repr

inductive OlderCommitteeStep where
  /-- The board sets up a committee. `seats`: all seats of the board, vacant ones included. `yes`: directors who voted for it. -/
  | setUp (seats yes : Nat)
  /-- The board moves the company to the newer rules on committees, those of `committee-act`. `seats`, `yes`: as above. -/
  | moveToNewRules (seats yes : Nat)
  /-- A committee decides. `authorized`: within the powers that the board resolution or the bylaws give it. -/
  | decide (matter : OlderCommitteeMatter) (authorized : Option Bool)
deriving DecidableEq, Repr

/-- A committee of the board at a company formed before July 1, 1996, that has not moved to the newer rules (§141(c)(1)). -/
structure OlderCommittee where
  /-- Day the company was formed. -/
  incorporated : Day
  step : OlderCommitteeStep
deriving DecidableEq, Repr

namespace OlderCommittee
def matter? (c : OlderCommittee) : Option OlderCommitteeMatter := match c.step with | .decide m _ => some m | _ => none
/-- For setting up a committee, or moving to the newer rules: more than half of all seats. -/
def WholeBoard (c : OlderCommittee) : Prop :=
  match c.step with
  | .setUp seats yes | .moveToNewRules seats yes => yes ≤ seats ∧ (Threshold.majority : Threshold .wholeBoard).Met yes ⟨seats⟩
  | .decide .. => True
instance (c : OlderCommittee) : Decidable c.WholeBoard := by unfold WholeBoard; split <;> infer_instance
def authorized (c : OlderCommittee) : Option Bool := match c.step with | .decide _ a => a | _ => some true
def older (c : OlderCommittee) : Prop := c.incorporated < .ymd 1996 7 1
instance (c : OlderCommittee) : Decidable c.older := by unfold older; infer_instance
/-- Leave for the matters that need it. `some true` for all others. -/
def seriesLeave (c : OlderCommittee) : Option Bool := match c.matter? with | some (.seriesTerms a) => a | _ => some true
def expressLeave (c : OlderCommittee) : Option Bool := match c.matter? with | some (.dividendStockOrShortMerger a) => a | _ => some true
end OlderCommittee

def olderCommitteeRules : List (Rule OlderCommittee) := [
  .split "141c1.older" (dgcl "141" "(c)(1)" "All corporations incorporated prior to July 1, 1996, shall be governed by this paragraph (c)(1) of this section")
    "The company was formed before July 1, 1996. For a later one see `committee-act`." (·.older),
  (Rule.dec "141c1.whole-board" (dgcl "141" "(c)(1)"
      "any such corporation may by a resolution adopted by a majority of the whole board elect to be governed by paragraph (c)(2) of this section")
    "More than half of all seats of the board voted to set up the committee, or to move to the newer rules." (·.WholeBoard)).when (·.older),
  (Rule.attested "141c1.scope" (dgcl "141" "(c)(1)" "to the extent provided in the resolution of the board of directors, or in the bylaws of the corporation")
    "The committee stayed within the powers it was given." (·.authorized)).when (·.older),
  (Rule.dec "141c1.reserved" (dgcl "141" "(c)(1)" "no such committee shall have the power or authority in reference to amending the certificate of incorporation")
    "The committee did not decide on the charter, a merger agreement or the bylaws, nor recommend a sale of all assets or a dissolution."
    (fun c => c.matter? ∉ [some .charterAmendment, some .mergerAgreement, some .recommendSaleOrDissolution, some .bylaws])).when (·.older),
  (Rule.attested "141c1.series" (dgcl "141" "(c)(1)"
      "except that a committee may, to the extent authorized in the resolution or resolutions providing for the issuance of shares of stock adopted by the board of directors")
    "If it fixed the terms of a series of stock, the board resolution on that stock allows this." (·.seriesLeave)).when (·.older),
  (Rule.attested "141c1.express" (dgcl "141" "(c)(1)"
      "unless the resolution, bylaws or certificate of incorporation expressly so provides, no such committee shall have the power or authority to declare a dividend, to authorize the issuance of stock or to adopt a certificate of ownership and merger")
    "If it declared a dividend, issued stock or adopted a merger with a 90% subsidiary, it was expressly given that power." (·.expressLeave)).when (·.older)
]

/-! ## §141(j): the governing body of a company without stock -/

/-- The governing body (board, trustees) of a company with members instead of stock decides. The charter may set other rules for how it decides: then
those count, and not this check. -/
structure GoverningBodyAct where
  /-- "Directors" are here the members of the governing body. -/
  act : BoardAct
  /-- Only for a quorum below a third of all seats: the charter itself sets it, and not only the bylaws. -/
  quorumInCharter : Option Bool := none
deriving DecidableEq, Repr

def governingBodyRules : List (Rule GoverningBodyAct) :=
  (boardRules.filter (·.id ≠ "141b.quorum-floor")).map (·.on GoverningBodyAct.act) ++ [
  (Rule.split "141j.quorum" (dgcl "141" "(j)"
      "The certificate of incorporation of any nonstock corporation may provide that less than 1/3 of the members of the governing body may constitute a quorum thereof")
    "A quorum below a third of all seats, if the decision needs it, is set by the charter itself."
    (fun g => g.act.QuorumFloor ∨ g.quorumInCharter = some true) (fun g => ¬ g.act.QuorumFloor ∧ g.quorumInCharter = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)).when (¬ ·.act.QuorumWithoutClause)
]

/-- Where the clause that splits the board into classes sits. -/
inductive StaggerSource where
  | charter
  /-- A bylaw that was there from the start. -/
  | initialBylaw
  | stockholderBylaw
  | boardBylaw
deriving DecidableEq, Repr

/-- A board with staggered terms: only some directors are elected each year. -/
structure StaggeredBoard where
  source : StaggerSource
  classes : Nat
  /-- The board itself put sitting directors into the classes. -/
  boardAssigned : Bool
  /-- The clause lets the board do so. -/
  assignmentAllowed : Bool
deriving DecidableEq, Repr

def staggeredBoardRules : List (Rule StaggeredBoard) := [
  .dec "141d.source" (dgcl "141" "(d)" "by the certificate of incorporation or by an initial bylaw, or by a bylaw adopted by a vote of the stockholders, be divided into 1, 2 or 3 classes")
    "Staggered terms come from the charter, the first bylaws, or a bylaw voted by the stockholders." (·.source ≠ .boardBylaw),
  .dec "141d.three-classes" (dgcl "141" "(d)" "be divided into 1, 2 or 3 classes") "There are at most three classes of directors."
    (fun b => 1 ≤ b.classes ∧ b.classes ≤ 3),
  -- The text says that the clause may give the board this power. It does not say who assigns directors otherwise.
  .split "141d.assignment" (dgcl "141" "(d)"
      "may authorize the board of directors to assign members of the board already in office to such classes at the time such classification becomes effective")
    "If the board placed sitting directors into classes, the clause allows it."
    (fun b => b.boardAssigned = true → b.assignmentAllowed = true)
]

/-- An annual meeting of a corporation with a staggered board. -/
structure StaggeredElection where
  classes : Nat
  /-- 1 for the first annual meeting after the classes took effect, 2 for the next, and so on. -/
  meeting : Nat
  /-- Classes whose seats were filled for a full term. Leave out seats filled in the middle of a term. -/
  elected : List Nat
deriving DecidableEq, Repr

namespace StaggeredElection
/-- Class `k` is first up at annual meeting `k`, and then once every as many years as there are classes. The statute gives the
first terms; that a "full term" is one year per class follows from the pattern. -/
def Due (e : StaggeredElection) (k : Nat) : Prop := 1 ≤ k ∧ k ≤ e.classes ∧ k ≤ e.meeting ∧ (e.meeting - k) % e.classes = 0
deriving Decidable

/-- **One class a year.** On a board with up to three classes, two different classes are never up at the same annual
meeting. (The law does not say that the classes have the same size, so one class may still be most of the board.) -/
theorem one_class_a_year {e : StaggeredElection} (h : e.classes ≤ 3) {j k : Nat} (hj : e.Due j) (hk : e.Due k) : j = k := by
  obtain ⟨c, m, l⟩ := e
  simp only [Due] at *
  have : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl <;> omega
end StaggeredElection

def staggeredElectionRules : List (Rule StaggeredElection) := [
  .dec "141d.class-due" (dgcl "141" "(d)"
      "the term of office of those of the first class to expire at the first annual meeting held after such classification becomes effective; of the second class 1 year thereafter; of the third class 2 years thereafter")
    "The class whose term ends at this meeting was elected." (fun e => ∀ k ∈ List.range' 1 e.classes, e.Due k → k ∈ e.elected),
  .dec "141d.not-early" (dgcl "141" "(d)" "directors shall be chosen for a full term, as the case may be, to succeed those whose terms expire")
    "No class was elected before its term ends." (fun e => ∀ k ∈ e.elected, e.Due k)
]

/-- How long this director serves, compared with the others. -/
inductive DirectorTerm where
  | sameAsOthers
  /-- Longer or shorter. `inCharter`: the certificate of incorporation says so. A certificate of designations, by which the board creates a series of
  stock, counts as part of it. -/
  | different (inCharter : Option Bool)
deriving DecidableEq, Repr

/-- A director elected by one class of stock, or with more or less than one vote. -/
structure SpecialDirector where
  electedByClass : Bool
  /-- Votes of this director on the board. -/
  votes : Nat
  /-- The certificate of incorporation gives the class its seat. -/
  seatInCharter : Bool
  /-- The certificate of incorporation gives the director this number of votes. -/
  votesInCharter : Bool
  /-- If this is left out, the answer assumes the same term as for the others. The classes of a staggered board are for `staggered-election`. -/
  term : DirectorTerm := .sameAsOthers
deriving DecidableEq, Repr

/-- A bylaw or a contract is not enough. A voting agreement, by which stockholders promise to elect somebody's candidate, is
something else: there all the stock elects the director. -/
def specialDirectorRules : List (Rule SpecialDirector) := [
  .dec "141d.class-seat" (dgcl "141" "(d)" "The certificate of incorporation may confer upon holders of any class or series of stock the right to elect 1 or more directors")
    "A class of stock elects its own director only if the charter says so." (fun d => d.electedByClass = true → d.seatInCharter = true),
  .dec "141d.votes" (dgcl "141" "(d)"
      "the certificate of incorporation may confer upon 1 or more directors, whether or not elected separately by the holders of any class or series of stock, voting powers greater than or less than those of other directors")
    "A director has more or less than one vote only if the charter says so." (fun d => d.votes ≠ 1 → d.votesInCharter = true),
  -- For a director whom all stock elects, the text does not speak of a term of its own.
  .split "141d.class-term" (dgcl "141" "(d)"
      "The terms of office and voting powers of the directors elected separately by the holders of any class or series of stock may be greater than or less than those of any other director or class of directors.")
    "A director elected by one class serves a longer or shorter term than the others only if the charter says so."
    (fun d => d.term = .sameAsOthers ∨ (d.electedByClass = true ∧ d.term = .different (some true)))
    (fun d => d.electedByClass = true ∧ d.term = .different (some false)) (fun _ h h' => by simp [h] at h')
]

/-! ## §141(b): how many directors, how long they stay, and how they resign -/

inductive SizeSource where
  /-- The charter itself gives a number. -/
  | charter
  /-- The charter gives no number but says who sets it, for example only the board by resolution. `followed`: the number is changed in that way. -/
  | charterSaysHow (followed : Option Bool)
  /-- The charter is silent. The bylaws give the number or say how it is fixed. -/
  | bylaws
deriving DecidableEq, Repr

inductive SizeChanger where
  | charterAmendment
  | bylawAmendment
  /-- A resolution of the board or of the stockholders. `bylawsAllow`: the bylaws let this body set the number that way. -/
  | resolution (bylawsAllow : Option Bool)
deriving DecidableEq, Repr

/-- Changing the number of directors. Whether the amendment itself was adopted properly is for the checks on amendments. -/
structure BoardSizeChange where
  /-- Where the number stands today. If the charter gives a number, that is the one that counts. -/
  fixedBy : SizeSource
  changedBy : SizeChanger
  newNumber : Nat
  /-- Directors in office who would stay on when the change takes effect. Leave out those whose term ends then, for example at the
  annual meeting that elects the smaller board, and those who resigned or were removed. -/
  staying : Nat
deriving DecidableEq, Repr

/-- Was the number changed in a way that the documents allow? A bylaw may not contradict the charter (§109(b)). -/
def BoardSizeChange.allowed (c : BoardSizeChange) : Option Bool :=
  match c.changedBy, c.fixedBy with
  | .charterAmendment, _ => some true
  | _, .charterSaysHow followed => followed
  | .resolution allow, _ => allow
  | .bylawAmendment, _ => some true

def boardSizeRules : List (Rule BoardSizeChange) := [
  .dec "141b.at-least-one" (dgcl "141" "(b)" "The board of directors of a corporation shall consist of 1 or more members")
    "The board keeps at least one seat." (0 < ·.newNumber),
  (Rule.dec "141b.charter-number" (dgcl "141" "(b)"
      "unless the certificate of incorporation fixes the number of directors, in which case a change in the number of directors shall be made only by amendment of the certificate")
    "If the charter gives the number, only a charter amendment changes it." (·.changedBy = .charterAmendment)).when (·.fixedBy = .charter),
  (Rule.attested "141b.bylaw-number" (dgcl "141" "(b)" "The number of directors shall be fixed by, or in the manner provided in, the bylaws")
    "Otherwise the number changes as the charter says or, if it is silent, by a change of the bylaws or a resolution that they allow."
    (·.allowed)).when (·.fixedBy ≠ .charter)
]

/-- Is a person still a director although the term is over? Death, a limit in the charter on who may serve, a term that the charter sets for a
director elected by one class (§141(d)), and removal by a court are not looked at. -/
structure DirectorHoldover where
  /-- Somebody was elected for this seat after the term ran out, and accepted. -/
  successorElected : Option Bool
  /-- The director resigned, and that is in force (see `director-resignation`), or was validly removed. -/
  resignedOrRemoved : Option Bool
deriving DecidableEq, Repr

def directorHoldoverRules : List (Rule DirectorHoldover) := [
  .attested "141b.successor" (dgcl "141" "(b)" "Each director shall hold office until such director’s successor is elected and qualified")
    "Nobody was elected for this seat. The end of the term alone does not end the office." (·.successorElected.map (!·)),
  .attested "141b.not-gone" (dgcl "141" "(b)" "or until such director’s earlier resignation or removal")
    "The director neither resigned nor was removed." (·.resignedOrRemoved.map (!·))
]

inductive ResignationWay where
  /-- On paper, by email or in another electronic way, to the corporation. -/
  | written
  /-- Said clearly at a meeting of the board. -/
  | spokenAtBoardMeeting
  | spokenElsewhere
deriving DecidableEq, Repr

inductive ResignationStart where
  /-- It names no later day or event. -/
  | atOnce
  | onDay (day : Day)
  /-- When something happens, such as a closing. `happened`: the day it did. -/
  | whenEvent (happened : Event)
deriving DecidableEq, Repr

/-- Has a director's resignation taken effect, so that the seat is empty? -/
structure DirectorResignation where
  way : ResignationWay
  /-- Day the corporation got it. -/
  delivered : Event
  start : ResignationStart
  /-- Day the director tried to take it back, if ever. -/
  takenBack : Event := .never
  /-- It says that it cannot be taken back, and depends on the director not getting enough votes for a new term. -/
  irrevocableOnLostVote : Bool := false
  /-- The day the question is about. -/
  on : Day
deriving DecidableEq, Repr

namespace DirectorResignation
/-- The day it named, or that of the event, has come. -/
def Started (r : DirectorResignation) : Prop :=
  match r.start with
  | .atOnce => True
  | .onDay d => d ≤ r.on
  | .whenEvent h => ∃ d ∈ h.day?, d ≤ r.on
/-- The day it named, or that of the event, was over. -/
def StartedBefore (r : DirectorResignation) (t : Day) : Prop :=
  match r.start with
  | .atOnce => True
  | .onDay s => s < t
  | .whenEvent h => ∃ s ∈ h.day?, s < t
/-- It was certainly in force before the director tried to take it back. On the same day, the hour decides. -/
def TooLateToTakeBack (r : DirectorResignation) (t : Day) : Prop := (∃ d ∈ r.delivered.day?, d < t) ∧ r.StartedBefore t
instance (r : DirectorResignation) : Decidable r.Started := by unfold Started; split <;> infer_instance
instance (r : DirectorResignation) (t : Day) : Decidable (r.StartedBefore t) := by unfold StartedBefore; split <;> infer_instance
instance (r : DirectorResignation) (t : Day) : Decidable (r.TooLateToTakeBack t) := by unfold TooLateToTakeBack; infer_instance
end DirectorResignation

def directorResignationRules : List (Rule DirectorResignation) := [
  -- "May" does not mean "may only": a clear spoken resignation at a board meeting counts (*Biolase v. Oracle Partners*, Del. 2014).
  .split "141b.resigned" (dgcl "141" "(b)" "Any director may resign at any time upon notice given in writing or by electronic transmission to the corporation.")
    "The director resigned in writing, electronically, or in clear words at a board meeting. Words spoken elsewhere are left to counsel."
    (·.way ≠ .spokenElsewhere),
  (Rule.dec "141b.delivered" (dgcl "141" "(b)" "A resignation is effective when the resignation is delivered")
    "The corporation had received the resignation." (fun r => ∃ d ∈ r.delivered.day?, d ≤ r.on)).dated (·.delivered),
  (Rule.dec "141b.start" (dgcl "141" "(b)"
      "unless the resignation specifies a later effective date or an effective date determined upon the happening of an event or events")
    "If the resignation names a later day or an event, that has come." (·.Started)).dated (fun r => match r.start with | .whenEvent h => h | _ => .never),
  -- Taking back any other resignation before it starts: the statute does not say.
  (Rule.split "141b.taken-back" (dgcl "141" "(b)"
      "A resignation which is conditioned upon the director failing to receive a specified vote for reelection as a director may provide that it is irrevocable.")
    "The director did not take it back, tried only after it was in force, or could not: it depends on losing a vote and says that it is final."
    (fun r => r.irrevocableOnLostVote = true ∨ ∀ t ∈ r.takenBack.day?, r.TooLateToTakeBack t)).dated
    (fun r => if r.irrevocableOnLostVote then .never else r.takenBack)
]

/-! ## §141(e), (h), (i): relying on others, pay, meeting by phone -/

/-- On whose word a director relied. -/
inductive ReliedOn where
  | companyRecords
  | officerOrEmployee
  | boardCommittee
  /-- Anyone else, such as a law firm, an accountant or a banker. -/
  | outsider
deriving DecidableEq, Repr

structure Reliance where
  source : ReliedOn
  goodFaith : Option Bool
  /-- The director reasonably believed that the matter was within the outsider's professional or expert competence. -/
  withinExpertise : Option Bool := none
  /-- The outsider was selected with reasonable care by or for the corporation. -/
  chosenWithCare : Option Bool := none
deriving DecidableEq, Repr

/-- `defective` means that this protection does not apply, not that the director is liable. -/
def relianceRules : List (Rule Reliance) := [
  .attested "141e.good-faith" (dgcl "141" "(e)" "be fully protected in relying in good faith upon the records of the corporation")
    "The director relied on it in good faith." (·.goodFaith),
  (Rule.attested "141e.expertise" (dgcl "141" "(e)"
      "as to matters the member reasonably believes are within such other person’s professional or expert competence")
    "The director reasonably believed that the outside adviser was competent on the matter." (·.withinExpertise)).when (·.source = .outsider),
  (Rule.attested "141e.chosen-with-care" (dgcl "141" "(e)" "who has been selected with reasonable care by or on behalf of the corporation")
    "The outside adviser was chosen with reasonable care." (·.chosenWithCare)).when (·.source = .outsider)
]

/-- The board sets the pay of its own members. It is also a deal with insiders, see `InsiderDeal`. -/
structure DirectorPay where
  setByBoard : Bool
  /-- The charter or bylaws take this power away from the board. -/
  restricted : Bool
deriving DecidableEq, Repr

def directorPayRules : List (Rule DirectorPay) := [
  .dec "141h.pay" (dgcl "141" "(h)"
      "Unless otherwise restricted by the certificate of incorporation or bylaws, the board of directors shall have the authority to fix the compensation of directors.")
    "The board set the pay of directors only if the charter and bylaws leave it that power."
    (fun p => p.setByBoard = true → p.restricted = false)
]

/-- Directors join a meeting by phone or video. -/
structure RemoteAttendance where
  /-- The charter or bylaws restrict it. -/
  restricted : Bool
  /-- Everybody in the meeting can hear everybody else. -/
  allCanHear : Bool
deriving DecidableEq, Repr

/-- If a rule fails, those directors do not count as present. -/
def remoteAttendanceRules : List (Rule RemoteAttendance) := [
  .dec "141i.permitted" (dgcl "141" "(i)" "Unless otherwise restricted by the certificate of incorporation or bylaws, members of the board of directors of any corporation")
    "The charter and bylaws allow joining by phone or video." (·.restricted = false),
  .dec "141i.all-can-hear" (dgcl "141" "(i)" "by means of which all persons participating in the meeting can hear each other")
    "Everyone in the meeting could hear everyone else." (·.allCanHear = true)
]

/-! ## §§141(g), 229: a board meeting -/

inductive NoticeCure where
  /-- The director signed a waiver or sent one electronically, before or after the meeting. -/
  | waived
  /-- The director came. -/
  | attended
  /-- The director came only to object, at the start, that the meeting was not lawfully called. -/
  | attendedToObject
  | nothing
deriving DecidableEq, Repr

/-- Was a board meeting properly called for one director who may have been missed? For the vote itself see the checks on board action. In an emergency see
`emergency-board-meeting`. -/
structure BoardMeetingCall where
  outsideDelaware : Bool := false
  /-- The charter or bylaws forbid meeting there. -/
  placeForbidden : Bool := false
  /-- The bylaws, the charter or a board rule ask for notice of this meeting. For regular meetings they often do not.
  For a special meeting enter `null` if they say nothing: then `special` settles it. -/
  noticeNeeded : Option Bool
  /-- A special meeting: called for the occasion, not one whose day the bylaws or the board fixed in advance. -/
  special : Option Bool := none
  /-- This director got that notice, in time. -/
  noticeGiven : Option Bool
  cure : NoticeCure
  /-- For a waiver: the charter and the bylaws do not ask that it name the business or purpose of the meeting, or it does. Few ask. Leave it out only if
  nobody doubts it. -/
  waiverAsDocumentsAsk : Option Bool := some true
deriving DecidableEq, Repr

namespace BoardMeetingCall
def Fine (c : BoardMeetingCall) : Prop :=
  c.noticeNeeded = some false ∨ c.noticeGiven = some true ∨ c.cure = .waived ∨ c.cure = .attended
deriving Decidable
def Missed (c : BoardMeetingCall) : Prop :=
  c.noticeNeeded = some true ∧ c.noticeGiven = some false ∧ c.cure ≠ .waived ∧ c.cure ≠ .attended
deriving Decidable
end BoardMeetingCall

def boardMeetingCallRules : List (Rule BoardMeetingCall) := [
  .dec "141g.place" (dgcl "141" "(g)"
      "Unless otherwise restricted by the certificate of incorporation or bylaws, the board of directors of any corporation organized under this chapter may hold its meetings, and have an office or offices, outside of this State.")
    "The board may meet anywhere, unless the charter or bylaws forbid it." (fun c => c.outsideDelaware = true → c.placeForbidden = false),
  .split "229.director" (dgcl "229" ""
      "a written waiver, signed by the person entitled to notice, or a waiver by electronic transmission by the person entitled to notice, whether before or after the time stated therein, shall be deemed equivalent to notice")
    "The director got the notice that the bylaws ask for, waived it, or came to the meeting for more than an objection to it."
    (·.Fine) (·.Missed) (by rintro c ⟨h1, h2, h3, h4⟩ (h | h | h | h) <;> simp_all),
  (Rule.split "229.director-waiver" (dgcl "229" ""
      "need be specified in any written waiver of notice or any waiver by electronic transmission unless so required by the certificate of incorporation or the bylaws")
    "A waiver in place of notice names the business of the meeting if the charter or the bylaws ask for that."
    (fun c => c.noticeNeeded = some false ∨ c.noticeGiven = some true ∨ c.waiverAsDocumentsAsk = some true)
    (fun c => c.noticeNeeded = some true ∧ c.noticeGiven = some false ∧ c.waiverAsDocumentsAsk = some false)
    (by rintro c ⟨h1, h2, h3⟩ (h | h | h) <;> simp_all)).when (·.cure = .waived)
]

/-! ## §§142, 143: officers, and loans to them -/

structure OfficerSetup where
  /-- The bylaws, or a board resolution that agrees with them, state the titles and duties. -/
  titlesStated : Bool
  /-- One officer has the duty to record the meetings of stockholders and directors. -/
  recorder : Bool
  /-- One person holds several offices. -/
  samePerson : Bool
  /-- The charter or bylaws forbid that. -/
  samePersonBarred : Bool
  /-- There are officers enough to sign what the corporation has to sign: state filings (§103, one officer) and stock certificates
  (§158, any two). -/
  canSign : Option Bool := none
deriving DecidableEq, Repr

/-- Duties. A failure to elect officers does not dissolve or otherwise affect the corporation (§142(d)). -/
def officerDuties : List (Rule OfficerSetup) := [
  .dec "142a.titles" (dgcl "142" "(a)"
      "shall have such officers with such titles and duties as shall be stated in the bylaws or in a resolution of the board of directors which is not inconsistent with the bylaws")
    "The bylaws or the board state the titles and duties of the officers." (·.titlesStated = true),
  .attested "142a.signers" (dgcl "142" "(a)"
      "as may be necessary to enable it to sign instruments and stock certificates which comply with §§ 103(a)(2) and 158 of this title")
    "There are officers enough to sign state filings and stock certificates." (·.canSign),
  .dec "142a.recorder" (dgcl "142" "(a)" "One of the officers shall have the duty to record the proceedings of the meetings of the stockholders and directors in a book to be kept for that purpose.")
    "One officer has the duty to keep the minutes." (·.recorder = true),
  .dec "142a.same-person" (dgcl "142" "(a)" "Any number of offices may be held by the same person unless the certificate of incorporation or bylaws otherwise provide.")
    "One person holds several offices only if the charter and bylaws do not forbid it."
    (fun o => o.samePerson = true → o.samePersonBarred = false)
]

/-- What the bylaws say on how an officer is chosen or a vacancy filled. The certificate of incorporation may say it instead
(§102(b)(1)), so read both. -/
inductive OfficerClause where
  | silent
  | followed
  | notFollowed
deriving DecidableEq, Repr

structure OfficerChoice where
  /-- The office was vacant after a death, a resignation or a removal. -/
  vacancy : Bool
  /-- Whether the bylaws or the certificate of incorporation say how to choose the officer, or how to fill the vacancy, and whether
  that was followed. `none`: nobody has read them. -/
  clause : Option OfficerClause
  /-- The board, or another body that governs the corporation in its place, chose the officer or decided how the officer is chosen. -/
  byBoard : Bool
deriving DecidableEq, Repr

def OfficerChoice.Proper (o : OfficerChoice) : Prop :=
  o.clause = some .followed ∨ (o.clause = some .silent ∧ o.byBoard = true)
deriving Decidable

def officerChoiceRules : List (Rule OfficerChoice) := [
  -- "By the bylaws or by the board" does not say which wins when the board ignores the bylaws.
  (Rule.split "142b.chosen" (dgcl "142" "(b)"
      "Officers shall be chosen in such manner and shall hold their offices for such terms as are prescribed by the bylaws or determined by the board of directors or other governing body.")
    "The officer was chosen as the bylaws or the charter say or, if they say nothing, by the board or other governing body."
    (·.Proper) (fun o => ¬ o.Proper ∧ o.clause ≠ none ∧ o.byBoard = false) (fun _ h => h.1)).when (·.vacancy = false),
  (Rule.split "142e.vacancy" (dgcl "142" "(e)"
      "In the absence of such provision, the vacancy shall be filled by the board of directors or other governing body.")
    "The vacant office was filled as the bylaws or the charter say or, if they say nothing, by the board or other governing body."
    (·.Proper) (fun o => ¬ o.Proper ∧ o.clause ≠ none) (fun _ h => h.1)).when (·.vacancy = true)
]

/-- The corporation lends money to somebody, guarantees a debt or helps in another way. -/
structure InsiderLoan where
  /-- How the board voted on it, or on the program or policy it falls under. If it voted on neither: a meeting with nobody present. -/
  board : BoardAct
  /-- The borrower is an officer or employee of the corporation or of its subsidiary. A director may be one too. For a loan to anybody else see
  `company-spending`. -/
  officerOrEmployee : Bool
  /-- It is a guaranty of somebody's debt, not a loan or other help. §143 leaves other powers to give guaranties untouched, see
  `guaranty`. `none`: not known. -/
  guaranty : Option Bool := none
  /-- The directors judged that the loan may reasonably be expected to benefit the corporation. -/
  benefitFound : Option Bool
  secured : Bool
  /-- The board approved the security, if there is one. -/
  securityApproved : Option Bool := none
deriving DecidableEq, Repr

/-- §143 sets the conditions. It does not speak of loans to others, and it leaves other powers to give guaranties untouched. There
the management may have authority without a vote of the board (§141(a)), so a condition that fails is a question. -/
def InsiderLoan.governed (l : InsiderLoan) : Option Bool :=
  if l.officerOrEmployee = true ∧ l.guaranty = some false then some true else none

/-- A loan to a director or officer is also a deal with an insider, see `InsiderDeal`. The benefit and the security
matter only for the borrowers whom §143 names. -/
def insiderLoanCore : List (Rule InsiderLoan) := [
  -- §143 does not forbid loans to others, such as an outside director. It only does not speak of them.
  .split "143.borrower" (dgcl "143" "" "any officer or other employee of the corporation or of its subsidiary, including any officer or employee who is a director")
    "The borrower is an officer or employee of the corporation or of its subsidiary." (·.officerOrEmployee = true),
  ((Rule.attested "143.benefit" (dgcl "143" "" "whenever, in the judgment of the directors, such loan, guaranty or assistance may reasonably be expected to benefit the corporation")
    "The directors judged that the loan should benefit the corporation." (·.benefitFound)).whenKnown (·.governed)).when
      (·.officerOrEmployee = true),
  (((Rule.attested "143.security" (dgcl "143" "" "may be unsecured, or secured in such manner as the board of directors shall approve")
    "The board approved the security, if there is one." (·.securityApproved)).when (·.secured = true)).whenKnown
      (·.governed)).when (·.officerOrEmployee = true)
]

def insiderLoanRules : List (Rule InsiderLoan) :=
  boardRules.map (fun r => (r.on InsiderLoan.board).whenKnown (·.governed)) ++ insiderLoanCore

/-! ## §142(b): an officer leaves -/

inductive OfficerEvent where
  /-- Resigned in writing. `inForce`: the company has the letter, and any later day that it names has come. `null` if the officer took
  it back. -/
  | wroteResignation (inForce : Option Bool)
  /-- Resigned by word of mouth only. -/
  | spokeResignation
  /-- A successor was chosen for this office and took it. -/
  | successor
  /-- Dismissed from this office. `byRightBody`: by the board, or as the bylaws say. -/
  | removedFromOffice (byRightBody : Option Bool)
  /-- Removed or resigned as a *director* only. -/
  | leftBoardOnly
  /-- The term ran out and nobody was chosen. -/
  | termRanOut
deriving DecidableEq, Repr

/-- Is a person no longer an officer (president, secretary, ...)? -/
structure OfficerExit where
  event : OfficerEvent
deriving DecidableEq, Repr

def officerExitRules : List (Rule OfficerExit) := [
  .dec "142b.term" (dgcl "142" "(b)"
      "Each officer shall hold office until such officer’s successor is elected and qualified or until such officer’s earlier resignation or removal.")
    "The officer resigned, was removed from that office, or has a successor. Leaving the board, or the end of the term, is not enough."
    (fun e => e.event ≠ .leftBoardOnly ∧ e.event ≠ .termRanOut),
  .split "142b.written" (dgcl "142" "(b)" "Any officer may resign at any time upon written notice to the corporation.")
    "The officer resigned in writing, the company has the letter, and the day it names has come. Spoken words are left to counsel."
    (fun e => e.event ≠ .spokeResignation ∧ e.event ≠ .wroteResignation none ∧ e.event ≠ .wroteResignation (some false))
    (·.event = .wroteResignation (some false)) (fun _ h h' => h'.2.2 h),
  -- §142 speaks of removal, but does not say who may remove an officer. So the wrong body is a question, not a breach.
  .confirmed "142b.removed" (dgcl "142" "(b)" "as are prescribed by the bylaws or determined by the board of directors or other governing body")
    "If the officer was removed, the board did it, or whoever may do it under the bylaws."
    (fun e => match e.event with | .removedFromOffice b => b | _ => some true)
]

/-! ## §144(d): who counts as disinterested, and what a controlling stockholder can owe -/

/-- May a director of a listed company be presumed disinterested in a deal? Without the presumption, see `director-interest`. -/
structure DisinterestPresumption where
  /-- The company has a class of stock on a national securities exchange. -/
  listed : Bool
  isParty : Bool
  /-- The board decided that the director meets the exchange's tests of independence from the corporation and, if the deal involves a controlling
  stockholder or a control group, from them too. -/
  boardFoundIndependent : Option Bool
  /-- Substantial and particular facts show that the director has a material interest, or a material relationship with someone who has one. -/
  rebutted : Option Bool
deriving DecidableEq, Repr

def disinterestPresumptionRules : List (Rule DisinterestPresumption) := [
  .dec "144d2.listed" (dgcl "144" "(d)(2)" "Any director of a corporation that has a class of stock listed on a national securities exchange shall be presumed to be a disinterested director")
    "The company is listed." (·.listed = true),
  .dec "144d2.not-party" (dgcl "144" "(d)(2)" "with respect to an act or transaction to which such director is not a party")
    "The director is not a party to the deal." (·.isParty = false),
  .attested "144d2.independent" (dgcl "144" "(d)(2)"
      "if the board of directors shall have determined that such director satisfies the applicable criteria for determining director independence from the corporation and, if applicable with respect to the act or transaction, the controlling stockholder or control group")
    "The board decided that the director meets the exchange's tests of independence." (·.boardFoundIndependent),
  .attested "144d2.not-rebutted" (dgcl "144" "(d)(2)" "which presumption shall be heightened and may only be rebutted by substantial and particularized facts")
    "No substantial and particular facts show an interest or a relationship." (·.rebutted.map (!·))
]

/-- Is a controlling stockholder, or a member of a control group, safe from paying damages for a breach of fiduciary duty? Whether someone controls
is for `control-test`. Not for a lawsuit that the law before 2025 governs (85 Del. Laws, c. 6, § 3), nor for claims other than fiduciary duty. -/
structure ControllerDamages where
  /-- The claim is made against them as controlling stockholder, by the company or its stockholders. As a director or officer, see
  `exculpation-defense`. -/
  asController : Bool
  /-- The claim asks for money damages. An order of the court to stop or undo a deal is something else. -/
  moneyDamages : Bool
  /-- A breach of the duty of loyalty. -/
  disloyal : Option Bool
  /-- An act or omission not in good faith, or with intentional misconduct or a knowing violation of law. -/
  badFaith : Option Bool
  personalBenefit : Option Bool
  /-- The claim is about a deal that §144(b) or (c) protects, because of an independent committee, a vote of disinterested stockholders or
  fairness (see `insider-deal`). A breach of fiduciary duty then leads to no damages, whatever the other answers. -/
  dealProtected : Option Bool := none
deriving DecidableEq, Repr

/-- The limits of (d)(5) matter only if the deal has no protection of its own. -/
def ControllerDamages.exceptionsCount (c : ControllerDamages) : Option Bool := c.dealProtected.map (!·)

def controllerDamagesRules : List (Rule ControllerDamages) := [
  -- A court may still stop a protected deal on other grounds, such as a vote that broke the charter (§144(d)(6)).
  .split "144d5.scope" (dgcl "144" "(d)(5)"
      "No person who is a controlling stockholder or member of a control group shall be liable in such capacity to the corporation or its stockholders for monetary damages for breach of fiduciary duty")
    "The claim is for money damages, and against the person as a controlling stockholder or over a protected deal."
    (fun c => c.moneyDamages = true ∧ (c.asController = true ∨ c.dealProtected = some true))
    (fun c => c.dealProtected = some false ∧ ¬ (c.asController = true ∧ c.moneyDamages = true))
    (by rintro c ⟨h, h'⟩ ⟨h1, h2 | h2⟩ <;> simp_all),
  (Rule.attested "144d5a.loyal" (dgcl "144" "(d)(5)a" "A breach of the duty of loyalty to the corporation or the other stockholders")
    "It was not a breach of loyalty." (·.disloyal.map (!·))).whenKnown (·.exceptionsCount),
  (Rule.attested "144d5b.good-faith" (dgcl "144" "(d)(5)b" "Acts or omissions not in good faith or which involve intentional misconduct or a knowing violation of law")
    "The person acted in good faith, without intentional misconduct." (·.badFaith.map (!·))).whenKnown (·.exceptionsCount),
  (Rule.attested "144d5c.benefit" (dgcl "144" "(d)(5)c" "Any transaction from which the person derived an improper personal benefit")
    "The person got no improper benefit from it." (·.personalBenefit.map (!·))).whenKnown (·.exceptionsCount)
]

/-! ## §144(e): who controls the company, and which director has no interest -/

/-- Is someone a "controlling stockholder" under §144? Count the shares of affiliates and associates. Several people who act together by
agreement are entered as one: together they can be a control group (§144(e)(1)). -/
structure ControlTest where
  /-- The person's votes in the election of directors. If one class elects directors who hold a majority of the board's votes, and the
  person's share is larger in that class, enter the votes in that class. -/
  votes : Nat
  /-- All votes outstanding, in the same election or class. Shares that a warrant or option could still bring do not count
  (*In re R1 RCM*, Del. Ch. Oct. 28, 2026). -/
  outstanding : Nat
  /-- By contract or otherwise, the person can have a majority of the board elected. In *R1 RCM* a right to nominate a majority was enough at an
  early stage, because the company had to do its best to seat them. -/
  picksMajority : Bool
  /-- The person has the power to run the business. If all there is are vetoes over the budget, hiring and the like, enter `null`: whether they
  are enough is not settled. -/
  runsBusiness : Option Bool
  /-- Together, the stake and that power come to the same as owning a majority. A judgment. -/
  likeMajority : Option Bool
deriving DecidableEq, Repr

namespace ControlTest
def Sure (c : ControlTest) : Prop := (Threshold.majority : Threshold .outstanding).Met c.votes ⟨c.outstanding⟩ ∨ c.picksMajority = true
deriving Decidable
def Third (c : ControlTest) : Prop := (Threshold.atLeast 1 3 : Threshold .outstanding).Met c.votes ⟨c.outstanding⟩
deriving Decidable
def Controls (c : ControlTest) : Prop := c.Sure ∨ (c.Third ∧ c.runsBusiness = some true ∧ c.likeMajority = some true)
deriving Decidable
def DoesNot (c : ControlTest) : Prop := ¬ c.Sure ∧ (¬ c.Third ∨ c.runsBusiness = some false ∨ c.likeMajority = some false)
deriving Decidable
end ControlTest

def controlTestRules : List (Rule ControlTest) := [
  .split "144e2.controls" (dgcl "144" "(e)(2)"
      "Has the power functionally equivalent to that of a stockholder that owns or controls a majority in voting power")
    "The person has a majority, picks a majority of the board, or has at least a third, runs the business and so has the same power."
    (·.Controls) (·.DoesNot) (by rintro c ⟨h1, h2⟩ (h | ⟨h3, h4, h5⟩); exact h1 h; rcases h2 with h | h | h <;> simp_all)
]

/-- Is a director "disinterested" in a deal under §144? -/
structure DirectorInterest where
  /-- The director is a party to the deal. -/
  isParty : Bool
  /-- The director gets a benefit from it, or avoids a loss, that the stockholders in general do not share, and that would reasonably be
  expected to impair their judgment. A gain in step with all other stockholders is none. -/
  materialInterest : Option Bool
  /-- The director has a tie (family, money, work) to someone with a material interest that would reasonably be expected to impair
  their judgment. That someone with an interest proposed or elected the director is not enough by itself. -/
  impairingTie : Option Bool
deriving DecidableEq, Repr

def directorInterestRules : List (Rule DirectorInterest) := [
  .dec "144e4.party" (dgcl "144" "(e)(4)" "a director who is not a party to the act or transaction") "The director is not a party to the deal."
    (·.isParty = false),
  .attested "144e4.interest" (dgcl "144" "(e)(4)" "does not have a material interest in the act or transaction")
    "The director has no material interest in the deal." (·.materialInterest.map (!·)),
  .attested "144e8.tie" (dgcl "144" "(e)(8)"
      "would reasonably be expected to impair the objectivity of the director’s judgment when participating in the negotiation, authorization, or approval")
    "The director has no tie to an interested person that would impair their judgment." (·.impairingTie.map (!·))
]

end GovLean.US.DE
