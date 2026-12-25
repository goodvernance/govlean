import GovLean.US.DE.DGCL.Lifecycle

/-!
# §§344 to 353: more on close corporations

Becoming one before stock is paid for, protecting the status in court, and who answers for what. The charter, the ordinary way in and out, and deadlocks are in
`Lifecycle.lean`.
-/

namespace GovLean.US.DE
open Lifecycle

/-! ## §344: before stock is paid for -/

/-- A company that has not yet received any payment for its stock becomes a close corporation. Directors or incorporators decide (§241). Later see `close-election`. -/
structure EarlyCloseElection where
  amendment : EarlyAmendment
  charter : CloseCharter
  /-- The amendment says in words that the company elects to become a close corporation. The heading alone is not enough. -/
  electsInWords : Option Bool
  /-- Shares that are outstanding already though nobody has paid for them: how many of each class were for this step. Left out, the answer assumes that no share is
  outstanding. -/
  classShares : List Poll := []
deriving DecidableEq, Repr

def earlyCloseElectionCore : List (Rule EarlyCloseElection) := [
  .attested "344.early-statement" (dgcl "344" "" "which shall contain a statement that it elects to become a close corporation")
    "The amendment says that the company elects to become a close corporation." (·.electsInWords),
  .dec "344.early-two-thirds" (dgcl "344" "" "it must be approved by a vote of the holders of record of at least 2/3 of the shares of each class of stock of the corporation which are outstanding")
    "If shares are outstanding already, two thirds of every class approved." (fun e => EveryClassReaches (.atLeast 2 3) e.classShares)
]
def earlyCloseElectionRules : List (Rule EarlyCloseElection) :=
  earlyAmendmentRules.map (·.on EarlyCloseElection.amendment) ++ closeCharterRules.map (·.on EarlyCloseElection.charter) ++ earlyCloseElectionCore

/-! ## §348(b): going to court for the status -/

inductive CloseStatusApplicant where
  | company
  | stockholder
  | somebodyElse
deriving DecidableEq, Repr

/-- Somebody asks the Court of Chancery to stop or undo an act that would cost the company its status as a close corporation. The court decides. -/
structure CloseStatusSuit where
  applicant : CloseStatusApplicant
  /-- The company or a stockholder did it, or threatens to, and it conflicts with the conditions of the status, such as too many holders. True also, whoever does it,
  for a public offering of the stock, and for a transfer that breaks the charter or another restriction that §202 permits, such as one in the bylaws or in an agreement. -/
  breaksCondition : Option Bool
  /-- The stockholders gave up the status in the proper way (§346, see `close-exit`), and this act belongs to that. -/
  approvedAsExit : Option Bool
deriving DecidableEq, Repr

def closeStatusSuitRules : List (Rule CloseStatusSuit) := [
  .dec "348b.applicant" (dgcl "348" "(b)" "The Court of Chancery, upon the suit of the corporation or any stockholder, shall have jurisdiction")
    "The company or a stockholder asks." (·.applicant ≠ .somebodyElse),
  .attested "348b.act" (dgcl "348" "(b)" "by enjoining or setting aside any act or threatened act on the part of the corporation or a stockholder which would be inconsistent with any of the provisions or conditions")
    "Somebody did, or threatens, a public offering or a transfer of shares that is not allowed, or the company or a stockholder something that conflicts with the conditions of the status." (·.breaksCondition),
  .attested "348b.no-exit" (dgcl "348" "(b)" "unless it is an act approved in accordance with § 346 of this title")
    "The act is not part of giving up the status in the proper way." (·.approvedAsExit.map (!·))
]

/-! ## §350: directors bound by an agreement of the stockholders -/

/-- A director of a close corporation is blamed for a decision that an agreement of the stockholders made for the board. Is the director free of it? The stockholders who
signed then answer in their place, see `holder-as-director`. -/
structure RelievedDirectors where
  /-- There is a valid agreement of the kind described in `close-agreement`: in writing, by holders of more than half of the votes. -/
  validAgreement : Option Bool
  /-- The agreement controlled this very decision at that time. False if the board was free to decide. -/
  controlledByAgreement : Option Bool
deriving DecidableEq, Repr

def relievedDirectorsRules : List (Rule RelievedDirectors) := [
  .attested "350.agreement" (dgcl "350" "" "The effect of any such agreement shall be to relieve the directors")
    "There is a valid agreement of the stockholders that binds the board." (·.validAgreement),
  .attested "350.controlled" (dgcl "350" "" "to the extent and so long as the discretion or powers of the board in its management of corporate affairs is controlled by such agreement")
    "The agreement, and not the board, decided this matter." (·.controlledByAgreement)
]

/-! ## §353(c): the provisional director -/

/-- Somebody removes a provisional director, whom the court named for a stuck board. The other directors cannot do it. -/
structure ProvisionalDirectorRemoval where
  /-- The Court of Chancery ordered it. -/
  courtOrdered : Bool
  /-- The vote on it of all shares that may elect directors, counted in shares. Leave it out only if there was none. -/
  holders : Option Poll := none
  /-- The vote of the class of shares that asked the court for this director. Leave it out if no class asked, or if it did not vote. -/
  classThatAsked : Option Poll := none
deriving DecidableEq, Repr

def provisionalDirectorRemovalRules : List (Rule ProvisionalDirectorRemoval) := [
  .dec "353c.removal" (dgcl "353" "(c)"
      "removed by order of the Court of Chancery or by the holders of a majority of all shares then entitled to vote to elect directors or by the holders of two thirds of the shares of that class of voting shares which filed the application")
    "The court ordered it, or holders of more than half of all shares that elect directors decided it, or two thirds of the class that asked for the director."
    (fun r => r.courtOrdered = true ∨ (∃ p ∈ r.holders, p.WF ∧ (VoteStandard.ofOutstanding .majority).Met p) ∨
      ∃ p ∈ r.classThatAsked, p.WF ∧ (VoteStandard.ofOutstanding (.atLeast 2 3)).Met p)
]

/-- What the company pays a provisional director. -/
structure ProvisionalDirectorPay where
  /-- The Court of Chancery approved the pay that the two agreed on, or fixed it because they did not agree. False if it refused. Null as long as it has not decided. -/
  courtApprovedOrFixed : Option Bool
deriving DecidableEq, Repr

def provisionalDirectorPayRules : List (Rule ProvisionalDirectorPay) := [
  .attested "353c.pay" (dgcl "353" "(c)" "shall be determined by agreement between such person and the corporation subject to approval of the Court of Chancery")
    "The court approved the pay, or fixed it." (·.courtApprovedOrFixed)
]

end GovLean.US.DE
