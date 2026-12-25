import GovLean.US.DE.DGCL.Basic

/-! # §141: action by the board of directors and its committees -/

namespace GovLean.US.DE

/-- How the board acted. Counts are director votes (one each unless the charter says
otherwise, §141(d)). A director who sent a proxy is neither present nor voting (*Lippman v. Kehoe Stenograph*, Del. Ch. 1915). -/
inductive BoardForm where
  | meeting (present yes : Nat)
  | writtenConsent (signed : Nat)
deriving DecidableEq, Repr

/-- A decision of the board of a corporation with stock. For the governing body of a company without stock see `governing-body-act`. -/
structure BoardAct where
  /-- Total number of directors: the whole board, vacancies included. -/
  total : Nat
  /-- Directors actually in office. -/
  inOffice : Nat
  form : BoardForm
  /-- Quorum set by the charter or bylaws, if any. Below a third of all seats it only counts in a company without stock, see `governing-body-act`. -/
  quorum : Option (Threshold .wholeBoard) := none
  /-- A greater vote set by the charter or bylaws, if any. -/
  greaterVote : Option (Threshold .dirPresent) := none
  /-- A greater vote measured against the whole board, if any. -/
  greaterVoteWhole : Option (Threshold .wholeBoard) := none
  /-- The charter or bylaws restrict action without a meeting. -/
  consentRestricted : Bool
deriving DecidableEq, Repr

namespace BoardAct

def whole (a : BoardAct) : Count .wholeBoard := ⟨a.total⟩

/-- Default: a majority of the total number. Otherwise the figure fixed by charter or bylaws. -/
def quorumRule (a : BoardAct) : Threshold .wholeBoard := a.quorum.getD .majority

/-- §141(b) sets a quorum for a meeting. Whether a consent needs one is for `boardRulings`. -/
def QuorumMet (a : BoardAct) : Prop :=
  match a.form with
  | .meeting present _ => a.quorumRule.Met present a.whole
  | .writtenConsent _ => True

def VoteMet (a : BoardAct) : Prop :=
  match a.form with
  | .meeting present yes =>
      (Threshold.majority : Threshold .dirPresent).Met yes ⟨present⟩ ∧
        AlsoMeets a.greaterVote yes ⟨present⟩ ∧ AlsoMeets a.greaterVoteWhole yes a.whole
  | .writtenConsent signed => AlsoMeets a.greaterVoteWhole signed a.whole

/-- Directors in favor. -/
def yes (a : BoardAct) : Nat :=
  match a.form with
  | .meeting _ yes => yes
  | .writtenConsent signed => signed

def ConsentOk (a : BoardAct) : Prop :=
  match a.form with
  | .meeting _ _ => True
  | .writtenConsent signed => a.consentRestricted = false ∧ 0 < signed ∧ signed = a.inOffice

/-- An overriding quorum may not go below one third of the total number of directors. -/
def QuorumFloor (a : BoardAct) : Prop :=
  match a.quorum with
  | none => True
  | some t => 0 < t.den ∧ t.den ≤ 3 * t.num

/-- A majority of all seats came, or everybody signed: then nothing turns on a clause that sets a lower quorum. -/
def QuorumWithoutClause (a : BoardAct) : Prop :=
  match a.form with
  | .meeting present _ => (Threshold.majority : Threshold .wholeBoard).Met present a.whole
  | .writtenConsent _ => True

/-- The numbers describe a possible board. -/
def Counts (a : BoardAct) : Prop :=
  0 < a.total ∧ a.inOffice ≤ a.total ∧
    match a.form with
    | .meeting present yes => present ≤ a.inOffice ∧ yes ≤ present
    | .writtenConsent signed => signed ≤ a.inOffice

instance (a : BoardAct) : Decidable a.QuorumMet := by unfold QuorumMet; split <;> infer_instance
instance (a : BoardAct) : Decidable a.VoteMet := by unfold VoteMet; split <;> infer_instance
instance (a : BoardAct) : Decidable a.ConsentOk := by unfold ConsentOk; split <;> infer_instance
instance (a : BoardAct) : Decidable a.QuorumFloor := by unfold QuorumFloor; split <;> infer_instance
instance (a : BoardAct) : Decidable a.QuorumWithoutClause := by unfold QuorumWithoutClause; split <;> infer_instance
instance (a : BoardAct) : Decidable a.Counts := by unfold Counts; split <;> infer_instance

end BoardAct

/-- What the statute asks of a board decision. The checks use `boardRules`, which adds the court rulings. -/
def boardStatuteRules : List (Rule BoardAct) := [
  .dec "141b.size" (dgcl "141" "(b)"
      "The board of directors of a corporation shall consist of 1 or more members")
    "The board has at least one seat and the head-counts are consistent." (·.Counts),
  (Rule.dec "141b.quorum-floor" (dgcl "141" "(b)"
      "a number less than a majority shall constitute a quorum which in no case shall be less than ⅓ of the total number of directors")
    "A lower quorum set by charter or bylaws, if the decision needs it, is at least one third of the total number of directors."
    (·.QuorumFloor)).when (¬ ·.QuorumWithoutClause),
  .dec "141b.quorum" (dgcl "141" "(b)"
      "A majority of the total number of directors shall constitute a quorum for the transaction of business")
    "A quorum was present at the meeting, counted against the total number of directors."
    (·.QuorumMet),
  .dec "141b.vote" (dgcl "141" "(b)"
      "The vote of the majority of the directors present at a meeting at which a quorum is present shall be the act of the board of directors")
    "A majority of the directors present voted yes, and any greater vote required was reached."
    (·.VoteMet),
  .dec "141f.consent" (dgcl "141" "(f)"
      "may be taken without a meeting if all members of the board or committee, as the case may be, consent thereto in writing, or by electronic transmission")
    "Action without a meeting was permitted and every director in office consented."
    (·.ConsentOk)
]

/-- What a committee is asked to do (corporations governed by §141(c)(2)). -/
inductive CommitteeMatter where
  | ordinary
  | electOrRemoveDirectors
  /-- A matter the DGCL itself requires to be submitted to stockholders. -/
  | stockholderMatter
  | bylaws
deriving DecidableEq, Repr

/-- What a committee may decide. Who sits on it and how it votes: `committee-vote`. -/
structure CommitteeAct where
  /-- Incorporated on or after July 1, 1996, or elected into (c)(2). For any other company see `older-committee`. -/
  under_c2 : Bool
  matter : CommitteeMatter
  /-- Within the authority given by board resolution or bylaws. -/
  authorized : Bool
deriving DecidableEq, Repr

def committeeRules : List (Rule CommitteeAct) := [
  .split "141c2.regime" (dgcl "141" "(c)(1)"
      "All corporations incorporated on or after July 1, 1996, shall be governed by paragraph (c)(2) of this section")
    "The corporation is governed by (c)(2); older corporations have different limits, not modeled."
    (·.under_c2 = true),
  .dec "141c2.scope" (dgcl "141" "(c)(2)"
      "Any such committee, to the extent provided in the resolution of the board of directors, or in the bylaws of the corporation, shall have and may exercise all the powers and authority of the board of directors")
    "The committee acted within the authority it was given." (·.authorized = true),
  (Rule.dec "141c2.reserved" (dgcl "141" "(c)(2)"
      "approving or adopting, or recommending to the stockholders, any action or matter (other than the election or removal of directors) expressly required by this chapter to be submitted to stockholders for approval or (ii) adopting, amending or repealing any bylaw of the corporation")
    "The committee did not act on a stockholder-approval matter or on the bylaws."
    (fun a => a.matter ≠ .stockholderMatter ∧ a.matter ≠ .bylaws)).when (·.under_c2 = true)
]

end GovLean.US.DE
