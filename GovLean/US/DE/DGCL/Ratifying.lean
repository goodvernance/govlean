import GovLean.US.DE.DGCL.Holders

/-!
# §204(h): what can be ratified, from when a ratification counts, and the board's judgment on doubtful shares

The ratification itself is in `S204.lean`, what follows it in `Holders.lean`.
-/

namespace GovLean.US.DE

/-- Is this a mistake that `ratification` or `first-board-ratified` can repair? Neither of them asks this. Shares issued beyond the authorized number count too. -/
structure RatifiableAct where
  /-- The company, in some form, really did take the act or issue the shares, on the day given, however badly. An idea, a promise or a remark is no act. -/
  actTaken : Option Bool
  /-- A corporation may do such a thing at all. Leave it out only if nobody doubts it: almost everything lawful counts. -/
  withinPower : Option Bool := some true
  /-- What went wrong is an approval that is missing or faulty under the law, the charter, the bylaws, a plan, a contract or a proxy statement, and because of
  it the act is void or a court could undo it. False if the act was properly approved and people now want another result. -/
  approvalFailed : Option Bool
deriving DecidableEq, Repr

def ratifiableActRules : List (Rule RatifiableAct) := [
  validityRequestRules[1].on fun a => { applicant := .company, ratified := true, actTaken := a.actTaken },
  .attested "204h1.within-power" (dgcl "204" "(h)(1)"
      "at the time such act or transaction was purportedly taken would have been, within the power of a corporation under subchapter II of this chapter")
    "It is something that a corporation may do." (·.withinPower),
  .attested "204h1.approval-failed" (dgcl "204" "(h)(1)" "but is void or voidable due to a failure of authorization")
    "The act is void, or can be undone, because an approval was missing or faulty." (·.approvalFailed)
]

example : validityRequestRules[1].id = "204h.real-act" := rfl

inductive RatifyingVote where
  /-- No stockholder vote was needed. -/
  | notNeeded
  /-- Day the stockholders approved the ratification. -/
  | needed (approved : Event)
deriving DecidableEq, Repr

inductive ValidationMoment where
  /-- A certificate of validation must be filed (see `validation-filing`). `takesEffect`: the day it takes effect, once it is filed. -/
  | certificateNeeded (takesEffect : Option Day)
  /-- None is needed. `chosen`: a later day that the board's resolutions name, if any. -/
  | noCertificate (chosen : Option Day)
deriving DecidableEq, Repr

/-- Had a ratification taken effect by a certain day? The 120 days to challenge it run from then at the earliest, see `ratification-challenge`. -/
structure RatificationEffect where
  /-- Day the board adopted the resolutions. -/
  resolved : Day
  vote : RatifyingVote
  moment : ValidationMoment
  /-- The day you ask about. -/
  asOf : Day
deriving DecidableEq, Repr

namespace RatificationEffect
def approved (r : RatificationEffect) : Event := match r.vote with | .notNeeded => .on r.resolved | .needed e => e
/-- `none`: no such day exists. -/
def chosen? (r : RatificationEffect) : Option Day := match r.moment with | .noCertificate c => c | _ => none
/-- `none`: no certificate is needed. `some none`: one is, and its day is not known. -/
def certificate? (r : RatificationEffect) : Option (Option Day) := match r.moment with | .certificateNeeded d => some d | _ => none
end RatificationEffect

def ratificationEffectRules : List (Rule RatificationEffect) := [
  (Rule.dec "204h6.approved" (dgcl "204" "(h)(6)a."
      "The time at which the defective corporate act submitted to the stockholders for approval pursuant to subsection (c) of this section is approved by such stockholders")
    "The stockholders had approved the ratification by that day or, if no vote was needed, the board had resolved on it."
    (fun r => ∃ d ∈ r.approved.day?, d ≤ r.asOf)).dated (·.approved),
  .dec "204h6.chosen" (dgcl "204" "(h)(6)b." "the time, if any, specified by the board of directors in the resolutions adopted pursuant to paragraph (b)(1) or (b)(2) of this section")
    "A later day that the resolutions name had come." (fun r => ∀ d ∈ r.chosen?, d ≤ r.asOf),
  -- A certificate that is needed and was never filed: the section names no moment for that.
  .split "204h6.certificate" (dgcl "204" "(h)(6)c."
      "The time at which any certificate of validation filed pursuant to subsection (e) of this section shall become effective in accordance with § 103 of this title.")
    "If a certificate of validation is needed, it had taken effect."
    (fun r => ∀ c ∈ r.certificate?, ∃ d ∈ c, d ≤ r.asOf) (fun r => ∃ c ∈ r.certificate?, ∃ d ∈ c, r.asOf < d)
    (by
      rintro r ⟨c, hc, d, hd, h⟩ h'
      obtain ⟨d', hd', h2⟩ := h' c hc
      cases hd.symm.trans hd'
      simp only [Day.lt_def, Day.le_def] at *; omega)
]

/-- The board decided whether certain shares are valid or in doubt ("putative stock"). Is its judgment final? -/
structure ShareJudgment where
  boardDecided : Bool
  /-- There was actual fraud in the transaction. -/
  fraud : Option Bool
  /-- The Court of Chancery decided otherwise under §205. -/
  courtDecidedOtherwise : Bool
deriving DecidableEq, Repr

def shareJudgmentRules : List (Rule ShareJudgment) := [
  .dec "204h.board-judgment" (dgcl "204" "(h)"
      "the judgment of the board of directors that shares of stock are valid stock or putative stock shall be conclusive, unless otherwise determined by the Court of Chancery")
    "The board decided whether the shares are valid, and the Court of Chancery did not decide otherwise."
    (fun j => j.boardDecided = true ∧ j.courtDecidedOtherwise = false),
  .attested "204h.no-fraud" (dgcl "204" "(h)" "In the absence of actual fraud in the transaction") "There was no actual fraud." (·.fraud.map (!·))
]

end GovLean.US.DE
