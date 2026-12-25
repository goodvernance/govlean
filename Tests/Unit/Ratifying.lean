import GovLean.US.DE.DGCL.Ratifying

namespace GovLean.Tests.Ratifying
open GovLean GovLean.US.DE

/-! ## §204(h): what can be ratified -/

/-- Options that nobody approved. -/
def grant : RatifiableAct := { actTaken := some true, approvalFailed := some true }
example : check ratifiableActRules grant = .valid := by decide
/-- A promise of shares that was never carried out. -/
example : check ratifiableActRules { grant with actTaken := some false } = .defective ["204h.real-act"] := by decide
example : check ratifiableActRules { grant with actTaken := none } = .deferToCounsel ["204h.real-act"] := by decide
/-- The split was properly approved, and now the founders want another ratio. -/
example : check ratifiableActRules { grant with approvalFailed := some false } = .defective ["204h1.approval-failed"] := by decide
example : check ratifiableActRules { grant with approvalFailed := none } = .deferToCounsel ["204h1.approval-failed"] := by decide
example : check ratifiableActRules { grant with withinPower := some false } = .defective ["204h1.within-power"] := by decide
example : check ratifiableActRules { grant with withinPower := none } = .deferToCounsel ["204h1.within-power"] := by decide

/-! ## §204(h)(6): from when a ratification counts -/

/-- The board resolved on 1 March and the stockholders approved on 1 April. No certificate is needed. -/
def repair (asOf : Day) : RatificationEffect :=
  { resolved := .ymd 2026 3 1, vote := .needed (.on (.ymd 2026 4 1)), moment := .noCertificate none, asOf }
example : check ratificationEffectRules (repair (.ymd 2026 4 1)) = .valid := by decide
example : check ratificationEffectRules (repair (.ymd 2026 3 31)) = .defective ["204h6.approved"] := by decide
example : check ratificationEffectRules { repair (.ymd 2026 3 31) with vote := .needed .never } = .defective ["204h6.approved"] := by decide
example : check ratificationEffectRules { repair (.ymd 2026 3 31) with vote := .needed .unknown } = .deferToCounsel ["204h6.approved"] := by decide
example : check ratificationEffectRules { repair (.ymd 2026 3 1) with vote := .notNeeded } = .valid := by decide
example : check ratificationEffectRules { repair (.ymd 2026 2 28) with vote := .notNeeded } = .defective ["204h6.approved"] := by decide
/-- The resolutions name a later day. -/
example : check ratificationEffectRules { repair (.ymd 2026 5 1) with moment := .noCertificate (some (.ymd 2026 5 1)) } = .valid := by decide
example : check ratificationEffectRules { repair (.ymd 2026 5 1) with moment := .noCertificate (some (.ymd 2026 5 2)) } = .defective ["204h6.chosen"] := by decide
/-- A certificate of validation is needed: in effect that day, a day later, or nobody knows. -/
example : check ratificationEffectRules { repair (.ymd 2026 5 1) with moment := .certificateNeeded (some (.ymd 2026 5 1)) } = .valid := by decide
example : check ratificationEffectRules { repair (.ymd 2026 5 1) with moment := .certificateNeeded (some (.ymd 2026 5 2)) } =
    .defective ["204h6.certificate"] := by decide
example : check ratificationEffectRules { repair (.ymd 2026 5 1) with moment := .certificateNeeded none } = .deferToCounsel ["204h6.certificate"] := by decide

/-! ## §204(h): the board's judgment on doubtful shares -/

example : check shareJudgmentRules ⟨true, some false, false⟩ = .valid := by decide
example : check shareJudgmentRules ⟨false, some false, false⟩ = .defective ["204h.board-judgment"] := by decide
example : check shareJudgmentRules ⟨true, some false, true⟩ = .defective ["204h.board-judgment"] := by decide
example : check shareJudgmentRules ⟨true, some true, false⟩ = .defective ["204h.no-fraud"] := by decide
example : check shareJudgmentRules ⟨true, none, false⟩ = .deferToCounsel ["204h.no-fraud"] := by decide

end GovLean.Tests.Ratifying
