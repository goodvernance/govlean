import GovLean.US.DE.DGCL.Misc

namespace GovLean.Tests.Misc
open GovLean.US.DE

example : check moneyBusinessRules { takesDeposits := false, issuesMoney := false } = .valid := by decide
example : check moneyBusinessRules { takesDeposits := true, issuesMoney := false } = .defective ["126a.deposits"] := by decide
example : check moneyBusinessRules { takesDeposits := false, issuesMoney := true } = .defective ["126a.money"] := by decide

/-- Signed on 2 March, before the company was formed. The buyer never backed out. -/
def promise : Subscription := { inWriting := true, signed := true, date := .ymd 2026 3 2, beforeFormation := true }
example : check subscriptionRules promise = .valid := by decide
example : check subscriptionRules { promise with inWriting := false } = .defective ["166.signed"] := by decide
example : check subscriptionRules { promise with signed := false } = .defective ["166.signed"] := by decide
/-- Backing out: one day before the six months end, and on the day they do. -/
example : check subscriptionRules { promise with withdrawnOn := .on (.ymd 2026 9 1) } = .valid := by decide
example : check subscriptionRules { promise with withdrawnOn := .on (.ymd 2026 9 2) } = .deferToCounsel ["165.six-months"] := by decide
/-- A promise made after the company was formed: §165 does not say. -/
example : check subscriptionRules { promise with withdrawnOn := .on (.ymd 2026 3 5), beforeFormation := false } =
    .deferToCounsel ["165.six-months"] := by decide
example : check subscriptionRules { promise with withdrawnOn := .on (.ymd 2026 3 5), releaseAgreed := true } =
    .defective ["165.six-months"] := by decide
example : check subscriptionRules { promise with withdrawnOn := .on (.ymd 2026 3 5), allowsWithdrawal := true } =
    .defective ["165.six-months"] := by decide
/-- The other subscribers let the buyer out: enough before the company exists, not said for later. -/
example : check subscriptionRules { promise with withdrawnOn := .on (.ymd 2026 3 5), othersAgreed := true } =
    .defective ["165.six-months"] := by decide
example : check subscriptionRules { promise with
    withdrawnOn := .on (.ymd 2026 3 5), othersAgreed := true, beforeFormation := false } =
    .deferToCounsel ["165.six-months"] := by decide
example : check subscriptionRules { promise with
    withdrawnOn := .on (.ymd 2026 3 5), releaseAgreed := true, beforeFormation := false } =
    .defective ["165.six-months"] := by decide

def newDirector : DirectorChoice := { naturalPerson := true, otherwiseQualified := some true }
example : check directorChoiceRules newDirector = .valid := by decide
example : check directorChoiceRules { newDirector with naturalPerson := false } = .defective ["141b.natural-person"] := by decide
example : check directorChoiceRules { newDirector with mustOwnStock := true } = .defective ["141b.stockholder"] := by decide
example : check directorChoiceRules { newDirector with mustOwnStock := true, ownsStock := true } = .valid := by decide
example : check directorChoiceRules { newDirector with otherwiseQualified := some false } = .defective ["141b.qualifications"] := by decide
example : check directorChoiceRules { newDirector with otherwiseQualified := none } = .deferToCounsel ["141b.qualifications"] := by decide

def lender : LenderRights := { vote := true, inspect := true, charterGivesVote := true, charterGivesInspection := true }
example : check lenderRightsRules lender = .valid := by decide
example : check lenderRightsRules { lender with charterGivesVote := false } = .defective ["221.vote"] := by decide
example : check lenderRightsRules { lender with charterGivesVote := false, vote := false } = .valid := by decide
example : check lenderRightsRules { lender with charterGivesInspection := false } = .defective ["221.inspection"] := by decide
example : check lenderRightsRules { lender with charterGivesInspection := false, contractGivesInspection := true } =
    .deferToCounsel ["221.inspection"] := by decide
example : check lenderRightsRules { lender with charterGivesInspection := false, inspect := false } = .valid := by decide

/-! ## Sections added to complete the chapter -/

example : check tradeSchoolRules ⟨some true⟩ = .valid := by decide
example : check tradeSchoolRules ⟨some false⟩ = .defective ["125.trade-school"] := by decide
example : check degreeGrantingRules ⟨true, some true⟩ = .valid := by decide
example : check degreeGrantingRules ⟨false, some true⟩ = .defective ["125.charter"] := by decide
example : check degreeGrantingRules ⟨true, some false⟩ = .defective ["125.approved"] := by decide

end GovLean.Tests.Misc
