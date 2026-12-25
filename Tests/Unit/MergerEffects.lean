import GovLean.US.DE.DGCL.MergerEffects

/-! # What follows from a merger or a conversion: controls and boundaries. All facts here are invented. -/

namespace GovLean.Tests.MergerEffects
open GovLean GovLean.US.DE

def merged : CompanyAfterMerger := { role := .disappears, effective := some true }
example : check companyAfterMergerRules merged = .defective ["259a.ended"] := by decide
example : check companyAfterMergerRules { merged with effective := some false } = .valid := by decide
example : check companyAfterMergerRules { merged with effective := none } = .deferToCounsel ["259a.ended"] := by decide
example : check companyAfterMergerRules { merged with role := .survivor } = .valid := by decide
example : check companyAfterMergerRules { merged with role := .notAParty } = .valid := by decide

def copyWanted : MergerAgreementCopy := { certificateFiled := some true, holderOfParty := some true }
example : check mergerAgreementCopyRules copyWanted = .valid := by decide
example : check mergerAgreementCopyRules { copyWanted with holderOfParty := some false } = .defective ["251c7.copy"] := by decide
example : check mergerAgreementCopyRules { copyWanted with holderOfParty := none } = .deferToCounsel ["251c7.copy"] := by decide
/-- The agreement itself is on file, where anybody can get a copy; the law then promises none from the company. -/
example : check mergerAgreementCopyRules { copyWanted with certificateFiled := some false } = .deferToCounsel ["251c7.certificate"] := by decide
example : check mergerAgreementCopyRules { copyWanted with certificateFiled := none } = .deferToCounsel ["251c7.certificate"] := by decide

def newText : CharterAfterMerger := { effective := some true, survivorDelawareCorp := true, parentSurvivedShortForm := false, inAgreement := some true }
example : check charterAfterMergerRules newText = .valid := by decide
example : check charterAfterMergerRules { newText with effective := some false } = .defective ["251e.effective"] := by decide
example : check charterAfterMergerRules { newText with effective := none } = .deferToCounsel ["251e.effective"] := by decide
example : check charterAfterMergerRules { newText with survivorDelawareCorp := false } = .deferToCounsel ["252e.delaware-survivor"] := by decide
example : check charterAfterMergerRules { newText with inAgreement := some false } = .defective ["251e.stated"] := by decide
example : check charterAfterMergerRules { newText with inAgreement := none } = .deferToCounsel ["251e.stated"] := by decide
example : check charterAfterMergerRules { newText with parentSurvivedShortForm := true } = .defective ["253c.parent-survives"] := by decide

def cashDeal : CharterAfterBuyout := { allSharesExchanged := some true, decidedBy := .boardOfNewOwner }
example : check charterAfterBuyoutRules cashDeal = .valid := by decide
example : check charterAfterBuyoutRules { cashDeal with decidedBy := .itsBoard } = .valid := by decide
example : check charterAfterBuyoutRules { cashDeal with decidedBy := .somebodyElse } = .deferToCounsel ["268a2.who-adopts"] := by decide
example : check charterAfterBuyoutRules { cashDeal with allSharesExchanged := some false } = .defective ["268a.all-shares"] := by decide
example : check charterAfterBuyoutRules { cashDeal with allSharesExchanged := none } = .deferToCounsel ["268a.all-shares"] := by decide

def firstShares : PlannedStep := { inPlan := some true, approved := some true, partOfConversion := some true }
example : check (plannedStepRules .conversion) firstShares = .valid := by decide
example : check (plannedStepRules .conversion) { firstShares with inPlan := some false } = .defective ["265l.in-plan"] := by decide
example : check (plannedStepRules .conversion) { firstShares with approved := some false } = .defective ["265l.approved"] := by decide
example : check (plannedStepRules .conversion) { firstShares with partOfConversion := some false } = .defective ["265l.connected"] := by decide
example : check (plannedStepRules .conversion) { firstShares with withinPowers := some false } = .defective ["265l.powers"] := by decide
example : check (plannedStepRules .conversion) { inPlan := none, approved := none, partOfConversion := none, withinPowers := none } =
    .deferToCounsel ["265l.in-plan", "265l.approved", "265l.connected", "265l.powers"] := by decide
example : check (plannedStepRules .domestication) firstShares = .valid := by decide
example : check (plannedStepRules .domestication) { firstShares with inPlan := some false } = .defective ["388m.in-plan"] := by decide

def oldDebt : ServiceOnSuccessor := { claim := .ofDelawareCompany, appointedState := some true, stepsDone := true }
example : check serviceOnSuccessorRules oldDebt = .valid := by decide
example : check serviceOnSuccessorRules { oldDebt with claim := .fromTheDeal } = .valid := by decide
example : check serviceOnSuccessorRules { oldDebt with claim := .another } = .deferToCounsel ["252d.claim"] := by decide
example : check serviceOnSuccessorRules { oldDebt with appointedState := some false } = .deferToCounsel ["252d.appointed"] := by decide
example : check serviceOnSuccessorRules { oldDebt with appointedState := none } = .deferToCounsel ["252d.appointed"] := by decide
example : check serviceOnSuccessorRules { oldDebt with stepsDone := false } = .defective ["252d.plaintiff"] := by decide

end GovLean.Tests.MergerEffects
