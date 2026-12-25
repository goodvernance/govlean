import GovLean.US.DE.DGCL.Appraisals

/-! # After the demand for an appraisal: controls and boundaries. All facts here are invented. -/

namespace GovLean.Tests.Appraisals
open GovLean GovLean.US.DE

/-! ## §262(e): how many shares demand an appraisal -/

/-- The deal took effect on 1 June. The request of 10 June came on 12 June; the time for demands had ended on 20 May. -/
def howMany : AppraisalStatement where
  effective := .ymd 2026 6 1
  demandValid := some true
  askedInWriting := true
  asked := .ymd 2026 6 10
  received := .ymd 2026 6 12
  demandsEnd := .ymd 2026 5 20
  answered := .on (.ymd 2026 6 22)
  complete := some true
  today := .ymd 2026 7 1
example : check appraisalStatementDuties howMany = .valid := by decide
example : check appraisalStatementDuties { howMany with answered := .on (.ymd 2026 6 23) } = .defective ["262e.statement"] := by decide
/-- Not answered: late from the 11th day on. -/
example : check appraisalStatementDuties { howMany with answered := .never } = .defective ["262e.statement"] := by decide
example : check appraisalStatementDuties { howMany with answered := .never, today := .ymd 2026 6 22 } = .deferToCounsel ["262e.statement"] := by decide
example : check appraisalStatementDuties { howMany with answered := .never, today := .ymd 2026 6 23 } = .defective ["262e.statement"] := by decide
example : check appraisalStatementDuties { howMany with answered := .unknown } = .deferToCounsel ["262e.statement"] := by decide
/-- If holders could still demand an appraisal, the 10 days run from the end of that time. -/
example : check appraisalStatementDuties { howMany with demandsEnd := .ymd 2026 6 15, answered := .on (.ymd 2026 6 25) } = .valid := by decide
example : check appraisalStatementDuties { howMany with demandsEnd := .ymd 2026 6 15, answered := .on (.ymd 2026 6 26) } =
    .defective ["262e.statement"] := by decide
/-- 29 September is the 120th day after 1 June. -/
def lastRequest : AppraisalStatement :=
  { howMany with asked := .ymd 2026 9 29, received := .ymd 2026 9 29, answered := .never, today := .ymd 2026 12 1 }
example : check appraisalStatementDuties lastRequest = .defective ["262e.statement"] := by decide
example : check appraisalStatementDuties { lastRequest with asked := .ymd 2026 9 30 } = .valid := by decide
example : check appraisalStatementDuties { howMany with answered := .never, askedInWriting := false } = .valid := by decide
example : check appraisalStatementDuties { howMany with answered := .never, demandValid := some false } = .valid := by decide
example : check appraisalStatementDuties { howMany with answered := .never, demandValid := none } = .deferToCounsel ["262e.statement"] := by decide
example : check appraisalStatementDuties { howMany with answered := .never, asked := .ymd 2026 5 31 } = .deferToCounsel ["262e.statement"] := by decide
example : check appraisalStatementDuties { howMany with answered := .never, asked := .ymd 2026 6 1 } = .defective ["262e.statement"] := by decide
example : check appraisalStatementDuties { howMany with complete := some false } = .defective ["262e.content"] := by decide
example : check appraisalStatementDuties { howMany with complete := none } = .deferToCounsel ["262e.content"] := by decide
/-- No statement yet: nobody asks what it says. -/
example : check appraisalStatementDuties { howMany with answered := .never, today := .ymd 2026 6 22, complete := none } =
    .deferToCounsel ["262e.statement"] := by decide

/-! ## §262(f): the list for the court -/

/-- The company got the petition of a holder on 1 August. -/
def courtList : AppraisalList where
  petitioner := .holder (.on (.ymd 2026 8 1))
  listFiled := .on (.ymd 2026 8 21)
  complete := some true
  today := .ymd 2026 9 1
example : check appraisalListDuties courtList = .valid := by decide
example : check appraisalListDuties { courtList with listFiled := .on (.ymd 2026 8 22) } = .defective ["262f.list"] := by decide
example : check appraisalListDuties { courtList with listFiled := .never } = .defective ["262f.list"] := by decide
example : check appraisalListDuties { courtList with listFiled := .never, today := .ymd 2026 8 21 } = .deferToCounsel ["262f.list"] := by decide
example : check appraisalListDuties { courtList with listFiled := .never, today := .ymd 2026 8 22 } = .defective ["262f.list"] := by decide
example : check appraisalListDuties { courtList with listFiled := .unknown } = .deferToCounsel ["262f.list"] := by decide
example : check appraisalListDuties { courtList with petitioner := .holder .never, listFiled := .never } = .deferToCounsel ["262f.served"] := by decide
example : check appraisalListDuties { courtList with petitioner := .holder .unknown, listFiled := .never } = .deferToCounsel ["262f.served"] := by decide
example : check appraisalListDuties { courtList with complete := some false } = .defective ["262f.content"] := by decide
example : check appraisalListDuties { courtList with complete := none } = .deferToCounsel ["262f.content"] := by decide
example : check appraisalListDuties { courtList with listFiled := .never, today := .ymd 2026 8 21, complete := none } =
    .deferToCounsel ["262f.list"] := by decide
/-- The company's own petition comes with the list. -/
def ownPetition : AppraisalList := { courtList with petitioner := .company (.ymd 2026 8 1), listFiled := .on (.ymd 2026 8 1) }
example : check appraisalListDuties ownPetition = .valid := by decide
example : check appraisalListDuties { ownPetition with listFiled := .on (.ymd 2026 8 2) } = .defective ["262f.own-petition"] := by decide
example : check appraisalListDuties { ownPetition with listFiled := .never } = .defective ["262f.own-petition"] := by decide
example : check appraisalListDuties { ownPetition with listFiled := .unknown } = .deferToCounsel ["262f.own-petition"] := by decide

/-! ## §262(k), (l): what the shares can do meanwhile -/

def lateVote : SharesUnderAppraisal := { effective := .ymd 2026 6 1, demandStands := some true, use := .vote (.ymd 2026 6 1) }
example : check sharesUnderAppraisalRules lateVote = .defective ["262k.no-vote-no-dividend"] := by decide
example : check sharesUnderAppraisalRules { lateVote with use := .vote (.ymd 2026 5 31) } = .valid := by decide
example : check sharesUnderAppraisalRules { lateVote with use := .dividend (.ymd 2026 6 1) } = .defective ["262k.no-vote-no-dividend"] := by decide
example : check sharesUnderAppraisalRules { lateVote with use := .dividend (.ymd 2026 5 31) } = .valid := by decide
example : check sharesUnderAppraisalRules { lateVote with demandStands := some false } = .valid := by decide
example : check sharesUnderAppraisalRules { lateVote with demandStands := none } = .deferToCounsel ["262k.no-vote-no-dividend"] := by decide
example : check sharesUnderAppraisalRules { lateVote with use := .countNewShares } = .defective ["262l.not-outstanding"] := by decide
example : check sharesUnderAppraisalRules { lateVote with use := .countNewShares, demandStands := some false } = .valid := by decide
example : check sharesUnderAppraisalRules { lateVote with use := .countNewShares, demandStands := none } = .deferToCounsel ["262l.not-outstanding"] := by decide

/-! ## §262(h): interest -/

def fivePercent : AppraisalInterest := { aboveDiscount := 500, quarterly := true, wholePeriod := true, courtSetOther := some false }
example : check appraisalInterestRules fivePercent = .valid := by decide
example : check appraisalInterestRules { fivePercent with aboveDiscount := 499 } = .defective ["262h.rate"] := by decide
example : check appraisalInterestRules { fivePercent with aboveDiscount := 501 } = .defective ["262h.rate"] := by decide
example : check appraisalInterestRules { fivePercent with quarterly := false } = .defective ["262h.rate"] := by decide
example : check appraisalInterestRules { fivePercent with wholePeriod := false } = .defective ["262h.period"] := by decide
/-- The court may set less, more or nothing, so nothing is certain. -/
example : check appraisalInterestRules { fivePercent with courtSetOther := some true, aboveDiscount := 0, quarterly := false, wholePeriod := false } =
    .deferToCounsel ["262h.court"] := by decide
example : check appraisalInterestRules { fivePercent with courtSetOther := none, aboveDiscount := 499 } = .deferToCounsel ["262h.court", "262h.rate"] := by decide
example : check appraisalInterestRules { fivePercent with courtSetOther := none, wholePeriod := false } =
    .deferToCounsel ["262h.court", "262h.period"] := by decide

def earlyMoney : AppraisalPrepayment := { inCash := true, paidOn := .ymd 2026 9 1, judgment := .on (.ymd 2026 9 2), toEverybody := some true }
example : check appraisalPrepaymentRules earlyMoney = .valid := by decide
example : check appraisalPrepaymentRules { earlyMoney with judgment := .never } = .valid := by decide
example : check appraisalPrepaymentRules { earlyMoney with judgment := .on (.ymd 2026 9 1) } = .deferToCounsel ["262h.before-judgment"] := by decide
example : check appraisalPrepaymentRules { earlyMoney with judgment := .on (.ymd 2026 8 31) } = .defective ["262h.before-judgment"] := by decide
example : check appraisalPrepaymentRules { earlyMoney with judgment := .unknown } = .deferToCounsel ["262h.before-judgment"] := by decide
example : check appraisalPrepaymentRules { earlyMoney with inCash := false } = .defective ["262h.cash"] := by decide
example : check appraisalPrepaymentRules { earlyMoney with toEverybody := some false } = .deferToCounsel ["262h.everybody"] := by decide
example : check appraisalPrepaymentRules { earlyMoney with toEverybody := none } = .deferToCounsel ["262h.everybody"] := by decide

/-! ## §262(j): costs. The court decides, so the best answer is a question. -/

def expenses : AppraisalCosts := { onList := true, tookPart := true, hadExpenses := true }
example : check appraisalCostsRules expenses = .deferToCounsel ["262j.court"] := by decide
example : check appraisalCostsRules { expenses with onList := false } = .defective ["262j.who-asks"] := by decide
example : check appraisalCostsRules { expenses with tookPart := false } = .defective ["262j.who-asks"] := by decide
example : check appraisalCostsRules { expenses with hadExpenses := false } = .defective ["262j.who-asks"] := by decide

end GovLean.Tests.Appraisals
