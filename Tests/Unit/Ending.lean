import GovLean.US.DE.DGCL.Ending

namespace GovLean.Tests.Ending
open GovLean GovLean.US.DE

/-! ## §277: taxes first -/

def owes (deal : TaxedDeal) (tax reports : Nat) : TaxesBeforeDeal := { deal, franchiseTaxOwed := tax, reportsMissing := reports }
example : ∀ deal ∈ [.disappearsInMerger, .converts, .leavesDelaware],
    check taxesBeforeDealDuties (owes deal 0 0) = .valid ∧ check taxesBeforeDealDuties (owes deal 1 0) = .defective ["277.deal-taxes"] ∧
      check taxesBeforeDealDuties (owes deal 0 1) = .defective ["277.deal-reports"] := by decide
/-- Does "merged" mean the company that survives too? -/
example : check taxesBeforeDealDuties (owes .survivesMerger 0 0) = .valid := by decide
example : check taxesBeforeDealDuties (owes .survivesMerger 1 1) = .deferToCounsel ["277.deal-taxes", "277.deal-reports"] := by decide
example : check taxesBeforeDealDuties (owes .staysInDelawareToo 1 1) = .valid := by decide

/-! ## §273(c): a charity ends a joint venture -/

/-- Filed on 2 March 2026. The week ends on 9 March. -/
def charity (copySent : Event) (today : Day := .ymd 2026 6 1) : CharityPetition := { petitionFiled := .ymd 2026 3 2, copySent, today }
example : check charityPetitionDuties (charity (.on (.ymd 2026 3 9))) = .valid := by decide
example : check charityPetitionDuties (charity (.on (.ymd 2026 3 10))) = .defective ["273c.attorney-general"] := by decide
example : check charityPetitionDuties (charity .never) = .defective ["273c.attorney-general"] := by decide
example : check charityPetitionDuties (charity .never (.ymd 2026 3 9)) = .deferToCounsel ["273c.attorney-general"] := by decide
example : check charityPetitionDuties (charity .unknown) = .deferToCounsel ["273c.attorney-general"] := by decide

/-! ## §275(g), (h): from which day -/

/-- The charter ends the company on 30 June 2026, and nobody filed anything. -/
def expiring (on : Day) : DissolutionDay := { charterEndDate := some (.ymd 2026 6 30), certificateEffective := .never, on }
example : check dissolutionDayRules (expiring (.ymd 2026 7 1)) = .valid := by decide
example : check dissolutionDayRules (expiring (.ymd 2026 6 30)) = .deferToCounsel ["275g.end-day"] := by decide
example : check dissolutionDayRules (expiring (.ymd 2026 6 29)) = .defective ["275g.end-day"] := by decide
/-- A certificate that took effect before the end date counts, and one after it changes nothing. -/
example : check dissolutionDayRules { expiring (.ymd 2026 4 2) with certificateEffective := .on (.ymd 2026 4 1) } = .valid := by decide
example : check dissolutionDayRules { expiring (.ymd 2026 7 1) with certificateEffective := .on (.ymd 2026 8 1) } = .valid := by decide
example : check dissolutionDayRules { expiring (.ymd 2026 3 31) with certificateEffective := .on (.ymd 2026 4 1) } =
    .defective ["275g.end-day"] := by decide
example : check dissolutionDayRules { expiring (.ymd 2026 4 1) with certificateEffective := .on (.ymd 2026 4 1) } =
    .deferToCounsel ["275g.end-day"] := by decide
example : check dissolutionDayRules { expiring (.ymd 2026 4 2) with certificateEffective := .unknown } = .deferToCounsel ["275g.end-day"] := by decide
example : check dissolutionDayRules { charterEndDate := none, certificateEffective := .never, on := .ymd 2026 7 1 } =
    .defective ["275g.end-day"] := by decide

/-- The certificate took effect on 1 April 2026. -/
def papers (served : Day) : AgentAfterDissolution := { certificateEffective := .on (.ymd 2026 4 1), served }
example : check agentAfterDissolutionRules (papers (.ymd 2026 3 31)) = .valid := by decide
example : check agentAfterDissolutionRules (papers (.ymd 2026 4 1)) = .deferToCounsel ["275h.agent"] := by decide
example : check agentAfterDissolutionRules (papers (.ymd 2026 4 2)) = .defective ["275h.agent"] := by decide
example : check agentAfterDissolutionRules { papers (.ymd 2026 4 2) with certificateEffective := .never } = .valid := by decide
example : check agentAfterDissolutionRules { papers (.ymd 2026 4 2) with certificateEffective := .unknown } =
    .deferToCounsel ["275h.agent"] := by decide

/-! ## §§275(i), 381(d), 382(c): serving a company through the Secretary of State -/

/-- The three kinds of company, each with the rule about it. -/
def servedKinds : List (ServedCompany × String) :=
  [(.dissolved, "275i.plaintiff"), (.withdrawn, "381d.plaintiff"), (.neverRegistered (some true), "382c.plaintiff")]
example : ∀ k ∈ servedKinds, check servicePapersDuties ⟨k.1, 2, true, true⟩ = .valid := by decide
example : ∀ k ∈ servedKinds, check servicePapersDuties ⟨k.1, 1, true, true⟩ = .defective [k.2] := by decide
example : ∀ k ∈ servedKinds, check servicePapersDuties ⟨k.1, 2, false, true⟩ = .defective [k.2] := by decide
example : ∀ k ∈ servedKinds, check servicePapersDuties ⟨k.1, 2, true, false⟩ = .defective [k.2] := by decide
example : check servicePapersDuties ⟨.neverRegistered (some false), 2, true, true⟩ = .deferToCounsel ["382c.address"] := by decide
example : check servicePapersDuties ⟨.neverRegistered none, 2, true, true⟩ = .deferToCounsel ["382c.address"] := by decide

/-! ## §296(a): a receiver or trustee looks at the claims -/

/-- Told on 2 March 2026. The 30 days end on 1 April. -/
def review : ClaimsReview where
  toldOfClaims := .ymd 2026 3 2
  inspected := .on (.ymd 2026 4 1)
  disputesTold := some true
  decisionsTold := some true
  today := .ymd 2026 6 1
example : check claimsReviewDuties review = .valid := by decide
example : check claimsReviewDuties { review with inspected := .on (.ymd 2026 4 2) } = .defective ["296a.thirty-days"] := by decide
example : check claimsReviewDuties { review with inspected := .never } = .defective ["296a.thirty-days"] := by decide
example : check claimsReviewDuties { review with inspected := .never, today := .ymd 2026 4 1 } = .deferToCounsel ["296a.thirty-days"] := by decide
example : check claimsReviewDuties { review with inspected := .unknown } = .deferToCounsel ["296a.thirty-days"] := by decide
example : check claimsReviewDuties { review with disputesTold := some false } = .defective ["296a.disputes"] := by decide
example : check claimsReviewDuties { review with disputesTold := none } = .deferToCounsel ["296a.disputes"] := by decide
example : check claimsReviewDuties { review with decisionsTold := some false } = .defective ["296a.notified"] := by decide
example : check claimsReviewDuties { review with decisionsTold := none } = .deferToCounsel ["296a.notified"] := by decide

/-! ## §311(f): a company without stock comes back -/

/-- Dissolved on 1 April 2023, back on the last day. -/
def clubReturns : NonstockRevocation where
  ended := .ordinaryDissolution
  dissolved := .ymd 2023 4 1
  sameWayAsBefore := some true
  filed := .ymd 2026 4 1
  nameTaken := some false
  newName := false
example : check nonstockRevocationRules clubReturns = .valid := by decide
example : check nonstockRevocationRules { clubReturns with ended := .expired } = .valid := by decide
example : check nonstockRevocationRules { clubReturns with ended := .otherwise } = .defective ["311f.kind"] := by decide
example : check nonstockRevocationRules { clubReturns with filed := .ymd 2026 4 2 } = .defective ["311f.three-years"] := by decide
example : check nonstockRevocationRules { clubReturns with filed := .ymd 2026 4 2, courtExtendedTo := some (.ymd 2026 4 2) } = .valid := by decide
example : check nonstockRevocationRules { clubReturns with filed := .ymd 2023 3 31 } = .defective ["311f.three-years"] := by decide
example : check nonstockRevocationRules { clubReturns with sameWayAsBefore := some false } = .defective ["311f.same-way"] := by decide
example : check nonstockRevocationRules { clubReturns with sameWayAsBefore := none } = .deferToCounsel ["311f.same-way"] := by decide
example : check nonstockRevocationRules { clubReturns with nameTaken := some true } = .defective ["311f.name"] := by decide
example : check nonstockRevocationRules { clubReturns with nameTaken := some true, newName := true } = .valid := by decide
example : check nonstockRevocationRules { clubReturns with nameTaken := none } = .deferToCounsel ["311f.name"] := by decide

/-! ## §312(e), (g): after a lost charter -/

example : check revivedPropertyRules ⟨true, some false⟩ = .valid := by decide
example : check revivedPropertyRules ⟨false, some false⟩ = .deferToCounsel ["312e.property"] := by decide
example : check revivedPropertyRules ⟨true, some true⟩ = .deferToCounsel ["312e.property"] := by decide
example : check revivedPropertyRules ⟨true, none⟩ = .deferToCounsel ["312e.property"] := by decide

example : check validationTaxesDuties ⟨some true, some true⟩ = .valid := by decide
example : check validationTaxesDuties ⟨some true, some false⟩ = .defective ["312g.validation"] := by decide
example : check validationTaxesDuties ⟨some true, none⟩ = .deferToCounsel ["312g.validation"] := by decide
example : check validationTaxesDuties ⟨some false, some false⟩ = .valid := by decide
example : check validationTaxesDuties ⟨none, some false⟩ = .deferToCounsel ["312g.validation"] := by decide

end GovLean.Tests.Ending
