import GovLean.US.DE.DGCL.Holders

/-!
# Tests: the holders of shares

For every limit, the last value that passes and the first that fails; for every judgment, yes, no and unknown. Each test
changes one fact and names the one rule that must trip. All facts are invented.
-/

namespace GovLean.Tests.Holders
open GovLean.US.DE

private def day (k : Int) : Day := ⟨(Day.ymd 2026 6 1).n + k⟩

/-! ## §202: selling shares -/

/-- "Can we stop an employee selling their shares?" A bylaw in force when the shares were issued asks for the consent of the
corporation to any sale, and the notice sent to the employee says so. -/
def sale : TransferRestriction where
  written := true
  source := .bylaws
  kind := .consentNeeded
  adoptedOn := day 0
  issuedOn := day 0
  holderAgreed := false
  noted := some true
  known := some false

example : check transferRestrictionRules sale = .valid := by decide
/-- A bylaw adopted the day after the shares were issued binds only a holder who agreed. -/
example : check transferRestrictionRules { sale with adoptedOn := day 1 } = .defective ["202b.earlier-shares"] := by decide
example : check transferRestrictionRules { sale with adoptedOn := day 1, holderAgreed := true } = .valid := by decide
/-- An agreement binds those who signed it. For later shares of somebody who did not, ask. -/
example : check transferRestrictionRules { sale with source := .agreement } = .deferToCounsel ["202b.earlier-shares"] := by decide
example : check transferRestrictionRules { sale with source := .agreement, holderAgreed := true } = .valid := by decide
example : check transferRestrictionRules { sale with source := .charter } = .valid := by decide
example : check transferRestrictionRules { sale with source := .somethingElse } = .defective ["202b.source"] := by decide
example : check transferRestrictionRules { sale with written := false } = .defective ["202a.written"] := by decide
/-- No note on the shares: it depends on what the person knew. -/
example : check transferRestrictionRules { sale with noted := some false } = .defective ["202a.noted"] := by decide
example : check transferRestrictionRules { sale with noted := some false, known := some true } = .valid := by decide
example : check transferRestrictionRules { sale with noted := some false, known := none } = .deferToCounsel ["202a.noted"] := by decide
example : check transferRestrictionRules { sale with noted := none } = .deferToCounsel ["202a.noted"] := by decide
/-- The kinds that the statute lists. One that misses the condition there may still be lawful under (e). -/
example : check transferRestrictionRules { sale with kind := .firstOffer (some true) } = .valid := by decide
example : check transferRestrictionRules { sale with kind := .firstOffer (some false) } =
    .deferToCounsel ["202e.other-kind"] := by decide
example : check transferRestrictionRules { sale with kind := .firstOffer none } = .deferToCounsel ["202c.kind"] := by decide
example : check transferRestrictionRules { sale with kind := .buySell } = .valid := by decide
example : check transferRestrictionRules { sale with kind := .forcedSale } = .valid := by decide
example : check transferRestrictionRules { sale with kind := .barredBuyers (some true) } = .valid := by decide
example : check transferRestrictionRules { sale with kind := .barredBuyers (some false) } =
    .deferToCounsel ["202e.other-kind"] := by decide
example : check transferRestrictionRules { sale with kind := .barredBuyers none } = .deferToCounsel ["202c.kind"] := by decide
/-- A ban on every sale is not on the list. -/
example : check transferRestrictionRules { sale with kind := .another none } =
    .deferToCounsel ["202e.other-kind"] := by decide
example : check transferRestrictionRules { sale with kind := .another (some true) } = .valid := by decide
example : check transferRestrictionRules { sale with kind := .another (some true), forTaxOrLaw := true } = .valid := by decide
example : check transferRestrictionRules { sale with kind := .another (some false), forTaxOrLaw := true } =
    .defective ["202e.other-kind"] := by decide

/-! ## §212: proxies -/

/-- "Can I vote with a proxy?" A signed proxy that says nothing about its length, used on the last day of its three years. -/
def proxy : ProxyVote where
  dated := .ymd 2023 6 1
  votedOn := .ymd 2026 6 1
  term := .silent
  form := .signed
  fromRecordHolder := true

example : check proxyRules proxy = .valid := by decide
example : check proxyRules { proxy with votedOn := .ymd 2026 6 2 } = .defective ["212b.three-years"] := by decide
example : check proxyRules { proxy with votedOn := .ymd 2023 6 1 } = .valid := by decide
example : check proxyRules { proxy with votedOn := .ymd 2023 5 31 } = .defective ["212b.given-first"] := by decide
/-- The proxy sets its own last day. -/
example : check proxyRules { proxy with votedOn := .ymd 2030 1 1, term := .until (.ymd 2030 1 1) } = .valid := by decide
example : check proxyRules { proxy with votedOn := .ymd 2030 1 2, term := .until (.ymd 2030 1 1) } =
    .defective ["212b.three-years"] := by decide
example : check proxyRules { proxy with term := .until (.ymd 2026 5 31) } = .defective ["212b.three-years"] := by decide
example : check proxyRules { proxy with term := .openEnded } = .valid := by decide
example : check proxyRules { proxy with term := .openEnded, votedOn := .ymd 2026 6 2 } =
    .deferToCounsel ["212b.three-years"] := by decide
/-- A photo of the proxy: all of it, part of it, or nobody looked. -/
example : check proxyRules { proxy with handedIn := .copy (some true) } = .valid := by decide
example : check proxyRules { proxy with handedIn := .copy (some false) } = .defective ["212d.copy"] := by decide
example : check proxyRules { proxy with handedIn := .copy none } = .deferToCounsel ["212d.copy"] := by decide
example : check proxyRules { proxy with form := .electronic true } = .valid := by decide
example : check proxyRules { proxy with form := .electronic false } = .defective ["212c.form"] := by decide
example : check proxyRules { proxy with form := .another } = .deferToCounsel ["212c.form"] := by decide
example : check proxyRules { proxy with fromRecordHolder := false } = .defective ["219c.ledger"] := by decide
/-- Taken back the day before, the same day and the day after the vote. -/
example : check proxyRules { proxy with revokedOn := .on (.ymd 2026 5 31) } = .defective ["212e.revoked"] := by decide
example : check proxyRules { proxy with revokedOn := .on (.ymd 2026 6 1) } = .deferToCounsel ["212e.revoked"] := by decide
example : check proxyRules { proxy with revokedOn := .on (.ymd 2026 6 2) } = .valid := by decide
/-- An irrevocable proxy needs the words and the interest. -/
def lasting : ProxyVote := { proxy with revokedOn := .on (.ymd 2026 1 1), saysIrrevocable := true, interest := some true }
example : check proxyRules lasting = .valid := by decide
example : check proxyRules { lasting with saysIrrevocable := false } = .defective ["212e.revoked"] := by decide
example : check proxyRules { lasting with interest := some false } = .defective ["212e.revoked"] := by decide
example : check proxyRules { lasting with interest := none } = .deferToCounsel ["212e.revoked"] := by decide

/-! ## §§212(a), 217: the votes of one block -/

def block : HolderVote := { shares := 100, yes := 100, no := 0 }
example : check holderVoteRules block = .valid := by decide
example : check holderVoteRules { block with yes := 60, no := 40 } = .valid := by decide
example : check holderVoteRules { block with yes := 60, no := 41 } = .defective ["212a.votes"] := by decide
example : check holderVoteRules { block with charterVotes := some 10, yes := 1000 } = .valid := by decide
example : check holderVoteRules { block with charterVotes := some 10, yes := 1001 } = .defective ["212a.votes"] := by decide
/-- Non-voting shares. -/
example : check holderVoteRules { block with charterVotes := some 0, yes := 1 } = .defective ["212a.votes"] := by decide

/-- Cumulative voting for three directors. -/
example : check holderVoteRules { block with seats := 3, yes := 300 } = .valid := by decide
example : check holderVoteRules { block with seats := 3, yes := 301 } = .defective ["212a.votes"] := by decide
example : check holderVoteRules { block with yes := 300 } = .defective ["212a.votes"] := by decide

example : check holderVoteRules { block with pledge := some ⟨false, false, none⟩ } = .valid := by decide
example : check holderVoteRules { block with pledge := some ⟨true, true, none⟩ } = .valid := by decide
example : check holderVoteRules { block with pledge := some ⟨true, false, none⟩ } = .defective ["217a.pledge"] := by decide
/-- The lender voted without the entry in the books. As the owner's proxy it could. -/
example : check holderVoteRules { block with pledge := some ⟨false, true, some true⟩ } = .valid := by decide
example : check holderVoteRules { block with pledge := some ⟨false, true, some false⟩ } = .defective ["217a.pledge"] := by decide
example : check holderVoteRules { block with pledge := some ⟨false, true, none⟩ } = .deferToCounsel ["217a.pledge"] := by decide
example : check holderVoteRules { block with pledge := some ⟨true, false, some true⟩ } = .defective ["217a.pledge"] := by decide
/-- Nobody voted the shares; then a single vote against. -/
example : check holderVoteRules { block with yes := 0, pledge := some ⟨true, false, none⟩ } = .valid := by decide
example : check holderVoteRules { block with yes := 0, no := 1, pledge := some ⟨true, false, none⟩ } =
    .defective ["217a.pledge"] := by decide

/-- Co-owners: one votes and binds all; two against one; a tie. -/
def owned (o : CoOwnedShares) (yes no : Nat) : HolderVote := { block with yes := yes, no := no, coOwners := some o }
example : check holderVoteRules (owned ⟨1, 0, false⟩ 100 0) = .valid := by decide
example : check holderVoteRules (owned ⟨1, 0, false⟩ 99 0) = .defective ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨2, 1, false⟩ 100 0) = .valid := by decide
example : check holderVoteRules (owned ⟨2, 1, false⟩ 67 33) = .defective ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨1, 2, false⟩ 0 100) = .valid := by decide
example : check holderVoteRules (owned ⟨1, 2, false⟩ 0 99) = .defective ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨0, 0, false⟩ 0 0) = .valid := by decide
example : check holderVoteRules (owned ⟨0, 0, false⟩ 1 0) = .defective ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨1, 1, false⟩ 50 50) = .valid := by decide
example : check holderVoteRules (owned ⟨1, 1, false⟩ 51 49) = .defective ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨1, 1, false⟩ 49 51) = .defective ["217b.co-owners"] := by decide
/-- Votes left out, and an odd number that has no half. -/
example : check holderVoteRules (owned ⟨1, 1, false⟩ 50 49) = .deferToCounsel ["217b.co-owners"] := by decide
example : check holderVoteRules { owned ⟨1, 1, false⟩ 51 50 with shares := 101 } = .deferToCounsel ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨2, 1, true⟩ 100 0) = .deferToCounsel ["217b.co-owners"] := by decide
example : check holderVoteRules (owned ⟨2, 1, true⟩ 67 33) = .deferToCounsel ["217b.co-owners"] := by decide
/-- Co-owners with cumulative votes: the totals do not show whom each vote was for. -/
example : check holderVoteRules { owned ⟨2, 1, false⟩ 300 0 with seats := 3 } = .deferToCounsel ["217b.co-owners"] := by decide
example : check holderVoteRules { owned ⟨2, 1, false⟩ 100 0 with seats := 3 } = .deferToCounsel ["217b.co-owners"] := by decide

/-! ## §218: voting together -/

example : check votingAgreementRules ⟨2, true, true⟩ = .valid := by decide
example : check votingAgreementRules ⟨1, true, true⟩ = .deferToCounsel ["218c.signed"] := by decide
example : check votingAgreementRules ⟨2, false, true⟩ = .deferToCounsel ["218c.signed"] := by decide
example : check votingAgreementRules ⟨2, true, false⟩ = .deferToCounsel ["218c.signed"] := by decide

/-- Three trustees, two of them for, on the first day of the trust. -/
def trust : VotingTrust where
  written := true
  period := (day 0, day 365)
  votedOn := day 0
  trustees := 3
  yes := 2
  no := 1
  count := ⟨100, 100, 0⟩
  copyDelivered := .on (day 0)
  sharesIssued := day 0
  ledgerSaysSo := true
  copyOpen := some true
  oldSharesCancelled := some true

example : check votingTrustRules trust = .valid := by decide
example : check votingTrustRules { trust with written := false } = .deferToCounsel ["218a.written"] := by decide
example : check votingTrustRules { trust with votedOn := day 365 } = .valid := by decide
example : check votingTrustRules { trust with votedOn := day 366 } = .defective ["218a.period"] := by decide
example : check votingTrustRules { trust with votedOn := day (-1) } = .defective ["218a.period"] := by decide
example : check votingTrustRules { trust with count := ⟨100, 67, 33⟩ } = .defective ["218a.trustees"] := by decide
example : check votingTrustRules { trust with count := ⟨100, 67, 33⟩, methodAgreed := true } = .valid := by decide
example : check votingTrustRules { trust with yes := 1, no := 2, count := ⟨100, 0, 100⟩ } = .valid := by decide
example : check votingTrustRules { trust with yes := 1, no := 2 } = .defective ["218a.trustees"] := by decide
/-- Evenly divided; then one for, one against and one silent, which the section does not settle. -/
example : check votingTrustRules { trust with trustees := 2, yes := 1, count := ⟨100, 50, 50⟩ } = .valid := by decide
example : check votingTrustRules { trust with trustees := 2, yes := 1 } = .defective ["218a.trustees"] := by decide
example : check votingTrustRules { trust with yes := 1, count := ⟨100, 50, 50⟩ } = .deferToCounsel ["218a.trustees"] := by decide
/-- One of two trustees is not a majority of them. -/
example : check votingTrustRules { trust with trustees := 2, yes := 1, no := 0 } = .deferToCounsel ["218a.trustees"] := by decide
example : check votingTrustRules { trust with amendedInWriting := some true } = .valid := by decide
example : check votingTrustRules { trust with amendedInWriting := some false } = .defective ["218b.amendment"] := by decide

example : check votingTrustDuties trust = .valid := by decide
example : check votingTrustDuties { trust with copyDelivered := .on (day 1) } = .defective ["218a.copy-first"] := by decide
example : check votingTrustDuties { trust with copyDelivered := .never } = .defective ["218a.copy-first"] := by decide
example : check votingTrustDuties { trust with ledgerSaysSo := false } = .defective ["218a.recorded"] := by decide
example : check votingTrustDuties { trust with certificateSaysSo := some true } = .valid := by decide
example : check votingTrustDuties { trust with certificateSaysSo := some false } = .defective ["218a.recorded"] := by decide
example : check votingTrustDuties { trust with amendmentDelivered := some true } = .valid := by decide
example : check votingTrustDuties { trust with amendmentDelivered := some false } = .defective ["218b.copy"] := by decide
example : check votingTrustDuties { trust with copyOpen := some false } = .defective ["218a.open-copy"] := by decide
example : check votingTrustDuties { trust with oldSharesCancelled := some false } = .defective ["218a.reissued"] := by decide
example : check votingTrustDuties { trust with copyOpen := none, oldSharesCancelled := none } = .deferToCounsel ["218a.open-copy", "218a.reissued"] := by decide

/-- The trustee voted for a merger that turned out badly; then took a bribe for it; then kept the dividends. -/
example : check trusteeProtectionRules ⟨true, some false⟩ = .valid := by decide
example : check trusteeProtectionRules ⟨true, some true⟩ = .defective ["218a.trustee-liability"] := by decide
example : check trusteeProtectionRules ⟨false, some false⟩ = .defective ["218a.voting-only"] := by decide
example : check trusteeProtectionRules ⟨true, none⟩ = .deferToCounsel ["218a.trustee-liability"] := by decide

/-! ## §220: the books -/

def asked (k : CompanyRecord) : AskedRecord := { what := k, related := some true }

/-- "Can an ex-employee with shares ask to see our books?" Yes, if the demand is like this one. -/
def demand : InspectionDemand where
  by_ := .recordHolder
  demandedOn := .ymd 2026 6 1
  written := true
  underOath := true
  rightAddress := true
  properPurpose := some true
  goodFaith := some true
  particular := some true
  records := [asked (.annualAccounts (.ymd 2025 12 31)), asked .boardMinutes, asked .stockLedger]

def demandFor (r : AskedRecord) : InspectionDemand := { demand with records := [r] }

example : check inspectionRules demand = .valid := by decide
example : check inspectionRules { demand with by_ := .notStockholder } = .defective ["220a3.stockholder"] := by decide
example : check inspectionRules { demand with written := false } = .defective ["220b1.oath"] := by decide
example : check inspectionRules { demand with underOath := false } = .defective ["220b1.oath"] := by decide
example : check inspectionRules { demand with rightAddress := false } = .defective ["220b7.address"] := by decide
example : check inspectionRules { demand with by_ := .beneficialOwner true true true } = .valid := by decide
example : check inspectionRules { demand with by_ := .beneficialOwner false true true } = .defective ["220b5.proof"] := by decide
example : check inspectionRules { demand with by_ := .beneficialOwner true false true } = .defective ["220b5.proof"] := by decide
example : check inspectionRules { demand with by_ := .beneficialOwner true true false } = .defective ["220b5.proof"] := by decide
example : check inspectionRules { demand with agentPapers := some true } = .valid := by decide
example : check inspectionRules { demand with agentPapers := some false } = .defective ["220b6.agent"] := by decide
example : check inspectionRules { demand with properPurpose := some false } = .defective ["220b1.purpose"] := by decide
example : check inspectionRules { demand with properPurpose := none } = .deferToCounsel ["220b1.purpose"] := by decide
example : check inspectionRules { demand with goodFaith := some false } = .defective ["220b2a.good-faith"] := by decide
example : check inspectionRules { demand with goodFaith := none } = .deferToCounsel ["220b2a.good-faith"] := by decide
example : check inspectionRules { demand with particular := some false } = .defective ["220b2b.particular"] := by decide
example : check inspectionRules { demand with particular := none } = .deferToCounsel ["220b2b.particular"] := by decide

/-- Only the stock ledger or the list of holders: it is unclear whether these conditions apply. -/
def ledgerOnly : InspectionDemand := { demand with records := [asked .stockLedger, asked .stockholderList] }
example : check inspectionRules ledgerOnly = .valid := by decide
example : check inspectionRules { ledgerOnly with goodFaith := some false } = .deferToCounsel ["220b2a.good-faith"] := by decide
example : check inspectionRules { ledgerOnly with particular := some false } = .deferToCounsel ["220b2b.particular"] := by decide
example : check inspectionRules { ledgerOnly with properPurpose := some false } = .defective ["220b1.purpose"] := by decide
example : check inspectionRules (demandFor { asked .stockLedger with related := some false }) =
    .deferToCounsel ["220b2c.related"] := by decide
example : check inspectionRules (demandFor { asked .stockholderList with related := some false }) =
    .deferToCounsel ["220b2c.related"] := by decide

example : check inspectionRules (demandFor { asked .boardMinutes with related := some false }) =
    .defective ["220b2c.related"] := by decide
example : check inspectionRules (demandFor { asked .boardMinutes with related := none }) =
    .deferToCounsel ["220b2c.related"] := by decide

/-- What is on the list, and three years back to the day. -/
example : check inspectionRules { demand with records := [asked .charter, asked .bylaws, asked .boardMaterials,
    asked .governanceAgreement, asked .independenceForms] } = .valid := by decide
example : check inspectionRules (demandFor (asked (.stockholderMinutes (.ymd 2023 6 1)))) = .valid := by decide
example : check inspectionRules (demandFor (asked (.sentToStockholders (.ymd 2023 6 1)))) = .valid := by decide
example : check inspectionRules (demandFor (asked (.annualAccounts (.ymd 2023 6 1)))) = .valid := by decide
example : check inspectionRules (demandFor (asked (.stockholderMinutes (.ymd 2023 5 31)))) =
    .deferToCounsel ["220e.listed-records"] := by decide
/-- "May they read our emails?" Not without a compelling need. -/
def emails : AskedRecord := asked .another
example : check inspectionRules (demandFor emails) = .deferToCounsel ["220e.listed-records"] := by decide
example : check inspectionRules (demandFor { emails with compellingNeed := some false }) =
    .defective ["220e.listed-records"] := by decide
example : check inspectionRules (demandFor { emails with compellingNeed := some true }) =
    .deferToCounsel ["220e.listed-records"] := by decide
/-- Records outside the three years, with no compelling need. -/
def old (k : CompanyRecord) : InspectionDemand := demandFor { asked k with compellingNeed := some false }
example : check inspectionRules (old (.stockholderMinutes (.ymd 2023 5 31))) = .defective ["220e.listed-records"] := by decide
example : check inspectionRules (old (.sentToStockholders (.ymd 2023 5 31))) = .defective ["220e.listed-records"] := by decide
example : check inspectionRules (old (.annualAccounts (.ymd 2023 5 31))) = .defective ["220e.listed-records"] := by decide
example : check inspectionRules (old (.annualAccounts (.ymd 2026 6 1))) = .valid := by decide
example : check inspectionRules (old (.annualAccounts (.ymd 2026 6 2))) = .defective ["220e.listed-records"] := by decide
/-- The corporation keeps no minutes or accounts, so other records may take their place. -/
def instead (k : CompanyRecord) : InspectionDemand := demandFor { emails with compellingNeed := some false, inPlaceOf := some k }
example : check inspectionRules (instead .boardMinutes) = .deferToCounsel ["220e.listed-records"] := by decide
example : check inspectionRules (instead (.stockholderMinutes (.ymd 2023 6 1))) =
    .deferToCounsel ["220e.listed-records"] := by decide
example : check inspectionRules (instead (.stockholderMinutes (.ymd 2023 5 31))) =
    .defective ["220e.listed-records"] := by decide
example : check inspectionRules (instead (.annualAccounts (.ymd 2025 12 31))) =
    .deferToCounsel ["220e.listed-records"] := by decide
example : check inspectionRules (instead .boardMaterials) = .defective ["220e.listed-records"] := by decide
example : check inspectionRules (instead .independenceForms) = .defective ["220e.listed-records"] := by decide
example : check inspectionRules { instead .independenceForms with listedCompany := true } =
    .deferToCounsel ["220e.listed-records"] := by decide

/-- Records of a subsidiary. -/
def ofSubsidiary (s : SubsidiaryRecords) : InspectionDemand := { demand with subsidiary := some s }
def reachable : SubsidiaryRecords := ⟨false, some true, some false, some false⟩
example : check inspectionRules (ofSubsidiary ⟨true, none, none, none⟩) = .valid := by decide
example : check inspectionRules (ofSubsidiary ⟨false, none, none, none⟩) = .deferToCounsel ["220b1b.subsidiary"] := by decide
example : check inspectionRules (ofSubsidiary reachable) = .valid := by decide
example : check inspectionRules (ofSubsidiary { reachable with obtainable := some false }) =
    .defective ["220b1b.subsidiary"] := by decide
example : check inspectionRules (ofSubsidiary { reachable with breachesAgreement := some true }) =
    .defective ["220b1b.subsidiary"] := by decide
example : check inspectionRules (ofSubsidiary { reachable with mayRefuseParent := some true }) =
    .defective ["220b1b.subsidiary"] := by decide
example : check inspectionRules (ofSubsidiary { reachable with obtainable := none }) =
    .deferToCounsel ["220b1b.subsidiary"] := by decide
example : check inspectionRules (ofSubsidiary { reachable with breachesAgreement := none }) =
    .deferToCounsel ["220b1b.subsidiary"] := by decide
example : check inspectionRules (ofSubsidiary { reachable with mayRefuseParent := none }) =
    .deferToCounsel ["220b1b.subsidiary"] := by decide

/-- What the corporation may ask for and black out. -/
example : check inspectionTermsRules {} = .valid := by decide
example : check inspectionTermsRules ⟨some (some true), some (some true)⟩ = .valid := by decide
example : check inspectionTermsRules { limitsReasonable := some (some false) } = .defective ["220b3.limits"] := by decide
example : check inspectionTermsRules { limitsReasonable := some none } = .deferToCounsel ["220b3.limits"] := by decide
example : check inspectionTermsRules { redactedUnrelated := some (some false) } = .defective ["220b3.redactions"] := by decide
example : check inspectionTermsRules { redactedUnrelated := some none } = .deferToCounsel ["220b3.redactions"] := by decide

/-- Going to court over a demand: on the sixth business day without a reply, or at once after a refusal. -/
example : check inspectionSuitRules ⟨.nothing, 6, none, true, true⟩ = .valid := by decide
example : check inspectionSuitRules ⟨.nothing, 6, none, false, true⟩ = .defective ["220c1.holder"] := by decide
example : check inspectionSuitRules ⟨.nothing, 6, none, true, false⟩ = .defective ["220c2.demand"] := by decide
example : check inspectionSuitRules ⟨.nothing, 5, none, true, true⟩ = .defective ["220c.five-days"] := by decide
example : check inspectionSuitRules ⟨.refused, 1, none, true, true⟩ = .valid := by decide
example : check inspectionSuitRules ⟨.refused, 15, some true, true, true⟩ = .valid := by decide
/-- The records were shown: in time, late, and nobody knows. On the fifth day any reply was in time. -/
example : check inspectionSuitRules ⟨.allowed, 15, some true, true, true⟩ = .defective ["220c.five-days"] := by decide
example : check inspectionSuitRules ⟨.allowed, 15, some false, true, true⟩ = .deferToCounsel ["220c.five-days"] := by decide
example : check inspectionSuitRules ⟨.allowed, 6, none, true, true⟩ = .deferToCounsel ["220c.five-days"] := by decide
example : check inspectionSuitRules ⟨.allowed, 5, none, true, true⟩ = .defective ["220c.five-days"] := by decide
/-- "We are looking into it": in time, on the tenth day, and nobody knows. -/
example : check inspectionSuitRules ⟨.unclear, 15, some true, true, true⟩ = .deferToCounsel ["220c.five-days"] := by decide
example : check inspectionSuitRules ⟨.unclear, 15, some false, true, true⟩ = .valid := by decide
example : check inspectionSuitRules ⟨.unclear, 6, some false, true, true⟩ = .valid := by decide
example : check inspectionSuitRules ⟨.unclear, 5, some false, true, true⟩ = .deferToCounsel ["220c.five-days"] := by decide
example : check inspectionSuitRules ⟨.unclear, 15, none, true, true⟩ = .deferToCounsel ["220c.five-days"] := by decide

example : check directorInspectionRules ⟨true, some true⟩ = .valid := by decide
example : check directorInspectionRules ⟨false, some true⟩ = .defective ["220d.director"] := by decide
example : check directorInspectionRules ⟨true, some false⟩ = .defective ["220d.purpose"] := by decide
example : check directorInspectionRules ⟨true, none⟩ = .deferToCounsel ["220d.purpose"] := by decide

/-! ## §§204(e)-(g), 205(f): after a ratification -/

def validation : ValidationFiling where
  earlierNeedsChange := none
  filed := true
  statesRatified := true
  statesCompliance := true
  attachesCertificate := true
  statesEffectiveTime := true
  identifiesEarlier := false

example : check validationFilingRules validation = .valid := by decide
example : check validationFilingRules { validation with filed := false } = .defective ["204e1.filed"] := by decide
example : check validationFilingRules { validation with filed := false, earlierNeedsChange := some true } =
    .defective ["204e1.filed"] := by decide
/-- The old certificate was right: nothing to file, so nothing to put in it. -/
example : check validationFilingRules ⟨some false, false, .unrelated, false, false, false, false, false⟩ = .valid := by decide
example : check validationFilingRules { validation with bundle := .oneFilingAnyway } = .valid := by decide
example : check validationFilingRules { validation with bundle := .overissues true } = .valid := by decide
example : check validationFilingRules { validation with bundle := .overissues false } = .defective ["204e2.one-act"] := by decide
example : check validationFilingRules { validation with bundle := .unrelated } = .defective ["204e2.one-act"] := by decide
example : check validationFilingRules { validation with statesRatified := false } = .defective ["204e3.contents"] := by decide
example : check validationFilingRules { validation with statesCompliance := false } = .defective ["204e3.contents"] := by decide
example : check validationFilingRules { validation with attachesCertificate := false } = .defective ["204e3.contents"] := by decide
example : check validationFilingRules { validation with statesEffectiveTime := false } = .defective ["204e3.contents"] := by decide
example : check validationFilingRules { validation with earlierNeedsChange := some true } =
    .defective ["204e3.contents"] := by decide
example : check validationFilingRules { validation with earlierNeedsChange := some true, identifiesEarlier := true } =
    .valid := by decide

def ratified : RatificationNotice where
  resolved := day 0
  holdersAsOf := day 60
  sentToHolders := true
  sentToPastHolders := true
  hasResolutions := true
  statesDeadline := true
  prompt := some true

example : check ratificationNoticeDuties ratified = .valid := by decide
example : check ratificationNoticeDuties { ratified with holdersAsOf := day 0 } = .valid := by decide
example : check ratificationNoticeDuties { ratified with holdersAsOf := day 61 } = .defective ["204g.holder-date"] := by decide
example : check ratificationNoticeDuties { ratified with holdersAsOf := day (-1) } = .defective ["204g.holder-date"] := by decide
example : check ratificationNoticeDuties { ratified with sentToHolders := false } = .defective ["204g.recipients"] := by decide
example : check ratificationNoticeDuties { ratified with sentToPastHolders := false } = .defective ["204g.past-holders"] := by decide
example : check ratificationNoticeDuties { ratified with sentToHolders := false, sentToPastHolders := false, inSecFiling := true } =
    .valid := by decide
example : check ratificationNoticeDuties { ratified with hasResolutions := false } = .defective ["204g.contents"] := by decide
example : check ratificationNoticeDuties { ratified with statesDeadline := false } = .defective ["204g.contents"] := by decide
example : check ratificationNoticeDuties { ratified with prompt := some false } = .defective ["204g.prompt"] := by decide
example : check ratificationNoticeDuties { ratified with prompt := none } = .deferToCounsel ["204g.prompt"] := by decide

/-- "How long can somebody attack the clean-up?" 120 days from the later of its effect and the notice. -/
def challenge : RatificationChallenge where
  ground := .stillVoid
  effective := day 0
  noticeGiven := .on (day 10)
  noticeRequired := some true
  notNotified := false
  filedOn := day 130

example : check ratificationChallengeRules challenge = .valid := by decide
example : check ratificationChallengeRules { challenge with filedOn := day 131 } = .defective ["205f.deadline"] := by decide
example : check ratificationChallengeRules { challenge with filedOn := day 131, ground := .setAside } =
    .defective ["205f.deadline"] := by decide
example : check ratificationChallengeRules { challenge with filedOn := day 131, ground := .notDoneRight } = .valid := by decide
example : check ratificationChallengeRules { challenge with filedOn := day 131, notNotified := true } = .valid := by decide
/-- No notice, or a notice before the effect: the days run from the effect. -/
example : check ratificationChallengeRules { challenge with noticeGiven := .never, filedOn := day 120 } = .valid := by decide
example : check ratificationChallengeRules { challenge with noticeGiven := .never, noticeRequired := some false, filedOn := day 121 } =
    .defective ["205f.deadline"] := by decide
/-- A notice that §204(g) did not ask for does not start the days again. -/
example : check ratificationChallengeRules { challenge with noticeRequired := some false, filedOn := day 120 } = .valid := by decide
example : check ratificationChallengeRules { challenge with noticeRequired := some false, filedOn := day 121 } =
    .defective ["205f.deadline"] := by decide
/-- Nobody knows whether it was required: a question only while the notice would save the claim. -/
example : check ratificationChallengeRules { challenge with noticeRequired := none, filedOn := day 120 } = .valid := by decide
example : check ratificationChallengeRules { challenge with noticeRequired := none, filedOn := day 121 } =
    .deferToCounsel ["205f.deadline"] := by decide
example : check ratificationChallengeRules { challenge with noticeRequired := none } = .deferToCounsel ["205f.deadline"] := by decide
example : check ratificationChallengeRules { challenge with noticeRequired := none, filedOn := day 131 } =
    .defective ["205f.deadline"] := by decide
/-- A notice was required and nobody got one, or nobody knows whether it was. -/
example : check ratificationChallengeRules { challenge with noticeGiven := .never, noticeRequired := some true, filedOn := day 121 } =
    .deferToCounsel ["205f.deadline"] := by decide
example : check ratificationChallengeRules { challenge with noticeGiven := .never, noticeRequired := none, filedOn := day 121 } =
    .deferToCounsel ["205f.deadline"] := by decide
example : check ratificationChallengeRules { challenge with noticeGiven := .on (day (-5)), filedOn := day 120 } = .valid := by
  decide

/-! ## §§211, 223(a): holding and calling meetings -/

/-- "We never held an annual meeting." Thirteen months after the company was set up. -/
def clock : AnnualMeetingClock := { organized := .ymd 2025 5 1, today := .ymd 2026 6 1 }
example : check annualMeetingDuties clock = .valid := by decide
example : check annualMeetingDuties { clock with today := .ymd 2026 6 2 } = .defective ["211c.overdue"] := by decide
/-- A close corporation that its stockholders run needs no such meeting. -/
example : check annualMeetingDuties { clock with today := .ymd 2026 6 2, runByStockholders := some true } = .valid := by decide
example : check annualMeetingDuties { clock with today := .ymd 2026 6 2, runByStockholders := none } =
    .deferToCounsel ["211c.overdue"] := by decide
/-- The last meeting or the last consent starts the clock again, whichever is later. -/
example : check annualMeetingDuties { clock with lastMeeting := .on (.ymd 2025 5 2), today := .ymd 2026 6 2 } = .valid := by decide
example : check annualMeetingDuties { clock with lastConsent := .on (.ymd 2025 5 2), today := .ymd 2026 6 2 } = .valid := by decide
example : check annualMeetingDuties { clock with lastMeeting := .on (.ymd 2025 7 1), lastConsent := .on (.ymd 2025 6 1),
                                                 today := .ymd 2026 8 1 } = .valid := by decide
example : check annualMeetingDuties { clock with lastMeeting := .on (.ymd 2025 7 1), today := .ymd 2026 8 2 } =
    .defective ["211c.overdue"] := by decide
/-- A day was set for the meeting: thirty days after it. -/
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 2), beingHeldSoon := some true } = .valid := by decide
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 1), beingHeldSoon := some true } = .defective ["211c.overdue"] := by decide
/-- The thirteen months end on 1 June 2026. A day set for 1 August helps if it was set before that; if not, the section does not say. -/
def lateDay (setInTime : Option Bool) (today : Day) : AnnualMeetingClock :=
  { clock with designated := some (.ymd 2026 8 1), designatedInTime := setInTime, beingHeldSoon := some true, today }
example : check annualMeetingDuties (lateDay none (.ymd 2026 6 1)) = .valid := by decide
example : check annualMeetingDuties (lateDay none (.ymd 2026 6 2)) = .deferToCounsel ["211c.overdue"] := by decide
example : check annualMeetingDuties (lateDay (some false) (.ymd 2026 8 31)) = .deferToCounsel ["211c.overdue"] := by decide
example : check annualMeetingDuties (lateDay (some true) (.ymd 2026 8 31)) = .valid := by decide
example : check annualMeetingDuties (lateDay (some true) (.ymd 2026 9 1)) = .defective ["211c.overdue"] := by decide
/-- A day within the thirteen months needs no such question. -/
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 6 1), today := .ymd 2026 6 2, beingHeldSoon := some true } = .valid := by decide
/-- The duty to hold it soon starts the day after the day set. -/
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 6 1), beingHeldSoon := some false } = .valid := by decide
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 31), beingHeldSoon := some false } = .defective ["211c.as-soon"] := by decide
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 31), beingHeldSoon := some false, runByStockholders := some true } = .valid := by decide
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 31) } = .deferToCounsel ["211c.as-soon"] := by decide
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 31), beingHeldSoon := some false, lastConsent := .unknown } =
    .deferToCounsel ["211c.overdue", "211c.as-soon"] := by decide
example : check annualMeetingDuties { clock with designated := some (.ymd 2026 5 31), beingHeldSoon := some false, lastMeeting := .unknown } =
    .deferToCounsel ["211c.overdue", "211c.as-soon"] := by decide
/-- The meeting set for 10 January 2026 was not held, but the stockholders elected directors by consent: on the day itself, on the
last of the thirty days, and a day later, when the court could already act. -/
def skipped (consent : Day) : AnnualMeetingClock :=
  { organized := .ymd 2020 1 1, designated := some (.ymd 2026 1 10), lastConsent := .on consent, today := .ymd 2026 3 1,
    beingHeldSoon := some true }
example : check annualMeetingDuties (skipped (.ymd 2026 1 10)) = .valid := by decide
example : check annualMeetingDuties (skipped (.ymd 2026 2 9)) = .valid := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 2 9) with beingHeldSoon := some false } = .valid := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 2 10) with beingHeldSoon := some false } = .deferToCounsel ["211c.overdue", "211c.as-soon"] := by decide
example : check annualMeetingDuties (skipped (.ymd 2026 2 10)) = .deferToCounsel ["211c.overdue"] := by decide
/-- From then on, thirteen months count. -/
example : check annualMeetingDuties { skipped (.ymd 2026 2 9) with today := .ymd 2027 3 9 } = .valid := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 2 9) with today := .ymd 2027 3 10 } = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 2 10) with today := .ymd 2027 3 10 } =
    .deferToCounsel ["211c.overdue"] := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 2 10) with today := .ymd 2027 3 11 } = .defective ["211c.overdue"] := by decide
/-- A consent before the day set: for that meeting, or for the one of the year before? -/
example : check annualMeetingDuties (skipped (.ymd 2026 1 9)) = .deferToCounsel ["211c.overdue"] := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 1 9) with consentReplaces := some true } = .valid := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 1 9) with consentReplaces := some false } =
    .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties { skipped (.ymd 2026 1 9) with consentReplaces := some false, today := .ymd 2026 2 9 } =
    .valid := by decide
/-- An annual meeting since that consent, or on the same day, shows that it was for an earlier year; one before it does not. -/
def metSince (meeting : Day) : AnnualMeetingClock := { skipped (.ymd 2025 2 20) with lastMeeting := .on meeting }
example : check annualMeetingDuties (metSince (.ymd 2025 2 21)) = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties (metSince (.ymd 2025 2 20)) = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties (metSince (.ymd 2025 2 19)) = .deferToCounsel ["211c.overdue"] := by decide
/-- Unless somebody says that the consent was for this one. -/
example : check annualMeetingDuties { metSince (.ymd 2025 2 21) with consentReplaces := some true } = .valid := by decide
/-- Dates that contradict each other: the meeting that was not held on 10 January was held that day or later. -/
example : check annualMeetingDuties (metSince (.ymd 2026 1 10)) = .deferToCounsel ["211c.overdue"] := by decide
example : check annualMeetingDuties (metSince (.ymd 2026 1 9)) = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties { metSince (.ymd 2026 1 20) with lastConsent := .never } =
    .deferToCounsel ["211c.overdue"] := by decide
example : check annualMeetingDuties { metSince (.ymd 2026 1 20) with lastConsent := .never, today := .ymd 2027 2 21 } =
    .defective ["211c.overdue"] := by decide
/-- The meeting was held ten days late: no day is set any more, and thirteen months count from it. -/
example : check annualMeetingDuties { organized := .ymd 2020 1 1, lastMeeting := .on (.ymd 2026 1 20), today := .ymd 2026 3 1 } =
    .valid := by decide
/-- Months that end early, and the turn of the year. -/
example : check annualMeetingDuties { organized := .ymd 2025 1 31, today := .ymd 2026 2 28 } = .valid := by decide
example : check annualMeetingDuties { organized := .ymd 2025 1 31, today := .ymd 2026 3 1 } = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties { organized := .ymd 2027 1 31, today := .ymd 2028 2 29 } = .valid := by decide
example : check annualMeetingDuties { organized := .ymd 2027 1 31, today := .ymd 2028 3 1 } = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties { organized := .ymd 2025 11 30, today := .ymd 2026 12 30 } = .valid := by decide
example : check annualMeetingDuties { organized := .ymd 2025 11 30, today := .ymd 2026 12 31 } = .defective ["211c.overdue"] := by decide
example : check annualMeetingDuties { organized := .ymd 2025 12 31, today := .ymd 2027 1 31 } = .valid := by decide
example : check annualMeetingDuties { organized := .ymd 2025 12 31, today := .ymd 2027 2 1 } = .defective ["211c.overdue"] := by decide

/-- "Can a large stockholder call a meeting?" Only if the documents say so, or nobody is left on the board. -/
example : check specialMeetingCallRules ⟨.theBoard, 3⟩ = .valid := by decide
example : check specialMeetingCallRules ⟨.allowedByDocuments, 3⟩ = .valid := by decide
example : check specialMeetingCallRules ⟨.officerOrStockholder, 1⟩ = .defective ["211d.caller"] := by decide
example : check specialMeetingCallRules ⟨.officerOrStockholder, 0⟩ = .valid := by decide
example : check specialMeetingCallRules ⟨.someoneElse, 0⟩ = .defective ["211d.caller"] := by decide

def remote : RemoteMeeting where
  onlyRemote := true
  placeFixed := false
  boardAuthorized := true
  checksIdentity := some true
  canTakePart := some true
  votesRecorded := true

example : check remoteMeetingRules remote = .valid := by decide
example : check remoteMeetingRules { remote with placeFixed := true } = .defective ["211a1.place"] := by decide
example : check remoteMeetingRules { remote with placeFixed := true, onlyRemote := false } = .valid := by decide
example : check remoteMeetingRules { remote with boardAuthorized := false } = .defective ["211a2.board"] := by decide
example : check remoteMeetingRules { remote with checksIdentity := some false } = .defective ["211a2.identity"] := by decide
example : check remoteMeetingRules { remote with checksIdentity := none } = .deferToCounsel ["211a2.identity"] := by decide
example : check remoteMeetingRules { remote with canTakePart := some false } = .defective ["211a2.take-part"] := by decide
example : check remoteMeetingRules { remote with canTakePart := none } = .deferToCounsel ["211a2.take-part"] := by decide
example : check remoteMeetingRules { remote with votesRecorded := false } = .defective ["211a2.record"] := by decide

example : check directorBallotRules ⟨.written, false⟩ = .valid := by decide
example : check directorBallotRules ⟨.spoken, false⟩ = .defective ["211e.ballot"] := by decide
example : check directorBallotRules ⟨.spoken, true⟩ = .valid := by decide
example : check directorBallotRules ⟨.electronic true true, false⟩ = .valid := by decide
example : check directorBallotRules ⟨.electronic false true, false⟩ = .defective ["211e.ballot"] := by decide
example : check directorBallotRules ⟨.electronic true false, false⟩ = .defective ["211e.ballot"] := by decide

/-! ## §219: the list of stockholders -/

def voters : VoterList where
  held := day 10
  prepared := day 0
  votingRecordDate := day (-20)
  asOf := day (-20)
  complete := true
  access := .atOffice
  openFrom := day 0
  openTo := day 9

example : check voterListDuties voters = .valid := by decide
example : check voterListDuties { voters with prepared := day 1 } = .defective ["219a.ready"] := by decide
example : check voterListDuties { voters with asOf := day (-19) } = .defective ["219a.as-of"] := by decide
/-- A record date for voting ten days before the meeting, then nine. -/
example : check voterListDuties { voters with votingRecordDate := day 0, asOf := day 0 } = .valid := by decide
example : check voterListDuties { voters with votingRecordDate := day 1, asOf := day 0 } = .valid := by decide
example : check voterListDuties { voters with votingRecordDate := day 1, asOf := day 1 } = .defective ["219a.as-of"] := by decide
example : check voterListDuties { voters with complete := false } = .defective ["219a.contents"] := by decide
example : check voterListDuties { voters with access := .online true } = .valid := by decide
example : check voterListDuties { voters with access := .online false } = .defective ["219a.open"] := by decide
example : check voterListDuties { voters with access := .none } = .defective ["219a.open"] := by decide
example : check voterListDuties { voters with openFrom := day 1 } = .defective ["219a.open"] := by decide
example : check voterListDuties { voters with openTo := day 8 } = .defective ["219a.open"] := by decide
example : check voterListDuties { voters with refused := true } = .deferToCounsel ["219a.refusal"] := by decide
example : check voterListDuties { voters with refused := true, germane := some true } = .defective ["219a.refusal"] := by decide
example : check voterListDuties { voters with refused := true, germane := some false } = .valid := by decide
/-- An epidemic closed the office, so nobody could see the list. The other duties go on. -/
example : check voterListDuties { voters with access := .none, refused := true, germane := some true, emergency := some true } = .valid := by decide
example : check voterListDuties { voters with access := .none, emergency := none } = .deferToCounsel ["219a.open"] := by decide
example : check voterListDuties { voters with refused := true, germane := some true, emergency := none } =
    .deferToCounsel ["219a.refusal"] := by decide
example : check voterListDuties { voters with complete := false, emergency := some true } = .defective ["219a.contents"] := by decide

/-! ## Notices -/

/-- Adjourned for thirty days, as announced at the meeting. -/
def adjourned : AdjournedMeeting := { adjournedOn := day 0, resumesOn := day 30, announced := true }
example : check adjournmentRules adjourned = .valid := by decide
example : check adjournmentRules { adjourned with resumesOn := day 31 } = .defective ["222c.new-notice"] := by decide
example : check adjournmentRules { adjourned with resumesOn := day 31, waivedByAll := true } = .valid := by decide
example : check adjournmentRules { adjourned with announced := false } = .defective ["222c.new-notice"] := by decide
example : check adjournmentRules { adjourned with bylawsAskNotice := true } = .defective ["222c.new-notice"] := by decide
example : check adjournmentRules { adjourned with newVotingDate := true, newNoticeDate := true } =
    .defective ["222c.new-notice"] := by decide
/-- A meeting called for a merger also removes a director when it resumes. -/
example : check adjournmentRules { adjourned with newBusiness := some true } = .defective ["222c.same-business"] := by decide
example : check adjournmentRules { adjourned with newBusiness := none } = .deferToCounsel ["222c.same-business"] := by decide
example : check adjournmentRules { adjourned with newBusiness := some true, waivedByAll := true } = .deferToCounsel ["222c.same-business"] := by decide
example : check adjournmentRules { adjourned with newBusiness := some true, noticeGiven := .on (day 20) } = .deferToCounsel ["222c.same-business"] := by decide
example : check adjournmentRules { adjourned with newBusiness := some true, noticeGiven := .unknown } = .deferToCounsel ["222c.same-business"] := by decide
/-- With a new notice: ten days ahead, nine, sixty, sixty-one. -/
def renoticed (resumes notice : Int) : AdjournedMeeting :=
  { adjourned with resumesOn := day resumes, noticeGiven := .on (day notice) }
example : check adjournmentRules (renoticed 31 21) = .valid := by decide
example : check adjournmentRules (renoticed 31 22) = .deferToCounsel ["222c.new-notice"] := by decide
example : check adjournmentRules (renoticed 61 1) = .valid := by decide
example : check adjournmentRules (renoticed 62 1) = .deferToCounsel ["222c.new-notice"] := by decide
/-- New record dates 10 and 60 days before the session, on the same day for notice and for voting. -/
def redated (notice voting : Int) : AdjournedMeeting :=
  { renoticed 61 50 with newVotingDate := true, newNoticeDate := true, newDates := some (day notice, day voting) }
example : check adjournmentRules (redated 51 51) = .valid := by decide
example : check adjournmentRules (redated 1 1) = .valid := by decide
example : check adjournmentRules (redated 52 52) = .deferToCounsel ["213a.adjourned-dates"] := by decide
example : check adjournmentRules (redated 0 0) = .deferToCounsel ["213a.adjourned-dates"] := by decide
example : check adjournmentRules (redated 40 39) = .defective ["213a.adjourned-dates"] := by decide
example : check adjournmentRules (redated 40 61) = .valid := by decide
example : check adjournmentRules (redated 40 62) = .deferToCounsel ["213a.adjourned-dates"] := by decide
example : check adjournmentRules { redated 40 40 with newDates := none } = .deferToCounsel ["213a.adjourned-dates"] := by decide
example : check adjournmentRules { renoticed 31 21 with newVotingDate := true } = .defective ["222c.new-date"] := by decide
/-- A waiver replaces the notice, not the record date. -/
example : check adjournmentRules { adjourned with newVotingDate := true, waivedByAll := true } =
    .defective ["222c.new-date"] := by decide

/-- A notice by email of a meeting at an office. -/
def notice : HolderNotice where
  statesDateAndHour := true
  statesPlace := some true
  statesRemoteAccess := none
  channel := .email true false
  toAddressOnRecord := true

example : check holderNoticeRules notice = .valid := by decide
example : check holderNoticeRules { notice with statesDateAndHour := false } = .defective ["222a.contents"] := by decide
example : check holderNoticeRules { notice with statesPlace := some false } = .defective ["222a.contents"] := by decide
example : check holderNoticeRules { notice with statesPlace := none, statesRemoteAccess := some true } = .valid := by decide
example : check holderNoticeRules { notice with statesRemoteAccess := some false } = .defective ["222a.contents"] := by decide
example : check holderNoticeRules { notice with statesVotingDate := some false } = .defective ["222a.contents"] := by decide
example : check holderNoticeRules { notice with channel := .email false false } = .defective ["232a.legend"] := by decide
example : check holderNoticeRules { notice with channel := .email false true } = .defective ["232a.legend"] := by decide
example : check holderNoticeRules { notice with channel := .email true true } = .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with toAddressOnRecord := false } = .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with channel := .mail true } = .valid := by decide
example : check holderNoticeRules { notice with channel := .mail false } = .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with channel := .mail true, toAddressOnRecord := false } =
    .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with channel := .courier } = .valid := by decide
example : check holderNoticeRules { notice with channel := .courier, toAddressOnRecord := false } =
    .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with channel := .otherElectronic true } = .valid := by decide
example : check holderNoticeRules { notice with channel := .otherElectronic false } = .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with channel := .another } = .deferToCounsel ["232a.channel"] := by decide
/-- Two emails in a row came back. -/
example : check holderNoticeRules { notice with bounced := 1, bounceKnown := true } = .valid := by decide
example : check holderNoticeRules { notice with bounced := 2, bounceKnown := true } = .defective ["232e.bounced"] := by decide
example : check holderNoticeRules { notice with bounced := 2 } = .valid := by decide
example : check holderNoticeRules { notice with bounced := 2, bounceKnown := true, channel := .otherElectronic true } =
    .defective ["232e.bounced"] := by decide
example : check holderNoticeRules { notice with bounced := 2, bounceKnown := true, channel := .mail true } = .valid := by decide

/-- The amendment is behind a link: with a contact who helps, without one, and in a letter. -/
example : check holderNoticeRules { notice with links := .linked (some true) } = .valid := by decide
example : check holderNoticeRules { notice with links := .linked (some false) } = .deferToCounsel ["232d2.linked-files"] := by decide
example : check holderNoticeRules { notice with links := .linked none } = .deferToCounsel ["232d2.linked-files"] := by decide
example : check holderNoticeRules { notice with links := .linked none, channel := .mail true } = .valid := by decide
/-- A meeting to undo a dissolution: a letter is fine, an email is a question, whatever it says and however many came back. -/
example : check holderNoticeRules { notice with lettersOnly := true, channel := .mail true } = .valid := by decide
example : check holderNoticeRules { notice with lettersOnly := true, channel := .mail false } = .deferToCounsel ["232a.channel"] := by decide
example : check holderNoticeRules { notice with lettersOnly := true, channel := .courier } = .deferToCounsel ["232h.excluded-notices"] := by decide
example : check holderNoticeRules { notice with lettersOnly := true, channel := .email false false, bounced := 2, bounceKnown := true } =
    .deferToCounsel ["232h.excluded-notices"] := by decide

example : check noticeAffidavitRules ⟨some true, true, some false⟩ = .valid := by decide
example : check noticeAffidavitRules ⟨some false, true, some false⟩ = .defective ["232f.affidavit"] := by decide
example : check noticeAffidavitRules ⟨some true, false, some false⟩ = .defective ["232f.affidavit"] := by decide
example : check noticeAffidavitRules ⟨none, true, some false⟩ = .deferToCounsel ["232f.affidavit"] := by decide
example : check noticeAffidavitRules ⟨some true, true, some true⟩ = .defective ["232f.no-fraud"] := by decide
example : check noticeAffidavitRules ⟨some true, true, none⟩ = .deferToCounsel ["232f.no-fraud"] := by decide

/-- "We forgot to notify one stockholder." -/
def missed (r : NoNoticeReason) : MissingNotice := { reason := r, noticeDay := day 0 }
example : check missingNoticeRules (missed .noReason) = .defective ["222b.everyone"] := by decide
example : check missingNoticeRules (missed .waived) = .valid := by decide
example : check missingNoticeRules (missed .contactUnlawful) = .valid := by decide
example : check missingNoticeRules (missed (.attended false)) = .valid := by decide
example : check missingNoticeRules (missed (.attended true)) = .defective ["229.attendance"] := by decide
example : check missingNoticeRules (missed (.mailReturned 2 true)) = .valid := by decide
example : check missingNoticeRules (missed (.mailReturned 1 true)) = .defective ["230b.returned"] := by decide
example : check missingNoticeRules (missed (.mailReturned 2 false)) = .defective ["230b.returned"] := by decide
example : check missingNoticeRules { missed (.mailReturned 2 true) with newAddressGiven := true } =
    .defective ["230b.returned"] := by decide
example : check missingNoticeRules { missed (.mailReturned 2 true) with emailUsable := true } =
    .defective ["230b.returned"] := by decide
example : check missingNoticeRules (missed (.paymentsReturned 2 true)) = .valid := by decide
example : check missingNoticeRules (missed (.paymentsReturned 1 true)) = .defective ["230b.returned"] := by decide
example : check missingNoticeRules (missed (.paymentsReturned 2 false)) = .defective ["230b.returned"] := by decide
example : check missingNoticeRules { missed (.paymentsReturned 2 true) with newAddressGiven := true } =
    .defective ["230b.returned"] := by decide
/-- The exception for email addresses is about notices, not payments. -/
example : check missingNoticeRules { missed (.paymentsReturned 2 true) with emailUsable := true } = .valid := by decide
example : check missingNoticeRules (missed (.sharedAddress .consented)) = .valid := by decide
example : check missingNoticeRules (missed (.sharedAddress (.didNotObject (day (-61))))) = .valid := by decide
example : check missingNoticeRules (missed (.sharedAddress (.didNotObject (day (-60))))) =
    .deferToCounsel ["233.shared-address"] := by decide
example : check missingNoticeRules (missed (.sharedAddress .noConsent)) = .deferToCounsel ["233.shared-address"] := by decide

/-- The bylaws ask that a waiver name the business, and this one does not. It matters only for a waiver. -/
example : check missingNoticeRules { missed .waived with waiverAsDocumentsAsk := some false } = .defective ["229.waiver-purpose"] := by decide
example : check missingNoticeRules { missed .waived with waiverAsDocumentsAsk := none } = .deferToCounsel ["229.waiver-purpose"] := by decide
example : check missingNoticeRules { missed .contactUnlawful with waiverAsDocumentsAsk := some false } = .valid := by decide
/-- One notice for a shared address, for a meeting to undo a dissolution. Other reasons still count there. -/
example : check missingNoticeRules { missed (.sharedAddress .consented) with lettersOnly := true } = .deferToCounsel ["233d.excluded-notices"] := by decide
example : check missingNoticeRules { missed .waived with lettersOnly := true } = .valid := by decide

/-! ## §223(c)-(d): vacancies -/

/-- Two of three directors choose, on the day before one of the two leaves. -/
def successor : SuccessorChoice where
  inOffice := 3
  yes := 2
  otherwiseProvided := false
  resignationEffective := day 1
  seatTaken := day 1

example : check successorChoiceRules successor = .valid := by decide
example : check successorChoiceRules { successor with inOffice := 4 } = .defective ["223d.vote"] := by decide
example : check successorChoiceRules { successor with yes := 4 } = .defective ["223d.vote"] := by decide
example : check successorChoiceRules { successor with otherwiseProvided := true } = .defective ["223d.power"] := by decide
example : check successorChoiceRules { successor with seatTaken := day 0 } = .defective ["223d.timing"] := by decide

/-- Two of five seats filled; holders of exactly one tenth apply. -/
example : check shortBoardElectionRules ⟨2, 5, 10, 100⟩ = .valid := by decide
example : check shortBoardElectionRules ⟨3, 5, 10, 100⟩ = .defective ["223c.short-board"] := by decide
example : check shortBoardElectionRules ⟨2, 4, 10, 100⟩ = .valid := by decide
example : check shortBoardElectionRules ⟨2, 5, 9, 100⟩ = .defective ["223c.ten-percent"] := by decide

/-! ## §§225(c), 226: when a court steps in -/

/-- "My co-founder and I are deadlocked. Can a court step in?" -/
def deadlock (g : DeadlockGround) : CustodianRequest := { by_ := .stockholder, ground := g }
example : check custodianRules (deadlock (.stockholdersDivided true true)) = .valid := by decide
example : check custodianRules (deadlock (.stockholdersDivided false true)) = .defective ["226a1.no-election"] := by decide
example : check custodianRules (deadlock (.stockholdersDivided true false)) = .defective ["226a1.no-election"] := by decide
example : check custodianRules { deadlock (.stockholdersDivided true true) with by_ := .director } =
    .defective ["226a.stockholder"] := by decide
example : check custodianRules (deadlock (.directorsDivided true (some true) (some true))) = .valid := by decide
example : check custodianRules (deadlock (.directorsDivided false (some true) (some true))) =
    .defective ["226a2.board-deadlock"] := by decide
example : check custodianRules (deadlock (.directorsDivided true (some false) (some true))) =
    .defective ["226a2.board-deadlock"] := by decide
example : check custodianRules (deadlock (.directorsDivided true (some true) (some false))) =
    .defective ["226a2.board-deadlock"] := by decide
example : check custodianRules (deadlock (.directorsDivided true none (some true))) =
    .deferToCounsel ["226a2.board-deadlock"] := by decide
example : check custodianRules (deadlock (.directorsDivided true (some true) none)) =
    .deferToCounsel ["226a2.board-deadlock"] := by decide
example : check custodianRules (deadlock (.abandoned (some true))) = .valid := by decide
example : check custodianRules (deadlock (.abandoned (some false))) = .defective ["226a3.abandoned"] := by decide
example : check custodianRules (deadlock (.abandoned none)) = .deferToCounsel ["226a3.abandoned"] := by decide
/-- A receiver instead of a custodian: the company is insolvent, is not, or nobody knows. -/
example : check custodianRules { deadlock (.abandoned (some true)) with wants := .receiver (some true) } = .valid := by decide
example : check custodianRules { deadlock (.abandoned (some true)) with wants := .receiver (some false) } = .defective ["226a.receiver"] := by decide
example : check custodianRules { deadlock (.abandoned (some true)) with wants := .receiver none } = .deferToCounsel ["226a.receiver"] := by decide

example : check custodianPowerRules ⟨.carryOn⟩ = .valid := by decide
example : check custodianPowerRules ⟨.windUp (some false) (some false)⟩ = .defective ["226b.no-liquidation"] := by decide
example : check custodianPowerRules ⟨.windUp (some true) (some false)⟩ = .valid := by decide
example : check custodianPowerRules ⟨.windUp (some false) (some true)⟩ = .valid := by decide
example : check custodianPowerRules ⟨.windUp (some false) none⟩ = .deferToCounsel ["226b.no-liquidation"] := by decide
example : check custodianPowerRules ⟨.windUp none (some false)⟩ = .deferToCounsel ["226b.no-liquidation"] := by decide

/-- Filed on 1 March. The copy went out a week later, or a day after that, or not yet. -/
def charity : CharityCopy := { charity := true, filed := .ymd 2026 3 1, copySent := .on (.ymd 2026 3 8), today := .ymd 2026 3 20 }
example : check charityCopyDuties charity = .valid := by decide
example : check charityCopyDuties { charity with copySent := .on (.ymd 2026 3 9) } = .defective ["226c.charity-copy"] := by decide
example : check charityCopyDuties { charity with copySent := .never, today := .ymd 2026 3 9 } = .defective ["226c.charity-copy"] := by decide
example : check charityCopyDuties { charity with copySent := .never, today := .ymd 2026 3 8 } = .deferToCounsel ["226c.charity-copy"] := by decide
example : check charityCopyDuties { charity with copySent := .unknown } = .deferToCounsel ["226c.charity-copy"] := by decide
example : check charityCopyDuties { charity with charity := false, copySent := .never } = .valid := by decide

def ousted : CourtRemoval := ⟨.corporation, true, false, some true, some true⟩
example : check courtRemovalRules ousted = .valid := by decide
example : check courtRemovalRules { ousted with by_ := .stockholder } = .valid := by decide
example : check courtRemovalRules { ousted with by_ := .director } = .defective ["225c.applicant"] := by decide
example : check courtRemovalRules { ousted with felony := false, disloyal := true } = .valid := by decide
example : check courtRemovalRules { ousted with felony := false } = .defective ["225c.earlier-case"] := by decide
example : check courtRemovalRules { ousted with badFaith := some false } = .defective ["225c.bad-faith"] := by decide
example : check courtRemovalRules { ousted with badFaith := none } = .deferToCounsel ["225c.bad-faith"] := by decide
example : check courtRemovalRules { ousted with needed := some false } = .defective ["225c.needed"] := by decide
example : check courtRemovalRules { ousted with needed := none } = .deferToCounsel ["225c.needed"] := by decide

/-! ## §228: one signed consent -/

/-- Signed electronically and sent to the address that the corporation set up for consents. -/
def signedOnline : SignedConsent where
  signed := true
  statesAction := true
  deliveredTo := .designatedSystem true
  onPaper := false
  electronicSignature := true
  holderOnRecordDate := true
  effectiveOn := day 0

example : check signedConsentRules signedOnline = .valid := by decide
example : check signedConsentRules { signedOnline with signed := false } = .defective ["228a.signed"] := by decide
example : check signedConsentRules { signedOnline with handedIn := .copy (some true) } = .valid := by decide
example : check signedConsentRules { signedOnline with handedIn := .copy (some false) } = .defective ["228d2.copy"] := by decide
example : check signedConsentRules { signedOnline with handedIn := .copy none } = .deferToCounsel ["228d2.copy"] := by decide
example : check signedConsentRules { signedOnline with statesAction := false } = .defective ["228a.signed"] := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .designatedSystem false } =
    .defective ["228d.delivery"] := by decide
/-- Emailed to the secretary instead. If that address is not where the company takes consents, it has to arrive on paper;
until that is known, and for a scan of a paper consent, ask. -/
example : check signedConsentRules { signedOnline with deliveredTo := .minuteKeeper, addressTakesConsents := some false } =
    .defective ["228d.paper"] := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .minuteKeeper } = .deferToCounsel ["228d.paper"] := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .minuteKeeper, onPaper := true } = .valid := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .minuteKeeper, electronicSignature := false,
                                                                 addressTakesConsents := some false } =
    .deferToCounsel ["228d.paper"] := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .principalOffice, onPaper := true } = .valid := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .registeredOffice true, onPaper := true } = .valid := by
  decide
example : check signedConsentRules { signedOnline with deliveredTo := .registeredOffice false, onPaper := true } =
    .defective ["228d.delivery"] := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .elsewhere, onPaper := true } =
    .defective ["228d.delivery"] := by decide
/-- Emailed to some other address, which the company may have been using for consents. -/
example : check signedConsentRules { signedOnline with deliveredTo := .elsewhere } = .deferToCounsel ["228d.delivery"] := by decide
example : check signedConsentRules { signedOnline with deliveredTo := .elsewhere, addressTakesConsents := some false } =
    .defective ["228d.delivery"] := by decide
/-- To take effect in sixty days, then sixty-one, then on a day already past. -/
def later (k : Int) : SignedConsent :=
  { signedOnline with postponed := some (day 0, day k), evidenceGiven := some true, effectiveOn := day k }
example : check signedConsentRules (later 60) = .valid := by decide
example : check signedConsentRules (later 61) = .defective ["228c.postponed"] := by decide
example : check signedConsentRules (later (-1)) = .defective ["228c.postponed"] := by decide
example : check signedConsentRules { later 60 with evidenceGiven := none } = .deferToCounsel ["228c.evidence"] := by decide
example : check signedConsentRules { later 60 with evidenceGiven := some false } = .deferToCounsel ["228c.evidence"] := by decide
/-- Counted for an action that took effect a day before the consent did. -/
example : check signedConsentRules { later 60 with effectiveOn := day 59 } = .defective ["228c.in-effect"] := by decide
example : check signedConsentRules { later 60 with effectiveOn := day 59, evidenceGiven := none } =
    .deferToCounsel ["228c.evidence", "228c.in-effect"] := by decide
example : check signedConsentRules { later 60 with effectiveOn := day 61 } = .valid := by decide
/-- Taken back while postponed: the day before it takes effect, the same day, the day after. -/
def withdrawn (k : Int) : SignedConsent := { later 60 with effectiveOn := day 5, revokedOn := .on (day k) }
example : check signedConsentRules (withdrawn 59) = .defective ["228c.in-effect", "228c.revoked"] := by decide
example : check signedConsentRules (withdrawn 60) = .defective ["228c.in-effect"] := by decide
example : signedConsentRules.map (·.eval (withdrawn 60)) = [.ok, .ok, .ok, .ok, .ok, .ok, .broken, .ok, .ok, .gap] := by decide
example : signedConsentRules.map (·.eval (withdrawn 61)) = [.ok, .ok, .ok, .ok, .ok, .ok, .broken, .ok, .ok, .ok] := by decide
/-- Without evidence it may have taken effect with the action, on day 5. -/
example : check signedConsentRules { withdrawn 10 with evidenceGiven := none } =
    .deferToCounsel ["228c.evidence", "228c.in-effect", "228c.revoked"] := by decide
example : check signedConsentRules { withdrawn 4 with evidenceGiven := none } = .defective ["228c.revoked"] := by decide
/-- The action waits for other consents, so this one can still be taken back after its own day. -/
example : check signedConsentRules { later 60 with effectiveOn := day 70, revokedOn := .on (day 65) } =
    .defective ["228c.revoked"] := by decide
/-- An investor signs before the shares are issued. -/
example : check signedConsentRules { signedOnline with holderWhenSigned := false } = .valid := by decide
example : check signedConsentRules { signedOnline with holderWhenSigned := false, holderOnRecordDate := false } =
    .defective ["228c.holder"] := by decide
example : check signedConsentRules { signedOnline with holderOnRecordDate := false } = .defective ["213b.holder"] := by decide
example : check signedConsentRules { signedOnline with revokedOn := .on (day (-1)) } = .defective ["228c.revoked"] := by decide
example : check signedConsentRules { signedOnline with revokedOn := .on (day 0) } = .deferToCounsel ["228c.revoked"] := by decide
example : check signedConsentRules { signedOnline with revokedOn := .on (day 1) } = .valid := by decide
example : check signedConsentRules { signedOnline with revokedOn := .on (day (-1)), irrevocable := true } =
    .deferToCounsel ["228c.revoked"] := by decide

/-! ## §231: inspectors -/

def polls : PollRecord where
  listedOrQuoted := true
  recordHolders := 50
  inspectorsAppointed := true
  inspectorsSworn := true
  certifiedInWriting := true
  pollTimesAnnounced := true
  lateVotesTaken := false
  countedAll := some true
  challengesRecorded := some true
  onlyAllowedSources := some true

example : check lateVoteRules polls = .valid := by decide
example : check lateVoteRules { polls with lateVotesTaken := true } = .defective ["231c.late-votes"] := by decide
example : check lateVoteRules { polls with lateVotesTaken := true, courtAllowedLate := true } = .valid := by decide
/-- A startup is outside the section: 2,000 holders of record, then 2,001, then bylaws that adopt it. -/
def startup : PollRecord := { polls with
  listedOrQuoted := false, recordHolders := 2000, inspectorsAppointed := false, inspectorsSworn := false, certifiedInWriting := false,
  pollTimesAnnounced := false, lateVotesTaken := true, countedAll := none, challengesRecorded := none, onlyAllowedSources := none }
example : check (lateVoteRules ++ inspectorDuties) startup = .valid := by decide
example : check (lateVoteRules ++ inspectorDuties) { startup with recordHolders := 2001 } =
    .defective ["231c.late-votes", "231a.appointed", "231a.sworn", "231b.certified", "231c.announced"] := by decide
example : check (lateVoteRules ++ inspectorDuties) { startup with documentsAdopt := true } =
    .defective ["231c.late-votes", "231a.appointed", "231a.sworn", "231b.certified", "231c.announced"] := by decide
example : check inspectorDuties polls = .valid := by decide
example : check inspectorDuties { polls with inspectorsAppointed := false } = .defective ["231a.appointed"] := by decide
example : check inspectorDuties { polls with inspectorsSworn := false } = .defective ["231a.sworn"] := by decide
example : check inspectorDuties { polls with certifiedInWriting := false } = .defective ["231b.certified"] := by decide
example : check inspectorDuties { polls with pollTimesAnnounced := false } = .defective ["231c.announced"] := by decide

/-- Whoever accepts an electronic proxy owes an explanation, at a startup too. -/
example : check inspectorDuties { startup with electronicProxyBasis := some false } = .defective ["212c2.inspectors"] := by decide
example : check inspectorDuties { startup with electronicProxyBasis := none } = .deferToCounsel ["212c2.inspectors"] := by decide

/-! ## §§113, 115: clauses -/

example : check proxyExpenseRules ⟨day 0, day 0, some true⟩ = .valid := by decide
example : check proxyExpenseRules ⟨day 1, day 0, some true⟩ = .defective ["113b.record-date"] := by decide
example : check proxyExpenseRules ⟨day 0, day 0, some false⟩ = .defective ["113a.conditions"] := by decide
example : check proxyExpenseRules ⟨day 0, day 0, none⟩ = .deferToCounsel ["113a.conditions"] := by decide

/-- "Can our bylaws send every dispute to our home state?" Not if that shuts the courts of Delaware. -/
def forum : ForumClause where
  internalDelawareOpen := some true
  other := some ⟨some true, true⟩
  jurisdictionOk := some true

example : check forumClauseRules forum = .valid := by decide
example : check forumClauseRules { forum with internalDelawareOpen := none } = .valid := by decide
example : check forumClauseRules { forum with internalDelawareOpen := some false } = .defective ["115a.delaware-open"] := by decide
example : check forumClauseRules { forum with other := none } = .valid := by decide
example : check forumClauseRules { forum with other := some ⟨some true, false⟩ } = .defective ["115c.delaware-court"] := by decide
example : check forumClauseRules { forum with other := some ⟨some false, true⟩ } = .defective ["115c.related"] := by decide
example : check forumClauseRules { forum with other := some ⟨none, true⟩ } = .deferToCounsel ["115c.related"] := by decide
example : check forumClauseRules { forum with jurisdictionOk := some false } = .defective ["115.jurisdiction"] := by decide
example : check forumClauseRules { forum with jurisdictionOk := none } = .deferToCounsel ["115.jurisdiction"] := by decide

/-! ## Sections added to complete the chapter -/

/-- A notice needed by 10 March 2026. -/
def byTheTenth (s : NoticeSending) : NoticeTime := ⟨s, .ymd 2026 3 10, false⟩
def d (n : Nat) : Day := .ymd 2026 3 n
example : check noticeTimeRules (byTheTenth (.mail (d 10) true)) = .valid := by decide
example : check noticeTimeRules (byTheTenth (.mail (d 11) true)) = .defective ["232a1.mailed"] := by decide
example : check noticeTimeRules (byTheTenth (.mail (d 10) false)) = .deferToCounsel ["232a1.mailed"] := by decide
/-- The earlier of the two days counts for a courier, the later one for a posting. -/
example : check noticeTimeRules (byTheTenth (.courier (some (d 12)) (some (d 10)))) = .valid := by decide
example : check noticeTimeRules (byTheTenth (.courier (some (d 10)) none)) = .valid := by decide
example : check noticeTimeRules (byTheTenth (.courier none none)) = .defective ["232a2.courier"] := by decide
example : check noticeTimeRules (byTheTenth (.email (d 10))) = .valid := by decide
example : check noticeTimeRules (byTheTenth (.email (d 11))) = .defective ["232a3.emailed"] := by decide
example : check noticeTimeRules (byTheTenth (.fax (d 11))) = .defective ["232c1.faxed"] := by decide
example : check noticeTimeRules (byTheTenth (.posting (d 2) (.on (d 10)))) = .valid := by decide
example : check noticeTimeRules (byTheTenth (.posting (d 2) (.on (d 11)))) = .defective ["232c2.posted"] := by decide
example : check noticeTimeRules (byTheTenth (.posting (d 11) (.on (d 2)))) = .defective ["232c2.posted"] := by decide
example : check noticeTimeRules (byTheTenth (.posting (d 2) .never)) = .defective ["232c2.posted"] := by decide
example : check noticeTimeRules (byTheTenth (.posting (d 2) .unknown)) = .deferToCounsel ["232c2.posted"] := by decide
example : check noticeTimeRules (byTheTenth (.otherElectronic (d 11))) = .defective ["232c3.other"] := by decide

example : check proxyAccessRules ⟨some true, true, some true⟩ = .valid := by decide
example : check proxyAccessRules ⟨some false, true, some true⟩ = .deferToCounsel ["112.bylaw"] := by decide
example : check proxyAccessRules ⟨some true, false, some true⟩ = .deferToCounsel ["112.solicits"] := by decide
example : check proxyAccessRules ⟨some true, true, some false⟩ = .defective ["112.conditions"] := by decide

example : check electronicRecordRules ⟨some true, false, none⟩ = .valid := by decide
example : check electronicRecordRules ⟨some false, false, none⟩ = .defective ["224.printable"] := by decide
example : check electronicRecordRules ⟨some true, true, some false⟩ = .defective ["224.ledger"] := by decide

example : check paperCopyDuties ⟨some true, some true, some true⟩ = .valid := by decide
example : check paperCopyDuties ⟨some true, some false, none⟩ = .defective ["224.on-request"] := by decide
example : check paperCopyDuties ⟨some true, some true, some false⟩ = .defective ["224.accurate-copy"] := by decide
example : check paperCopyDuties ⟨some false, some false, none⟩ = .valid := by decide
example : check paperCopyDuties ⟨none, some false, none⟩ = .deferToCounsel ["224.on-request"] := by decide

/-! ## §§212(a), 242(b)(2), 251(c): who may vote, and clauses on votes -/

def voter : VoterStanding := { occasion := .meetingOrConsent, holderOfRecord := true, carriesVote := true }
example : check voterStandingRules voter = .valid := by decide
example : check voterStandingRules { voter with holderOfRecord := false } = .defective ["219c.voter"] := by decide
example : check voterStandingRules { voter with holderOfRecord := none } = .deferToCounsel ["219c.voter"] := by decide
example : check voterStandingRules { voter with occasion := .undoingDissolution, holderOfRecord := none } =
    .deferToCounsel ["311a1.voter"] := by decide
example : check voterStandingRules { voter with occasion := .ratification, holderOfRecord := false } = .defective ["219c.voter"] := by decide
example : check voterStandingRules { voter with occasion := .undoingDissolution } = .valid := by decide
example : check voterStandingRules { voter with occasion := .undoingDissolution, holderOfRecord := false } =
    .defective ["311a1.voter"] := by decide
example : check voterStandingRules { voter with occasion := .ratification } = .valid := by decide
example : check voterStandingRules { voter with occasion := .ratification, putative := true } = .defective ["204d5.putative"] := by decide
example : check voterStandingRules { voter with putative := true } = .deferToCounsel ["204d5.putative"] := by decide
example : check voterStandingRules { voter with carriesVote := some false } = .defective ["212a.carries-vote"] := by decide
example : check voterStandingRules { voter with carriesVote := none } = .deferToCounsel ["212a.carries-vote"] := by decide

/-- Pledged shares: the owner may be the voter although the lender is in the ledger. -/
example : check voterStandingRules { voter with pledged := true } = .deferToCounsel ["217a.pledged"] := by decide
example : check voterStandingRules { voter with pledged := true, holderOfRecord := false } = .deferToCounsel ["217a.pledged"] := by decide
example : check voterStandingRules { voter with occasion := .undoingDissolution, pledged := true, holderOfRecord := false } =
    .deferToCounsel ["217a.pledged"] := by decide

example : check votesClauseRules { place := .charter } = .valid := by decide
example : check votesClauseRules { place := .bylaws } = .defective ["212a.clause"] := by decide
example : check votesClauseRules { place := .elsewhere } = .defective ["212a.clause"] := by decide
/-- "Class B has no vote, not even on changes that harm its rights." -/
example : check votesClauseRules { place := .charter, takesClassVote := some true } = .defective ["221.class-vote-kept"] := by decide
example : check votesClauseRules { place := .charter, takesClassVote := none } = .deferToCounsel ["221.class-vote-kept"] := by decide

example : check nonvotingHolderRules ⟨.wholeCompany, some false⟩ = .defective ["251c.entitled"] := by decide
example : check nonvotingHolderRules ⟨.wholeCompany, some true⟩ = .valid := by decide
example : check nonvotingHolderRules ⟨.wholeCompany, none⟩ = .deferToCounsel ["251c.entitled"] := by decide
example : check nonvotingHolderRules ⟨.amendment (some true), some false⟩ = .valid := by decide
example : check nonvotingHolderRules ⟨.amendment (some false), some false⟩ = .defective ["242b2.class"] := by decide
example : check nonvotingHolderRules ⟨.amendment (some false), some true⟩ = .valid := by decide
example : check nonvotingHolderRules ⟨.amendment none, some false⟩ = .deferToCounsel ["242b2.class"] := by decide
example : check nonvotingHolderRules ⟨.amendment (some false), none⟩ = .deferToCounsel ["242b2.class"] := by decide
example : check nonvotingHolderRules ⟨.closeCorporation, some false⟩ = .valid := by decide
example : check nonvotingHolderRules ⟨.another, some false⟩ = .deferToCounsel ["212a.other-matter"] := by decide
example : check nonvotingHolderRules ⟨.another, some true⟩ = .valid := by decide

/-! ## §§204, 205: ratifying the first board, and asking the court about validity -/

example : check firstBoardRatifiedRules ⟨3, 2, some true⟩ = .valid := by decide
example : check firstBoardRatifiedRules ⟨2, 1, some true⟩ = .defective ["204b2.majority"] := by decide
example : check firstBoardRatifiedRules ⟨3, 4, some true⟩ = .defective ["204b2.majority"] := by decide
example : check firstBoardRatifiedRules ⟨3, 2, none⟩ = .deferToCounsel ["204b2.resolution"] := by decide

def request : ValidityRequest := { applicant := .stockholder, ratified := false, actTaken := true }
example : check validityRequestRules request = .valid := by decide
example : check validityRequestRules { request with applicant := .company } = .valid := by decide
example : check validityRequestRules { request with applicant := .director } = .valid := by decide
example : check validityRequestRules { request with applicant := .formerStockholder } = .defective ["205a.applicant"] := by decide
example : check validityRequestRules { request with applicant := .formerStockholder, ratified := true } = .valid := by decide
example : check validityRequestRules { request with applicant := .outsider (some true) } = .defective ["205a.applicant"] := by decide
example : check validityRequestRules { request with applicant := .outsider (some true), ratified := true } = .valid := by decide
example : check validityRequestRules { request with applicant := .outsider (some false), ratified := true } = .defective ["205a.applicant"] := by decide
example : check validityRequestRules { request with applicant := .outsider none, ratified := true } = .deferToCounsel ["205a.applicant"] := by decide
example : check validityRequestRules { request with actTaken := false } = .defective ["204h.real-act"] := by decide

/-! ## §§211(c), 213(c): a meeting ordered by the court, and record dates for payments -/

example : check courtOrderedMeetingRules ⟨true, 1⟩ = .valid := by decide
example : check courtOrderedMeetingRules ⟨true, 0⟩ = .defective ["211c.quorum"] := by decide
example : check courtOrderedMeetingRules ⟨false, 100⟩ = .deferToCounsel ["211c.quorum"] := by decide

/-- Resolved on 10 June, record date on 20 June, paid on 19 August: day 60. -/
def dividend : PaymentRecordDate := { resolved := .ymd 2026 6 10, recordDate := some (.ymd 2026 6 20), paid := some (.ymd 2026 8 19) }
example : check paymentRecordDateRules dividend = .valid := by decide
example : check paymentRecordDateRules { dividend with paid := some (.ymd 2026 8 20) } = .defective ["213c.sixty-days"] := by decide
example : check paymentRecordDateRules { dividend with paid := some (.ymd 2026 6 20) } = .valid := by decide
example : check paymentRecordDateRules { dividend with paid := some (.ymd 2026 6 19) } = .defective ["213c.sixty-days"] := by decide
example : check paymentRecordDateRules { dividend with resolved := .ymd 2026 6 20 } = .valid := by decide
example : check paymentRecordDateRules { dividend with resolved := .ymd 2026 6 21 } = .defective ["213c.not-before"] := by decide

example : check paymentRecordDateRules { dividend with paid := none } = .deferToCounsel ["213c.sixty-days"] := by decide
example : check paymentRecordDateRules { dividend with recordDate := none } = .deferToCounsel ["213c.sixty-days"] := by decide

/-! ## §219(b): the list was refused -/

def refused : ListRefused := { refused := true, inTheTenDays := true, stockholder := true, purposeForeign := false, wish := .seeTheList }
example : check listRefusedRules refused = .valid := by decide
example : check listRefusedRules { refused with refused := false } = .defective ["219b.applicant"] := by decide
example : check listRefusedRules { refused with stockholder := false } = .defective ["219b.applicant"] := by decide
example : check listRefusedRules { refused with inTheTenDays := false } = .deferToCounsel ["219a.ten-days"] := by decide
example : check listRefusedRules { refused with purposeForeign := true } = .defective ["219b.purpose"] := by decide
example : check listRefusedRules { refused with purposeForeign := none } = .deferToCounsel ["219b.purpose"] := by decide
example : check listRefusedRules { refused with wish := .undoTheMeeting } = .deferToCounsel ["219b.result"] := by decide

/-! ## §223(a), (b): new seats, a board with nobody left, and how long a replacement serves -/

example : check seatFilledByHoldersRules { onlyDirectors := some false } = .valid := by decide

example : check seatFilledByHoldersRules { onlyDirectors := some false, classSeat := true } =
    .deferToCounsel ["223a2.class-seat"] := by decide

example : check emptyBoardRules ⟨0, .stockholder⟩ = .valid := by decide
example : check emptyBoardRules ⟨0, .officer⟩ = .valid := by decide
example : check emptyBoardRules ⟨0, .actingForStockholder⟩ = .valid := by decide
example : check emptyBoardRules ⟨0, .somebodyElse⟩ = .defective ["223a.who-asks"] := by decide
example : check emptyBoardRules ⟨1, .stockholder⟩ = .defective ["223a.nobody-left"] := by decide

example : check replacementTermRules ⟨false, none⟩ = .valid := by decide
example : check replacementTermRules ⟨true, some true⟩ = .valid := by decide
example : check replacementTermRules ⟨true, some false⟩ = .defective ["223b.class"] := by decide
example : check replacementTermRules ⟨true, none⟩ = .deferToCounsel ["223b.class"] := by decide

/-! ## §225: disputes about an office or a vote -/

example : check officeDisputeRules ⟨.directorOrOfficer, .stockholder⟩ = .valid := by decide
example : check officeDisputeRules ⟨.directorOrOfficer, .director⟩ = .valid := by decide
example : check officeDisputeRules ⟨.directorOrOfficer, .officerInDispute⟩ = .valid := by decide
example : check officeDisputeRules ⟨.directorOrOfficer, .behindABroker⟩ = .deferToCounsel ["225.broker"] := by decide
example : check officeDisputeRules ⟨.directorOrOfficer, .corporation⟩ = .defective ["225a.applicant"] := by decide
example : check officeDisputeRules ⟨.directorOrOfficer, .somebodyElse⟩ = .defective ["225a.applicant"] := by decide
example : check officeDisputeRules ⟨.removalVote, .corporation⟩ = .valid := by decide
example : check officeDisputeRules ⟨.removalVote, .somebodyElse⟩ = .defective ["225a.applicant"] := by decide
example : check officeDisputeRules ⟨.otherVote, .stockholder⟩ = .valid := by decide
example : check officeDisputeRules ⟨.otherVote, .corporation⟩ = .valid := by decide
example : check officeDisputeRules ⟨.otherVote, .behindABroker⟩ = .deferToCounsel ["225.broker"] := by decide
example : check officeDisputeRules ⟨.otherVote, .director⟩ = .defective ["225b.applicant"] := by decide
example : check officeDisputeRules ⟨.otherVote, .officerInDispute⟩ = .defective ["225b.applicant"] := by decide

example : check officePapersDuties ⟨some true, some true⟩ = .valid := by decide
/-- Sent to the company alone; then sent by email. -/
example : check officePapersDuties ⟨some false, some true⟩ = .defective ["225a.forwarding"] := by decide
example : check officePapersDuties ⟨some true, some false⟩ = .defective ["225a.registered-letter"] := by decide
example : check officePapersDuties ⟨none, none⟩ = .deferToCounsel ["225a.forwarding", "225a.registered-letter"] := by decide

example : check inspectorDuties { polls with countedAll := some false } = .defective ["231b.counted"] := by decide
example : check inspectorDuties { polls with challengesRecorded := some false } = .defective ["231b.challenges"] := by decide
example : check inspectorDuties { polls with onlyAllowedSources := some false } = .defective ["231d.sources"] := by decide

/-- The notice of a revival, which only a letter surely satisfies. -/
example : check noticeTimeRules { byTheTenth (.mail (d 10) true) with lettersOnly := true } = .valid := by decide
example : check noticeTimeRules { byTheTenth (.email (d 10)) with lettersOnly := true } = .deferToCounsel ["232h.letters-only"] := by decide
/-- The days for other ways of sending do not apply to these notices, so nothing is certainly late. -/
example : [.courier none (some (d 11)), .email (d 11), .fax (d 11), .posting (d 11) (.on (d 11)), .otherElectronic (d 11)].all
    (fun w => check noticeTimeRules { byTheTenth w with lettersOnly := true } = .deferToCounsel ["232h.letters-only"]) := by decide

end GovLean.Tests.Holders
