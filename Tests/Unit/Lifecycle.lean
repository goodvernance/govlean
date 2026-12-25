import Tests.Unit.Controls
import GovLean.US.DE.DGCL.Lifecycle

/-!
# Tests for `Lifecycle.lean`

For every limit, the last value that passes and the first that fails. For every condition without a number, one act that lacks
it. Each change of one fact trips the one rule that is meant. All facts here are invented.
-/

namespace GovLean.Tests.Lifecycle
open GovLean.US.DE GovLean.US.DE.Lifecycle

/-! ## Months and periods -/

example : (monthsAfter (.ymd 2026 1 15) 3).toYMD = (2026, 4, 15) := by decide
example : (monthsAfter (.ymd 2025 11 30) 3).toYMD = (2026, 2, 28) := by decide
example : (monthsAfter (.ymd 2025 12 31) 6).toYMD = (2026, 6, 30) := by decide
example : (monthsAfter (.ymd 2026 6 30) 6).toYMD = (2026, 12, 30) := by decide

/-! ## §103: filings -/

def filing : StateFiling where
  beforeFirstBoard := false
  signer := .authorizedOfficer
  signerSetElsewhere := some false
  filed := .ymd 2026 3 2
  effective := .ymd 2026 5 31
  factsTrue := some true

/-- An officer signed, and it takes effect on the 90th day. -/
example : check stateFilingRules filing = .valid := by decide
example : check stateFilingRules { filing with effective := .ymd 2026 6 1 } = .defective ["103d.ninety-days"] := by decide
example : check stateFilingRules { filing with effective := .ymd 2026 3 2 } = .valid := by decide
example : check stateFilingRules { filing with effective := .ymd 2026 3 1 } = .defective ["103d.ninety-days"] := by decide
example : check stateFilingRules { filing with signer := .allHolders } = .valid := by decide
example : check stateFilingRules { filing with signer := .directors } = .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with signer := .directors, showsNoOfficers := true } = .valid := by decide
example : check stateFilingRules { filing with signer := .majorityHolders, showsNoOfficers := true } =
    .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with signer := .majorityHolders, showsNoDirectors := true } =
    .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with signer := .majorityHolders, showsNoOfficers := true, showsNoDirectors := true } =
    .valid := by decide
example : check stateFilingRules { filing with signer := .other } = .deferToCounsel ["103a.signer"] := by decide
/-- Before the first board, the incorporators sign and nobody else. -/
example : check stateFilingRules { filing with signer := .incorporators } = .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with beforeFirstBoard := true } = .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with beforeFirstBoard := true, signer := .incorporators } = .valid := by decide
/-- The person for whom a missing incorporator acted may sign a later paper, but not the original charter. -/
example : check stateFilingRules { filing with beforeFirstBoard := true, signer := .other } = .deferToCounsel ["103a.signer"] := by
  decide
example : check stateFilingRules { filing with beforeFirstBoard := true, original := true, signer := .other } =
    .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with original := true } = .defective ["103a.signer"] := by decide
/-- Two directors give up a company that never started: §274 names them as signers. The original charter knows no such exception. -/
example : check stateFilingRules { filing with signer := .directors, signerSetElsewhere := none } = .deferToCounsel ["103a.signer"] := by
  decide
example : check stateFilingRules { filing with signer := .directors, signerSetElsewhere := some true } =
    .deferToCounsel ["103a.signer"] := by decide
example : check stateFilingRules { filing with signerSetElsewhere := some true } = .deferToCounsel ["103a.signer"] := by decide
example : check stateFilingRules { filing with signerSetElsewhere := none } = .valid := by decide
example : check stateFilingRules { filing with original := true, signerSetElsewhere := none } = .defective ["103a.signer"] := by decide
/-- An heir of the incorporator signs: a later paper before the first board, but not the original charter, and nothing once there is a board. -/
example : check stateFilingRules { filing with beforeFirstBoard := true, signer := .successorOfIncorporator } = .valid := by decide
example : check stateFilingRules { filing with beforeFirstBoard := true, original := true, signer := .successorOfIncorporator } =
    .defective ["103a.signer"] := by decide
example : check stateFilingRules { filing with signer := .successorOfIncorporator } = .defective ["103a.signer"] := by decide
/-- What the paper says is false, or nobody has checked it. -/
example : check stateFilingRules { filing with factsTrue := some false } = .defective ["103b.true"] := by decide
example : check stateFilingRules { filing with factsTrue := none } = .deferToCounsel ["103b.true"] := by decide

/-- A merger was to take effect on 1 June. It is called off on the day before. -/
def takenBack : FiledPaperUpdate :=
  { filed := .ymd 2026 3 3, effective := .ymd 2026 6 1, change := .calledOff, changeFiled := .on (.ymd 2026 5 31), today := .ymd 2026 6 5 }
example : check filedPaperUpdateRules takenBack = .valid := by decide
example : check filedPaperUpdateRules { takenBack with changeFiled := .on (.ymd 2026 6 1) } = .deferToCounsel ["103d.change-in-time"] := by decide
example : check filedPaperUpdateRules { takenBack with changeFiled := .on (.ymd 2026 6 2) } = .defective ["103d.change-in-time"] := by decide
example : check filedPaperUpdateRules { takenBack with changeFiled := .never } = .defective ["103d.change-in-time"] := by decide
example : check filedPaperUpdateRules { takenBack with changeFiled := .never, today := .ymd 2026 6 1 } =
    .deferToCounsel ["103d.change-in-time"] := by decide
example : check filedPaperUpdateRules { takenBack with changeFiled := .unknown } = .deferToCounsel ["103d.change-in-time"] := by decide
/-- Moved: the 90th day after the first filing is 1 June. -/
example : check filedPaperUpdateRules { takenBack with effective := .ymd 2026 5 1, changeFiled := .on (.ymd 2026 4 30), change := .movedTo (.ymd 2026 6 1) } =
    .valid := by decide
example : check filedPaperUpdateRules { takenBack with effective := .ymd 2026 5 1, changeFiled := .on (.ymd 2026 4 30), change := .movedTo (.ymd 2026 6 2) } =
    .deferToCounsel ["103d.moved-ninety-days"] := by decide
/-- The 90th day after the second filing is 29 July. -/
example : check filedPaperUpdateRules { takenBack with effective := .ymd 2026 5 1, changeFiled := .on (.ymd 2026 4 30), change := .movedTo (.ymd 2026 7 29) } =
    .deferToCounsel ["103d.moved-ninety-days"] := by decide
example : check filedPaperUpdateRules { takenBack with effective := .ymd 2026 5 1, changeFiled := .on (.ymd 2026 4 30), change := .movedTo (.ymd 2026 7 30) } =
    .defective ["103d.moved-ninety-days"] := by decide
/-- Moved to the day of the change itself, and to the day before it: a change does not work backwards. -/
example : check filedPaperUpdateRules { takenBack with change := .movedTo (.ymd 2026 5 31) } = .valid := by decide
example : check filedPaperUpdateRules { takenBack with change := .movedTo (.ymd 2026 5 30) } = .deferToCounsel ["103d.moved-ninety-days"] := by decide
example : check filedPaperUpdateRules { takenBack with change := .movedTo (.ymd 2026 3 2), changeFiled := .never } = .defective ["103d.change-in-time", "103d.moved-ninety-days"] := by decide
example : check filedPaperUpdateRules { takenBack with change := .movedTo (.ymd 2026 3 2) } = .defective ["103d.moved-ninety-days"] := by decide

def typo : FilingCorrection := { reason := .misrecordsDecision, saysWhatIsWrong := true, givesCorrectedText := true }
example : check filingCorrectionRules typo = .valid := by decide
example : check filingCorrectionRules { typo with reason := .badExecution } = .valid := by decide
example : check filingCorrectionRules { typo with reason := .newDecision } = .defective ["103f.reason"] := by decide
example : check filingCorrectionRules { typo with reason := .mistakeInApprovedText } = .deferToCounsel ["103f.reason"] := by decide
example : check filingCorrectionRules { typo with saysWhatIsWrong := false } = .defective ["103f.content"] := by decide
example : check filingCorrectionRules { typo with givesCorrectedText := false } = .defective ["103f.content"] := by decide

/-! ## §116: electronic delivery -/

def email : ElectronicDelivery := { document := .ordinary, systemDesignated := some true, retrievable := true, forbidden := some false }
example : check electronicDeliveryRules email = .valid := by decide
example : check electronicDeliveryRules { email with document := .noticeOrWaiver } = .deferToCounsel ["116b.kind"] := by decide
example : check electronicDeliveryRules { email with document := .stockholderProxyOrConsent } = .deferToCounsel ["116a3.proxies"] := by
  decide
example : check electronicDeliveryRules { email with systemDesignated := none } = .deferToCounsel ["116a3.designated"] := by decide
example : check electronicDeliveryRules { email with systemDesignated := some false } = .deferToCounsel ["116a3.designated"] := by decide
example : check electronicDeliveryRules { email with retrievable := false } = .deferToCounsel ["116a3.retrievable"] := by decide
/-- For a notice, a ban in the bylaws settles nothing: §116 leaves notices to other sections. -/
example : check electronicDeliveryRules { email with document := .noticeOrWaiver, forbidden := some true } = .deferToCounsel ["116b.kind"] := by decide
example : check electronicDeliveryRules { email with document := .stockholderProxyOrConsent, forbidden := some true } = .defective ["116b.delivery-forbidden"] := by decide
/-- The bylaws forbid it, nobody looked, or the two agreed on another rule. -/
example : check electronicDeliveryRules { email with forbidden := some true } = .defective ["116b.delivery-forbidden"] := by decide
example : check electronicDeliveryRules { email with forbidden := none } = .deferToCounsel ["116b.delivery-forbidden"] := by decide
example : check electronicDeliveryRules { email with otherAgreement := some true } = .deferToCounsel ["116a3.agreed"] := by decide
example : check electronicDeliveryRules { email with otherAgreement := none } = .deferToCounsel ["116a3.agreed"] := by decide

/-! ## §§131-136: the registered agent -/

def agent : RegisteredAgent where
  kind := .individual true
  officeInDelaware := true
  onlyVirtualOrForwarding := false
  entitiesServed := 50
  hasDelawareBusinessLicense := false
  contactCurrent := true
  presentAtOffice := some true
  passesPapersOn := some true

/-- A founder who lives in Delaware can do it. -/
example : check registeredAgentDuties agent = .valid := by decide
example : check registeredAgentDuties { agent with kind := .individual false } = .defective ["132a.who"] := by decide
example : check registeredAgentDuties { agent with kind := .foreignEntity true } = .valid := by decide
example : check registeredAgentDuties { agent with kind := .foreignEntity false } = .defective ["132a.who"] := by decide
example : check registeredAgentDuties { agent with kind := .theCompanyItself } = .valid := by decide
example : check registeredAgentDuties { agent with officeInDelaware := false } = .defective ["131a.office"] := by decide
example : check registeredAgentDuties { agent with onlyVirtualOrForwarding := true } = .defective ["132b2.not-only-virtual"] := by decide
example : check registeredAgentDuties { agent with entitiesServed := 51 } = .defective ["132c.license"] := by decide
example : check registeredAgentDuties { agent with entitiesServed := 51, hasDelawareBusinessLicense := true } = .valid := by decide
example : check registeredAgentDuties { agent with contactCurrent := false } = .defective ["132d.contact"] := by decide
example : check registeredAgentDuties { agent with kind := .foreignGeneralPartnership } = .deferToCounsel ["132a.who"] := by decide
example : check registeredAgentDuties { agent with passesPapersOn := some false } = .defective ["132b1.forwards"] := by decide
example : check registeredAgentDuties { agent with presentAtOffice := none } = .deferToCounsel ["132b1.presence"] := by decide
example : check registeredAgentDuties { agent with presentAtOffice := some false } = .defective ["132b1.presence"] := by decide

def newAgent : AgentChange where
  board := goodBoard
  resolved := .ymd 2026 3 2
  certificateFiled := .ymd 2026 3 2
  givesAddressAndName := true
example : check agentChangeRules newAgent = .valid := by decide
example : check agentChangeRules { newAgent with resolved := .ymd 2026 3 3 } = .defective ["133.order"] := by decide
example : check agentChangeRules { newAgent with givesAddressAndName := false } = .defective ["133.detail"] := by decide
example : check agentChangeRules { newAgent with board := { goodBoard with form := .meeting 4 2 } } = .defective ["141b.vote"] := by decide

/-- Warned on 2 March, filed 30 days later, replaced on the last day. -/
def resigned : AgentResignation where
  warned := .ymd 2026 3 2
  toLastAddress := some true
  resignationFiled := .ymd 2026 4 1
  newAgentFiled := .on (.ymd 2026 5 1)
  today := .ymd 2026 6 1
example : check agentResignationRules resigned = .valid := by decide
example : check agentResignationRules { resigned with warned := .ymd 2026 3 3 } = .defective ["136a.warning"] := by decide
example : check agentResignationRules { resigned with newAgentFiled := .on (.ymd 2026 5 2) } = .defective ["136b.new-agent"] := by decide
example : check agentResignationRules { resigned with toLastAddress := some false } = .defective ["136a.address"] := by decide
example : check agentResignationRules { resigned with toLastAddress := none } = .deferToCounsel ["136a.address"] := by decide
/-- Nobody yet: still time on the 30th day, too late on the 31st. -/
example : check agentResignationRules { resigned with newAgentFiled := .never, today := .ymd 2026 5 1 } =
    .deferToCounsel ["136b.new-agent"] := by decide
example : check agentResignationRules { resigned with newAgentFiled := .never, today := .ymd 2026 5 2 } =
    .defective ["136b.new-agent"] := by decide
/-- The late filing counts as late whatever day "today" says. -/
example : check agentResignationRules { resigned with newAgentFiled := .on (.ymd 2026 5 2), today := .ymd 2026 4 2 } =
    .defective ["136b.new-agent"] := by decide

/-- The resignation was filed on 1 April. A lawsuit is handed to the agent on the 29th day. -/
def stillThere : AgentInPlace := { resignationFiled := .ymd 2026 4 1, newAgentFiled := .never, on := .ymd 2026 4 30 }
example : check agentInPlaceRules stillThere = .valid := by decide
example : check agentInPlaceRules { stillThere with on := .ymd 2026 5 1 } = .deferToCounsel ["136a.effective"] := by decide
example : check agentInPlaceRules { stillThere with on := .ymd 2026 5 2 } = .defective ["136a.effective"] := by decide
example : check agentInPlaceRules { stillThere with newAgentFiled := .on (.ymd 2026 5 1) } = .valid := by decide
example : check agentInPlaceRules { stillThere with newAgentFiled := .on (.ymd 2026 4 30) } = .deferToCounsel ["136b.no-new-agent"] := by decide
example : check agentInPlaceRules { stillThere with newAgentFiled := .on (.ymd 2026 4 29) } = .defective ["136b.no-new-agent"] := by decide
example : check agentInPlaceRules { stillThere with newAgentFiled := .unknown } = .deferToCounsel ["136b.no-new-agent"] := by decide

/-! ## §§109, 241, 274: before anyone has paid for stock -/

def firstBylaws : BylawAdoption := { author := .board, stockPaidFor := false, hasDirectors := true, charterEmpowersBoard := none }
example : check bylawAdoptionRules firstBylaws = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with stockPaidFor := true } = .deferToCounsel ["109a.who"] := by decide
example : check bylawAdoptionRules { firstBylaws with stockPaidFor := true, charterEmpowersBoard := some true } = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with stockPaidFor := true, charterEmpowersBoard := some false } =
    .defective ["109a.who"] := by decide
example : check bylawAdoptionRules { firstBylaws with author := .incorporators, hasDirectors := false } = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with author := .incorporators } = .deferToCounsel ["109a.who"] := by decide
example : check bylawAdoptionRules { firstBylaws with author := .incorporators, hasDirectors := false, stockPaidFor := true } =
    .defective ["109a.who"] := by decide
example : check bylawAdoptionRules { firstBylaws with author := .stockholders, stockPaidFor := true } = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with author := .stockholders } = .deferToCounsel ["109a.who"] := by decide
/-- A company without stock: its members, the first governing body that the charter names, a later one. -/
example : check bylawAdoptionRules { firstBylaws with author := .members } = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with author := .governingBody true, votingMembers := some false } = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with author := .governingBody true, votingMembers := some true } = .deferToCounsel ["109a.nonstock"] := by decide
example : check bylawAdoptionRules { firstBylaws with author := .governingBody true, charterEmpowersBoard := some false } =
    .deferToCounsel ["109a.nonstock"] := by decide
example : check bylawAdoptionRules { firstBylaws with author := .governingBody false } = .deferToCounsel ["109a.nonstock"] := by decide
example : check bylawAdoptionRules { firstBylaws with author := .governingBody false, charterEmpowersBoard := some true } = .valid := by decide
example : check bylawAdoptionRules { firstBylaws with author := .governingBody false, charterEmpowersBoard := some false } =
    .defective ["109a.nonstock"] := by decide

/-- Two of three directors change the charter at a meeting, before anyone has paid. -/
def early : EarlyAmendment where
  stockPaidFor := false
  decision := { hasDirectors := true, decider := .directors, number := 3, inFavor := 2 }
  atMeeting := true
  certificateSaysUnpaid := true
  certificateSetsOutAmendment := true
example : check earlyAmendmentRules early = .valid := by decide
example : check earlyAmendmentRules { early with stockPaidFor := true } = .defective ["241a.unpaid"] := by decide
example : check earlyAmendmentRules { early with decision := { early.decision with decider := .incorporators } } =
    .defective ["241b.who"] := by decide
example : check earlyAmendmentRules { early with decision := { early.decision with hasDirectors := false } } =
    .defective ["241b.who"] := by decide
/-- A sole incorporator, by signing. -/
example : check earlyAmendmentRules { early with
    decision := { hasDirectors := false, decider := .incorporators, number := 1, inFavor := 1 }, atMeeting := false } = .valid := by decide
/-- Half is not a majority. -/
example : check earlyAmendmentRules { early with decision := { early.decision with number := 4 } } = .defective ["241b.majority"] := by decide
example : check earlyAmendmentRules { early with decision := { early.decision with number := 1 } } = .defective ["241b.majority"] := by decide
example : check earlyAmendmentRules { early with atMeeting := false } = .deferToCounsel ["241b.without-meeting"] := by decide
/-- All three signed, then the same where the bylaws allow no decision without a meeting. -/
example : check earlyAmendmentRules { early with atMeeting := false, decision := { early.decision with inFavor := 3 } } = .valid := by decide
example : check earlyAmendmentRules
    { early with atMeeting := false, consentRestricted := true, decision := { early.decision with inFavor := 3 } } =
    .deferToCounsel ["241b.without-meeting"] := by decide
example : check earlyAmendmentRules { early with atMeeting := false, decision := { early.decision with inFavor := 3 } } = .valid := by decide
example : check earlyAmendmentRules { early with certificateSaysUnpaid := false } = .defective ["241b.certificate"] := by decide
example : check earlyAmendmentRules { early with certificateSetsOutAmendment := false } = .defective ["241b.certificate"] := by decide

/-- Shares were issued for $1,000, the business never started, $300 went on filing costs. -/
def neverStarted : EarlyDissolution where
  sharesIssued := true
  businessBegun := false
  decision := early.decision
  paidIn := 1000
  spent := 300
  returned := 700
  debtsUnpaid := 0
  certificatesOut := 0
example : check earlyDissolutionRules neverStarted = .valid := by decide
example : check earlyDissolutionRules { neverStarted with businessBegun := true } = .defective ["274.early"] := by decide
example : check earlyDissolutionRules { neverStarted with businessBegun := true, sharesIssued := false } = .valid := by decide
example : check earlyDissolutionRules { neverStarted with returned := 699 } = .defective ["274.capital"] := by decide
example : check earlyDissolutionRules { neverStarted with certificatesOut := 1 } = .defective ["274.certificates"] := by decide
example : check earlyDissolutionRules { neverStarted with businessBegun := true, sharesIssued := false, certificatesOut := 1 } =
    .valid := by decide
example : check earlyDissolutionRules { neverStarted with businessBegun := true, sharesIssued := false, debtsUnpaid := 1 } =
    .defective ["274.debts"] := by decide
/-- The certificate need not speak of debts if the business never started. -/
example : check earlyDissolutionRules { neverStarted with debtsUnpaid := 1 } = .valid := by decide
example : check earlyDissolutionRules { neverStarted with decision := { early.decision with decider := .incorporators } } =
    .defective ["274.who"] := by decide
example : check earlyDissolutionRules { neverStarted with decision := { early.decision with inFavor := 1 } } =
    .defective ["274.majority"] := by decide

/-! ## §§242, 245: other charter changes -/

/-- The members of a club met on day 40, `days` days after the notice. -/
def asked (days : Int) (waived := false) (summary := some true) : MemberSubmission where
  resolved := ⟨-30⟩
  route := .meeting ⟨none, ⟨40 - days⟩, ⟨40⟩, true, true, waived⟩
  noticeSetsForthAmendment := summary
  filed := ⟨40⟩

def nonstock : NonstockAmendment where
  governingBody := 5
  inFavor := 3
  setsForthAmendment := true
  declaresAdvisable := true
  memberVotes := [{ needed := .atLeast 2 3, poll := ⟨30, 20, 0, 0⟩ }]
  submission := some (asked 10)
  greaterVoteClause := some false
example : check nonstockAmendmentRules nonstock = .valid := by decide
example : check nonstockAmendmentRules { nonstock with submission := some (asked 60) } = .valid := by decide
example : check nonstockAmendmentRules { nonstock with submission := some (asked 9) } = .deferToCounsel ["242b3.member-notice"] := by decide
example : check nonstockAmendmentRules { nonstock with submission := some (asked 61) } = .deferToCounsel ["242b3.member-notice"] := by decide
example : check nonstockAmendmentRules { nonstock with submission := some (asked 9 (waived := true)) } = .valid := by decide
example : check nonstockAmendmentRules { nonstock with submission := some (asked 10 (summary := some false)) } = .defective ["242b3.member-notice"] := by decide
example : check nonstockAmendmentRules { nonstock with submission := some (asked 10 (summary := none)) } = .deferToCounsel ["242b3.member-notice"] := by decide
example : check nonstockAmendmentRules { nonstock with submission := none } = .deferToCounsel ["242b3.submitted", "242b3.member-notice"] := by decide
/-- The certificate was filed the day before the members met; the governing body acted the day after the notice. -/
example : check nonstockAmendmentRules { nonstock with submission := some { asked 10 with filed := ⟨39⟩ } } = .defective ["242b3.submitted"] := by decide
example : check nonstockAmendmentRules { nonstock with submission := some { asked 10 with resolved := ⟨30⟩ } } = .valid := by decide
example : check nonstockAmendmentRules { nonstock with submission := some { asked 10 with resolved := ⟨31⟩ } } = .defective ["242b3.submitted"] := by decide
/-- The charter does not ask for the members. -/
example : check nonstockAmendmentRules { nonstock with memberVotes := [], submission := none } = .valid := by decide
/-- By written consent, complete after 60 days, then after 61. -/
def signedBy (day : Int) : NonstockAmendment :=
  { nonstock with submission := some ⟨⟨0⟩, .consent { firstDelivered := ⟨0⟩, sufficientOn := ⟨day⟩, charterForbids := false }, none, ⟨day⟩⟩ }
example : check nonstockAmendmentRules (signedBy 60) = .valid := by decide
example : check nonstockAmendmentRules (signedBy 61) = .defective ["228c.sixty-days"] := by decide
example : check nonstockAmendmentRules { nonstock with governingBody := 6 } = .defective ["242b3.majority"] := by decide
example : check nonstockAmendmentRules { nonstock with governingBody := 2 } = .defective ["242b3.majority"] := by decide
example : check nonstockAmendmentRules { nonstock with setsForthAmendment := false } = .defective ["242b3.resolution"] := by decide
example : check nonstockAmendmentRules { nonstock with declaresAdvisable := false } = .defective ["242b3.resolution"] := by decide
example : check nonstockAmendmentRules { nonstock with memberVotes := [{ needed := .atLeast 2 3, poll := ⟨30, 19, 0, 0⟩ }] } =
    .defective ["242b3.members"] := by decide
example : check nonstockAmendmentRules { nonstock with greaterVoteClause := none } = .deferToCounsel ["242b4.nonstock"] := by decide
example : check nonstockAmendmentRules { nonstock with greaterVoteClause := some true } = .deferToCounsel ["242b4.nonstock"] := by decide

/-- Filed with a later effective day, and withdrawn the day before. -/
def dropped : BoardAbandonment where
  step := .charterAmendment
  resolutionAllowsIt := true
  takesEffect := .on (.ymd 2026 5 2)
  terminationFiled := .on (.ymd 2026 5 1)
  today := .ymd 2026 5 3
example : check boardAbandonmentRules dropped = .valid := by decide
example : check boardAbandonmentRules { dropped with terminationFiled := .on (.ymd 2026 5 2) } =
    .deferToCounsel ["103d.termination"] := by decide
example : check boardAbandonmentRules { dropped with terminationFiled := .on (.ymd 2026 5 3) } = .defective ["103d.termination"] := by decide
example : check boardAbandonmentRules { dropped with terminationFiled := .never } = .defective ["103d.termination"] := by decide
/-- Not filed yet, and there is still time. -/
example : check boardAbandonmentRules { dropped with terminationFiled := .never, today := .ymd 2026 5 2 } = .deferToCounsel ["103d.termination"] := by decide
example : check boardAbandonmentRules { dropped with takesEffect := .never, terminationFiled := .never } = .valid := by decide
example : check boardAbandonmentRules { dropped with resolutionAllowsIt := false } = .deferToCounsel ["242c.reserved"] := by decide
example : check boardAbandonmentRules { dropped with step := .dissolution, resolutionAllowsIt := false } =
    .deferToCounsel ["275e.reserved"] := by decide
/-- The board drops the repair of a faulty act the day before it takes effect, that day, and the day after. -/
def droppedRepair (validFrom : Option Day) : BoardAbandonment :=
  { step := .ratification (.ymd 2026 5 1) validFrom, resolutionAllowsIt := true, takesEffect := .never, terminationFiled := .never, today := .ymd 2026 5 3 }
example : check boardAbandonmentRules (droppedRepair (some (.ymd 2026 5 2))) = .valid := by decide
example : check boardAbandonmentRules (droppedRepair (some (.ymd 2026 5 1))) = .deferToCounsel ["204b1.abandon-in-time"] := by decide
example : check boardAbandonmentRules (droppedRepair (some (.ymd 2026 4 30))) = .defective ["204b1.abandon-in-time"] := by decide
example : check boardAbandonmentRules (droppedRepair none) = .deferToCounsel ["204b1.abandon-in-time"] := by decide
example : check boardAbandonmentRules { droppedRepair (some (.ymd 2026 5 2)) with resolutionAllowsIt := false } = .deferToCounsel ["204b1.abandon"] := by decide

/-- The board alone puts the charter into one clean document. -/
def cleanCopy : Restatement where
  board := goodBoard
  change := .nothing
  stockPaidFor := true
  stockholderVote := none
  nameEverChanged := false
  states := [.headingSaysRestated, .presentName, .originalFilingDate, .dulyAdopted, .onlyRestates]
example : check restatementRules cleanCopy = .valid := by decide
example : check restatementRules { cleanCopy with change := .nameOrCleanup } = .valid := by decide
example : check restatementRules { cleanCopy with change := .other } = .defective ["245b.vote"] := by decide
example : check restatementRules { cleanCopy with change := .other, stockPaidFor := false } = .valid := by decide
example : check restatementRules { cleanCopy with change := .possibleShortcut } = .deferToCounsel ["245b.vote"] := by decide
example : check restatementRules { cleanCopy with change := .other, stockholderVote := some ⟨100, 51, 0, 0⟩ } = .valid := by decide
example : check restatementRules { cleanCopy with change := .other, stockholderVote := some ⟨100, 50, 0, 0⟩ } =
    .defective ["245b.vote"] := by decide
example : check restatementRules { cleanCopy with change := .other, stockholderVote := some ⟨100, 101, 0, 0⟩ } =
    .defective ["245b.vote"] := by decide
example : check restatementRules { cleanCopy with nameEverChanged := true } = .defective ["245c.content"] := by decide
example : check restatementRules { cleanCopy with nameEverChanged := true, states := .originalName :: cleanCopy.states } = .valid := by decide
/-- The sentence "only restates" is for a restatement by the board alone. -/
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4 } = .defective ["245c.content"] := by decide
/-- Before stock is paid for, only a restatement that changes something falls under §241. For a plain one the sentence is a question,
and so it is for the deletions of §242(a)(7), which are no change. -/
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4, stockPaidFor := false } =
    .deferToCounsel ["245c.content"] := by decide
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4, stockPaidFor := false, change := .other } =
    .valid := by decide
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4, stockPaidFor := false, change := .nameOrCleanup } =
    .deferToCounsel ["245c.content"] := by decide
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4, stockPaidFor := false, change := .possibleShortcut } =
    .valid := by decide
/-- A split by the board alone: what the document must say about it is a question. -/
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4, change := .possibleShortcut } =
    .deferToCounsel ["245b.vote", "245c.content"] := by decide
example : check restatementRules { cleanCopy with
    states := cleanCopy.states.take 4, change := .possibleShortcut, stockholderVote := some ⟨100, 40, 10, 0⟩ } =
    .deferToCounsel ["245b.vote"] := by decide
/-- A vote that failed settles nothing, before payment either. Nor does a vote with no stock behind it. -/
example : check restatementRules { cleanCopy with
    states := cleanCopy.states.take 4, stockPaidFor := false, stockholderVote := some ⟨100, 10, 90, 0⟩ } =
    .deferToCounsel ["245b.vote", "245c.content"] := by decide
example : check restatementRules { cleanCopy with
    states := cleanCopy.states.take 4, stockPaidFor := false, change := .nameOrCleanup, stockholderVote := some ⟨0, 0, 0, 0⟩ } =
    .deferToCounsel ["245b.vote", "245c.content"] := by decide
example : check restatementRules { cleanCopy with stockPaidFor := false, change := .other, stockholderVote := some ⟨100, 10, 90, 0⟩ } =
    .valid := by decide
/-- Submitted to the stockholders and turned down. -/
example : check restatementRules { cleanCopy with stockholderVote := some ⟨100, 10, 90, 0⟩ } = .deferToCounsel ["245b.vote"] := by decide
example : check restatementRules { cleanCopy with change := .nameOrCleanup, stockholderVote := some ⟨100, 10, 90, 0⟩ } =
    .deferToCounsel ["245b.vote"] := by decide
/-- Two of the three directors present carry a plain restatement, but no change of the charter: that takes three of the five. -/
def twoOfThree : Restatement :=
  { cleanCopy with stockPaidFor := false, change := .other, board := { goodBoard with form := .meeting 3 2 } }
example : check restatementRules twoOfThree = .defective ["245b.before-payment"] := by decide
example : check restatementRules { twoOfThree with change := .possibleShortcut } = .defective ["245b.before-payment"] := by decide
example : check restatementRules { twoOfThree with change := .nameOrCleanup } = .deferToCounsel ["245b.before-payment"] := by decide
example : check restatementRules { twoOfThree with change := .nothing } = .valid := by decide
example : check restatementRules { twoOfThree with board := { goodBoard with form := .meeting 3 3 } } = .valid := by decide
/-- Once stock is paid for, two of three carry the board's part, and the stockholders decide. -/
example : check restatementRules { twoOfThree with stockPaidFor := true, stockholderVote := some ⟨100, 51, 0, 0⟩ } = .valid := by decide
example : check restatementRules { twoOfThree with board := { goodBoard with total := 5, inOffice := 4, form := .meeting 3 2 } } =
    .defective ["245b.before-payment"] := by decide
example : check restatementRules { twoOfThree with board := { goodBoard with total := 5, inOffice := 3, form := .meeting 3 2 } } =
    .valid := by decide
/-- No directors yet: the incorporators decide. Once stock is paid for, a board is needed. -/
def emptyBoard : BoardAct := { goodBoard with total := 0, inOffice := 0, form := .writtenConsent 0 }
example : check restatementRules { twoOfThree with board := emptyBoard } = .deferToCounsel ["245b.before-payment"] := by decide
example : check restatementRules { cleanCopy with board := emptyBoard } =
    .defective ["141b.size", "141f.consent", "case.consent-quorum"] := by decide
example : check restatementRules { cleanCopy with states := cleanCopy.states.take 4, stockholderVote := some ⟨100, 51, 0, 0⟩ } =
    .valid := by decide
example : ∀ i ∈ cleanCopy.states, check restatementRules { cleanCopy with states := cleanCopy.states.filter (· ≠ i) } =
    .defective ["245c.content"] := by decide

/-! ## §275: dissolving the company -/

/-- A meeting on 1 April, with 30 days' notice. -/
def aprilMeeting : Meeting where
  recordFixed := none
  noticeGiven := .ymd 2026 3 2
  held := .ymd 2026 4 1
  special := true
  purposeStated := true

/-- Three of five directors, then 51 of 100 votes at a meeting. -/
def closing : Dissolution where
  board := goodBoard
  resolved := .ymd 2026 3 2
  boardMeetingCalledForIt := true
  advisable := some true
  noticeSaysBoardResolved := true
  route := .meeting aprilMeeting
  electorate := ⟨100, 51, 49, 0⟩
  charterVote := none
  charterClassVotes := [{ needed := .majority, poll := ⟨20, 11, 0, 0⟩ }]
  charterVotesListed := some true
  filed := .ymd 2026 4 1

def byConsent (c : Consent) : Dissolution := { closing with route := .consent c }
def signedInMarch : Consent := { firstDelivered := .ymd 2026 3 2, sufficientOn := .ymd 2026 3 2, charterForbids := false }

example : check dissolutionRules closing = .valid := by decide
/-- The board only passed on the wish of a stockholder. -/
example : check dissolutionRules { closing with advisable := some false } = .defective ["275a.advisable"] := by decide
example : check dissolutionRules { closing with advisable := none } = .deferToCounsel ["275a.advisable"] := by decide
/-- Two of the three directors present carry an ordinary motion, but not this one. -/
example : check dissolutionRules { closing with board := { goodBoard with form := .meeting 3 2 } } =
    .defective ["275a.whole-board"] := by decide
/-- Six seats: three votes are only half. -/
example : check dissolutionRules { closing with board := { goodBoard with total := 6 } } = .defective ["275a.whole-board"] := by decide
example : check dissolutionRules { closing with boardMeetingCalledForIt := false } = .deferToCounsel ["275a.called-for"] := by decide
example : check dissolutionRules { closing with
    boardMeetingCalledForIt := false, board := { goodBoard with form := .writtenConsent 5 } } = .valid := by decide
/-- The board acts after the notice; the filing comes before the vote. -/
example : check dissolutionRules { closing with resolved := .ymd 2026 3 3 } = .defective ["275a.order"] := by decide
example : check dissolutionRules { closing with filed := .ymd 2026 3 31 } = .defective ["275a.order"] := by decide
example : check dissolutionRules { byConsent signedInMarch with resolved := .ymd 2026 3 3 } = .defective ["275a.order"] := by decide
example : check dissolutionRules { closing with noticeSaysBoardResolved := false } = .defective ["275a.notice"] := by decide
example : check dissolutionRules { closing with
    noticeSaysBoardResolved := false, route := .meeting { aprilMeeting with waivedByAll := true } } = .valid := by decide
example : check dissolutionRules { closing with route := .meeting { aprilMeeting with noticeGiven := .ymd 2026 3 23 } } =
    .defective ["222b.notice"] := by decide
/-- Stuck at 50/50. -/
example : check dissolutionRules { closing with electorate := ⟨100, 50, 50, 0⟩ } = .defective ["275b.majority"] := by decide
/-- A majority of those present is not enough, and nobody votes twice. -/
example : check dissolutionRules { closing with electorate := ⟨100, 50, 10, 0⟩ } = .defective ["275b.majority"] := by decide
example : check dissolutionRules { closing with electorate := ⟨100, 51, 50, 0⟩ } = .defective ["275b.majority"] := by decide
example : check dissolutionRules { closing with charterVote := some (.atLeast 2 3) } = .defective ["102b4.dissolution-vote"] := by decide
example : check dissolutionRules { closing with charterVote := some (.atLeast 51 100) } = .valid := by decide
example : check dissolutionRules { closing with charterClassVotes := [{ needed := .majority, poll := ⟨20, 10, 0, 0⟩ }] } =
    .defective ["102b4.dissolution-vote"] := by decide
example : check dissolutionRules { closing with charterVotesListed := none } = .deferToCounsel ["102b4.dissolution-listed"] := by decide
example : check dissolutionRules (byConsent signedInMarch) = .valid := by decide
example : check dissolutionRules (byConsent { signedInMarch with charterForbids := true }) = .defective ["228a.permitted"] := by decide

/-- Every stockholder signs. No board. -/
def allSign : ConsentDissolution where
  votes := 100
  signed := 100
  charterForbidsConsent := false
  lastSigned := .ymd 2026 3 2
  filed := .ymd 2026 3 2
example : check consentDissolutionRules allSign = .valid := by decide
example : check consentDissolutionRules { allSign with signed := 99 } = .defective ["275c.everyone"] := by decide
example : check consentDissolutionRules { allSign with votes := 0, signed := 0 } = .defective ["275c.everyone"] := by decide
example : check consentDissolutionRules { allSign with charterForbidsConsent := true } = .deferToCounsel ["228a.dissolution-consent"] := by decide
example : check consentDissolutionRules { allSign with filed := .ymd 2026 3 1 } = .defective ["275c.order"] := by decide

def closingPapers : DissolutionFiling where
  states := [.companyName, .dateAuthorized, .whoAuthorized, .directorsAndOfficers, .originalFilingDate, .serviceOfProcess]
  franchiseTaxOwed := 0
  reportsMissing := 0
example : check dissolutionFilingDuties closingPapers = .valid := by decide
example : ∀ i ∈ closingPapers.states, check dissolutionFilingDuties { closingPapers with
    states := closingPapers.states.filter (· ≠ i) } = .defective ["275d.states"] := by decide
example : check dissolutionFilingDuties { closingPapers with franchiseTaxOwed := 1 } = .defective ["277.taxes"] := by decide
example : check dissolutionFilingDuties { closingPapers with reportsMissing := 1 } = .defective ["277.reports"] := by decide

/-- 90 days before the end date, and 91. -/
def ending : ExpiryFiling := { endDate := .ymd 2026 5 31, filed := .ymd 2026 3 2, effective := .ymd 2026 5 31 }
example : check expiryFilingDuties ending = .valid := by decide
example : check expiryFilingDuties { ending with filed := .ymd 2026 3 1 } = .defective ["275f.ninety-days"] := by decide
example : check expiryFilingDuties { ending with filed := .ymd 2026 5 30 } = .valid := by decide
example : check expiryFilingDuties { ending with filed := .ymd 2026 5 31 } = .deferToCounsel ["275f.ninety-days"] := by decide
example : check expiryFilingDuties { ending with filed := .ymd 2026 6 1 } = .defective ["275f.ninety-days"] := by decide
example : check expiryFilingDuties { ending with effective := .ymd 2026 5 30 } = .defective ["275f.ninety-days"] := by decide

def club : NonstockDissolution :=
  { membersVote := true, members := ⟨40, 21, 0, 0⟩, seats := 5, inOffice := 4, inFavor := 3, atMeeting := true,
    otherStepsRight := some true }
example : check nonstockDissolutionRules club = .valid := by decide
example : check nonstockDissolutionRules { club with members := ⟨40, 20, 0, 0⟩ } = .defective ["276a.members"] := by decide
example : check nonstockDissolutionRules { club with members := ⟨40, 21, 20, 0⟩ } = .defective ["276a.members"] := by decide
example : check nonstockDissolutionRules { club with seats := 6 } = .defective ["276a.whole-body"] := by decide
example : check nonstockDissolutionRules { club with inOffice := 2 } = .defective ["276a.whole-body"] := by decide
/-- All the members agree in writing: the governing body is not needed. At a meeting, even a vote of all is not enough. -/
def allAgree : NonstockDissolution := { club with members := ⟨40, 40, 0, 0⟩, inFavor := 0, atMeeting := false, allMembersSigned := some true }
example : check nonstockDissolutionRules allAgree = .valid := by decide
example : check nonstockDissolutionRules { allAgree with allMembersSigned := some false } = .defective ["276a.whole-body"] := by decide
example : check nonstockDissolutionRules { allAgree with allMembersSigned := none } = .deferToCounsel ["276a.whole-body"] := by decide
example : check nonstockDissolutionRules { allAgree with allMembersSigned := none, inFavor := 3 } = .valid := by decide
/-- One member did not vote for it, so not all can have signed. -/
example : check nonstockDissolutionRules { allAgree with members := ⟨40, 39, 0, 0⟩ } = .defective ["276a.whole-body"] := by decide
example : check nonstockDissolutionRules { club with otherStepsRight := none } = .deferToCounsel ["276a.other-steps"] := by decide
example : check nonstockDissolutionRules { club with otherStepsRight := some false } = .deferToCounsel ["276a.other-steps"] := by decide
/-- No member has a vote: a majority of those in office decides, at a meeting. -/
def foundation : NonstockDissolution := { club with membersVote := false, members := ⟨0, 0, 0, 0⟩, seats := 9 }
example : check nonstockDissolutionRules foundation = .valid := by decide
example : check nonstockDissolutionRules { foundation with inFavor := 2 } = .defective ["276a.no-members"] := by decide
example : check nonstockDissolutionRules { foundation with inFavor := 5 } = .defective ["276a.no-members"] := by decide
example : check nonstockDissolutionRules { foundation with atMeeting := false } = .deferToCounsel ["276a.meeting"] := by decide

/-! ## §273: 50/50 and stuck -/

def stuck : JointVenturePetition where
  holdings := [5000, 5000]
  jointVenture := some true
  cannotAgree := some true
  notRuledOut := some true
  planAttached := true
  sentToOther := true
  sentToManagement := true
  petitionStates := some true
  acknowledged := some true
example : check jointVenturePetitionRules stuck = .valid := by decide
example : check jointVenturePetitionRules { stuck with petitionStates := some false } = .defective ["273a.petition"] := by decide
example : check jointVenturePetitionRules { stuck with petitionStates := none } = .deferToCounsel ["273a.petition"] := by decide
example : check jointVenturePetitionRules { stuck with acknowledged := some false } = .defective ["273a.signed"] := by decide
example : check jointVenturePetitionRules { stuck with acknowledged := none } = .deferToCounsel ["273a.signed"] := by decide
example : check jointVenturePetitionRules { stuck with holdings := [5000, 4999] } = .defective ["273a.two-halves"] := by decide
/-- An adviser with one share. -/
example : check jointVenturePetitionRules { stuck with holdings := [5000, 5000, 1] } = .defective ["273a.two-halves"] := by decide
example : check jointVenturePetitionRules { stuck with holdings := [5000] } = .defective ["273a.two-halves"] := by decide
example : check jointVenturePetitionRules { stuck with holdings := [0, 0] } = .defective ["273a.two-halves"] := by decide
example : check jointVenturePetitionRules { stuck with jointVenture := none } = .deferToCounsel ["273a.joint-venture"] := by decide
example : check jointVenturePetitionRules { stuck with jointVenture := some false } = .defective ["273a.joint-venture"] := by decide
example : check jointVenturePetitionRules { stuck with cannotAgree := none } = .deferToCounsel ["273a.deadlock"] := by decide
example : check jointVenturePetitionRules { stuck with cannotAgree := some false } = .defective ["273a.deadlock"] := by decide
example : check jointVenturePetitionRules { stuck with notRuledOut := none } = .deferToCounsel ["273a.not-ruled-out"] := by decide
example : check jointVenturePetitionRules { stuck with notRuledOut := some false } = .defective ["273a.not-ruled-out"] := by decide
example : check jointVenturePetitionRules { stuck with planAttached := false } = .defective ["273a.papers"] := by decide
example : check jointVenturePetitionRules { stuck with sentToOther := false } = .defective ["273a.papers"] := by decide
example : check jointVenturePetitionRules { stuck with sentToManagement := false } = .defective ["273a.papers"] := by decide

def settled : JointVentureSettlement where
  petitionFiled := .ymd 2026 3 2
  agreedFiled := .on (.ymd 2026 6 2)
  completedFiled := .on (.ymd 2027 3 2)
  today := .ymd 2027 4 1
example : check jointVentureSettlementRules settled = .valid := by decide
example : check jointVentureSettlementRules { settled with agreedFiled := .on (.ymd 2026 6 3) } = .defective ["273b1.three-months"] := by
  decide
example : check jointVentureSettlementRules { settled with agreedFiled := .on (.ymd 2026 6 3), agreedBy := some (.ymd 2026 6 3) } =
    .valid := by decide
example : check jointVentureSettlementRules { settled with completedFiled := .on (.ymd 2027 3 3) } = .defective ["273b2.one-year"] := by
  decide
example : check jointVentureSettlementRules { settled with completedFiled := .on (.ymd 2027 3 3), completedBy := some (.ymd 2027 3 3) } =
    .valid := by decide
/-- Two months in, nothing is late yet. -/
example : check jointVentureSettlementRules { settled with agreedFiled := .never, completedFiled := .never, today := .ymd 2026 5 2 } =
    .deferToCounsel ["273b1.three-months", "273b2.one-year"] := by decide

/-! ## §§278-282: after dissolution -/

def sale : WindingUpAct := { dissolved := .ymd 2023 1 10, kind := .sellProperty, on := .ymd 2026 1 10 }
example : check windingUpRules sale = .valid := by decide
example : check windingUpRules { sale with on := .ymd 2026 1 11 } = .defective ["278.three-years"] := by decide
example : check windingUpRules { sale with on := .ymd 2026 1 11, extensionUnknown := true } = .deferToCounsel ["278.three-years"] := by
  decide
example : check windingUpRules { sale with on := .ymd 2026 1 11, courtExtendedTo := some (.ymd 2026 1 11) } = .valid := by decide
example : check windingUpRules { sale with on := .ymd 2023 1 10 } = .valid := by decide
/-- The day before the dissolution: §278 has nothing to say yet. -/
example : check windingUpRules { sale with on := .ymd 2023 1 9 } = .deferToCounsel ["278.after"] := by decide
example : check windingUpRules { sale with kind := .carryOnBusiness, on := .ymd 2023 1 9 } = .deferToCounsel ["278.after"] := by decide
example : check windingUpRules { sale with kind := .carryOnBusiness, on := .ymd 2023 1 11 } = .defective ["278.purpose"] := by decide
/-- On the day itself it depends on the hour. -/
example : check windingUpRules { sale with kind := .carryOnBusiness, on := .ymd 2023 1 10 } = .deferToCounsel ["278.purpose"] := by decide
example : check windingUpRules { sale with kind := .carryOnBusiness } = .defective ["278.purpose"] := by decide
example : check windingUpRules { sale with kind := .other } = .deferToCounsel ["278.purpose"] := by decide
/-- A lawsuit begun on the last day goes on for years; one begun a day later does not start. -/
example : check windingUpRules { sale with kind := .lawsuit (.ymd 2026 1 10), on := .ymd 2029 5 1 } = .valid := by decide
example : check windingUpRules { sale with kind := .lawsuit (.ymd 2026 1 11), on := .ymd 2029 5 1 } =
    .defective ["278.three-years"] := by decide
example : check windingUpRules { sale with kind := .lawsuit (.ymd 2026 6 1), on := .ymd 2029 5 1, courtExtendedTo := some (.ymd 2027 1 10) } =
    .deferToCounsel ["278.three-years"] := by decide

def callForClaims : ClaimsNotice where
  dissolved := .on (.ymd 2026 3 1)
  states := [.whatToSend, .whereToSend, .deadline, .lateIsBarred, .othersMayBePaid, .pastDistributions]
  dated := .ymd 2026 3 2
  deadline := .ymd 2026 5 1
  weeksInAgentCounty := 2
  weeksAtHome := 2
  totalAssets := 9999999
  nationalDaily := false
  firstPublished := .ymd 2026 3 9
  knownClaimants := 12
  mailed := 12
  lastMailed := .ymd 2026 3 9
  contingentClaimantsAsked := true
example : check claimsNoticeRules callForClaims = .valid := by decide
example : ∀ i ∈ callForClaims.states, check claimsNoticeRules { callForClaims with
    states := callForClaims.states.filter (· ≠ i) } = .defective ["280a1.states"] := by decide
example : check claimsNoticeRules { callForClaims with deadline := .ymd 2026 4 30 } = .defective ["280a1.sixty-days"] := by decide
example : check claimsNoticeRules { callForClaims with weeksInAgentCounty := 1 } = .defective ["280a1.published"] := by decide
example : check claimsNoticeRules { callForClaims with weeksAtHome := 1 } = .defective ["280a1.published"] := by decide
example : check claimsNoticeRules { callForClaims with totalAssets := 10000000 } = .defective ["280a1.national"] := by decide
example : check claimsNoticeRules { callForClaims with totalAssets := 10000000, nationalDaily := true } = .valid := by decide
example : check claimsNoticeRules { callForClaims with mailed := 11 } = .defective ["280a1.mailed"] := by decide
example : check claimsNoticeRules { callForClaims with lastMailed := .ymd 2026 3 10 } = .defective ["280a1.mailed"] := by decide
example : check claimsNoticeRules { callForClaims with lastMailed := .ymd 2026 3 10, knownClaimants := 0, mailed := 0 } = .valid := by decide
example : check claimsNoticeRules { callForClaims with contingentClaimantsAsked := false } = .defective ["280b1.contingent"] := by decide
/-- The notice follows the dissolution. On the same day it depends on the hour. -/
example : check claimsNoticeRules { callForClaims with dissolved := .on (.ymd 2026 3 2) } = .deferToCounsel ["280a1.after"] := by decide
example : check claimsNoticeRules { callForClaims with dissolved := .on (.ymd 2026 3 3) } = .defective ["280a1.after"] := by decide
example : check claimsNoticeRules { callForClaims with dissolved := .never } = .defective ["280a1.after"] := by decide
example : check claimsNoticeRules { callForClaims with dissolved := .unknown } = .deferToCounsel ["280a1.after"] := by decide
/-- With a receiver the court may set other times, so a short deadline is no longer surely wrong. -/
example : check claimsNoticeRules { callForClaims with receiver := some true } = .deferToCounsel ["280f.notice"] := by decide
example : check claimsNoticeRules { callForClaims with receiver := none } = .deferToCounsel ["280f.notice"] := by decide
example : check claimsNoticeRules { callForClaims with receiver := some true, deadline := .ymd 2026 4 30 } =
    .deferToCounsel ["280a1.sixty-days", "280f.notice"] := by decide

/-- Turned down on the 90th day, with exactly 150 days of the 3 years left. -/
def turnedDown : ClaimRejection where
  dissolved := .ymd 2023 7 30
  claimReceived := .ymd 2025 12 2
  rejectionMailed := .ymd 2026 3 2
  certifiedMail := true
  says120Days := true
  enclosesStatute := true
example : check claimRejectionRules turnedDown = .valid := by decide
example : check claimRejectionRules { turnedDown with claimReceived := .ymd 2025 12 1 } = .defective ["280a3.ninety-days"] := by decide
example : check claimRejectionRules { turnedDown with claimReceived := .ymd 2026 3 3 } = .defective ["280a3.ninety-days"] := by decide
example : check claimRejectionRules { turnedDown with certifiedMail := false } = .defective ["280a3.ninety-days"] := by decide
example : check claimRejectionRules { turnedDown with dissolved := .ymd 2023 7 29 } = .defective ["280a3.before-the-end"] := by decide
example : check claimRejectionRules { turnedDown with dissolved := .ymd 2023 7 29, courtExtendedTo := some (.ymd 2027 1 1) } =
    .valid := by decide
example : check claimRejectionRules { turnedDown with says120Days := false } = .defective ["280a3.states"] := by decide
example : check claimRejectionRules { turnedDown with enclosesStatute := false } = .defective ["280a3.states"] := by decide
/-- A receiver encloses two more sections, and the court may set other times. -/
def byReceiver (enclosed : Option Bool) : ClaimRejection := { turnedDown with receiver := some true, enclosesReceiverSections := enclosed }
example : check claimRejectionRules (byReceiver (some true)) = .deferToCounsel ["280f.rejection"] := by decide
example : check claimRejectionRules { turnedDown with receiver := none } = .deferToCounsel ["280f.rejection", "280a3.receiver"] := by decide
example : check claimRejectionRules (byReceiver (some false)) = .deferToCounsel ["280f.rejection", "280a3.receiver"] := by decide
example : check claimRejectionRules { byReceiver (some true) with says120Days := false } = .deferToCounsel ["280a3.states", "280f.rejection"] := by decide
example : check claimRejectionRules (byReceiver none) = .deferToCounsel ["280f.rejection", "280a3.receiver"] := by decide
example : check claimRejectionRules { byReceiver (some true) with claimReceived := .ymd 2025 12 1 } =
    .deferToCounsel ["280a3.ninety-days", "280f.rejection"] := by decide
example : check claimRejectionRules { byReceiver (some true) with dissolved := .ymd 2023 7 29 } =
    .deferToCounsel ["280a3.before-the-end", "280f.rejection"] := by decide
example : check claimRejectionRules { turnedDown with enclosesReceiverSections := some false } = .valid := by decide

def supplier : CreditorClaim where
  barredBefore := some false
  claimClear := some true
  actualNotice := true
  noticeProper := some true
  deadline := .ymd 2026 5 1
  received := .on (.ymd 2026 5 1)
  rejected := .on (.ymd 2026 6 1)
  rejectionProper := some true
  suedOn := .on (.ymd 2026 9 29)
  today := .ymd 2027 1 1
example : check creditorClaimRules supplier = .valid := by decide
/-- The notice does not bring back a claim that was too old already. -/
example : check creditorClaimRules { supplier with barredBefore := some true } = .defective ["280d.no-revival"] := by decide
example : check creditorClaimRules { supplier with barredBefore := none } = .deferToCounsel ["280d.no-revival"] := by decide
/-- Sent in by phone, or without saying what for: what follows is not said. -/
example : check creditorClaimRules { supplier with claimClear := some false } = .deferToCounsel ["280a1.claim-form"] := by decide
example : check creditorClaimRules { supplier with claimClear := none } = .deferToCounsel ["280a1.claim-form"] := by decide
example : check creditorClaimRules { supplier with claimClear := none, received := .never, rejected := .never, inLawsuit := true } = .valid := by decide
/-- With a receiver the claim goes to the court, and a late one is not surely lost. -/
example : check creditorClaimRules { supplier with receiver := some true } = .deferToCounsel ["280f.claim"] := by decide
example : check creditorClaimRules { supplier with receiver := none } = .deferToCounsel ["280f.claim"] := by decide
example : check creditorClaimRules { supplier with receiver := some true, received := .on (.ymd 2026 5 2) } =
    .deferToCounsel ["280a2.presented", "280f.claim"] := by decide
example : check creditorClaimRules { supplier with receiver := some true, suedOn := .never } =
    .deferToCounsel ["280a4.sued", "280f.claim"] := by decide
/-- Already suing when the notice came: nothing need be sent in. -/
example : check creditorClaimRules { supplier with received := .never, rejected := .never, inLawsuit := true } = .valid := by decide
example : check creditorClaimRules { supplier with received := .never, rejected := .never, today := .ymd 2027 1 1 } =
    .defective ["280a2.presented"] := by decide
example : check creditorClaimRules { supplier with received := .on (.ymd 2026 5 2) } = .defective ["280a2.presented"] := by decide
/-- The company skipped a newspaper, or nobody looked: open for a late claim, and for a rejection that got no answer. -/
example : check creditorClaimRules { supplier with received := .on (.ymd 2026 5 2), noticeProper := some false } =
    .deferToCounsel ["280a2.presented"] := by decide
example : check creditorClaimRules { supplier with received := .on (.ymd 2026 5 2), noticeProper := none } =
    .deferToCounsel ["280a2.presented"] := by decide
example : check creditorClaimRules { supplier with suedOn := .never, noticeProper := some false } = .deferToCounsel ["280a4.sued"] := by decide
example : check creditorClaimRules { supplier with suedOn := .never, noticeProper := none } = .deferToCounsel ["280a4.sued"] := by decide
example : check creditorClaimRules { supplier with noticeProper := none } = .valid := by decide
example : check creditorClaimRules { supplier with received := .on (.ymd 2026 5 2), actualNotice := false } = .valid := by decide
example : check creditorClaimRules { supplier with received := .never, rejected := .never, today := .ymd 2026 4 1 } =
    .deferToCounsel ["280a2.presented"] := by decide
example : check creditorClaimRules { supplier with suedOn := .on (.ymd 2026 9 30) } = .defective ["280a4.sued"] := by decide
example : check creditorClaimRules { supplier with suedOn := .never } = .defective ["280a4.sued"] := by decide
example : check creditorClaimRules { supplier with suedOn := .never, rejected := .never } = .valid := by decide
example : check creditorClaimRules { supplier with suedOn := .never, today := .ymd 2026 9 29 } = .deferToCounsel ["280a4.sued"] := by decide
/-- Turned down on the 90th day after it came in, on the 91st, and before it came in. -/
example : check creditorClaimRules { supplier with suedOn := .never, received := .on (.ymd 2026 3 3) } = .defective ["280a4.sued"] := by
  decide
example : check creditorClaimRules { supplier with suedOn := .never, received := .on (.ymd 2026 3 2) } = .deferToCounsel ["280a4.sued"] := by
  decide
example : check creditorClaimRules { supplier with suedOn := .never, received := .on (.ymd 2026 6 2), actualNotice := false } =
    .deferToCounsel ["280a4.sued"] := by decide
/-- A letter without the warning does not start the 120 days for certain. A creditor who sued in time need not ask. -/
example : check creditorClaimRules { supplier with suedOn := .never, rejectionProper := none } = .deferToCounsel ["280a4.sued"] := by decide
example : check creditorClaimRules { supplier with suedOn := .never, rejectionProper := some false } = .deferToCounsel ["280a4.sued"] := by
  decide
example : check creditorClaimRules { supplier with rejectionProper := none } = .valid := by decide

/-- Paid out on the last day of a plan adopted the same day. -/
def payout : LiquidatingDistribution where
  dissolved := .ymd 2023 3 2
  path := .plan (.ymd 2026 3 2)
  knownClaims := 80000
  paidOrSetAside := 80000
  enoughForUnknown := some true
  paidOn := .ymd 2026 3 2
  toStockholders := 50000
example : check liquidatingDistributionRules payout = .valid := by decide
/-- The directors kept some of the rest. -/
example : check liquidatingDistributionRules { payout with restToOthers := some true } = .defective ["281a.remainder"] := by decide
example : check liquidatingDistributionRules { payout with restToOthers := none } = .deferToCounsel ["281a.remainder"] := by decide
/-- A nonprofit without stock: may its members have something? What is left may also have to go elsewhere. -/
def fromNonprofit (membersMayReceive : Option Bool) : LiquidatingDistribution := { payout with company := .nonprofitNonstock membersMayReceive }
example : check liquidatingDistributionRules (fromNonprofit (some true)) = .valid := by decide
example : check liquidatingDistributionRules (fromNonprofit (some false)) = .defective ["281f.nonprofit"] := by decide
example : check liquidatingDistributionRules (fromNonprofit none) = .deferToCounsel ["281f.nonprofit"] := by decide
example : check liquidatingDistributionRules { fromNonprofit (some false) with toStockholders := 0, restToOthers := some true } =
    .valid := by decide
example : check liquidatingDistributionRules { fromNonprofit (some true) with restToOthers := some true } =
    .deferToCounsel ["281a.remainder"] := by decide
example : check liquidatingDistributionRules { payout with paidOrSetAside := 79999 } = .defective ["281.creditors-first"] := by decide
example : check liquidatingDistributionRules { payout with paidOrSetAside := 79999, toStockholders := 0 } =
    .deferToCounsel ["281.creditors-first"] := by decide
example : check liquidatingDistributionRules { payout with paidOrSetAside := 79999, toStockholders := 1 } =
    .defective ["281.creditors-first"] := by decide
example : check liquidatingDistributionRules { payout with enoughForUnknown := none } = .deferToCounsel ["281.unknown-claims"] := by decide
example : check liquidatingDistributionRules { payout with enoughForUnknown := some false } = .defective ["281.unknown-claims"] := by decide
/-- The assets fall short and stockholders get nothing. -/
example : check liquidatingDistributionRules { payout with paidOrSetAside := 60000, enoughForUnknown := some false, toStockholders := 0 } =
    .deferToCounsel ["281.creditors-first", "281.unknown-claims"] := by decide
example : check liquidatingDistributionRules { payout with enoughForUnknown := some false, toStockholders := 0 } =
    .deferToCounsel ["281.unknown-claims"] := by decide
example : check liquidatingDistributionRules { payout with enoughForUnknown := none, toStockholders := 0 } =
    .deferToCounsel ["281.unknown-claims"] := by decide
example : check liquidatingDistributionRules { payout with toStockholders := 0 } = .valid := by decide
example : check liquidatingDistributionRules { payout with enoughForUnknown := some false, toStockholders := 1 } =
    .defective ["281.unknown-claims"] := by decide
/-- Paid a day after the three years, and the day before the dissolution. -/
example : check liquidatingDistributionRules { payout with paidOn := .ymd 2026 3 3 } = .deferToCounsel ["278.paid-in-time"] := by decide
example : check liquidatingDistributionRules { payout with paidOn := .ymd 2026 3 3, courtExtendedTo := some (.ymd 2026 3 3) } =
    .valid := by decide
example : check liquidatingDistributionRules { payout with path := .plan (.ymd 2023 3 1), paidOn := .ymd 2023 3 1 } =
    .deferToCounsel ["278.paid-in-time"] := by decide
example : check liquidatingDistributionRules { payout with path := .plan (.ymd 2023 3 1), paidOn := .ymd 2023 3 2 } = .valid := by decide
/-- Before the dissolution §§280 and 281 do not bind the company, whatever it did. The next day they do, and on the day
itself it depends on the hour. -/
def tooEarly : LiquidatingDistribution :=
  { payout with paidOrSetAside := 60000, enoughForUnknown := some false, paidOn := .ymd 2023 3 1 }
example : check liquidatingDistributionRules tooEarly = .deferToCounsel ["278.paid-in-time"] := by decide
example : check liquidatingDistributionRules { tooEarly with path := .noticeAndCourt (some (.ymd 2023 2 1)) false } =
    .deferToCounsel ["278.paid-in-time"] := by decide
example : check liquidatingDistributionRules { tooEarly with paidOn := .ymd 2023 3 2 } =
    .deferToCounsel ["281.creditors-first", "281.unknown-claims", "281b.plan"] := by decide
example : check liquidatingDistributionRules { tooEarly with paidOn := .ymd 2023 3 3 } =
    .defective ["281.creditors-first", "281.unknown-claims", "281b.plan"] := by decide
/-- Creditors may be paid before there is a plan and before the court is asked. The plan still has its last day. -/
example : check liquidatingDistributionRules { payout with paidOn := .ymd 2026 3 1, toStockholders := 0 } = .valid := by decide
example : check liquidatingDistributionRules { payout with dissolved := .ymd 2023 3 1, paidOn := .ymd 2026 3 1, toStockholders := 0 } =
    .defective ["281b.plan"] := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt none false, toStockholders := 0 } =
    .deferToCounsel ["280c.court"] := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt none false, toStockholders := 1 } =
    .defective ["280c.court"] := by decide
example : check liquidatingDistributionRules { payout with paidOn := .ymd 2026 3 1 } = .defective ["281b.plan"] := by decide
example : check liquidatingDistributionRules { payout with dissolved := .ymd 2023 3 1 } = .defective ["281b.plan"] := by decide
/-- Nobody knows whether the court gave more time. That does not excuse paying stockholders before the plan. -/
example : check liquidatingDistributionRules { payout with dissolved := .ymd 2023 3 1, extensionUnknown := true } =
    .deferToCounsel ["281b.plan", "278.paid-in-time"] := by decide
example : check liquidatingDistributionRules { payout with paidOn := .ymd 2026 3 1, extensionUnknown := true } =
    .defective ["281b.plan"] := by decide
example : check liquidatingDistributionRules { payout with
    dissolved := .ymd 2023 3 1, paidOn := .ymd 2026 3 1, toStockholders := 0, extensionUnknown := true } =
    .deferToCounsel ["281b.plan"] := by decide
example : check liquidatingDistributionRules { payout with dissolved := .ymd 2023 3 1, courtExtendedTo := some (.ymd 2026 3 2) } =
    .valid := by decide
/-- Paid on the 151st day, the 150th and the 149th. Creditors need not wait. -/
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt (some (.ymd 2025 10 2)) true } = .valid := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt (some (.ymd 2025 10 3)) true } =
    .deferToCounsel ["281a.wait"] := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt (some (.ymd 2026 2 1)) true, toStockholders := 0 } =
    .valid := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt (some (.ymd 2026 2 1)) true, toStockholders := 1 } =
    .defective ["281a.wait"] := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt (some (.ymd 2025 10 4)) true } =
    .defective ["281a.wait"] := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt none true } = .valid := by decide
example : check liquidatingDistributionRules { payout with path := .noticeAndCourt none false } = .defective ["280c.court"] := by decide

/-- A holder of a tenth received $5,000. A creditor with a claim of $20,000 may ask for $2,000. -/
def clawback : StockholderClawback where
  afterCourt := some true
  claim := 20000
  shares := 10
  allShares := 100
  received := 5000
  repaid := 3000
  asked := 2000
  dissolved := .ymd 2023 3 2
  suitBegun := .ymd 2026 3 2
example : check stockholderClawbackRules clawback = .valid := by decide
example : check stockholderClawbackRules { clawback with asked := 2001, repaid := 2999 } = .defective ["282a.share"] := by decide
example : check stockholderClawbackRules { clawback with asked := 2001, repaid := 2999, afterCourt := none } = .valid := by decide
/-- Capped by what was received, however large the claim. -/
example : check stockholderClawbackRules { clawback with claim := 90000, asked := 5000, repaid := 0 } = .valid := by decide
example : check stockholderClawbackRules { clawback with claim := 90000, asked := 5001, repaid := 0 } =
    .defective ["282a.share", "282c.total"] := by decide
example : check stockholderClawbackRules { clawback with repaid := 3001 } = .defective ["282c.total"] := by decide
example : check stockholderClawbackRules { clawback with suitBegun := .ymd 2026 3 3 } = .defective ["282b.in-time"] := by decide
/-- The time limit is a reward for going through notice and court. -/
example : check stockholderClawbackRules { clawback with suitBegun := .ymd 2026 3 3, afterCourt := some false } = .valid := by decide
example : check stockholderClawbackRules { clawback with suitBegun := .ymd 2026 3 3, courtExtendedTo := some (.ymd 2026 3 3) } =
    .valid := by decide

/-! ## §300: wages -/

def wages : WageLien :=
  { coveredCompany := some true, insolvent := some true, officer := false, regularEmployee := true, wagesDue := 15000, monthlyWage := 5000, claimed := 10000 }
example : check wageLienRules wages = .valid := by decide
/-- A company from elsewhere that does no business in Delaware. -/
example : check wageLienRules { wages with coveredCompany := some false } = .defective ["300.company"] := by decide
example : check wageLienRules { wages with coveredCompany := none } = .deferToCounsel ["300.company"] := by decide
example : check wageLienRules { wages with claimed := 10001 } = .defective ["300.two-months"] := by decide
example : check wageLienRules { wages with wagesDue := 9999 } = .defective ["300.two-months"] := by decide
example : check wageLienRules { wages with officer := true } = .defective ["300.employee"] := by decide
example : check wageLienRules { wages with regularEmployee := false } = .defective ["300.employee"] := by decide
example : check wageLienRules { wages with insolvent := none } = .deferToCounsel ["300.insolvent"] := by decide
example : check wageLienRules { wages with insolvent := some false } = .defective ["300.insolvent"] := by decide

/-! ## §§311, 312: coming back -/

def changedOurMind : DissolutionRevocation where
  ended := .ordinaryDissolution
  dissolved := .ymd 2023 4 1
  board := goodBoard
  resolved := .ymd 2026 3 2
  route := closing.route
  electorate := ⟨100, 51, 49, 0⟩
  everyHolderNotified := some true
  filed := .ymd 2026 4 1
  nameTaken := some false
  newName := false
example : check revocationRules changedOurMind = .valid := by decide
/-- Holders of shares without a vote heard nothing. -/
example : check revocationRules { changedOurMind with everyHolderNotified := some false } = .defective ["311a3.everyone"] := by decide
example : check revocationRules { changedOurMind with everyHolderNotified := none } = .deferToCounsel ["311a3.everyone"] := by decide
example : check revocationRules { changedOurMind with route := .consent signedInMarch, everyHolderNotified := none } = .valid := by decide
example : check revocationRules { changedOurMind with ended := .expired } = .valid := by decide
example : check revocationRules { changedOurMind with ended := .otherwise } = .defective ["311a.kind"] := by decide
example : check revocationRules { changedOurMind with dissolved := .ymd 2023 3 31 } = .defective ["311a.three-years"] := by decide
example : check revocationRules { changedOurMind with dissolved := .ymd 2023 3 31, courtExtendedTo := some (.ymd 2026 4 1) } =
    .valid := by decide
example : check revocationRules { changedOurMind with dissolved := .ymd 2026 4 2 } = .defective ["311a.three-years"] := by decide
example : check revocationRules { changedOurMind with resolved := .ymd 2026 3 3 } = .defective ["311a2.order"] := by decide
/-- Decided at the annual meeting, without a word in the notice. -/
example : check revocationRules { changedOurMind with route := .meeting { aprilMeeting with special := false, purposeStated := false } } =
    .deferToCounsel ["311a2.special-meeting"] := by decide
example : check revocationRules { changedOurMind with route := .meeting { aprilMeeting with purposeStated := false } } =
    .defective ["222a.purpose"] := by decide
example : check revocationRules { changedOurMind with route := .meeting { aprilMeeting with noticeGiven := .ymd 2026 3 23 } } =
    .defective ["222b.notice"] := by decide
/-- The voters are the holders on the day of the dissolution, three years back. No other record date will do. -/
example : check revocationRules { changedOurMind with
    route := .meeting { aprilMeeting with recordFixed := some (.ymd 2026 3 2, .ymd 2023 4 1) } } = .valid := by decide
example : check revocationRules { changedOurMind with
    route := .meeting { aprilMeeting with recordFixed := some (.ymd 2026 3 2, .ymd 2026 3 11) } } =
    .deferToCounsel ["311a1.record-date"] := by decide
example : check revocationRules { changedOurMind with
    route := .consent { signedInMarch with recordFixed := some (.ymd 2026 3 2, .ymd 2023 4 1) } } = .valid := by decide
example : check revocationRules { changedOurMind with
    route := .consent { signedInMarch with recordFixed := some (.ymd 2026 3 2, .ymd 2026 3 2) } } =
    .deferToCounsel ["311a1.record-date"] := by decide
example : check revocationRules { changedOurMind with route := .consent { signedInMarch with charterForbids := true } } =
    .defective ["228a.permitted"] := by decide
example : check revocationRules { changedOurMind with filed := .ymd 2026 3 31 } = .defective ["311a2.order"] := by decide
example : check revocationRules { changedOurMind with route := .consent signedInMarch, resolved := .ymd 2026 3 3 } =
    .defective ["311a2.order"] := by decide
example : check revocationRules { changedOurMind with electorate := ⟨100, 50, 10, 0⟩ } = .defective ["311a4.majority"] := by decide
example : check revocationRules { changedOurMind with electorate := ⟨100, 51, 50, 0⟩ } = .defective ["311a4.majority"] := by decide
example : check revocationRules { changedOurMind with nameTaken := some true } = .defective ["311d.name"] := by decide
example : check revocationRules { changedOurMind with nameTaken := some true, newName := true } = .valid := by decide
example : check revocationRules { changedOurMind with nameTaken := none } = .deferToCounsel ["311d.name"] := by decide
example : check revocationRules { changedOurMind with nameTaken := none, newName := true } = .valid := by decide
example : check returnTaxDuties { taxOwed := 0, reportsMissing := 0 } = .valid := by decide
example : check returnTaxDuties { taxOwed := 1, reportsMissing := 0 } = .defective ["311g.taxes"] := by decide
example : check returnTaxDuties { taxOwed := 0, reportsMissing := 1 } = .defective ["311g.taxes"] := by decide
/-- A company without stock: subsections (f) and (g) do not fit together. -/
example : check returnTaxDuties { taxOwed := 1, reportsMissing := 0, withoutStock := some true } = .deferToCounsel ["311g.taxes"] := by decide
example : check returnTaxDuties { taxOwed := 1, reportsMissing := 0, withoutStock := none } = .deferToCounsel ["311g.taxes"] := by decide
example : check returnTaxDuties { taxOwed := 0, reportsMissing := 0, withoutStock := some true } = .valid := by decide
example : check revocationRules { changedOurMind with board := { goodBoard with form := .meeting 4 2 } } = .defective ["141b.vote"] := by decide

/-- Void for unpaid tax for exactly five years: the arrears are due. -/
def forgotTheTax : CharterRevival where
  lost := .unpaidTax
  lostOn := .ymd 2021 3 1
  filed := .ymd 2026 3 1
  directors := 3
  inFavor := 2
  nameTaken := some false
  newName := false
  dueWhenLost := 900
  annualTaxNow := 400
  paid := 900
example : check charterRevivalRules forgotTheTax = .valid := by decide
example : check charterRevivalRules { forgotTheTax with paid := 899 } = .defective ["312g.price"] := by decide
/-- One day more, and three years of today's tax take the place of the arrears. -/
example : check charterRevivalRules { forgotTheTax with filed := .ymd 2026 3 2 } = .defective ["312g.price"] := by decide
example : check charterRevivalRules { forgotTheTax with filed := .ymd 2026 3 2, paid := 1200 } = .valid := by decide
example : check charterRevivalRules { forgotTheTax with filed := .ymd 2026 3 2, paid := 1199 } = .defective ["312g.price"] := by decide
/-- Even after half a century. -/
example : check charterRevivalRules { forgotTheTax with lostOn := .ymd 1976 3 1, paid := 1200 } = .valid := by decide
example : check charterRevivalRules { forgotTheTax with lost := .noRegisteredAgent } = .valid := by decide
example : check charterRevivalRules { forgotTheTax with filed := ⟨forgotTheTax.lostOn.n - 1⟩ } = .defective ["312b.lost-first"] := by decide
example : check charterRevivalRules { forgotTheTax with lost := .revokedByCourt } = .defective ["312b.not-by-court"] := by decide
example : check charterRevivalRules { forgotTheTax with directors := 4 } = .defective ["312h.directors"] := by decide
example : check charterRevivalRules { forgotTheTax with directors := 1 } = .defective ["312h.directors"] := by decide
/-- One director left is enough; none is not, so the stockholders elect a board first. -/
example : check charterRevivalRules { forgotTheTax with directors := 1, inFavor := 1 } = .valid := by decide
example : check charterRevivalRules { forgotTheTax with directors := 0, inFavor := 0 } = .defective ["312h.directors"] := by decide
example : check charterRevivalRules { forgotTheTax with nameTaken := some true } = .defective ["312f.name"] := by decide
example : check charterRevivalRules { forgotTheTax with nameTaken := some true, newName := true } = .valid := by decide
example : check charterRevivalRules { forgotTheTax with nameTaken := none } = .deferToCounsel ["312f.name"] := by decide
example : check charterRevivalRules { forgotTheTax with nameTaken := none, newName := true } = .valid := by decide

/-! ## §§325, 327: who may sue -/

def suedPersonally : PersonalDebtSuit :=
  { liableUnderChapter := some true, judgmentAgainstCompany := true, collectionFailed := true, complaintStatesBoth := some true }
example : check personalDebtSuitRules suedPersonally = .valid := by decide
example : check personalDebtSuitRules { suedPersonally with judgmentAgainstCompany := false } = .defective ["325b.company-first"] := by decide
example : check personalDebtSuitRules { suedPersonally with collectionFailed := false } = .defective ["325b.company-first"] := by decide
example : check personalDebtSuitRules { suedPersonally with liableUnderChapter := none } = .deferToCounsel ["325a.ground"] := by decide
example : check personalDebtSuitRules { suedPersonally with liableUnderChapter := some false } = .defective ["325a.ground"] := by decide
/-- The complaint can still be put right. -/
example : check personalDebtSuitRules { suedPersonally with complaintStatesBoth := some false } = .deferToCounsel ["325a.complaint"] := by decide
example : check personalDebtSuitRules { suedPersonally with complaintStatesBoth := none } = .deferToCounsel ["325a.complaint"] := by decide

def plaintiff : DerivativePlaintiff :=
  { stillHolder := some true, boughtOn := .ymd 2026 3 1, wrongOn := .ymd 2026 3 2, byOperationOfLaw := false, complaintSaysSo := some true }
example : check derivativePlaintiffRules plaintiff = .valid := by decide
/-- Someone who has sold the shares is no longer a stockholder. -/
example : check derivativePlaintiffRules { plaintiff with stillHolder := some false } = .defective ["327.holder-now"] := by decide
example : check derivativePlaintiffRules { plaintiff with stillHolder := none } = .deferToCounsel ["327.holder-now"] := by decide
example : check derivativePlaintiffRules { plaintiff with boughtOn := .ymd 2026 3 2 } = .deferToCounsel ["327.owner-then"] := by decide
example : check derivativePlaintiffRules { plaintiff with boughtOn := .ymd 2026 3 3 } = .defective ["327.owner-then"] := by decide
example : check derivativePlaintiffRules { plaintiff with boughtOn := .ymd 2026 3 3, byOperationOfLaw := true } = .valid := by decide
example : check derivativePlaintiffRules { plaintiff with complaintSaysSo := some false } = .deferToCounsel ["327.averred"] := by decide
example : check derivativePlaintiffRules { plaintiff with complaintSaysSo := none } = .deferToCounsel ["327.averred"] := by decide

/-! ## §§341-355: close corporations -/

def closeCharter : CloseCharter where
  headingSaysClose := true
  maxHolders := some 30
  sharesCertificated := true
  transfersRestricted := true
  barsPublicOffering := true
example : check closeCharterRules closeCharter = .valid := by decide
example : check closeCharterRules { closeCharter with maxHolders := some 31 } = .defective ["342a1.thirty"] := by decide
example : check closeCharterRules { closeCharter with maxHolders := none } = .defective ["342a1.thirty"] := by decide
example : check closeCharterRules { closeCharter with headingSaysClose := false } = .defective ["343.heading"] := by decide
example : check closeCharterRules { closeCharter with sharesCertificated := false } = .defective ["342a1.certificates"] := by decide
example : check closeCharterRules { closeCharter with transfersRestricted := false } = .defective ["342a2.transfers"] := by decide
example : check closeCharterRules { closeCharter with barsPublicOffering := false } = .defective ["342a3.no-offering"] := by decide

def becomeClose : CloseElection where
  amendment := goodAmendment
  charter := closeCharter
  classShares := [⟨90, 60, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  everyClassListed := some true
  electsInWords := some true
example : check closeElectionRules becomeClose = .valid := by decide
/-- The heading says "close corporation", but no sentence elects it. -/
example : check closeElectionRules { becomeClose with electsInWords := some false } = .defective ["344.statement"] := by decide
example : check closeElectionRules { becomeClose with electsInWords := none } = .deferToCounsel ["344.statement"] := by decide
example : check closeElectionRules { becomeClose with classShares := [⟨90, 59, 0, 0⟩] } = .defective ["344.two-thirds"] := by decide
example : check closeElectionRules { becomeClose with classShares := [⟨90, 60, 0, 0⟩, ⟨30, 19, 0, 0⟩] } =
    .defective ["344.two-thirds"] := by decide
example : check closeElectionRules { becomeClose with classShares := [⟨90, 60, 31, 0⟩] } = .defective ["344.two-thirds"] := by decide
example : check closeElectionRules { becomeClose with everyClassListed := none } = .deferToCounsel ["344.classes"] := by decide
example : check closeElectionRules { becomeClose with charter := { closeCharter with maxHolders := some 31 } } =
    .defective ["342a1.thirty"] := by decide
example : check closeElectionRules { becomeClose with amendment := { goodAmendment with electorate := ⟨1000, 500, 100, 50⟩ } } =
    .defective ["242b1.majority"] := by decide

def stopClose : CloseExit where
  amendment := goodAmendment
  classShares := [⟨90, 60, 0, 0⟩]
  everyClassListed := some true
  charterVote := none
example : check closeExitRules stopClose = .valid := by decide
example : check closeExitRules { stopClose with classShares := [⟨90, 59, 0, 0⟩] } = .defective ["346a.two-thirds"] := by decide
example : check closeExitRules { stopClose with everyClassListed := none } = .deferToCounsel ["346a.classes"] := by decide
example : check closeExitRules { stopClose with charterVote := some (.atLeast 1 1) } = .defective ["346b.charter-vote"] := by decide
example : check closeExitRules { stopClose with charterVote := some (.atLeast 1 1), classShares := [⟨90, 90, 0, 0⟩] } = .valid := by decide
/-- The charter asks for all shares of one class only: that goes with the amendment, and the other class needs two thirds. -/
def oneClassAll (yes : Nat) : CloseExit := { stopClose with
  classShares := [⟨90, yes, 0, 0⟩, ⟨90, 60, 0, 0⟩]
  amendment := { goodAmendment with charterClassVotes := [⟨.atLeast 1 1, ⟨90, yes, 0, 0⟩⟩] } }
example : check closeExitRules (oneClassAll 90) = .valid := by decide
example : check closeExitRules (oneClassAll 89) = .defective ["102b4.charter-vote"] := by decide
/-- The charter asks for all of a nonvoting class, counted in shares: 400 of 500 are not enough. -/
example : check closeExitRules { stopClose with
    classShares := [⟨90, 90, 0, 0⟩, ⟨500, 400, 100, 0⟩]
    amendment := { goodAmendment with charterClassVotes := [⟨.atLeast 1 1, ⟨500, 400, 100, 0⟩⟩] } } =
    .defective ["102b4.charter-vote"] := by decide
/-- Nonvoting stock counts too: 5,000 shares, of which 1,000 approved. -/
example : check closeExitRules { stopClose with classShares := [⟨90, 60, 0, 0⟩, ⟨5000, 1000, 4000, 0⟩] } =
    .defective ["346a.two-thirds"] := by decide
example : check closeExitRules { stopClose with amendment := { goodAmendment with declaresAdvisable := false } } =
    .defective ["242b1.resolution"] := by decide

/-- A 31st holder on 1 January, found out on 2 March. -/
def tooManyHolders : CloseBreach where
  happened := .ymd 2026 1 1
  discovered := .ymd 2026 3 2
  certificateFiled := .on (.ymd 2026 4 1)
  copyToEachStockholder := true
  repaired := some true
  today := .ymd 2026 5 1
example : check closeBreachRules tooManyHolders = .valid := by decide
example : check closeBreachRules { tooManyHolders with certificateFiled := .on (.ymd 2026 4 2) } = .defective ["348a1.thirty-days"] := by
  decide
example : check closeBreachRules { tooManyHolders with certificateFiled := .never, today := .ymd 2026 4 1 } =
    .deferToCounsel ["348a1.thirty-days"] := by decide
/-- Known before it happened: the 30 days run from the event. -/
example : check closeBreachRules { tooManyHolders with discovered := .ymd 2026 1 1, happened := .ymd 2026 3 2 } = .valid := by decide
example : check closeBreachRules { tooManyHolders with copyToEachStockholder := false } = .defective ["348a1.copies"] := by decide
/-- Two days after the discovery nothing has been done yet, and nothing is late. -/
example : check closeBreachRules { tooManyHolders with
    certificateFiled := .never, copyToEachStockholder := false, repaired := some false, today := .ymd 2026 3 4 } =
    .deferToCounsel ["348a1.thirty-days", "348a1.copies", "348a2.repair"] := by decide
/-- The copies are due on the same last day as the certificate, April 1. -/
example : check closeBreachRules { tooManyHolders with copyToEachStockholder := false, today := .ymd 2026 4 1 } =
    .deferToCounsel ["348a1.copies"] := by decide
example : check closeBreachRules { tooManyHolders with copyToEachStockholder := false, today := .ymd 2026 4 2 } =
    .defective ["348a1.copies"] := by decide
example : check closeBreachRules { tooManyHolders with repaired := none } = .deferToCounsel ["348a2.repair"] := by decide
example : check closeBreachRules { tooManyHolders with repaired := some false } = .defective ["348a2.repair"] := by decide
/-- Without a certificate, only the certificate is late: the repair goes with it. -/
example : check closeBreachRules { tooManyHolders with certificateFiled := .never, repaired := some false } = .defective ["348a1.thirty-days"] := by decide
/-- On April 1, the last day, it can still file again. -/
example : check closeBreachRules { tooManyHolders with repaired := some false, today := .ymd 2026 4 1 } = .deferToCounsel ["348a2.repair"] := by decide
example : check closeBreachRules { tooManyHolders with repaired := some false, today := .ymd 2026 4 2 } = .defective ["348a2.repair"] := by decide

def refusal : CloseTransferRefusal where
  ground := .tooMany 31 30
  shownOnCertificate := true
  buyerKnew := none
  allStockholdersAgreed := false
  noLongerClose := false
example : check closeTransferRefusalRules refusal = .valid := by decide
example : check closeTransferRefusalRules { refusal with ground := .tooMany 30 30 } = .defective ["347d.ground"] := by decide
example : check closeTransferRefusalRules { refusal with ground := .none } = .defective ["347d.ground"] := by decide
example : check closeTransferRefusalRules { refusal with ground := .notEligible } = .valid := by decide
/-- A restriction counts only if §202 permits it. -/
example : check closeTransferRefusalRules { refusal with ground := .breaksRestriction, restrictionPermitted := some true } = .valid := by
  decide
example : check closeTransferRefusalRules { refusal with ground := .breaksRestriction, restrictionPermitted := some false } =
    .defective ["347c.permitted"] := by decide
example : check closeTransferRefusalRules { refusal with ground := .breaksRestriction } = .deferToCounsel ["347c.permitted"] := by decide
example : check closeTransferRefusalRules { refusal with shownOnCertificate := false } = .deferToCounsel ["347d.warned"] := by decide
example : check closeTransferRefusalRules { refusal with shownOnCertificate := false, buyerKnew := some true } = .valid := by decide
example : check closeTransferRefusalRules { refusal with shownOnCertificate := false, buyerKnew := some false } =
    .defective ["347d.warned"] := by decide
example : check closeTransferRefusalRules { refusal with allStockholdersAgreed := true } = .defective ["347e.not-waived"] := by decide
example : check closeTransferRefusalRules { refusal with noLongerClose := true } = .defective ["347e.not-waived"] := by decide

def pact : CloseAgreement := { closeCorporation := true, written := true, votes := 100, held := 51, betweenSigners := some true }
example : check closeAgreementRules pact = .valid := by decide
/-- Against somebody who never signed, the law gives no answer. -/
example : check closeAgreementRules { pact with betweenSigners := some false } = .deferToCounsel ["350.between-parties"] := by decide
example : check closeAgreementRules { pact with betweenSigners := none } = .deferToCounsel ["350.between-parties"] := by decide
example : check closeAgreementRules { pact with held := 50 } = .deferToCounsel ["350.safe-harbor"] := by decide
example : check closeAgreementRules { pact with written := false } = .deferToCounsel ["350.safe-harbor"] := by decide
example : check closeAgreementRules { pact with closeCorporation := false } = .deferToCounsel ["350.safe-harbor"] := by decide

def noBoard : StockholderManagement := { adopting := true, shares := ⟨100, 100, 0, 0⟩, shownOnCertificates := true }
example : check stockholderManagementRules noBoard = .valid := by decide
example : check stockholderManagementRules { noBoard with shares := ⟨100, 99, 0, 0⟩ } = .defective ["351.adopt"] := by decide
example : check stockholderManagementRules { noBoard with shares := ⟨0, 0, 0, 0⟩ } = .defective ["351.adopt"] := by decide
/-- Without the legend the clause holds, but a duty was missed. -/
example : check stockholderManagementRules { noBoard with shownOnCertificates := false } = .valid := by decide
/-- The duty depends on whether the charter has the clause, and not on what is being voted on. -/
def noLegend (inCharter : Option Bool) : StockholderManagement :=
  { noBoard with adopting := false, shownOnCertificates := false, clauseInCharter := inCharter }
example : check stockholderManagementDuties noBoard = .valid := by decide
example : check stockholderManagementDuties (noLegend (some true)) = .defective ["351.shown"] := by decide
example : check stockholderManagementDuties (noLegend (some false)) = .valid := by decide
example : check stockholderManagementDuties (noLegend none) = .deferToCounsel ["351.shown"] := by decide
example : check stockholderManagementRules { noBoard with shares := ⟨100, 100, 50, 0⟩ } = .defective ["351.adopt"] := by decide
/-- Going back to a board takes a majority, and no legend. -/
example : check stockholderManagementRules { noBoard with adopting := false, shares := ⟨100, 51, 49, 0⟩, shownOnCertificates := false } =
    .valid := by decide
example : check stockholderManagementRules { noBoard with adopting := false, shares := ⟨100, 50, 50, 0⟩ } = .defective ["351.drop"] := by decide
example : check stockholderManagementRules { noBoard with adopting := false, shares := ⟨100, 51, 50, 0⟩ } = .defective ["351.drop"] := by decide

/-- One of two directors asks. -/
def oneMoreDirector : ProvisionalDirectorPetition where
  deadlocked := some true
  directorsInOffice := 2
  directorsAsking := 1
  shares := 99
  stockholderAsks := some false
  charterAsksLess := some false
  sharesAsking := 0
  candidateIndependent := some true
def holdersAsk : ProvisionalDirectorPetition :=
  { oneMoreDirector with directorsAsking := 0, sharesAsking := 33, stockholderAsks := some true }
example : check provisionalDirectorRules oneMoreDirector = .valid := by decide
example : check provisionalDirectorRules { oneMoreDirector with directorsInOffice := 3 } = .defective ["353b.enough"] := by decide
example : check provisionalDirectorRules { oneMoreDirector with directorsAsking := 0, directorsInOffice := 0 } =
    .defective ["353b.enough"] := by decide
example : check provisionalDirectorRules holdersAsk = .valid := by decide
/-- Too few stockholders ask: the court may still act under §352(b). -/
example : check provisionalDirectorRules { holdersAsk with sharesAsking := 32 } = .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { holdersAsk with sharesAsking := 0, shares := 0 } = .deferToCounsel ["353b.enough"] := by decide
/-- Too few directors ask, and none of them is a stockholder. -/
def oneOfThree : ProvisionalDirectorPetition := { oneMoreDirector with directorsInOffice := 3 }
example : check provisionalDirectorRules { oneOfThree with stockholderAsks := none } = .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { oneOfThree with charterAsksLess := some true } = .deferToCounsel ["353b.enough"] := by decide
/-- Nobody has read the charter. -/
example : check provisionalDirectorRules { oneOfThree with charterAsksLess := none } = .deferToCounsel ["353b.enough"] := by decide
/-- Whoever holds shares and asks is a stockholder, whatever the form says. -/
example : check provisionalDirectorRules { oneOfThree with sharesAsking := 20 } = .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { oneOfThree with classes := [(69, 1), (30, 0)] } = .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { oneOfThree with classes := [(69, 0), (30, 0)] } = .defective ["353b.enough"] := by decide
/-- Two thirds of a class, if more than one class elects directors. -/
example : check provisionalDirectorRules { holdersAsk with sharesAsking := 20, classes := [(69, 0), (30, 20)] } = .valid := by decide
example : check provisionalDirectorRules { holdersAsk with sharesAsking := 19, classes := [(69, 0), (30, 19)] } =
    .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { holdersAsk with sharesAsking := 20, classes := [(30, 20)] } =
    .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { holdersAsk with sharesAsking := 0, classes := [(69, 0), (0, 0)] } =
    .deferToCounsel ["353b.enough"] := by decide
example : check provisionalDirectorRules { oneMoreDirector with deadlocked := none } = .deferToCounsel ["353a.deadlock"] := by decide
example : check provisionalDirectorRules { oneMoreDirector with deadlocked := some false } = .defective ["353a.deadlock"] := by decide
example : check provisionalDirectorRules { oneMoreDirector with candidateIndependent := none } = .valid := by decide
/-- The court may name somebody else. -/
example : check provisionalDirectorRules { oneMoreDirector with candidateIndependent := some false } =
    .deferToCounsel ["353c.independent"] := by decide

/-- Any holder of half the shares may end the company, 31 days after telling the other. -/
def wayOut : DissolutionOption where
  inFirstCharter := true
  adoption := ⟨0, 0, 0, 0⟩
  charterAdoptionVote := none
  shownOnFace := true
  sharesNeeded := 50
  sharesUsing := 50
  eventHappened := some true
  everyoneNotified := true
  noticeSent := .ymd 2026 3 2
  proceeds := .ymd 2026 4 2
def addedLater (p : Poll) (t : Option (Threshold .outstanding)) : DissolutionOption :=
  { wayOut with inFirstCharter := false, adoption := p, charterAdoptionVote := t }
example : check dissolutionOptionRules wayOut = .valid := by decide
example : check dissolutionOptionRules (addedLater ⟨0, 0, 0, 0⟩ none) = .defective ["355b.adopted"] := by decide
example : check dissolutionOptionRules (addedLater ⟨90, 90, 0, 0⟩ none) = .valid := by decide
example : check dissolutionOptionRules (addedLater ⟨90, 89, 0, 0⟩ none) = .defective ["355b.adopted"] := by decide
example : check dissolutionOptionRules (addedLater ⟨90, 60, 0, 0⟩ (some (.atLeast 2 3))) = .valid := by decide
example : check dissolutionOptionRules (addedLater ⟨90, 59, 0, 0⟩ (some (.atLeast 2 3))) = .defective ["355b.adopted"] := by decide
example : check dissolutionOptionRules (addedLater ⟨90, 60, 31, 0⟩ (some (.atLeast 2 3))) = .defective ["355b.adopted"] := by decide
/-- The charter cannot settle for less than two thirds. -/
example : check dissolutionOptionRules (addedLater ⟨90, 60, 0, 0⟩ (some (.atLeast 65 100))) = .defective ["355b.adopted"] := by decide
example : check dissolutionOptionRules { wayOut with shownOnFace := false } = .defective ["355c.shown"] := by decide
example : check dissolutionOptionRules { wayOut with sharesUsing := 49 } = .defective ["355a.enough"] := by decide
example : check dissolutionOptionRules { wayOut with sharesNeeded := 0, sharesUsing := 0 } = .defective ["355a.enough"] := by decide
example : check dissolutionOptionRules { wayOut with eventHappened := none } = .deferToCounsel ["355a.event"] := by decide
example : check dissolutionOptionRules { wayOut with eventHappened := some false } = .defective ["355a.event"] := by decide
example : check dissolutionOptionRules { wayOut with everyoneNotified := false } = .defective ["355a.notice"] := by decide
example : check dissolutionOptionRules { wayOut with proceeds := .ymd 2026 4 1 } = .deferToCounsel ["355a.thirty-days"] := by decide
example : check dissolutionOptionRules { wayOut with proceeds := .ymd 2026 3 31 } = .defective ["355a.thirty-days"] := by decide

/-! ## §§361-367: public benefit corporations -/

def benefitCharter : BenefitCharter := { benefitsNamed := 1, benefitsSpecific := some true, headingSaysBenefit := true }
example : check benefitCharterRules benefitCharter = .valid := by decide
example : check benefitCharterRules { benefitCharter with benefitsNamed := 0 } = .defective ["362a1.benefit"] := by decide
example : check benefitCharterRules { benefitCharter with benefitsSpecific := none } = .deferToCounsel ["362a1.specific"] := by decide
example : check benefitCharterRules { benefitCharter with benefitsSpecific := some false } = .defective ["362a1.specific"] := by decide
example : check benefitCharterRules { benefitCharter with headingSaysBenefit := false } = .defective ["362a2.heading"] := by decide

/-- An existing company becomes one with an ordinary majority: 501 of 1,000 votes. -/
def becomeBenefit : BenefitConversion :=
  { amendment := { goodAmendment with electorate := ⟨1000, 501, 400, 0⟩ }, charter := benefitCharter }
example : check benefitConversionRules becomeBenefit = .valid := by decide
example : check benefitConversionRules { becomeBenefit with amendment := { goodAmendment with electorate := ⟨1000, 500, 400, 0⟩ } } =
    .defective ["242b1.majority"] := by decide
example : check benefitConversionRules { becomeBenefit with charter := { benefitCharter with headingSaysBenefit := false } } =
    .defective ["362a2.heading"] := by decide

def disclosure : BenefitDisclosure where
  nameSaysIt := false
  buyersTold := true
  federallyRegistered := false
  certificatesSayIt := true
  meetingNoticesSayIt := true
example : check benefitDisclosureDuties disclosure = .valid := by decide
example : check benefitDisclosureDuties { disclosure with buyersTold := false } = .defective ["362c.buyers"] := by decide
example : check benefitDisclosureDuties { disclosure with buyersTold := false, nameSaysIt := true } = .valid := by decide
example : check benefitDisclosureDuties { disclosure with buyersTold := false, federallyRegistered := true } = .valid := by decide
/-- Having "PBC" in the name does not excuse the rest. -/
example : check benefitDisclosureDuties { disclosure with nameSaysIt := true, certificatesSayIt := false } =
    .defective ["364.certificates"] := by decide
example : check benefitDisclosureDuties { disclosure with nameSaysIt := true, meetingNoticesSayIt := false } =
    .defective ["366a.meeting-notice"] := by decide

def benefitStatement : BenefitReport where
  previous := .ymd 2024 3 1
  provided := .on (.ymd 2026 3 1)
  contains := [.objectives, .standards, .facts, .assessment]
  ownTermsKept := some true
  today := .ymd 2026 6 1
example : check benefitReportDuties benefitStatement = .valid := by decide
/-- The bylaws ask for a statement every year. -/
example : check benefitReportDuties { benefitStatement with ownTermsKept := some false } = .defective ["366c.own-terms"] := by decide
example : check benefitReportDuties { benefitStatement with ownTermsKept := none } = .deferToCounsel ["366c.own-terms"] := by decide
example : check benefitReportDuties { benefitStatement with provided := .on (.ymd 2026 3 2) } = .deferToCounsel ["366b.two-years"] := by decide
example : check benefitReportDuties { benefitStatement with provided := .on (.ymd 2027 3 1) } = .deferToCounsel ["366b.two-years"] := by decide
example : check benefitReportDuties { benefitStatement with provided := .on (.ymd 2027 3 2) } = .defective ["366b.two-years"] := by decide
example : check benefitReportDuties { benefitStatement with provided := .never, contains := [] } = .deferToCounsel ["366b.two-years"] := by decide
example : check benefitReportDuties { benefitStatement with provided := .never, today := .ymd 2027 3 2 } = .defective ["366b.two-years"] := by
  decide
example : ∀ i ∈ benefitStatement.contains, check benefitReportDuties { benefitStatement with
    contains := benefitStatement.contains.filter (· ≠ i) } = .defective ["366b.contents"] := by decide

def balanced : BenefitDecision := { informed := some true, disinterested := some true, defensible := some true, weighedAllThree := some true }
example : check benefitDecisionRules balanced = .valid := by decide
example : check benefitDecisionRules { balanced with informed := none } = .deferToCounsel ["365b.safe-harbor"] := by decide
example : check benefitDecisionRules { balanced with disinterested := some false } = .deferToCounsel ["365b.safe-harbor"] := by decide
example : check benefitDecisionRules { balanced with defensible := none } = .deferToCounsel ["365b.safe-harbor"] := by decide
/-- The duty itself: the board never thought of the workers. -/
example : check benefitDecisionDuties balanced = .valid := by decide
example : check benefitDecisionDuties { balanced with weighedAllThree := some false } = .defective ["365a.balanced"] := by decide
example : check benefitDecisionDuties { balanced with weighedAllThree := none } = .deferToCounsel ["365a.balanced"] := by decide

def notBalanced : BenefitGoodFaith := { onlyBalancing := some true, conflict := some false, charterSaysOtherwise := some false }
example : check benefitGoodFaithRules notBalanced = .valid := by decide
example : check benefitGoodFaithRules { notBalanced with onlyBalancing := some false } = .defective ["365c.only-balancing"] := by decide
example : check benefitGoodFaithRules { notBalanced with onlyBalancing := none } = .deferToCounsel ["365c.only-balancing"] := by decide
example : check benefitGoodFaithRules { notBalanced with conflict := some true } = .defective ["365c.no-conflict"] := by decide
example : check benefitGoodFaithRules { notBalanced with conflict := none } = .deferToCounsel ["365c.no-conflict"] := by decide
example : check benefitGoodFaithRules { notBalanced with charterSaysOtherwise := some true } = .defective ["365c.charter"] := by decide
example : check benefitGoodFaithRules { notBalanced with charterSaysOtherwise := none } = .deferToCounsel ["365c.charter"] := by decide

def smallHolder : BenefitSuit := { owned := 2, outstanding := 100, listed := false, marketValue := 0 }
example : check benefitSuitRules smallHolder = .valid := by decide
example : check benefitSuitRules { smallHolder with outstanding := 101 } = .defective ["367.two-percent"] := by decide
example : check benefitSuitRules { smallHolder with outstanding := 101, marketValue := 2000000 } = .defective ["367.two-percent"] := by decide
example : check benefitSuitRules { smallHolder with outstanding := 101, marketValue := 2000000, listed := true } = .valid := by decide
example : check benefitSuitRules { smallHolder with outstanding := 101, marketValue := 1999999, listed := true } =
    .defective ["367.two-percent"] := by decide
example : check benefitSuitRules { smallHolder with owned := 0, outstanding := 0 } = .defective ["367.two-percent"] := by decide

example : check benefitMergerRules { nonprofitNonstockParty := true, involvesBenefitCorporation := true } =
    .defective ["363.nonprofit"] := by decide
example : check benefitMergerRules { nonprofitNonstockParty := true, involvesBenefitCorporation := false } = .valid := by decide
example : check benefitMergerRules { nonprofitNonstockParty := false, involvesBenefitCorporation := true } = .valid := by decide

/-! ## §§371-383: foreign companies -/

/-- A company of another state opens an office in Delaware on the day after it files, with papers exactly six months old. -/
def arrival : ForeignQualification where
  activities := [.other]
  locatedThere := some true
  businessBegan := .ymd 2026 3 3
  filed := .on (.ymd 2026 3 2)
  certificateDated := .ymd 2025 9 2
  balanceDated := .ymd 2025 9 2
  nameFree := true
  assumedName := false
example : check foreignQualificationRules arrival = .valid := by decide
example : check foreignQualificationRules { arrival with businessBegan := .ymd 2026 3 2 } = .deferToCounsel ["371b.before-business"] := by decide
example : check foreignQualificationRules { arrival with businessBegan := .ymd 2026 3 1 } = .defective ["371b.before-business"] := by decide
/-- Nobody acts for it in Delaware, or that is not known. -/
example : check foreignQualificationRules { arrival with filed := .never, locatedThere := some false } = .deferToCounsel ["371b.before-business"] := by decide
example : check foreignQualificationRules { arrival with filed := .never, locatedThere := none } = .deferToCounsel ["371b.before-business"] := by decide
example : check foreignQualificationRules { arrival with filed := .never } = .defective ["371b.before-business"] := by decide
example : check foreignQualificationRules { arrival with filed := .never, activities := [.shippedOrders] } = .valid := by decide
example : check foreignQualificationRules { arrival with filed := .never, activities := [.saidToBeInterstate] } =
    .deferToCounsel ["371b.before-business"] := by decide
example : check foreignQualificationRules { arrival with activities := [.saidToBeInterstate] } = .valid := by decide
example : check foreignQualificationRules { arrival with certificateDated := .ymd 2025 9 1 } = .defective ["371b1.certificate-age"] := by decide
example : check foreignQualificationRules { arrival with certificateDated := .ymd 2026 3 3 } = .defective ["371b1.certificate-age"] := by decide
example : check foreignQualificationRules { arrival with balanceDated := .ymd 2025 9 1 } = .defective ["371b2.balance-age"] := by decide
example : check foreignQualificationRules { arrival with balanceDated := .ymd 2026 3 3 } = .defective ["371b2.balance-age"] := by decide
/-- Several exemptions may together cover all the business. -/
def doing (l : List ForeignActivity) : ForeignQualification := { arrival with filed := .never, activities := l }
example : check foreignQualificationRules (doing [.shippedOrders, .lendingOrCollecting]) = .valid := by decide
example : check foreignQualificationRules (doing [.shippedOrders, .other]) = .defective ["371b.before-business"] := by decide
example : check foreignQualificationRules (doing [.shippedOrders, .saidToBeInterstate]) = .deferToCounsel ["371b.before-business"] := by
  decide
example : check foreignQualificationRules (doing [.insurance, .other]) = .deferToCounsel ["371b.before-business"] := by decide
example : check foreignQualificationRules (doing [.lendingOrCollecting, .other]) = .deferToCounsel ["371b.before-business"] := by
  decide
example : check foreignQualificationRules (doing []) = .deferToCounsel ["371b.before-business"] := by decide
/-- An exempt company that files all the same need not meet §371. -/
def oldPapers (l : List ForeignActivity) : ForeignQualification :=
  { arrival with activities := l, certificateDated := .ymd 2024 1 1, balanceDated := .ymd 2024 1 1, nameFree := false }
example : check foreignQualificationRules (oldPapers [.insurance]) = .valid := by decide
example : check foreignQualificationRules (oldPapers [.saidToBeInterstate]) =
    .deferToCounsel ["371b1.certificate-age", "371b2.balance-age", "371c.name"] := by decide
example : check foreignQualificationRules (oldPapers [.other]) =
    .defective ["371b1.certificate-age", "371b2.balance-age", "371c.name"] := by decide
/-- Six months are counted back from the filing: on August 31 papers of February 28 are still good, those of February 27 are not. -/
def filedAtMonthEnd (dated : Day) : ForeignQualification := { arrival with
  businessBegan := .ymd 2026 9 1, filed := .on (.ymd 2026 8 31), certificateDated := dated, balanceDated := dated }
example : check foreignQualificationRules (filedAtMonthEnd (.ymd 2026 2 28)) = .valid := by decide
example : check foreignQualificationRules (filedAtMonthEnd (.ymd 2026 2 27)) =
    .defective ["371b1.certificate-age", "371b2.balance-age"] := by decide
example : (ForeignQualification.monthsBefore (.ymd 2026 5 31) 6).toYMD = (2025, 11, 30) := by decide
example : (ForeignQualification.monthsBefore (.ymd 2025 12 31) 6).toYMD = (2025, 6, 30) := by decide
example : (ForeignQualification.monthsBefore (.ymd 2026 6 30) 6).toYMD = (2025, 12, 30) := by decide
example : check foreignQualificationRules { arrival with nameFree := false } = .defective ["371c.name"] := by decide
example : check foreignQualificationRules { arrival with nameFree := false, assumedName := true } = .valid := by decide
/-- The name matters only once something is filed. -/
example : check foreignQualificationRules { arrival with nameFree := false, filed := .never } = .defective ["371b.before-business"] := by
  decide
example : check foreignQualificationRules { arrival with nameFree := false, filed := .never, activities := [.insurance] } = .valid := by decide

def renamed : ForeignUpkeep :=
  { event := .nameOrBusinessChanged, happened := .ymd 2026 3 2, filed := .on (.ymd 2026 4 1), exempt := some false
    today := .ymd 2026 12 1 }
example : check foreignUpkeepRules renamed = .valid := by decide
example : check foreignUpkeepRules { renamed with filed := .on (.ymd 2026 4 2) } = .defective ["372a.thirty-days"] := by decide
example : check foreignUpkeepRules { renamed with filed := .never, today := .ymd 2026 4 1 } = .deferToCounsel ["372a.thirty-days"] := by decide
example : check foreignUpkeepRules { renamed with event := .survivedMerger } = .valid := by decide
example : check foreignUpkeepRules { renamed with event := .survivedMerger, filed := .on (.ymd 2026 4 2) } =
    .defective ["372b.merger"] := by decide
/-- The company itself ended in the merger. No day is set for its withdrawal. -/
def swallowed (filed : Event) : ForeignUpkeep := { renamed with event := .disappearedInMerger, filed }
example : check foreignUpkeepRules (swallowed (.on (.ymd 2026 11 30))) = .valid := by decide
example : check foreignUpkeepRules (swallowed .never) = .deferToCounsel ["372c.ceased"] := by decide
example : check foreignUpkeepRules (swallowed .unknown) = .deferToCounsel ["372c.ceased"] := by decide
example : check foreignUpkeepRules { swallowed .never with exempt := some true } = .valid := by decide
example : check foreignUpkeepRules { renamed with event := .agentGone, filed := .on (.ymd 2026 3 12) } = .valid := by decide
example : check foreignUpkeepRules { renamed with event := .agentGone, filed := .on (.ymd 2026 3 13) } =
    .defective ["377c.new-agent"] := by decide
/-- A company whose whole business in Delaware is exempt need not report changes. Whether it has to replace its agent is open. -/
def exemptLate (e : ForeignEvent) : ForeignUpkeep := { renamed with event := e, filed := .never, exempt := some true }
example : check foreignUpkeepRules (exemptLate .nameOrBusinessChanged) = .valid := by decide
example : check foreignUpkeepRules (exemptLate .survivedMerger) = .valid := by decide
example : check foreignUpkeepRules (exemptLate .agentGone) = .deferToCounsel ["377c.new-agent"] := by decide
example : check foreignUpkeepRules { exemptLate .agentGone with exempt := none } = .deferToCounsel ["377c.new-agent"] := by decide
example : check foreignUpkeepRules { exemptLate .agentGone with exempt := some false } = .defective ["377c.new-agent"] := by decide
example : check foreignUpkeepRules { exemptLate .nameOrBusinessChanged with exempt := none } = .deferToCounsel ["372a.thirty-days"] := by
  decide
example : check foreignUpkeepRules { exemptLate .survivedMerger with exempt := none } = .deferToCounsel ["372b.merger"] := by decide
example : check foreignUpkeepRules { renamed with exempt := none } = .valid := by decide

/-- The annual report for 2026, by a company that has been in Delaware for years. -/
def yearly : ForeignUpkeep :=
  { renamed with
    event := .yearBegan
    filed := .on (.ymd 2026 6 30)
    doingBusinessSince := some (.ymd 2020 5 1)
    stillOnJune30 := some true }
example : check foreignUpkeepRules yearly = .valid := by decide
example : check foreignUpkeepRules { yearly with filed := .on (.ymd 2026 1 1) } = .valid := by decide
example : check foreignUpkeepRules { yearly with filed := .on (.ymd 2026 7 1) } = .defective ["374.june-30"] := by decide
example : check foreignUpkeepRules { yearly with filed := .never } = .defective ["374.june-30"] := by decide
example : check foreignUpkeepRules { yearly with filed := .never, today := .ymd 2026 6 30 } = .deferToCounsel ["374.june-30"] := by decide
/-- Last year's report is not this year's. -/
example : check foreignUpkeepRules { yearly with filed := .on (.ymd 2025 12 31) } = .deferToCounsel ["374.june-30"] := by decide
/-- One that left before June 30, or may have. -/
example : check foreignUpkeepRules { yearly with filed := .never, stillOnJune30 := some false } = .deferToCounsel ["374.june-30"] := by decide
example : check foreignUpkeepRules { yearly with filed := .never, stillOnJune30 := none } = .deferToCounsel ["374.june-30"] := by decide
/-- A company that came after June 30 owes nothing for that year. -/
example : check foreignUpkeepRules { yearly with filed := .never, doingBusinessSince := some (.ymd 2026 7 1) } = .valid := by decide
example : check foreignUpkeepRules { yearly with filed := .never, doingBusinessSince := some (.ymd 2026 6 30) } =
    .defective ["374.june-30"] := by decide
example : check foreignUpkeepRules { yearly with filed := .never, doingBusinessSince := none } = .deferToCounsel ["374.june-30"] := by decide
example : check foreignUpkeepRules { yearly with doingBusinessSince := none } = .valid := by decide

def suing : ForeignSuit := { neededAdmission := some true, successor := some false, admittedNow := true, owed := 0 }
example : check foreignSuitRules suing = .valid := by decide
example : check foreignSuitRules { suing with admittedNow := false } = .defective ["383a.admitted"] := by decide
example : check foreignSuitRules { suing with admittedNow := false, defending := true } = .valid := by decide
/-- The bar does not reach a successor in interest. -/
def tookOver (inDefault : Option Bool) : ForeignSuit :=
  { suing with admittedNow := false, successor := some true, successorInDefault := inDefault }
example : check foreignSuitRules (tookOver (some false)) = .valid := by decide
/-- Its own failure is another matter, also if the predecessor's was put right. -/
example : check foreignSuitRules (tookOver (some true)) = .deferToCounsel ["383a.successor"] := by decide
example : check foreignSuitRules { tookOver (some true) with admittedNow := true } = .deferToCounsel ["383a.successor"] := by decide
example : check foreignSuitRules (tookOver none) = .valid := by decide
/-- That question is only for a successor. A company that sues on its own claim is judged on its own admission. -/
example : check foreignSuitRules { suing with successorInDefault := some true } = .valid := by decide
example : check foreignSuitRules { suing with admittedNow := false, successor := none } = .deferToCounsel ["383a.admitted"] := by decide
example : check foreignSuitRules { suing with successor := none } = .valid := by decide
example : check foreignSuitRules { suing with owed := 1 } = .defective ["383a.admitted"] := by decide
example : check foreignSuitRules { suing with admittedNow := false, neededAdmission := none } = .deferToCounsel ["383a.admitted"] := by decide
example : check foreignSuitRules { suing with admittedNow := false, neededAdmission := some false } = .valid := by decide

/-! ## §395: "trust" in the name -/

def trustLayer : TrustName := { nameHasTrust := true, supervised := false, clearlyNotTrustBusiness := none }
example : check trustNameRules trustLayer = .deferToCounsel ["395b.trust"] := by decide
example : check trustNameRules { trustLayer with clearlyNotTrustBusiness := some true } = .valid := by decide
example : check trustNameRules { trustLayer with clearlyNotTrustBusiness := some false } = .defective ["395b.trust"] := by decide
example : check trustNameRules { trustLayer with clearlyNotTrustBusiness := some false, supervised := true } = .valid := by decide
example : check trustNameRules { trustLayer with nameHasTrust := false } = .valid := by decide

/-- The business is another matter than the name. -/
example : check trustBusinessRules ⟨some false, some false⟩ = .valid := by decide
example : check trustBusinessRules ⟨some true, some true⟩ = .valid := by decide
example : check trustBusinessRules ⟨some true, some false⟩ = .defective ["395c.business"] := by decide
example : check trustBusinessRules ⟨some true, none⟩ = .deferToCounsel ["395c.business"] := by decide
example : check trustBusinessRules ⟨none, some false⟩ = .deferToCounsel ["395c.business"] := by decide

def trustReports : TrustReports := { sent := 2, yearOver := true, sworn := some true, directorsSigned := 3 }
example : check trustReportsDuties trustReports = .valid := by decide
example : check trustReportsDuties { trustReports with sent := 1 } = .defective ["395a.two-reports"] := by decide
example : check trustReportsDuties { trustReports with sent := 1, yearOver := false } = .deferToCounsel ["395a.two-reports"] := by decide
example : check trustReportsDuties { trustReports with sworn := some false } = .defective ["395a.sworn"] := by decide
example : check trustReportsDuties { trustReports with sworn := none } = .deferToCounsel ["395a.sworn"] := by decide
example : check trustReportsDuties { trustReports with directorsSigned := 2 } = .defective ["395a.directors"] := by decide
/-- Nothing sent yet: nothing to sign. -/
example : check trustReportsDuties ⟨0, false, none, 0⟩ = .deferToCounsel ["395a.two-reports"] := by decide

/-! ## Sections added to complete the chapter -/

def d (n : Nat) : Day := .ymd 2026 3 n

example : check debtReimbursementRules ⟨true, some true, true⟩ = .valid := by decide
example : check debtReimbursementRules ⟨false, some true, true⟩ = .deferToCounsel ["326.paid"] := by decide
example : check debtReimbursementRules ⟨true, some false, true⟩ = .deferToCounsel ["326.liable"] := by decide
example : check debtReimbursementRules ⟨true, some true, false⟩ = .defective ["326.company-only"] := by decide

example : check windUpProtectionRules ⟨some true, true⟩ = .valid := by decide
example : check windUpProtectionRules ⟨some false, true⟩ = .defective ["281c.followed"] := by decide
example : check windUpProtectionRules ⟨some true, false⟩ = .defective ["281c.claimants"] := by decide

example : check reserveJudgmentRules ⟨some true, some true, some false⟩ = .valid := by decide
example : check reserveJudgmentRules ⟨some false, some true, some false⟩ = .defective ["281a.procedure"] := by decide
example : check reserveJudgmentRules ⟨some true, some false, some false⟩ = .defective ["281a4.settled"] := by decide
example : check reserveJudgmentRules ⟨some true, some true, some true⟩ = .defective ["281a.no-fraud"] := by decide

def proof : InsolvencyClaim :=
  { underOath := true, filed := .on (d 10), deadline := d 10, today := .ymd 2026 4 12, allowed := some true, partAllowed := some false }
example : check insolvencyClaimRules proof = .valid := by decide
example : check insolvencyClaimRules { proof with underOath := false } = .deferToCounsel ["295.proof"] := by decide
example : check insolvencyClaimRules { proof with filed := .on (d 11) } = .deferToCounsel ["295.proof"] := by decide
/-- Rejected on 12 March: the 30 days end on 11 April. -/
example : check insolvencyClaimRules { proof with rejected := .on (d 12), appealed := .on (.ymd 2026 4 11) } = .deferToCounsel ["296b.appeal"] := by decide
example : check insolvencyClaimRules { proof with rejected := .on (d 12), appealed := .on (.ymd 2026 4 12) } = .defective ["296b.appeal"] := by decide
example : check insolvencyClaimRules { proof with rejected := .on (d 12) } = .defective ["296b.appeal"] := by decide
/-- The part that was allowed is safe. Silence from the receiver is not a yes. -/
example : check insolvencyClaimRules { proof with rejected := .on (d 12), partAllowed := some true } = .deferToCounsel ["296b.appeal"] := by decide
example : check insolvencyClaimRules { proof with allowed := none } = .deferToCounsel ["296a.examined", "296b.appeal"] := by decide
/-- The receiver asked for the invoices. What happens to a creditor who does not bring them is not said. -/
example : check insolvencyClaimRules { proof with allowed := none, answeredQuestions := some true } = .deferToCounsel ["296b.appeal"] := by decide
example : check insolvencyClaimRules { proof with allowed := none, answeredQuestions := some false } =
    .deferToCounsel ["296a.examined", "296b.appeal"] := by decide
example : check insolvencyClaimRules { proof with answeredQuestions := some false } = .valid := by decide
example : check insolvencyClaimRules { proof with rejected := .on (d 13) } = .deferToCounsel ["296b.appeal"] := by decide

example : check bankruptcyStepRules ⟨true, some true, some true, false⟩ = .valid := by decide
example : check bankruptcyStepRules ⟨false, some true, some true, false⟩ = .defective ["303a.case"] := by decide
example : check bankruptcyStepRules ⟨true, some false, some true, false⟩ = .defective ["303a.directed"] := by decide
example : check bankruptcyStepRules ⟨true, some true, some false, false⟩ = .defective ["303a.person"] := by decide
example : check bankruptcyStepRules ⟨true, some true, some true, true⟩ = .defective ["303d.open"] := by decide

example : check shareSeizureRules ⟨some true, true, false, none⟩ = .valid := by decide
example : check shareSeizureRules ⟨some false, true, false, none⟩ = .defective ["324a.on-books"] := by decide
example : check shareSeizureRules ⟨some true, false, false, none⟩ = .defective ["324a.judgment"] := by decide
example : check shareSeizureRules ⟨some true, true, true, some false⟩ = .defective ["324a.certificate"] := by decide

example : check agentSuccessionRules ⟨true, some true⟩ = .valid := by decide
example : check agentSuccessionRules ⟨false, some true⟩ = .defective ["135.filed"] := by decide
example : check agentSuccessionRules ⟨true, some false⟩ = .defective ["135.approved"] := by decide

def idle : CharterRevocation := { byAttorneyGeneral := true, ground := .nonuse, incorporated := .ymd 2024 3 10, started := d 11 }
example : check charterRevocationRules idle = .valid := by decide
example : check charterRevocationRules { idle with started := d 10 } = .deferToCounsel ["284c.two-years"] := by decide
example : check charterRevocationRules { idle with started := d 9 } = .defective ["284c.two-years"] := by decide
example : check charterRevocationRules { idle with started := d 9, ground := .abuseOrMisuse } = .valid := by decide
example : check charterRevocationRules { idle with ground := .another } = .defective ["284a.ground"] := by decide
example : check charterRevocationRules { idle with byAttorneyGeneral := false } = .defective ["284a.attorney-general"] := by decide

example : check disobeyedOrderRules ⟨true, d 10, .never, d 11⟩ = .valid := by decide
example : check disobeyedOrderRules ⟨true, d 10, .never, d 10⟩ = .defective ["322.disobeyed"] := by decide
example : check disobeyedOrderRules ⟨false, d 10, .never, d 11⟩ = .defective ["322.court"] := by decide

example : check disobeyedWritRules ⟨true, d 1, .never, true, .ymd 2026 4 1⟩ = .valid := by decide
example : check disobeyedWritRules ⟨false, d 1, .never, true, .ymd 2026 4 1⟩ = .defective ["323.court"] := by decide
example : check disobeyedWritRules ⟨true, d 1, .never, true, d 31⟩ = .defective ["323.thirty-days"] := by decide
example : check disobeyedWritRules ⟨true, d 1, .never, false, .ymd 2026 4 1⟩ = .defective ["323.statement"] := by decide

example : check exemptRevivalRules ⟨.unpaidTax, some true, true⟩ = .valid := by decide
example : check exemptRevivalRules ⟨.noRegisteredAgent, some true, true⟩ = .valid := by decide
example : check exemptRevivalRules ⟨.barredAgentNotReplaced, some true, true⟩ = .deferToCounsel ["313a.not-by-court"] := by decide
example : check exemptRevivalRules ⟨.revokedByCourt, some true, true⟩ = .defective ["313a.not-by-court"] := by decide
example : check exemptRevivalRules ⟨.unpaidTax, some false, true⟩ = .defective ["313a.exempt"] := by decide
example : check exemptRevivalRules ⟨.unpaidTax, some true, false⟩ = .defective ["313a.certificate"] := by decide

def struck : StruckRestriction := { closeCorporation := true, judgmentFinal := d 1, used := .on (d 31), today := .ymd 2026 4 1 }
example : check struckRestrictionRules struck = .valid := by decide
example : check struckRestrictionRules { struck with used := .on (.ymd 2026 4 1) } = .defective ["349.thirty-days"] := by decide
example : check struckRestrictionRules { struck with used := .never, today := d 31 } = .valid := by decide
example : check struckRestrictionRules { struck with used := .never, today := .ymd 2026 4 1 } = .defective ["349.thirty-days"] := by decide
example : check struckRestrictionRules { struck with closeCorporation := false } = .defective ["349.close"] := by decide

example : check closeCustodianRules ⟨true, true, .holdersDivided true true⟩ = .valid := by decide
example : check closeCustodianRules ⟨true, true, .rightToDissolve true⟩ = .valid := by decide
example : check closeCustodianRules ⟨true, false, .rightToDissolve true⟩ = .defective ["352a.applicant"] := by decide
example : check closeCustodianRules ⟨false, true, .rightToDissolve true⟩ = .defective ["352a.applicant"] := by decide
example : check closeCustodianRules ⟨true, true, .holdersDivided false true⟩ = .defective ["352a1.harm"] := by decide
example : check closeCustodianRules ⟨true, true, .holdersDivided true false⟩ = .defective ["352a1.remedy-failed"] := by decide
example : check closeCustodianRules ⟨true, true, .rightToDissolve false⟩ = .defective ["352a2.right"] := by decide

/-! ## §116(a)(2): signing electronically -/

def signature : ElectronicSignature :=
  { underCorporateLaw := true, excludedKind := false, attached := true, meantToSign := true, forbidden := false }
example : check electronicSignatureRules signature = .valid := by decide
example : check electronicSignatureRules { signature with excludedKind := true } = .deferToCounsel ["116b.signature"] := by decide
example : check electronicSignatureRules { signature with attached := false } = .defective ["116a2.attached"] := by decide
example : check electronicSignatureRules { signature with meantToSign := false } = .defective ["116a2.intent"] := by decide
example : check electronicSignatureRules { signature with forbidden := true } = .defective ["116b.forbidden"] := by decide

/-- A kind of document that the rule leaves out: never a no. -/
example : check electronicSignatureRules { signature with excludedKind := true, attached := false, meantToSign := false, forbidden := true } =
    .deferToCounsel ["116b.signature"] := by decide
example : check electronicSignatureRules { signature with underCorporateLaw := none } = .deferToCounsel ["116a.scope"] := by decide
example : check electronicSignatureRules
    { signature with underCorporateLaw := false, attached := false, meantToSign := false, forbidden := true } =
    .deferToCounsel ["116a.scope"] := by decide
example : check electronicSignatureRules { signature with underCorporateLaw := none, forbidden := true } =
    .deferToCounsel ["116a.scope", "116b.forbidden"] := by decide

/-- A certificate for the state: §103(h) alone decides. -/
example : check electronicSignatureRules { signature with forSecretaryOfState := true } = .valid := by decide
example : check electronicSignatureRules
    { signature with forSecretaryOfState := true, underCorporateLaw := none, excludedKind := true, attached := false, forbidden := true } =
    .valid := by decide
example : check electronicSignatureRules { signature with forSecretaryOfState := true, meantToSign := none } = .valid := by decide

/-! ## §§280(b)(2), 281(b): security for a claim, and too little money for all -/

/-- Received on 14 April. 12 August is day 120. -/
def offer : SecurityOffer := { received := .ymd 2026 4 14, rejected := .never, offerProper := true, today := .ymd 2026 8 13 }
example : check securityOfferRules offer = .valid := by decide
example : check securityOfferRules { offer with today := .ymd 2026 8 12 } = .defective ["280b2.silence"] := by decide
example : check securityOfferRules { offer with rejected := .on (.ymd 2026 8 12) } = .defective ["280b2.silence"] := by decide
example : check securityOfferRules { offer with rejected := .on (.ymd 2026 8 13) } = .valid := by decide
example : check securityOfferRules { offer with offerProper := none } = .deferToCounsel ["280b2.offer"] := by decide
example : check securityOfferRules { offer with offerProper := false } = .deferToCounsel ["280b2.offer"] := by decide
example : check securityOfferRules { offer with receiver := some true } = .deferToCounsel ["280f.offer"] := by decide
example : check securityOfferRules { offer with receiver := none } = .deferToCounsel ["280f.offer"] := by decide
example : check securityOfferRules { offer with receiver := some true, today := .ymd 2026 8 12 } =
    .deferToCounsel ["280b2.silence", "280f.offer"] := by decide

example : check shortfallRules ⟨some true, true⟩ = .valid := by decide
example : check shortfallRules ⟨some true, false⟩ = .defective ["281b.ratably"] := by decide
example : check shortfallRules ⟨some false, true⟩ = .defective ["281b.priority"] := by decide

/-! ## §§279, 291, 301: receivers -/

def receiver : ReceiverRequest := { company := .dissolved, applicant := .stockholder, somethingToDo := true }
example : check receiverRequestRules receiver = .valid := by decide
example : check receiverRequestRules { receiver with applicant := .director } = .valid := by decide
example : check receiverRequestRules { receiver with applicant := .somebodyElse none } = .deferToCounsel ["279.applicant"] := by decide
example : check receiverRequestRules { receiver with applicant := .somebodyElse (some true) } = .valid := by decide
example : check receiverRequestRules { receiver with somethingToDo := false } = .deferToCounsel ["279.something"] := by decide
example : check receiverRequestRules { receiver with company := .notDissolved none, applicant := .creditor } =
    .deferToCounsel ["291.insolvent"] := by decide
example : check receiverRequestRules { receiver with company := .notDissolved (some true) } = .valid := by decide
example : check receiverRequestRules { receiver with company := .notDissolved (some false) } = .defective ["291.insolvent"] := by decide
example : check receiverRequestRules { receiver with company := .notDissolved (some true), applicant := .director } =
    .defective ["291.applicant"] := by decide
example : check receiverRequestRules { receiver with company := .notDissolved (some true), applicant := .somebodyElse (some true) } =
    .defective ["291.applicant"] := by decide

example : check receivershipEndRules ⟨some false⟩ = .defective ["301.reason-gone"] := by decide
example : check receivershipEndRules ⟨some true⟩ = .deferToCounsel ["301.reason-gone"] := by decide
example : check receivershipEndRules ⟨none⟩ = .deferToCounsel ["301.reason-gone"] := by decide

/-! ## §312(e): who is liable after a revival -/

def lease : RevivedLiability := { revived := true, forCompany := true, ownLiability := false }
example : check revivedLiabilityRules lease = .valid := by decide
example : check revivedLiabilityRules { lease with revived := false } = .deferToCounsel ["312e.company-only"] := by decide
example : check revivedLiabilityRules { lease with forCompany := false } = .defective ["312e.company-only"] := by decide
example : check revivedLiabilityRules { lease with ownLiability := true } = .deferToCounsel ["312e.no-own-ground"] := by decide

/-! ## §§328, 329: old debts, and flaws in how the company was set up -/

example : check debtsAfterChangeRules ⟨some false⟩ = .valid := by decide
example : check debtsAfterChangeRules ⟨some true⟩ = .deferToCounsel ["328.not-lessened"] := by decide
example : check debtsAfterChangeRules ⟨none⟩ = .deferToCounsel ["328.not-lessened"] := by decide

example : check organizationDefenseRules { suit := .claim, certificateFiled := true } = .defective ["329a.no-defense"] := by decide
example : check organizationDefenseRules { suit := .aboutExistence, certificateFiled := true } = .deferToCounsel ["329a.no-defense"] := by decide
example : check organizationDefenseRules { suit := .claim, certificateFiled := none } = .deferToCounsel ["329a.no-defense"] := by decide

/-! ## §§124, 211(c), 312(e), 330, 383(b): a contract or act despite a defect -/

example : check actDespiteDefectRules ⟨.noPower .companyOrOtherSide⟩ = .valid := by decide
example : check actDespiteDefectRules ⟨.noPower .stockholderToStopIt⟩ = .deferToCounsel ["124.no-power"] := by decide
example : check actDespiteDefectRules ⟨.noPower .attorneyGeneral⟩ = .deferToCounsel ["124.no-power"] := by decide
example : check actDespiteDefectRules ⟨.noAnnualMeeting⟩ = .valid := by decide
example : check actDespiteDefectRules ⟨.notRegisteredHere⟩ = .valid := by decide
example : check actDespiteDefectRules ⟨.highInterest⟩ = .valid := by decide
example : check actDespiteDefectRules ⟨.charterWasVoid true (some true)⟩ = .valid := by decide
example : check actDespiteDefectRules ⟨.charterWasVoid false (some true)⟩ = .deferToCounsel ["312e.validated"] := by decide
example : check actDespiteDefectRules ⟨.charterWasVoid true (some false)⟩ = .deferToCounsel ["312e.validated"] := by decide
example : check actDespiteDefectRules ⟨.charterWasVoid true none⟩ = .deferToCounsel ["312e.validated"] := by decide

/-- A stockholder sues to stop a contract that goes beyond the charter. -/
def toCancel : ContractCancellation := { who := .stockholderToStopIt, allPartiesInCase := some true, fair := some true }
example : check contractCancellationRules toCancel = .valid := by decide
example : check contractCancellationRules { toCancel with who := .companyOrOtherSide } = .defective ["124.stockholder-suit"] := by decide
example : check contractCancellationRules { toCancel with who := .companyOrOtherSide, allPartiesInCase := some false, fair := some false } =
    .defective ["124.stockholder-suit"] := by decide
example : check contractCancellationRules { toCancel with who := .attorneyGeneral } = .deferToCounsel ["124.stockholder-suit"] := by decide
example : check contractCancellationRules { toCancel with allPartiesInCase := some false } = .defective ["124.all-parties"] := by decide
example : check contractCancellationRules { toCancel with allPartiesInCase := none } = .deferToCounsel ["124.all-parties"] := by decide
example : check contractCancellationRules { toCancel with fair := some false } = .defective ["124.fair"] := by decide
example : check contractCancellationRules { toCancel with fair := none } = .deferToCounsel ["124.fair"] := by decide

/-- The company sues a former president over a loss from business that the charter did not allow. -/
def overreach : BeyondPowersClaim := { claimant := .company, directorOrOfficer := true, unauthorized := some true, loss := some true }
example : check beyondPowersClaimRules overreach = .valid := by decide
example : check beyondPowersClaimRules { overreach with claimant := .stockholdersForCompany } = .valid := by decide
example : check beyondPowersClaimRules { overreach with claimant := .forThemselves } = .defective ["124.for-the-company"] := by decide
example : check beyondPowersClaimRules { overreach with directorOrOfficer := false } = .defective ["124.officer"] := by decide
example : check beyondPowersClaimRules { overreach with unauthorized := some false } = .defective ["124.unauthorized"] := by decide
example : check beyondPowersClaimRules { overreach with unauthorized := none } = .deferToCounsel ["124.unauthorized"] := by decide
example : check beyondPowersClaimRules { overreach with loss := some false } = .defective ["124.loss"] := by decide
example : check beyondPowersClaimRules { overreach with loss := none } = .deferToCounsel ["124.loss"] := by decide

/-! ## §351(3): stockholders of a close corporation liable as directors -/

example : check holderAsDirectorRules ⟨true, true, none⟩ = .valid := by decide
example : check holderAsDirectorRules ⟨false, true, none⟩ = .deferToCounsel ["351.liable"] := by decide
example : check holderAsDirectorRules ⟨false, true, some true⟩ = .deferToCounsel ["351.liable"] := by decide
example : check holderAsDirectorRules ⟨false, true, some false⟩ = .defective ["351.liable"] := by decide
example : check holderAsDirectorRules ⟨true, false, none⟩ = .defective ["351.liable"] := by decide

/-! ## §365(b): outsiders of a benefit corporation -/

example : check benefitOutsiderRules ⟨some false⟩ = .defective ["365b.no-duty"] := by decide
example : check benefitOutsiderRules ⟨some true⟩ = .deferToCounsel ["365b.no-duty"] := by decide
example : check benefitOutsiderRules ⟨none⟩ = .deferToCounsel ["365b.no-duty"] := by decide

/-! ## §§381(c), 382: suing a company that is not registered -/

def builder : ServiceOnState := { doesBusiness := true, registered := false, fromThatBusiness := true }
example : check serviceOnStateRules builder = .valid := by decide
example : check serviceOnStateRules { builder with registered := true } = .deferToCounsel ["382a.service"] := by decide
example : check serviceOnStateRules { builder with registered := true, agreedToCourt := true } = .valid := by decide
example : check serviceOnStateRules { builder with doesBusiness := false } = .defective ["382a.service"] := by decide
example : check serviceOnStateRules { builder with doesBusiness := none } = .deferToCounsel ["382a.service"] := by decide
example : check serviceOnStateRules { builder with fromThatBusiness := false } = .defective ["382a.service"] := by decide
example : check serviceOnStateRules { builder with insurer := true } = .deferToCounsel ["382a.service"] := by decide
example : check serviceOnStateRules { builder with insurer := true, doesBusiness := none } = .deferToCounsel ["382a.service"] := by decide
example : check serviceOnStateRules { builder with insurer := true, doesBusiness := false, agreedToCourt := true } = .valid := by decide
example : check serviceOnStateRules { builder with insurer := true, doesBusiness := none, agreedToCourt := true } =
    .deferToCounsel ["382a.service"] := by decide
/-- Withdrawn from Delaware, over a roof built there while it was registered. -/
def withdrawn : ServiceOnState := { doesBusiness := false, registered := false, fromThatBusiness := none, withdrewSince := true }
example : check serviceOnStateRules withdrawn = .valid := by decide
example : check serviceOnStateRules { withdrawn with insurer := true } = .valid := by decide
example : check serviceOnStateRules { withdrawn with registered := true } = .deferToCounsel ["381c.withdrawn"] := by decide
example : check serviceOnStateRules { withdrawn with withdrewSince := false } = .defective ["382a.service"] := by decide
example : check serviceOnStateRules { withdrawn with withdrewSince := false, tookOverDelawareCompany := true } =
    .deferToCounsel ["382a.service"] := by decide
example : check serviceOnStateRules { builder with insurer := true, registered := true } = .deferToCounsel ["382a.service"] := by decide
example : check serviceOnStateRules { builder with insurer := true, agreedToCourt := true } = .deferToCounsel ["382a.service"] := by decide

/-! ## Papers for the state: refused, corrected, complete -/

/-- Somebody signs for an incorporator who has died. -/
def standIn : StateFiling := { filing with beforeFirstBoard := true, signer := .principalOfIncorporator, explainsAbsence := some true }
example : check stateFilingRules standIn = .valid := by decide
example : check stateFilingRules { standIn with explainsAbsence := some false } = .defective ["103a.signer"] := by decide
example : check stateFilingRules { standIn with explainsAbsence := none } = .deferToCounsel ["103a.signer"] := by decide
example : check stateFilingRules { standIn with original := true } = .defective ["103a.signer"] := by decide
example : check stateFilingRules { standIn with beforeFirstBoard := false, explainsAbsence := none } = .defective ["103a.signer"] := by decide

example : check replacedFilingRules ⟨some true, 5, true⟩ = .valid := by decide
example : check replacedFilingRules ⟨some true, 6, true⟩ = .defective ["103c4.five-days"] := by decide
example : check replacedFilingRules ⟨some true, 5, false⟩ = .defective ["103c4.five-days"] := by decide
example : check replacedFilingRules ⟨some false, 5, true⟩ = .defective ["103c4.held"] := by decide

example : check correctionReachRules { harmed := some false } = .valid := by decide
example : check correctionReachRules { harmed := some true } = .defective ["103f.reach"] := by decide
example : check correctionReachRules { harmed := none } = .deferToCounsel ["103f.reach"] := by decide
example : check correctionReachRules ⟨.emergencyFiling, some false⟩ = .valid := by decide
example : check correctionReachRules ⟨.emergencyFiling, some true⟩ = .defective ["103i.reach"] := by decide
example : check correctionReachRules ⟨.emergencyFiling, none⟩ = .deferToCounsel ["103i.reach"] := by decide

/-- A storm closed the state's office. The papers went in two business days after it opened again. -/
def afterStorm : EmergencyFilingDate := { stateAccepted := some true, affidavit := some true, causedByEmergency := some true, businessDays := some 2 }
example : check emergencyFilingDateRules afterStorm = .valid := by decide
example : check emergencyFilingDateRules { afterStorm with affidavit := some false } = .defective ["103i.paper"] := by decide
example : check emergencyFilingDateRules { afterStorm with affidavit := none } = .deferToCounsel ["103i.paper"] := by decide
/-- The finding of the state settles the cause and the delay. -/
example : check emergencyFilingDateRules { afterStorm with causedByEmergency := none, businessDays := some 3 } = .valid := by decide
example : check emergencyFilingDateRules { afterStorm with stateAccepted := some false } = .defective ["103i.accepted"] := by decide
/-- Before the state has decided. -/
example : check emergencyFilingDateRules { afterStorm with stateAccepted := none } = .deferToCounsel ["103i.accepted"] := by decide
example : check emergencyFilingDateRules { afterStorm with stateAccepted := none, causedByEmergency := some false } =
    .defective ["103i.cause"] := by decide
example : check emergencyFilingDateRules { afterStorm with stateAccepted := none, causedByEmergency := none } =
    .deferToCounsel ["103i.accepted", "103i.cause"] := by decide
example : check emergencyFilingDateRules { afterStorm with stateAccepted := none, businessDays := some 3 } = .defective ["103i.two-days"] := by decide
example : check emergencyFilingDateRules { afterStorm with stateAccepted := none, businessDays := none } =
    .deferToCounsel ["103i.accepted", "103i.two-days"] := by decide

/-! ## Agents, closings, creditors and revivals -/

/-- Told on 1 March: the 30 days end on 31 March. -/
def barred : AgentBarred := { told := d 1, newAgentFiled := .on (d 31), today := .ymd 2026 4 1 }
example : check agentBarredDuties barred = .valid := by decide
example : check agentBarredDuties { barred with newAgentFiled := .on (.ymd 2026 4 1) } = .defective ["132f4.thirty-days"] := by decide
example : check agentBarredDuties { barred with newAgentFiled := .unknown } = .deferToCounsel ["132f4.thirty-days"] := by decide
example : check agentBarredDuties { barred with newAgentFiled := .never } = .defective ["132f4.thirty-days"] := by decide
example : check agentBarredDuties { barred with newAgentFiled := .never, today := d 31 } = .deferToCounsel ["132f4.thirty-days"] := by decide

example : check nonstockEarlyClosingRules ⟨some true, 5, 3, some true⟩ = .valid := by decide
example : check nonstockEarlyClosingRules ⟨some true, 5, 3, some false⟩ = .defective ["276b.certificate"] := by decide
example : check nonstockEarlyClosingRules ⟨some true, 4, 2, some true⟩ = .defective ["276b.majority"] := by decide
example : check nonstockEarlyClosingRules ⟨some true, 2, 3, some true⟩ = .defective ["276b.majority"] := by decide
example : check nonstockEarlyClosingRules ⟨some false, 5, 3, some true⟩ = .defective ["276b.not-begun"] := by decide

example : check creditorPaymentDuties ⟨some true, some true, some true, some true, some true, some true⟩ = .valid := by decide
example : check creditorPaymentDuties ⟨some true, some false, some true, some true, some true, some true⟩ = .defective ["281a1.accepted"] := by decide
example : check creditorPaymentDuties ⟨some true, some true, some false, some true, some true, some true⟩ = .defective ["281a2.offered"] := by decide
example : check creditorPaymentDuties ⟨some true, some true, some true, some true, some false, some true⟩ = .defective ["281a3.ordered"] := by decide
example : check creditorPaymentDuties ⟨some true, some true, some true, some true, some true, some false⟩ = .defective ["281a4.others"] := by decide
/-- The holder of a guarantee was never offered security. -/
example : check creditorPaymentDuties ⟨some true, some true, some true, some false, some true, some true⟩ = .defective ["280b2.offered"] := by decide
example : check creditorPaymentDuties ⟨some true, some true, some true, none, some true, some true⟩ = .deferToCounsel ["280b2.offered"] := by decide
/-- With too little money nobody is paid in full, and nobody is wronged by that alone. -/
example : check creditorPaymentDuties ⟨some false, some false, some true, some true, some true, some true⟩ = .deferToCounsel ["281a1.accepted"] := by decide
example : check creditorPaymentDuties ⟨none, some false, some true, some true, some true, some true⟩ = .deferToCounsel ["281a1.accepted"] := by decide

example : check revivalElectionRules ⟨0, .meetingCalledByOfficerOrHolder, 3, 3⟩ = .valid := by decide
example : check revivalElectionRules ⟨1, .meetingCalledByOfficerOrHolder, 3, 3⟩ = .defective ["312h.none-left"] := by decide
example : check revivalElectionRules ⟨0, .writtenConsent, 3, 3⟩ = .valid := by decide
example : check revivalElectionRules ⟨0, .meetingCalledByAnother, 3, 3⟩ = .deferToCounsel ["312h.caller"] := by decide
example : check revivalElectionRules ⟨0, .meetingCalledByOfficerOrHolder, 3, 2⟩ = .deferToCounsel ["312h.full-board"] := by decide
example : check revivalElectionRules ⟨0, .meetingCalledByOfficerOrHolder, 3, 0⟩ = .defective ["312h.full-board"] := by decide
example : check revivalElectionRules ⟨0, .meetingCalledByOfficerOrHolder, 3, 4⟩ = .defective ["312h.full-board"] := by decide

/-- Served on 1 March: the 20 days end on 21 March. -/
def answered : SeizureReply := { servedOnCompany := true, served := d 1, replied := .on (d 21), repliedInFull := some true, today := d 22 }
example : check seizureReplyDuties answered = .valid := by decide
example : check seizureReplyDuties { answered with replied := .on (d 22) } = .defective ["324b.twenty-days"] := by decide
example : check seizureReplyDuties { answered with replied := .never } = .defective ["324b.twenty-days"] := by decide
example : check seizureReplyDuties { answered with replied := .never, repliedInFull := none, today := d 21 } = .deferToCounsel ["324b.twenty-days"] := by decide
example : check seizureReplyDuties { answered with repliedInFull := some false } = .defective ["324b.content"] := by decide
example : check seizureReplyDuties { answered with servedOnCompany := false, replied := .never } = .valid := by decide
example : check seizedSharesBoughtRules ⟨true, true⟩ = .valid := by decide
example : check seizedSharesBoughtRules ⟨false, true⟩ = .defective ["324c.confirmed"] := by decide
example : check seizedSharesBoughtRules ⟨true, false⟩ = .deferToCounsel ["324c.papers"] := by decide

/-- The debtor lives in another county. The sale was on 20 March. -/
def auction : SeizedSharesSale where
  publicToHighestBidder := some true
  soldMoreThanNeeded := some false
  debtor := .otherCounty (some true) (.on (d 10))
  sold := d 20
example : check seizedSharesSaleRules auction = .valid := by decide
example : check seizedSharesSaleRules { auction with debtor := .sameCounty } = .valid := by decide
example : check seizedSharesSaleRules { auction with publicToHighestBidder := some false } = .defective ["324a.public-sale"] := by decide
example : check seizedSharesSaleRules { auction with publicToHighestBidder := none } = .deferToCounsel ["324a.public-sale"] := by decide
example : check seizedSharesSaleRules { auction with soldMoreThanNeeded := some true } = .defective ["324a.no-more"] := by decide
example : check seizedSharesSaleRules { auction with soldMoreThanNeeded := none } = .deferToCounsel ["324a.no-more"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .otherCounty (some false) (.on (d 10)) } = .defective ["324a.mailed"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .otherCounty none (.on (d 10)) } = .deferToCounsel ["324a.mailed"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .otherCounty (some true) (.on (d 11)) } = .defective ["324a.published"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .otherCounty (some true) .never } = .defective ["324a.published"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .otherCounty (some true) .unknown } = .deferToCounsel ["324a.published"] := by decide
/-- Outside Delaware: two weeks in a row. -/
def farAway (weeks last : Nat) : SeizedSharesSale := { auction with debtor := .outsideDelaware (some true) weeks (.on (d last)) }
example : check seizedSharesSaleRules (farAway 2 10) = .valid := by decide
example : check seizedSharesSaleRules (farAway 1 10) = .defective ["324a.published-twice"] := by decide
example : check seizedSharesSaleRules (farAway 2 11) = .defective ["324a.published-twice"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .outsideDelaware (some false) 2 (.on (d 10)) } = .defective ["324a.mailed"] := by decide
example : check seizedSharesSaleRules { auction with debtor := .outsideDelaware (some true) 2 .unknown } =
    .deferToCounsel ["324a.published-twice"] := by decide

example : check transferOfSeizedSharesRules ⟨d 10, d 9, some true⟩ = .valid := by decide
example : check transferOfSeizedSharesRules ⟨d 10, d 10, some true⟩ = .deferToCounsel ["324a.transfer-void"] := by decide
example : check transferOfSeizedSharesRules ⟨d 10, d 11, some true⟩ = .defective ["324a.transfer-void"] := by decide
example : check transferOfSeizedSharesRules ⟨d 10, d 11, some false⟩ = .valid := by decide
/-- The sale may still come. -/
example : check transferOfSeizedSharesRules ⟨d 10, d 11, none⟩ = .deferToCounsel ["324a.transfer-void"] := by decide

example : check seizedSharesDividendRules ⟨⟨true, true⟩, d 10, d 11⟩ = .valid := by decide
example : check seizedSharesDividendRules ⟨⟨true, true⟩, d 10, d 10⟩ = .deferToCounsel ["324c.income"] := by decide
example : check seizedSharesDividendRules ⟨⟨true, true⟩, d 10, d 9⟩ = .defective ["324c.income"] := by decide
example : check seizedSharesDividendRules ⟨⟨false, true⟩, d 10, d 11⟩ = .defective ["324c.confirmed"] := by decide

example : check directorNotCustodianRules ⟨true, some true, some true⟩ = .valid := by decide
example : check directorNotCustodianRules ⟨false, some true, some true⟩ = .defective ["352b.close"] := by decide
example : check directorNotCustodianRules ⟨true, some false, some true⟩ = .defective ["352b.instead"] := by decide
example : check directorNotCustodianRules ⟨true, some true, some false⟩ = .defective ["352b.best-interest"] := by decide

example : check foreignReinstatementRules ⟨true, true, true⟩ = .valid := by decide
example : check foreignReinstatementRules ⟨false, true, true⟩ = .defective ["377d.certificate"] := by decide
example : check foreignReinstatementRules ⟨true, false, true⟩ = .defective ["377e.arrears"] := by decide
example : check foreignReinstatementRules ⟨true, true, false⟩ = .defective ["377e.arrears"] := by decide

/-- Papers sent on 1 March, move on the 31st. -/
def refuge : EmergencyMove :=
  { emergency := some true, forbiddenAtHome := some false, papersSent := d 1, accepted := true, confirmedEachYear := true, moved := d 31,
    signedByListed := true, confirmsStatements := true }
example : check emergencyMoveRules refuge = .valid := by decide
example : check emergencyMoveRules { refuge with confirmsStatements := false } = .defective ["389e.confirmed"] := by decide
example : check emergencyMoveRules { refuge with moved := d 30 } = .defective ["389c.thirty-days"] := by decide
example : check emergencyMoveRules { refuge with moved := d 30, thirtyDaysWaived := true } = .valid := by decide
example : check emergencyMoveRules { refuge with papersSent := .ymd 2026 4 1, thirtyDaysWaived := true } =
    .defective ["389c.thirty-days"] := by decide
example : check emergencyMoveRules { refuge with emergency := some false } = .defective ["389c.emergency"] := by decide
example : check emergencyMoveRules { refuge with forbiddenAtHome := some true } = .defective ["389b.not-forbidden"] := by decide
example : check emergencyMoveRules { refuge with accepted := false } = .defective ["389e.accepted"] := by decide
example : check emergencyMoveRules { refuge with confirmedEachYear := false } = .defective ["389d.yearly"] := by decide
example : check emergencyMoveRules { refuge with signedByListed := false } = .defective ["389e.signed"] := by decide

example : check emergencyDividendHoldRules ⟨some true, some true, some true⟩ = .valid := by decide
example : check emergencyDividendHoldRules ⟨some false, some false, some false⟩ = .defective ["389i.moved", "389i.finding", "389i.kept"] := by decide
example : check emergencyDividendHoldRules ⟨none, none, none⟩ = .deferToCounsel ["389i.moved", "389i.finding", "389i.kept"] := by decide

example : check emergencyReturnRules ⟨true, true, some true, true, some true⟩ = .valid := by decide
example : check emergencyReturnRules ⟨false, false, some false, false, some false⟩ =
    .defective ["389k.application", "389k.resolution", "389k.home-consent", "389k.service", "389k.fees"] := by decide
example : check emergencyReturnRules ⟨true, true, none, true, none⟩ = .deferToCounsel ["389k.home-consent", "389k.fees"] := by decide

/-- A stockholder may ask without a deadlock where the court could name a custodian (§352(b)). -/
example : check provisionalDirectorRules { oneMoreDirector with deadlocked := some false, stockholderAsks := none } =
    .deferToCounsel ["353a.deadlock"] := by decide

/-- The company is no longer close, but §202 may still permit the restriction. -/
example : check closeTransferRefusalRules { refusal with noLongerClose := true, ground := .breaksRestriction, restrictionPermitted := some true } =
    .deferToCounsel ["347e.not-waived"] := by decide

/-- A company that is not dissolved: what is left to do does not matter. -/
example : check receiverRequestRules { receiver with company := .notDissolved true, somethingToDo := false } = .valid := by decide

end GovLean.Tests.Lifecycle
