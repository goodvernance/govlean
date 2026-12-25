import Tests.Unit.Deals
import Tests.Unit.Holders
import GovLean.US.DE.Rulings

/-! # Tests of the rules that come from court rulings -/

namespace GovLean.Tests.Rulings
open GovLean.US.DE

/-- One of three seats is filled, then two. The two sign. -/
def signedBy (n : Nat) : BoardAct := { total := 3, inOffice := n, form := .writtenConsent n, consentRestricted := false }
example : check boardRulings (signedBy 1) = .defective ["case.consent-quorum"] := by decide
example : check boardRulings (signedBy 2) = .valid := by decide
/-- At a meeting, §141(b) itself asks for the quorum. -/
example : check boardRulings { signedBy 1 with form := .meeting 1 1 } = .valid := by decide

/-- Five directors stay on. -/
def boardOf (n : Nat) : BoardSizeChange := { fixedBy := .bylaws, changedBy := .bylawAmendment, newNumber := n, staying := 5 }
example : check boardSizeRulings (boardOf 5) = .valid := by decide
example : check boardSizeRulings (boardOf 4) = .defective ["case.no-ousting"] := by decide

example : check seatFilledByHoldersRulings { onlyDirectors := some false } = .valid := by decide
example : check seatFilledByHoldersRulings { onlyDirectors := some true } = .defective ["case.holders-fill-seats"] := by decide
example : check seatFilledByHoldersRulings { onlyDirectors := none } = .deferToCounsel ["case.holders-fill-seats"] := by decide

example : check bylawRulings {} = .valid := by decide
def peerRemoval : BylawText := { boardRemovesDirectors := true, boardRemovesInCharter := some false }
example : check bylawRulings peerRemoval = .defective ["case.board-removes-nobody"] := by decide
example : check bylawRulings { peerRemoval with boardRemovesInCharter := none } = .deferToCounsel ["case.board-removes-nobody"] := by decide
example : check bylawRulings { commitsBoard := true } = .deferToCounsel ["case.duties-first"] := by decide

/-- Net assets of 1 above a capital of 1. Nobody has checked these figures. -/
def books : CapitalPosition := { assets := 3, liabilities := 1, capital := 1, checked := none }
def anyBoard : BoardAct := signedBy 3
def oneShare : ShareBuyback :=
  { board := anyBoard, on := .ymd 2026 6 1, kind := .purchase, shares := 1, price := 1, position := books,
    preferred := false, preferredOutstanding := false, charterAllows := some true, staysSolvent := some true }
example : check buybackRulings oneShare = .deferToCounsel ["case.figures-checked"] := by decide
example : check buybackRulings { oneShare with position := { books with checked := some false } } =
    .deferToCounsel ["case.figures-checked"] := by decide
example : check buybackRulings { oneShare with position := { books with checked := some true } } = .valid := by decide
/-- Nothing is paid, so there is nothing to check. -/
example : check buybackRulings { oneShare with price := 0 } = .valid := by decide

def smallDividend : DividendDeclaration :=
  { board := anyBoard, declared := .ymd 2026 6 1, paid := .ymd 2026 6 1, form := .paidOut 1, position := books, charterAllows := some true }
example : check dividendRulings smallDividend = .deferToCounsel ["case.figures-checked"] := by decide
example : check dividendRulings { smallDividend with form := .split 1 1 0 } = .valid := by decide
example : check capitalIncreaseRulings { board := anyBoard, position := books, amount := 1 } =
    .deferToCounsel ["case.figures-checked"] := by decide

/-- A ban on every sale, which a lawyer has found lawful. -/
def ban (reasonable : Option Bool) : TransferRestriction :=
  { written := true, source := .bylaws, kind := .another (some true), adoptedOn := .ymd 2026 6 1, issuedOn := .ymd 2026 6 1,
    holderAgreed := false, noted := some true, known := none, purposeReasonable := reasonable }
example : check transferRestrictionRulings (ban none) = .deferToCounsel ["case.reasonable-restriction"] := by decide
example : check transferRestrictionRulings (ban (some false)) = .deferToCounsel ["case.reasonable-restriction"] := by decide
example : check transferRestrictionRulings (ban (some true)) = .valid := by decide
example : check transferRestrictionRulings { ban none with forTaxOrLaw := true } = .valid := by decide
/-- §202(c) lists this kind, so nobody asks for its purpose. -/
example : check transferRestrictionRulings { ban none with kind := .buySell } = .valid := by decide

/-- A suit over a wrong of 2 March 2026, by someone who had bought shares the day before. -/
def plaintiff (since : Option HoldingSinceSuit) : DerivativePlaintiff :=
  { stillHolder := some true, since, boughtOn := .ymd 2026 3 1, wrongOn := .ymd 2026 3 2, byOperationOfLaw := false,
    boardAskedOrFutile := some true }
example : check derivativePlaintiffRulings (plaintiff (some .stillHolds)) = .valid := by decide
example : check derivativePlaintiffRulings (plaintiff none) = .deferToCounsel ["case.continuous-owner"] := by decide
example : check derivativePlaintiffRulings (plaintiff (some .sold)) = .defective ["case.continuous-owner"] := by decide
example : check derivativePlaintiffRulings (plaintiff (some (.takenInMerger false false))) = .defective ["case.continuous-owner"] := by decide
example : check derivativePlaintiffRulings (plaintiff (some (.takenInMerger false none))) = .deferToCounsel ["case.continuous-owner"] := by decide
example : check derivativePlaintiffRulings (plaintiff (some (.takenInMerger true false))) = .valid := by decide
example : check derivativePlaintiffRulings (plaintiff (some (.takenInMerger false true))) = .valid := by decide

/-- A board with staggered terms: only for cause. -/
def forCause : DirectorRemoval :=
  { poll := ⟨100, 60, 0, 0⟩, cause := some true, classified := true, fairProcess := some true,
    route := .consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5, charterForbids := false } }
example : check removalRulings forCause = .valid := by decide
example : check removalRulings { forCause with fairProcess := some false } = .defective ["case.fair-removal"] := by decide
example : check removalRulings { forCause with fairProcess := none } = .deferToCounsel ["case.fair-removal"] := by decide
example : check removalRulings { forCause with fairProcess := some false, cause := none } = .deferToCounsel ["case.fair-removal"] := by decide
example : check removalRulings { forCause with fairProcess := some false, classified := false } = .defective ["case.fair-removal"] := by decide
example : check removalRulings { forCause with fairProcess := some false, cause := some false } = .valid := by decide
example : check removalRulings { forCause with fairProcess := some false, classified := false, cumulativeSeats := some 3 } =
    .defective ["case.fair-removal"] := by decide
example : check removalRulings { forCause with fairProcess := some false, classified := false, classPoll := some ⟨10, 0, 0, 0⟩ } =
    .defective ["case.fair-removal"] := by decide

/-- The bylaws say nothing on notice, and one director never heard of the meeting. -/
def unannounced : BoardMeetingCall := { noticeNeeded := none, special := some true, noticeGiven := some false, cure := .nothing }
example : check boardMeetingCallRulings unannounced = .defective ["case.special-notice"] := by decide
example : check boardMeetingCallRulings { unannounced with special := some false } = .valid := by decide
example : check boardMeetingCallRulings { unannounced with special := none } = .deferToCounsel ["case.special-notice"] := by decide
example : check boardMeetingCallRulings { unannounced with cure := .waived } = .valid := by decide
example : check boardMeetingCallRulings { unannounced with cure := .attended } = .valid := by decide
example : check boardMeetingCallRulings { unannounced with cure := .attendedToObject } = .defective ["case.special-notice"] := by decide
example : check boardMeetingCallRulings { unannounced with noticeGiven := some true } = .valid := by decide
example : check boardMeetingCallRulings { unannounced with noticeNeeded := some false } = .deferToCounsel ["case.special-notice"] := by decide

/-- A surplus, and yet no cash for the next bills. -/
def illiquid : ShareBuyback := { oneShare with position := { books with checked := some true }, staysSolvent := some false }
def terms : RedemptionTerms := { stated := true, price := 1, opens := .ymd 2026 1 1, votingSharesLeft := 1 }
example : check buybackRulings illiquid = .deferToCounsel ["case.redeem-solvent"] := by decide
example : check buybackRulings { illiquid with kind := .redemption terms } = .defective ["case.redeem-solvent"] := by decide
example : check buybackRulings { illiquid with kind := .redemption terms, staysSolvent := none } =
    .deferToCounsel ["case.redeem-solvent"] := by decide
example : check buybackRulings { illiquid with kind := .redemption terms, price := 0 } = .valid := by decide

def lastingProxy : ProxyVote :=
  { dated := .ymd 2026 1 1, votedOn := .ymd 2026 6 1, term := .openEnded, form := .signed, fromRecordHolder := true, saysIrrevocable := true }
example : check proxyRulings lastingProxy = .valid := by decide
example : check proxyRulings { lastingProxy with shares := .newOwner (some true) (some true), interest := some true } = .valid := by decide
/-- The ruling does not speak of a proxy that can be taken back, or that lacks an interest. -/
example : check proxyRulings { lastingProxy with shares := .newOwner (some true) (some true), interest := some true, saysIrrevocable := false } =
    .deferToCounsel ["case.clear-proxy"] := by decide
example : check proxyRulings { lastingProxy with shares := .newOwner (some true) (some true), interest := none } = .deferToCounsel ["case.clear-proxy"] := by decide
example : check proxyRulings { lastingProxy with shares := .newOwner (some false) none } = .defective ["case.clear-proxy"] := by decide
example : check proxyRulings { lastingProxy with shares := .newOwner none (some true) } = .deferToCounsel ["case.clear-proxy"] := by decide
/-- The court did not decide that the buyer must know of the proxy. -/
example : check proxyRulings { lastingProxy with shares := .newOwner (some true) (some false), interest := some true } = .deferToCounsel ["case.clear-proxy"] := by decide

open GovLean.Tests (goodMerger)
example : check mergerRulings goodMerger = .valid := by decide
example : check mergerRulings { goodMerger with lockedUp := true } = .deferToCounsel ["case.way-out"] := by decide

open GovLean.Tests.Deals (claim)
example : check appraisalRulings claim = .valid := by decide
example : check appraisalRulings { claim with waiver := .negotiated } = .defective ["case.appraisal-waiver"] := by decide
example : check appraisalRulings { claim with waiver := .another } = .deferToCounsel ["case.appraisal-waiver"] := by decide

example : check costsOfClaimingRulings ⟨some true, .asFarAsLawAllows⟩ = .valid := by decide
example : check costsOfClaimingRulings ⟨some false, .asFarAsLawAllows⟩ = .defective ["case.costs-won"] := by decide
example : check costsOfClaimingRulings ⟨some true, .excluded⟩ = .defective ["case.costs-promised"] := by decide
example : check costsOfClaimingRulings ⟨some true, .expressly⟩ = .valid := by decide
example : check costsOfClaimingRulings ⟨some true, .nothing⟩ = .deferToCounsel ["case.costs-promised"] := by decide
example : check costsOfClaimingRulings ⟨some true, .anotherText⟩ = .deferToCounsel ["case.costs-promised"] := by decide

open GovLean.Tests.Holders (demand)
example : check inspectionRulings { demand with aim := some .another } = .valid := by decide
example : check inspectionRulings { demand with aim := none } = .deferToCounsel ["case.credible-basis"] := by decide
example : check inspectionRulings { demand with aim := some (.wrongdoing (some true)) } = .valid := by decide
example : check inspectionRulings { demand with aim := some (.wrongdoing (some false)) } = .defective ["case.credible-basis"] := by decide
example : check inspectionRulings { demand with aim := some (.wrongdoing none) } = .deferToCounsel ["case.credible-basis"] := by decide

example : check derivativePlaintiffRulings { plaintiff (some .stillHolds) with boardAskedOrFutile := some false } =
    .defective ["case.ask-board-first"] := by decide
example : check derivativePlaintiffRulings { plaintiff (some .stillHolds) with boardAskedOrFutile := none } =
    .deferToCounsel ["case.ask-board-first"] := by decide

example : check creditorSuitRulings ⟨true, some true, some true, some true⟩ = .valid := by decide
example : check creditorSuitRulings ⟨false, some true, some true, some true⟩ = .defective ["case.creditor-for-company"] := by decide
example : check creditorSuitRulings ⟨true, some false, some true, some true⟩ = .defective ["case.creditor-insolvent"] := by decide
example : check creditorSuitRulings ⟨true, some true, some true, some false⟩ = .deferToCounsel ["case.creditor-asks-board"] := by decide
example : check creditorSuitRulings ⟨true, some true, some false, some true⟩ = .deferToCounsel ["case.still-creditor"] := by decide

end GovLean.Tests.Rulings
