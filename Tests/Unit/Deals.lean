import Tests.Unit.Controls
import GovLean.US.DE.DGCL.Deals

/-!
# Deals: controls and boundaries

For each act a lawful example, the last value that passes and the first that fails, and one-fact changes that trip exactly one
rule. All facts here are invented.
-/

namespace GovLean.Tests.Deals
open GovLean.US.DE

/-- Exactly 20 days' notice, no record date fixed. -/
def twentyDays : Meeting :=
  { recordFixed := none, noticeGiven := .ymd 2026 4 10, held := .ymd 2026 4 30, special := true, purposeStated := true }
def nineteenDays : Meeting := { twentyDays with held := .ymd 2026 4 29 }
/-- An annual meeting: §222 asks for no purpose in the notice, the deal sections do. -/
def silentAnnual : Meeting := { twentyDays with special := false, purposeStated := false }
def waivedNotice : Meeting := { nineteenDays with purposeStated := false, special := false, waivedByAll := true }

/-- 501 of 1,000 votes, at a meeting. -/
def vote : DealVote := { route := .meeting twentyDays, electorate := ⟨1000, 501, 400, 0⟩, nonvotingNotified := true }
def voteAt (m : Meeting) : DealVote := { vote with route := .meeting m }
/-- 500 of 1,000: half is not a majority, whoever stays away. -/
def halfVote : DealVote := { vote with electorate := ⟨1000, 500, 0, 0⟩ }
/-- More votes than there are. -/
def tooManyVotes : DealVote := { vote with electorate := ⟨1000, 501, 500, 0⟩ }
def bySigning (forbidden : Bool) : DealVote :=
  { vote with
    route := .consent { firstDelivered := .ymd 2026 4 1, sufficientOn := .ymd 2026 4 20, charterForbids := forbidden }
    electorate := ⟨1000, 501, 0, 0⟩ }
def badBoard : BoardAct := { goodBoard with form := .meeting 4 2 }

/-! ## §§271, 272 -/

def wholeSale : AssetSale where
  kind := .ordinary
  substantiallyAll := some true
  board := goodBoard
  resolved := .ymd 2026 3 2
  vote := some vote
  clauses := []
  closed := .ymd 2026 4 30

example : check assetSaleRules wholeSale = .valid := by decide
/-- Can we sell our assets without asking the stockholders? Not all of them. -/
example : check assetSaleRules { wholeSale with vote := none } = .defective ["271a.vote"] := by decide
example : check assetSaleRules { wholeSale with vote := none, substantiallyAll := none } = .deferToCounsel ["271a.vote"] := by
  decide
example : check assetSaleRules { wholeSale with vote := none, substantiallyAll := some false } = .valid := by decide
example : check assetSaleRules { wholeSale with vote := some halfVote } = .defective ["271a.vote"] := by decide
example : check assetSaleRules { wholeSale with vote := some tooManyVotes } = .defective ["271a.vote"] := by decide
example : check assetSaleRules { wholeSale with vote := some (bySigning false) } = .valid := by decide
example : check assetSaleRules { wholeSale with vote := some (bySigning true) } = .defective ["228a.permitted"] := by decide
/-- With the vote in hand, nobody needs to decide whether it was "substantially all". -/
example : check assetSaleRules { wholeSale with substantiallyAll := none } = .valid := by decide

example : check assetSaleRules { wholeSale with board := badBoard } = .defective ["141b.vote"] := by decide
example : check assetSaleRules { wholeSale with board := badBoard, substantiallyAll := none } =
    .deferToCounsel ["141b.vote"] := by decide
example : check assetSaleRules { wholeSale with resolved := .ymd 2026 5 1 } = .defective ["271a.board-first"] := by decide
example : check assetSaleRules { wholeSale with resolved := .ymd 2026 4 30 } = .valid := by decide
example : check assetSaleRules { wholeSale with closed := .ymd 2026 4 29 } = .defective ["271a.vote-first"] := by decide
example : check assetSaleRules { wholeSale with vote := some (voteAt nineteenDays) } = .defective ["271a.twenty-days"] := by decide
example : check assetSaleRules { wholeSale with vote := some (voteAt silentAnnual) } = .defective ["271a.notice-content"] := by
  decide
example : check assetSaleRules { wholeSale with vote := some (voteAt waivedNotice) } = .valid := by decide

/-- To one's own subsidiary: the board decides alone. But the board still decides. -/
example : check assetSaleRules { wholeSale with kind := .toOwnSubsidiary, vote := none } = .valid := by decide
example : check assetSaleRules { wholeSale with kind := .toOwnSubsidiary, vote := none, board := badBoard } =
    .defective ["141b.vote"] := by decide
/-- A pledge needs no vote. If the board turned it down, somebody else may still have had the authority: a question. -/
example : check assetSaleRules { wholeSale with kind := .pledge, vote := none } = .valid := by decide
example : check assetSaleRules { wholeSale with kind := .pledge, vote := none, board := badBoard } =
    .deferToCounsel ["141b.vote"] := by decide
/-- A sale by the lender needs neither. -/
example : check assetSaleRules { wholeSale with kind := .bySecuredParty, vote := none, board := badBoard } = .valid := by decide
/-- A vote that nobody had to take cannot spoil the sale. -/
example : check assetSaleRules { wholeSale with kind := .toOwnSubsidiary, vote := some (voteAt nineteenDays) } = .valid := by decide

def inLieu (f : ForeclosureAlternative) : AssetSale := { wholeSale with kind := .insteadOfForeclosure f, vote := none }
/-- Assets worth exactly the debt that goes away. -/
def underwater : ForeclosureAlternative :=
  { value := some 1000000, debtReduced := 1000000, pledgeLawAllows := some true, buyerInGoodFaith := none }

example : check assetSaleRules (inLieu underwater) = .valid := by decide
/-- One dollar more: the vote was needed, but a sale to a buyer in good faith stands all the same. -/
example : check assetSaleRules (inLieu { underwater with value := some 1000001 }) = .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (inLieu { underwater with value := some 1000001, buyerInGoodFaith := some true }) =
    .deferToCounsel ["271a.vote"] := by decide
/-- To a buyer in bad faith the vote counts, if the assets are worth more than the whole debt, not just than the part paid off. -/
def badBuyer (value : Nat) (total : Option Nat) : AssetSale :=
  inLieu { underwater with value := some value, totalDebt := total, buyerInGoodFaith := some false }
example : check assetSaleRules (badBuyer 1000001 (some 1000000)) = .defective ["271a.vote"] := by decide
example : check assetSaleRules (badBuyer 1000001 none) = .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (badBuyer 1000001 (some 2000000)) = .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (badBuyer 2000000 (some 2000000)) = .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (badBuyer 2000001 (some 2000000)) = .defective ["271a.vote"] := by decide
example : check assetSaleRules (inLieu { underwater with value := some 2000001, totalDebt := some 2000000 }) =
    .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (inLieu { underwater with value := none }) = .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (inLieu { underwater with pledgeLawAllows := none }) = .deferToCounsel ["271a.vote"] := by decide
example : check assetSaleRules (inLieu { underwater with pledgeLawAllows := some false }) = .defective ["271a.vote"] := by decide
example : check assetSaleRules (inLieu { underwater with value := some 0, debtReduced := 0 }) = .defective ["271a.vote"] := by
  decide
example : check assetSaleRules { inLieu { underwater with debtReduced := 0 } with substantiallyAll := some false } = .valid := by
  decide

/-- What the assets are worth no longer matters if the pledge forbids the sale, or if they are a minor part. -/
example : check assetSaleRules (inLieu { underwater with value := none, pledgeLawAllows := some false }) =
    .defective ["271a.vote"] := by decide
example : check assetSaleRules { inLieu { underwater with value := none } with substantiallyAll := some false } = .valid := by decide

/-- The preferred stock has a veto: a majority of its 100 votes. -/
def veto (yes : Nat) (since : Day) (names : Bool) : SaleClause :=
  { vote := { needed := .majority, poll := ⟨100, yes, 0, 0⟩ }, effective := since, namesSecuredSales := names }

example : check assetSaleRules { wholeSale with clauses := [veto 51 (.ymd 2024 1 1) false] } = .valid := by decide
example : check assetSaleRules { wholeSale with clauses := [veto 50 (.ymd 2024 1 1) false] } =
    .defective ["102b4.sale-vote"] := by decide
/-- The veto holds where the statute asks for no vote. -/
example : check assetSaleRules { wholeSale with kind := .toOwnSubsidiary, vote := none, clauses := [veto 50 (.ymd 2024 1 1) false] } =
    .defective ["102b4.sale-vote"] := by decide
example : check assetSaleRules { wholeSale with kind := .pledge, vote := none, clauses := [veto 50 (.ymd 2024 1 1) false] } =
    .defective ["102b4.sale-vote"] := by decide
/-- And the form of the vote then matters. -/
example : check assetSaleRules { wholeSale with kind := .toOwnSubsidiary, vote := some (bySigning true),
                                                clauses := [veto 51 (.ymd 2024 1 1) false] } =
    .defective ["228a.permitted"] := by decide
/-- Unless the lender sells: a clause from August 1, 2023 on must then say so expressly (§272(d)). -/
example : check assetSaleRules { wholeSale with kind := .bySecuredParty, vote := none, clauses := [veto 50 (.ymd 2023 8 1) false] } =
    .valid := by decide
example : check assetSaleRules { wholeSale with kind := .bySecuredParty, vote := none, clauses := [veto 50 (.ymd 2023 7 31) false] } =
    .defective ["102b4.sale-vote"] := by decide
example : check assetSaleRules { wholeSale with kind := .bySecuredParty, vote := none, clauses := [veto 50 (.ymd 2023 8 1) true] } =
    .defective ["102b4.sale-vote"] := by decide
example : check assetSaleRules { inLieu underwater with clauses := [veto 50 (.ymd 2023 8 1) false] } = .valid := by decide
example : check assetSaleRules { inLieu { underwater with value := none } with clauses := [veto 50 (.ymd 2023 8 1) false] } =
    .deferToCounsel ["271a.vote", "102b4.sale-vote"] := by decide
/-- Nobody knows yet whether a vote was needed, so a flaw in its form is a question too. -/
example : check assetSaleRules { inLieu { underwater with value := none } with vote := some (bySigning true) } =
    .deferToCounsel ["228a.permitted"] := by decide
example : check assetSaleRules { inLieu { underwater with value := none } with
    substantiallyAll := some false, vote := some (bySigning true), clauses := [veto 51 (.ymd 2023 8 1) false] } =
    .deferToCounsel ["228a.permitted"] := by decide

/-! ## §266: can we become an LLC, or move to another state? -/

/-- Into an LLC of another state. -/
def toLLC : Exit where
  board := goodBoard
  resolved := .ymd 2026 3 2
  namesDestination := true
  recommendsApproval := true
  planLeftOut := false
  sharesIssued := true
  vote := some vote
  newGeneralPartners := 0
  approvingGeneralPartners := 0
  charterVote := none
  charterClassVotes := []
  incorporated := .ymd 2021 6 1
  mergerClauses := []
  filed := .ymd 2026 4 30
  leavesDelaware := some true
  agreesToBeSued := some true

example : check entityConversionRules toLLC = .valid := by decide
example : check entityConversionRules { toLLC with agreesToBeSued := some false } = .defective ["266c5.service"] := by decide
example : check entityConversionRules { toLLC with agreesToBeSued := none } = .deferToCounsel ["266c5.service"] := by decide
/-- A Delaware LLC promises nothing. -/
example : check entityConversionRules { toLLC with agreesToBeSued := some false, leavesDelaware := some false } = .valid := by decide
example : check entityConversionRules { toLLC with agreesToBeSued := some false, leavesDelaware := none } =
    .deferToCounsel ["266c5.service"] := by decide
example : check entityConversionRules { toLLC with board := badBoard } = .defective ["141b.vote"] := by decide
example : check entityConversionRules { toLLC with namesDestination := false } = .defective ["266b.resolution"] := by decide
example : check entityConversionRules { toLLC with recommendsApproval := false } = .defective ["266b.resolution"] := by decide
example : check entityConversionRules { toLLC with planLeftOut := true } = .defective ["266b.plan"] := by decide
example : check entityConversionRules { toLLC with outsideFactsClear := some false } = .defective ["266l.outside-facts"] := by decide
example : check entityConversionRules { toLLC with outsideFactsClear := none } = .deferToCounsel ["266l.outside-facts"] := by decide
example : check foreignTransferRules ⟨{ toLLC with outsideFactsClear := some false }, true, false, false⟩ = .defective ["390j.outside-facts"] := by decide
example : check entityConversionRules { toLLC with vote := none } = .defective ["266b.vote"] := by decide
example : check entityConversionRules { toLLC with vote := some halfVote } = .defective ["266b.vote"] := by decide
/-- No stock issued yet: the board alone. -/
example : check entityConversionRules { toLLC with vote := none, sharesIssued := false, recommendsApproval := false } = .valid := by decide
/-- A vote that nobody had to take cannot spoil the move, whatever its flaws. -/
def needless (v : DealVote) : Exit :=
  { toLLC with
    sharesIssued := false, vote := some v, charterVote := some (.atLeast 9 10)
    charterClassVotes := [{ needed := .majority, poll := ⟨100, 0, 0, 0⟩ }] }
example : check entityConversionRules (needless vote) = .valid := by decide
example : check entityConversionRules (needless (voteAt nineteenDays)) = .valid := by decide
example : check entityConversionRules (needless { voteAt silentAnnual with nonvotingNotified := false }) = .valid := by decide
example : check entityConversionRules (needless (bySigning true)) = .valid := by decide
example : check entityConversionRules { needless vote with resolved := .ymd 2026 4 11 } = .valid := by decide
example : check entityConversionRules { toLLC with vote := none, sharesIssued := false, filed := .ymd 2026 3 1 } =
    .defective ["266b.order"] := by decide
example : check entityConversionRules { toLLC with filed := .ymd 2026 4 29 } = .defective ["266b.order"] := by decide
/-- The board decided after the notice, but before the meeting: the statute does not say. -/
example : check entityConversionRules { toLLC with resolved := .ymd 2026 4 11 } = .deferToCounsel ["266b.order"] := by decide
example : check entityConversionRules { toLLC with resolved := .ymd 2026 4 10 } = .valid := by decide
example : check entityConversionRules { toLLC with resolved := .ymd 2026 4 21, vote := some (bySigning false) } =
    .defective ["266b.order"] := by decide
example : check entityConversionRules { toLLC with vote := some (bySigning true) } = .defective ["228a.permitted"] := by decide
example : check entityConversionRules { toLLC with vote := some (voteAt nineteenDays) } = .defective ["266b.twenty-days"] := by decide
example : check entityConversionRules { toLLC with vote := some (voteAt silentAnnual) } = .defective ["266b.purpose"] := by decide
example : check entityConversionRules { toLLC with vote := some { vote with nonvotingNotified := false } } =
    .defective ["266b.nonvoting"] := by decide
example : check entityConversionRules { toLLC with vote := some { voteAt waivedNotice with nonvotingNotified := false } } = .valid := by
  decide
/-- Into a partnership: both holders who become general partners must agree. -/
example : check entityConversionRules { toLLC with newGeneralPartners := 2, approvingGeneralPartners := 2 } = .valid := by decide
example : check entityConversionRules { toLLC with newGeneralPartners := 2, approvingGeneralPartners := 1 } =
    .defective ["266b.general-partners"] := by decide
/-- The charter asks for half of all votes, then for 60%. -/
example : check entityConversionRules { toLLC with charterVote := some (.atLeast 1 2) } = .valid := by decide
example : check entityConversionRules { toLLC with charterVote := some (.atLeast 3 5) } = .defective ["102b4.conversion-vote"] := by decide
example : check entityConversionRules { toLLC with charterClassVotes := [{ needed := .majority, poll := ⟨100, 50, 0, 0⟩ }] } =
    .defective ["102b4.conversion-vote"] := by decide

/-- A preferred stock veto on mergers, in a charter; it says nothing about conversions. -/
def mergerVeto (met : Option Bool) : MergerClause := { agreementSince := none, saysOtherwise := false, met }

example : check entityConversionRules { toLLC with mergerClauses := [mergerVeto (some true)] } = .valid := by decide
example : check entityConversionRules { toLLC with mergerClauses := [mergerVeto (some false)] } =
    .defective ["266k.merger-clauses"] := by decide
example : check entityConversionRules { toLLC with mergerClauses := [mergerVeto none] } =
    .deferToCounsel ["266k.merger-clauses"] := by decide
example : check entityConversionRules { toLLC with mergerClauses := [{ mergerVeto (some false) with saysOtherwise := true }] } =
    .valid := by decide
/-- Incorporated the day before August 1, 2022, and on that day. -/
example : check entityConversionRules { toLLC with incorporated := .ymd 2022 7 31, mergerClauses := [mergerVeto (some false)] } =
    .defective ["266k.merger-clauses"] := by decide
example : check entityConversionRules { toLLC with incorporated := .ymd 2022 8 1, mergerClauses := [mergerVeto (some false)] } =
    .valid := by decide
/-- The same veto in a stockholder agreement: a broken contract, whose effect on the conversion is a question. -/
example : check entityConversionRules { toLLC with mergerClauses := [{ mergerVeto (some false) with agreementSince := some (.ymd 2022 8 1) }] } =
    .deferToCounsel ["266k.merger-clauses"] := by decide
example : check entityConversionRules { toLLC with mergerClauses := [{ mergerVeto (some false) with agreementSince := some (.ymd 2022 8 2) }] } =
    .valid := by decide

/-! ## §390: can we move the company to another country? -/

def toCayman : ForeignTransfer where
  exit := toLLC
  abroad := true
  staysInDelaware := false
  resolutionSaysStays := false

def transferOf (e : Exit) : ForeignTransfer := { toCayman with exit := e }

example : check foreignTransferRules toCayman = .valid := by decide
example : check foreignTransferRules { toCayman with abroad := false } = .defective ["390a.abroad"] := by decide
example : check foreignTransferRules { toCayman with staysInDelaware := true } = .defective ["390b.stays"] := by decide
example : check foreignTransferRules { toCayman with staysInDelaware := true, resolutionSaysStays := true } = .valid := by decide
/-- Leaving for good, the corporation agrees to be sued in Delaware; staying, it need not. -/
example : check foreignTransferRules (transferOf { toLLC with agreesToBeSued := some false }) = .defective ["390b5.service"] := by
  decide
example : check foreignTransferRules (transferOf { toLLC with agreesToBeSued := none, leavesDelaware := none }) =
    .deferToCounsel ["390b5.service"] := by decide
example : check foreignTransferRules { transferOf { toLLC with agreesToBeSued := some false } with
    staysInDelaware := true, resolutionSaysStays := true } = .valid := by decide
example : check foreignTransferRules (transferOf { toLLC with namesDestination := false }) = .defective ["390b.resolution"] := by
  decide
example : check foreignTransferRules (transferOf { toLLC with planLeftOut := true }) = .defective ["390b.plan"] := by decide
example : check foreignTransferRules (transferOf { toLLC with filed := .ymd 2026 4 29 }) = .defective ["390b.order"] := by decide
example : check foreignTransferRules (transferOf { toLLC with vote := none }) = .defective ["390b.vote"] := by decide
example : check foreignTransferRules (transferOf { toLLC with vote := none, sharesIssued := false }) = .valid := by decide
example : check foreignTransferRules (transferOf { toLLC with vote := some (voteAt nineteenDays) }) =
    .defective ["390b.twenty-days"] := by decide
example : check foreignTransferRules (transferOf { toLLC with vote := some (voteAt silentAnnual) }) =
    .defective ["390b.purpose"] := by decide
example : check foreignTransferRules (transferOf { toLLC with vote := some { vote with nonvotingNotified := false } }) =
    .defective ["390b.nonvoting"] := by decide
example : check foreignTransferRules (transferOf { toLLC with newGeneralPartners := 1 }) = .defective ["390b.general-partners"] := by
  decide
example : check foreignTransferRules (transferOf { toLLC with charterVote := some (.atLeast 3 5) }) =
    .defective ["102b4.transfer-vote"] := by decide
/-- For transfers the line is one year later: August 1, 2023. -/
example : check foreignTransferRules (transferOf { toLLC with incorporated := .ymd 2023 7 31, mergerClauses := [mergerVeto (some false)] }) =
    .defective ["390k.merger-clauses"] := by decide
example : check foreignTransferRules (transferOf { toLLC with incorporated := .ymd 2023 8 1, mergerClauses := [mergerVeto (some false)] }) =
    .valid := by decide

/-! ## §§265, 388: our LLC becomes a Delaware corporation -/

def fromLLC : Arrival where
  approvedAtHome := some true
  approvedOn := .ymd 2026 3 2
  charterSameApproval := true
  filedTogether := true
  signedByAuthorized := true
  effective := .ymd 2026 3 3

example : check toDelawareRules fromLLC = .valid := by decide
example : check toDelawareRules { fromLLC with approvedAtHome := some false } = .defective ["265h.approval"] := by decide
example : check toDelawareRules { fromLLC with approvedAtHome := none } = .deferToCounsel ["265h.approval"] := by decide
example : check toDelawareRules { fromLLC with effective := .ymd 2026 3 2 } = .deferToCounsel ["265h.before"] := by decide
example : check toDelawareRules { fromLLC with effective := .ymd 2026 3 1 } = .defective ["265h.before"] := by decide
example : check toDelawareRules { fromLLC with charterSameApproval := false } = .defective ["265h.charter"] := by decide
example : check toDelawareRules { fromLLC with filedTogether := false } = .defective ["265b.together"] := by decide
/-- The manager adds an option plan to the plan of conversion, although the LLC agreement asks the members. -/
example : check toDelawareRules { fromLLC with planStepsApproved := some false } = .defective ["265k.plan-steps"] := by decide
example : check toDelawareRules { fromLLC with planStepsApproved := none } = .deferToCounsel ["265k.plan-steps"] := by decide
example : check toDelawareRules { fromLLC with outsideFactsClear := some false } = .defective ["265k.outside-facts"] := by decide
example : check toDelawareRules { fromLLC with outsideFactsClear := none } = .deferToCounsel ["265k.outside-facts"] := by decide
example : check domesticationRules { fromLLC with fromAbroad := some true, planStepsApproved := some false, outsideFactsClear := some false } =
    .defective ["388l.plan-steps", "388l.outside-facts"] := by decide
example : check toDelawareRules { fromLLC with signedByAuthorized := false } = .defective ["265i.signed"] := by decide

def fromParis : Arrival := { fromLLC with fromAbroad := some true }
example : check domesticationRules fromParis = .valid := by decide
example : check domesticationRules { fromLLC with fromAbroad := some false } = .defective ["388b.from-abroad"] := by decide
example : check domesticationRules fromLLC = .deferToCounsel ["388b.from-abroad"] := by decide
example : check domesticationRules { fromParis with approvedAtHome := some false } = .defective ["388h.approval"] := by decide
example : check domesticationRules { fromParis with effective := .ymd 2026 3 1 } = .defective ["388h.before"] := by decide
example : check domesticationRules { fromParis with charterSameApproval := false } = .defective ["388h.charter"] := by decide
example : check domesticationRules { fromParis with filedTogether := false } = .defective ["388b.together"] := by decide
example : check domesticationRules { fromParis with signedByAuthorized := false } = .defective ["388g.signed"] := by decide

/-! ## §251(b), §252: the agreement, and mergers with other entities -/

def papers : MergerPapers where
  consolidation := false
  statesTerms := true
  statesHow := true
  survivorDelawareCorp := true
  coversCharter := true
  allSharesExchanged := false
  statesShareTreatment := true
  outsideFacts := false
  outsideFactsClear := none
  signedByAuthorized := true
  nonvotingNotified := true

example : check mergerPaperRules papers = .valid := by decide
example : check mergerPaperRules { papers with statesTerms := false } = .defective ["251b1.terms"] := by decide
example : check mergerPaperRules { papers with statesHow := false } = .defective ["251b2.how"] := by decide
example : check mergerPaperRules { papers with coversCharter := false } = .defective ["251b3.survivor-charter"] := by decide
/-- A buyout of every share (§268(a)), or a survivor that is no Delaware corporation: nothing to say about its charter. -/
example : check mergerPaperRules { papers with coversCharter := false, allSharesExchanged := true } = .valid := by decide
example : check mergerPaperRules { papers with coversCharter := false, survivorDelawareCorp := false } = .valid := by decide
example : check mergerPaperRules { papers with coversCharter := false, consolidation := true, allSharesExchanged := true } =
    .defective ["251b4.new-charter"] := by decide
example : check mergerPaperRules { papers with coversCharter := false, consolidation := true, survivorDelawareCorp := false } =
    .valid := by decide
example : check mergerPaperRules { papers with statesShareTreatment := false } = .defective ["251b5.shares"] := by decide
example : check mergerPaperRules { papers with outsideFacts := true } = .deferToCounsel ["251b.outside-facts"] := by decide
example : check mergerPaperRules { papers with outsideFacts := true, outsideFactsClear := some true } = .valid := by decide
example : check mergerPaperRules { papers with outsideFacts := true, outsideFactsClear := some false } =
    .defective ["251b.outside-facts"] := by decide
example : check mergerPaperRules { papers with signedByAuthorized := false } = .defective ["251b.signed"] := by decide
example : check mergerPaperRules { papers with nonvotingNotified := false } = .defective ["251c.nonvoting"] := by decide

/-- Into an LLC from another state. -/
def intoLLC : CrossMerger where
  approval := .voted goodMerger
  papers := { papers with survivorDelawareCorp := false, coversCharter := false }
  otherLawAllows := some true
  otherSideApproved := some true
  otherLawTerms := some true
  survivorElsewhere := true
  agreesToBeSued := true
  newGeneralPartners := 0
  approvingGeneralPartners := 0

example : check crossMergerRules intoLLC = .valid := by decide
/-- The Delaware side is approved as in any merger. -/
example : check crossMergerRules { intoLLC with approval := .voted { goodMerger with electorate := ⟨1000, 500, 0, 0⟩ } } =
    .defective ["251c.majority"] := by decide
example : check crossMergerRules { intoLLC with papers := { intoLLC.papers with statesTerms := false } } =
    .defective ["251b1.terms"] := by decide
example : check crossMergerRules { intoLLC with otherLawAllows := some false } = .defective ["252a.other-law-allows"] := by decide
example : check crossMergerRules { intoLLC with otherLawAllows := none } = .deferToCounsel ["252a.other-law-allows"] := by decide
example : check crossMergerRules { intoLLC with otherLawTerms := some false } = .defective ["252b7.other-law-terms"] := by decide
example : check crossMergerRules { intoLLC with otherLawTerms := none } = .deferToCounsel ["252b7.other-law-terms"] := by decide
example : check crossMergerRules { intoLLC with otherSideApproved := some false } = .defective ["252c.other-side"] := by decide
example : check crossMergerRules { intoLLC with otherSideApproved := none } = .deferToCounsel ["252c.other-side"] := by decide
example : check crossMergerRules { intoLLC with agreesToBeSued := false } = .defective ["252d.service"] := by decide
example : check crossMergerRules { intoLLC with agreesToBeSued := false, survivorElsewhere := false } = .valid := by decide
example : check crossMergerRules { intoLLC with newGeneralPartners := 1, approvingGeneralPartners := 1 } = .valid := by decide
example : check crossMergerRules { intoLLC with newGeneralPartners := 1 } = .defective ["263c.general-partners"] := by decide

/-- With an LLC, a new corporation has to be a Delaware one. Two corporations that form one in a third state: the law only says "may". -/
example : check crossMergerRules { intoLLC with survivorAllowed := some false } = .defective ["252a.survivor"] := by decide
example : check crossMergerRules { intoLLC with survivorAllowed := none } = .deferToCounsel ["252a.survivor"] := by decide

/-- A charity from another state merges into our stock corporation, or ours into the charity. -/
def intoUs (keeps : Option Bool) : CrossMerger :=
  { intoLLC with papers, survivorElsewhere := false, agreesToBeSued := false, otherIsCharity := true, otherKeepsCharity := keeps }
example : check crossMergerRules (intoUs (some true)) = .valid := by decide
example : check crossMergerRules (intoUs none) = .deferToCounsel ["258d.charity"] := by decide
example : check crossMergerRules (intoUs (some false)) = .defective ["258d.charity"] := by decide
example : check crossMergerRules { intoUs (some false) with otherIsCharity := false } = .valid := by decide
example : check crossMergerRules { intoLLC with otherIsCharity := true } = .valid := by decide
example : check crossMergerRules { intoLLC with otherIsCharity := true, otherKeepsCharity := some false } = .valid := by decide
/-- Both become a new stock corporation: the statute speaks only of a merger. -/
example : check crossMergerRules { intoUs (some false) with papers := { papers with consolidation := true } } =
    .deferToCounsel ["258d.charity"] := by decide

/-- Holders without a vote were told nothing: harmless if everybody waived notice, or if there was no meeting. -/
def untold (route : Route) : CrossMerger :=
  { intoLLC with approval := .voted { goodMerger with route }, papers := { intoLLC.papers with nonvotingNotified := false } }
example : check crossMergerRules (untold goodMerger.route) = .defective ["251c.nonvoting"] := by decide
example : check crossMergerRules (untold (.meeting { twentyDays with waivedByAll := true })) = .valid := by decide
example : check crossMergerRules (untold (.consent { firstDelivered := .ymd 2026 4 1, sufficientOn := .ymd 2026 4 20,
                                                     charterForbids := false })) = .valid := by decide

/-- A company from another state merges into ours, which issues little stock: no vote (§251(f)). -/
def small : SmallMerger :=
  { shell with
    noSharesIssued := false, amendsCharter := false, sharesUnchanged := true, commonOutstandingBefore := 1000, commonIssued := 200 }
def takesIn : CrossMerger :=
  { intoLLC with approval := .withoutVote small, papers, survivorElsewhere := false, agreesToBeSued := false }
example : check crossMergerRules takesIn = .valid := by decide
example : check crossMergerRules { takesIn with papers := { papers with nonvotingNotified := false } } = .valid := by decide
example : check crossMergerRules { takesIn with approval := .withoutVote { small with board := badBoard } } =
    .defective ["141b.vote"] := by decide
example : check crossMergerRules { takesIn with approval := .withoutVote { small with amendsCharter := true } } =
    .defective ["251f.1"] := by decide
example : check crossMergerRules { takesIn with approval := .withoutVote { small with commonIssued := 201 } } =
    .defective ["251f.3"] := by decide
/-- What the agreement says of the survivor counts, whatever is entered in the inner form. -/
example : check crossMergerRules { takesIn with approval := .withoutVote { small with survives := some false } } = .valid := by decide
/-- If ours is the one that disappears, or a new corporation is formed, its stockholders vote, unless it has none. -/
example : check crossMergerRules { takesIn with papers := intoLLC.papers } = .defective ["251f.survives"] := by decide
example : check crossMergerRules { takesIn with papers := { papers with consolidation := true } } =
    .defective ["251f.survives"] := by decide
example : check crossMergerRules { takesIn with papers := intoLLC.papers,
                                                approval := .withoutVote { small with noSharesIssued := true } } =
    .valid := by decide

/-! ## §251(d): the price changes after the vote -/

def harmlessFix : MergerRevision where
  board := goodBoard
  change := .amend false false (some false)
  otherBoardsApproved := some true
  agreementAllows := true
  decided := .ymd 2026 5 1
  effective := some (.ymd 2026 5 2)
  alreadyVoted := true
  allSharesExchanged := some false
  alreadyFiled := some false

example : check mergerRevisionRules harmlessFix = .valid := by decide
example : check mergerRevisionRules { harmlessFix with board := badBoard } = .defective ["141b.vote"] := by decide
example : check mergerRevisionRules { harmlessFix with agreementAllows := false } = .defective ["251d.allowed"] := by decide
/-- Before any vote, may the parties simply agree on it? The statute does not say. -/
example : check mergerRevisionRules { harmlessFix with agreementAllows := false, alreadyVoted := false } =
    .deferToCounsel ["251d.allowed"] := by decide
/-- One party cannot amend the agreement alone. It can end it alone. -/
example : check mergerRevisionRules { harmlessFix with otherBoardsApproved := some false } = .defective ["251d.all-boards"] := by
  decide
example : check mergerRevisionRules { harmlessFix with otherBoardsApproved := none } = .deferToCounsel ["251d.all-boards"] := by
  decide
example : check mergerRevisionRules { harmlessFix with change := .terminate, otherBoardsApproved := some false } = .valid := by
  decide
/-- Once the papers are filed, the change is filed too. -/
def afterFiling (change : AgreementChange) (changeFiled : Option Bool) : MergerRevision :=
  { harmlessFix with change, alreadyFiled := some true, changeFiled }
example : check mergerRevisionRules (afterFiling .terminate (some true)) = .valid := by decide
example : check mergerRevisionRules (afterFiling .terminate (some false)) = .defective ["251d.termination-filed"] := by decide
example : check mergerRevisionRules (afterFiling .terminate none) = .deferToCounsel ["251d.termination-filed"] := by decide
example : check mergerRevisionRules (afterFiling harmlessFix.change (some true)) = .valid := by decide
example : check mergerRevisionRules (afterFiling harmlessFix.change (some false)) =
    .deferToCounsel ["251d.amendment-filed"] := by decide
/-- Nobody said whether they were. -/
example : check mergerRevisionRules { harmlessFix with alreadyFiled := none } = .deferToCounsel ["251d.amendment-filed"] := by
  decide
example : check mergerRevisionRules { harmlessFix with change := .terminate, alreadyFiled := none } =
    .deferToCounsel ["251d.termination-filed"] := by decide
example : check mergerRevisionRules { harmlessFix with alreadyFiled := none, changeFiled := some true } = .valid := by decide
example : check mergerRevisionRules { harmlessFix with effective := none } = .valid := by decide
example : check mergerRevisionRules { harmlessFix with effective := some (.ymd 2026 5 1) } = .deferToCounsel ["251d.in-time"] := by
  decide
example : check mergerRevisionRules { harmlessFix with effective := some (.ymd 2026 4 30) } = .defective ["251d.in-time"] := by decide
/-- Even a higher price needs a new vote. -/
example : check mergerRevisionRules { harmlessFix with change := .amend true false (some false) } = .defective ["251d1.price"] := by
  decide
example : check mergerRevisionRules { harmlessFix with change := .amend false true (some false) } =
    .defective ["251d2.charter"] := by decide
example : check mergerRevisionRules { harmlessFix with change := .amend false true (some false), allSharesExchanged := some true } =
    .valid := by decide
/-- Bought out for one party, not for another that votes too: a question. -/
example : check mergerRevisionRules { harmlessFix with change := .amend false true (some false), allSharesExchanged := none } =
    .deferToCounsel ["251d2.charter"] := by decide
/-- A new charter after a full buyout is no amendment (§268(a)), so one party may decide it, with no clause in the agreement. -/
def oneSided (change : AgreementChange) (exchanged : Option Bool) : MergerRevision :=
  { harmlessFix with change, otherBoardsApproved := some false, agreementAllows := false, allSharesExchanged := exchanged }
example : check mergerRevisionRules (oneSided (.amend false true (some false)) (some true)) =
    .deferToCounsel ["251d.allowed", "251d.all-boards"] := by decide
example : check mergerRevisionRules (oneSided (.amend false true none) (some true)) =
    .deferToCounsel ["251d.allowed", "251d.all-boards", "251d3.adverse"] := by decide
example : check mergerRevisionRules (oneSided (.amend false true (some false)) none) =
    .deferToCounsel ["251d.allowed", "251d.all-boards", "251d2.charter"] := by decide
example : check mergerRevisionRules (oneSided (.amend false true (some false)) (some false)) =
    .defective ["251d.allowed", "251d.all-boards", "251d2.charter"] := by decide
/-- Not if something else changes with it, or instead of it. -/
example : check mergerRevisionRules (oneSided (.amend false true (some true)) (some true)) =
    .defective ["251d.allowed", "251d.all-boards", "251d3.adverse"] := by decide
example : check mergerRevisionRules (oneSided (.amend true true (some false)) (some true)) =
    .defective ["251d.allowed", "251d.all-boards", "251d1.price"] := by decide
example : check mergerRevisionRules (oneSided harmlessFix.change (some true)) =
    .defective ["251d.allowed", "251d.all-boards"] := by decide
example : check mergerRevisionRules { oneSided .terminate (some true) with otherBoardsApproved := none } =
    .defective ["251d.allowed"] := by decide
example : check mergerRevisionRules { harmlessFix with change := .amend false false (some true) } =
    .defective ["251d3.adverse"] := by decide
example : check mergerRevisionRules { harmlessFix with change := .amend false false none } =
    .deferToCounsel ["251d3.adverse"] := by decide
/-- Before the vote the boards may change everything; and they may call the deal off after it. -/
example : check mergerRevisionRules { harmlessFix with change := .amend true true (some true), alreadyVoted := false } = .valid := by
  decide
example : check mergerRevisionRules { harmlessFix with change := .terminate } = .valid := by decide

/-! ## §251(g): a holding company -/

def reorganization : HoldingReorganization where
  board := goodBoard
  resolved := .ymd 2026 3 2
  filed := .ymd 2026 3 2
  declaresAdvisable := true
  agreementFinal := some true
  charterRequiresVote := false
  onlyOwnSubsidiary := true
  sharesIdentical := true
  allDelaware := true
  holdingWasOwn := true
  documentsIdentical := true
  becomesSubsidiary := true
  directorsSame := true
  keepsVotes := true
  survivorIsCorporation := true
  boardWithDuties := false
  boardFoundTaxFree := true

example : check holdingRules reorganization = .valid := by decide
example : check holdingRules { reorganization with board := badBoard } = .defective ["141b.vote"] := by decide
example : check holdingRules { reorganization with declaresAdvisable := false, ratifiedBeforeEffective := some false } = .defective ["251g.advisable"] := by decide
example : check holdingRules { reorganization with filed := .ymd 2026 3 1, ratifiedBeforeEffective := some false } =
    .defective ["251g.advisable"] := by decide
/-- Not knowing whether the board ratified it later is a question. -/
example : check holdingRules { reorganization with filed := .ymd 2026 3 1 } = .deferToCounsel ["251g.advisable"] := by decide
/-- A ratification leaves a late approval open, and a missing declaration of advisability too. -/
example : check holdingRules { reorganization with filed := .ymd 2026 3 1, ratifiedBeforeEffective := some true } =
    .deferToCounsel ["251g.advisable"] := by decide
example : check holdingRules { reorganization with declaresAdvisable := false, ratifiedBeforeEffective := some true } =
    .deferToCounsel ["251g.advisable"] := by decide
example : check holdingRules { reorganization with agreementFinal := none } = .deferToCounsel ["251g.final-form"] := by decide
example : check holdingRules { reorganization with agreementFinal := some false } = .deferToCounsel ["251g.final-form"] := by decide
example : check holdingRules { reorganization with agreementFinal := some false, ratifiedBeforeEffective := some false } =
    .defective ["251g.final-form"] := by decide
example : check holdingRules { reorganization with agreementFinal := some false, ratifiedBeforeEffective := some true } = .valid := by
  decide
example : check holdingRules { reorganization with charterRequiresVote := true } = .defective ["251g.charter"] := by decide
example : check holdingRules { reorganization with onlyOwnSubsidiary := false } = .defective ["251g1.parties"] := by decide
example : check holdingRules { reorganization with sharesIdentical := false } = .defective ["251g2.same-shares"] := by decide
example : check holdingRules { reorganization with allDelaware := false } = .defective ["251g3.delaware"] := by decide
example : check holdingRules { reorganization with documentsIdentical := false } = .defective ["251g4.same-documents"] := by decide
example : check holdingRules { reorganization with becomesSubsidiary := false } = .defective ["251g5.subsidiary"] := by decide
example : check holdingRules { reorganization with directorsSame := false } = .defective ["251g6.directors"] := by decide
example : check holdingRules { reorganization with keepsVotes := false } = .defective ["251g7a.votes"] := by decide
/-- The survivor is an LLC: managers with duties, and changes of its documents that belong in a charter need the holding company's stockholders. -/
def intoOwnLLC : HoldingReorganization :=
  { reorganization with survivorIsCorporation := false, boardWithDuties := true, llcChangesNeedVote := some true }
example : check holdingRules intoOwnLLC = .valid := by decide
example : check holdingRules { intoOwnLLC with boardWithDuties := false } = .defective ["251g7b.duties"] := by decide
example : check holdingRules { intoOwnLLC with llcChangesNeedVote := some false } = .defective ["251g7a.llc-changes"] := by decide
example : check holdingRules { intoOwnLLC with llcChangesNeedVote := none } = .deferToCounsel ["251g7a.llc-changes"] := by decide
example : check holdingRules { reorganization with llcChangesNeedVote := some false } = .valid := by decide
example : check holdingRules { reorganization with boardFoundTaxFree := false } = .defective ["251g8.tax"] := by decide
example : check holdingRules { reorganization with holdingWasOwn := false } = .defective ["251g.holding"] := by decide

/-! ## §251(h): a tender offer first -/

/-- 400 tendered, 100 owned before, 1 to be rolled over: 501 of 1,000. -/
def tender : TenderMerger where
  board := goodBoard
  declaresAdvisable := true
  agreementFinal := some true
  resolved := .ymd 2026 3 2
  listed := false
  recordHolders := 2001
  charterRequiresVote := false
  agreementNamesRoute := true
  agreementSaysPrompt := true
  buyerIsCorporation := true
  offerForAll := true
  stock := ⟨1000, 400, 100, 1⟩
  charterVote := none
  classes := []
  buyerMerges := true
  samePrice := true
  offerClosed := .ymd 2026 4 10
  filed := .ymd 2026 4 10

example : check tenderMergerRules tender = .valid := by decide
example : check tenderMergerRules { tender with board := badBoard } = .defective ["141b.vote"] := by decide
example : check tenderMergerRules { tender with declaresAdvisable := false, ratifiedBeforeEffective := some false } = .defective ["251h.advisable"] := by decide
example : check tenderMergerRules { tender with resolved := .ymd 2026 4 11, ratifiedBeforeEffective := some false } =
    .defective ["251h.advisable"] := by decide
/-- Not knowing whether the board ratified it later is a question. -/
example : check tenderMergerRules { tender with resolved := .ymd 2026 4 11 } = .deferToCounsel ["251h.advisable"] := by decide
/-- A ratification leaves a late approval open, and a missing declaration of advisability too. -/
example : check tenderMergerRules { tender with resolved := .ymd 2026 4 11, ratifiedBeforeEffective := some true } =
    .deferToCounsel ["251h.advisable"] := by decide
example : check tenderMergerRules { tender with declaresAdvisable := false, ratifiedBeforeEffective := some true } =
    .deferToCounsel ["251h.advisable"] := by decide
example : check tenderMergerRules { tender with resolved := .ymd 2026 4 10 } = .valid := by decide
example : check tenderMergerRules { tender with agreementFinal := none } = .deferToCounsel ["251h.final-form"] := by decide
example : check tenderMergerRules { tender with agreementFinal := some false } = .deferToCounsel ["251h.final-form"] := by decide
example : check tenderMergerRules { tender with agreementFinal := some false, ratifiedBeforeEffective := some false } =
    .defective ["251h.final-form"] := by decide
example : check tenderMergerRules { tender with agreementFinal := some false, ratifiedBeforeEffective := some true } = .valid := by
  decide
/-- A startup cannot use this way: exactly 2,000 holders are not enough. -/
example : check tenderMergerRules { tender with recordHolders := 2000 } = .defective ["251h.public"] := by decide
example : check tenderMergerRules { tender with recordHolders := 5, listed := true } = .valid := by decide
example : check tenderMergerRules { tender with charterRequiresVote := true } = .defective ["251h.charter"] := by decide
example : check tenderMergerRules { tender with agreementNamesRoute := false } = .defective ["251h1.agreement"] := by decide
example : check tenderMergerRules { tender with agreementSaysPrompt := false } = .defective ["251h1.agreement"] := by decide
example : check tenderMergerRules { tender with buyerIsCorporation := false } = .defective ["251h2.offer"] := by decide
example : check tenderMergerRules { tender with offerForAll := false } = .defective ["251h2.offer"] := by decide
example : check tenderMergerRules { tender with stock := ⟨1000, 399, 100, 1⟩ } = .defective ["251h3.enough"] := by decide
example : check tenderMergerRules { tender with stock := ⟨1000, 400, 100, 0⟩ } = .defective ["251h3.enough"] := by decide
example : check tenderMergerRules { tender with stock := ⟨1000, 400, 99, 1⟩ } = .defective ["251h3.enough"] := by decide
example : check tenderMergerRules { tender with stock := ⟨1000, 900, 100, 1⟩ } = .defective ["251h3.enough"] := by decide
example : check tenderMergerRules { tender with stock := ⟨0, 0, 0, 0⟩ } = .defective ["251h3.enough"] := by decide
example : check tenderMergerRules { tender with charterVote := some (.atLeast 501 1000) } = .valid := by decide
example : check tenderMergerRules { tender with charterVote := some (.atLeast 502 1000) } = .defective ["251h3.enough"] := by decide
example : check tenderMergerRules { tender with classes := [(⟨100, 51, 0, 0⟩, .majority), (⟨0, 0, 0, 0⟩, .majority)] } = .valid := by
  decide
example : check tenderMergerRules { tender with classes := [(⟨100, 50, 0, 0⟩, .majority)] } = .defective ["251h3.enough"] := by
  decide
example : check tenderMergerRules { tender with buyerMerges := false } = .defective ["251h4.buyer-merges"] := by decide
example : check tenderMergerRules { tender with samePrice := false } = .defective ["251h5.same-price"] := by decide
example : check tenderMergerRules { tender with filed := .ymd 2026 4 9 } = .defective ["251h.order"] := by decide

/-- A Nevada corporation makes the offer (§252(e)), and goes on after the merger. -/
def fromNevada (law : Option Bool) (survives : Bool) (sued : Option Bool) : TenderMerger := { tender with foreignBuyer := some ⟨law, survives, sued⟩ }
example : check tenderMergerRules (fromNevada (some true) true (some true)) = .valid := by decide
example : check tenderMergerRules (fromNevada (some true) true (some false)) = .defective ["252e.buyer-service"] := by decide
example : check tenderMergerRules (fromNevada (some true) true none) = .deferToCounsel ["252e.buyer-service"] := by decide
example : check tenderMergerRules (fromNevada (some true) false none) = .valid := by decide
example : check tenderMergerRules (fromNevada (some false) false none) = .defective ["252e.buyer-law"] := by decide
example : check tenderMergerRules (fromNevada none false none) = .deferToCounsel ["252e.buyer-law"] := by decide

/-! ## §§253, 267: the 90% parent -/

/-- 90 of 100 common shares; the nonvoting class, of which the parent owns little, does not count. -/
def upstream : ShortFormMerger where
  parent := .delaware goodBoard (.ymd 2026 3 2) none
  classes := [⟨100, 90, true⟩, ⟨100, 10, false⟩]
  classesComplete := some true
  subsidiaryIsDelaware := some true
  holdingClause := false
  statesMinorityTerms := true
  parentSurvives := true
  proRata := false
  otherLawAllows := some true
  survivorElsewhere := false
  agreesToBeSued := false
  filed := .ymd 2026 4 30

example : check shortFormRules upstream = .valid := by decide
example : check shortFormRules { upstream with classes := [⟨100, 89, true⟩] } = .defective ["253a.ninety"] := by decide
/-- 95% of all shares, but only 89% of one class. -/
example : check shortFormRules { upstream with classes := [⟨1000, 960, true⟩, ⟨100, 89, true⟩] } = .defective ["253a.ninety"] := by
  decide
example : check shortFormRules { upstream with classes := [⟨100, 101, true⟩] } = .defective ["253a.ninety"] := by decide
example : check shortFormRules { upstream with classes := [⟨100, 100, false⟩] } = .defective ["253a.ninety"] := by decide
example : check shortFormRules { upstream with classes := [⟨0, 0, true⟩] } = .defective ["253a.ninety"] := by decide
example : check shortFormRules { upstream with classesComplete := none } = .deferToCounsel ["253a.classes-complete"] := by decide
example : check shortFormRules { upstream with holdingClause := true } = .defective ["253a.holding-clause"] := by decide
example : check shortFormRules { upstream with filed := .ymd 2026 3 2 } = .valid := by decide
example : check shortFormRules { upstream with filed := .ymd 2026 3 1 } = .defective ["253a.order"] := by decide
example : check shortFormRules { upstream with statesMinorityTerms := false } = .defective ["253a.minority-terms"] := by decide
example : check shortFormRules { upstream with statesMinorityTerms := false, classes := [⟨100, 100, true⟩] } = .valid := by decide
example : check shortFormRules { upstream with otherLawAllows := none } = .deferToCounsel ["253a.other-law-allows"] := by decide
example : check shortFormRules { upstream with otherLawAllows := some false } = .defective ["253a.other-law-allows"] := by decide
example : check shortFormRules { upstream with survivorElsewhere := true } = .defective ["253a2.service"] := by decide
example : check shortFormRules { upstream with survivorElsewhere := true, agreesToBeSued := true } = .valid := by decide
example : check shortFormRules { upstream with parent := .delaware badBoard (.ymd 2026 3 2) none } =
    .defective ["141b.vote"] := by decide

/-- "A price to be fixed later", with nothing on how. -/
example : check shortFormRules { upstream with outsideFactsClear := some false } = .defective ["253a.outside-facts"] := by decide
example : check shortFormRules { upstream with outsideFactsClear := none } = .deferToCounsel ["253a.outside-facts"] := by decide
/-- The new name is only in the press release. -/
example : check shortFormRules { upstream with newNameInBoth := some false } = .defective ["253b.name"] := by decide
example : check shortFormRules { upstream with newNameInBoth := none } = .deferToCounsel ["253b.name"] := by decide
/-- The parent doubles its authorized shares in the same certificate. -/
example : check shortFormRules { upstream with changesParentCharter := some true } = .defective ["253c.other-changes"] := by decide
example : check shortFormRules { upstream with changesParentCharter := none } = .deferToCounsel ["253c.other-changes"] := by decide
example : check shortFormRules { upstream with changesParentCharter := some true, parent := .otherEntity (some true) false } = .valid := by decide
/-- A nonprofit absorbs its stock subsidiary. -/
example : check shortFormRules { upstream with parentWithoutStock := true } = .valid := by decide
example : check shortFormRules { upstream with keepsCharity := some false } = .defective ["253f.charity"] := by decide
example : check shortFormRules { upstream with keepsCharity := none } = .deferToCounsel ["253f.charity"] := by decide

/-- The subsidiary survives, so the parent's own stockholders vote. -/
def downstream (v : Option DealVote) : ShortFormMerger :=
  { upstream with parent := .delaware goodBoard (.ymd 2026 3 2) v, parentSurvives := false, proRata := true }

example : check shortFormRules (downstream (some vote)) = .valid := by decide
example : check shortFormRules (downstream none) = .defective ["253a.parent-vote"] := by decide
/-- The other way round a parent without stock cannot use §253, and a change of the subsidiary's charter is no change of the parent's. -/
example : check shortFormRules { downstream (some vote) with parentWithoutStock := true } = .defective ["253e.nonstock-parent"] := by decide
example : check shortFormRules { downstream (some vote) with changesParentCharter := some true } = .valid := by decide
example : check shortFormRules (downstream (some halfVote)) = .defective ["253a.parent-vote"] := by decide
example : check shortFormRules (downstream (some (voteAt nineteenDays))) = .defective ["253a.parent-notice"] := by decide
example : check shortFormRules (downstream (some (voteAt silentAnnual))) = .defective ["253a.parent-notice"] := by decide
example : check shortFormRules (downstream (some (bySigning true))) = .defective ["228a.permitted"] := by decide
example : check shortFormRules { downstream (some vote) with filed := .ymd 2026 4 29 } = .defective ["253a.order"] := by decide
example : check shortFormRules (downstream (some (voteAt { twentyDays with noticeGiven := .ymd 2026 3 1 }))) = .deferToCounsel ["253a.order"] := by decide
example : check shortFormRules { downstream (some vote) with proRata := false } = .defective ["253a.pro-rata"] := by decide

/-- The parent's charter asks for two thirds, or for a vote of its preferred stock: also if the parent survives. -/
example : check shortFormRules { downstream (some vote) with charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.short-form-vote"] := by decide
example : check shortFormRules { downstream (some vote) with charterVote := some (.atLeast 1 2) } = .valid := by decide
example : check shortFormRules { upstream with charterVote := some .majority } = .defective ["102b4.short-form-vote"] := by decide
/-- More votes than there are. -/
example : check shortFormRules { upstream with charterVote := some .majority,
                                               parent := .delaware goodBoard (.ymd 2026 3 2) (some tooManyVotes) } =
    .defective ["102b4.short-form-vote"] := by decide
example : check shortFormRules { upstream with charterClassVotes := [⟨.majority, ⟨10, 5, 5, 0⟩⟩] } =
    .defective ["102b4.short-form-vote"] := by decide
example : check shortFormRules { upstream with charterClassVotes := [⟨.majority, ⟨10, 6, 4, 0⟩⟩] } = .valid := by decide

/-- A parent from elsewhere that survives: its board has to resolve all the same. -/
example : check shortFormRules { upstream with parent := .foreignCorporation (some true) } = .valid := by decide
example : check shortFormRules { upstream with parent := .foreignCorporation none } =
    .deferToCounsel ["253a.foreign-resolution"] := by decide
example : check shortFormRules { upstream with parent := .foreignCorporation (some false) } =
    .defective ["253a.foreign-resolution"] := by decide
/-- Its own law, not our §102, says what its charter can ask for. -/
example : check shortFormRules { upstream with parent := .foreignCorporation (some true), charterVote := some .majority } =
    .valid := by decide
/-- A Delaware parent and a subsidiary from elsewhere, then neither of them from Delaware. -/
example : check shortFormRules { upstream with subsidiaryIsDelaware := some false } = .valid := by decide
example : check shortFormRules { upstream with subsidiaryIsDelaware := none } = .valid := by decide
example : check shortFormRules { upstream with parent := .otherEntity (some true) false, subsidiaryIsDelaware := some false } =
    .defective ["253a.delaware-subsidiary"] := by decide
example : check shortFormRules { upstream with parent := .foreignCorporation (some true), subsidiaryIsDelaware := none } =
    .deferToCounsel ["253a.delaware-subsidiary"] := by decide
example : check shortFormRules { downstream none with parent := .foreignCorporation (some true) } = .valid := by decide
example : check shortFormRules { downstream none with parent := .foreignCorporation none } =
    .deferToCounsel ["253a.foreign-parent"] := by decide
example : check shortFormRules { downstream none with parent := .foreignCorporation (some false) } =
    .defective ["253a.foreign-parent"] := by decide
/-- An LLC or a partnership as the parent (§267). -/
example : check shortFormRules { downstream none with parent := .otherEntity (some true) false, proRata := false } = .valid := by
  decide
example : check shortFormRules { upstream with parent := .otherEntity none false } = .deferToCounsel ["267a.authorized"] := by decide
example : check shortFormRules { upstream with parent := .otherEntity (some false) false } = .defective ["267a.authorized"] := by
  decide
example : check shortFormRules { upstream with parent := .otherEntity (some true) true } =
    .defective ["267a.general-partner"] := by decide

/-! ## §255: nonprofits -/

def clubs : NonstockMerger where
  bodyApproved := true
  agreementFinal := some true
  resolved := .ymd 2026 3 2
  bodySize := 6
  bodyYes := 3
  membersVote := true
  vote := some vote
  noticeHasAgreementOrSummary := some true
  keepsCharity := some true
  other := { delawareCorporation := true, approved := some true, lawAllows := none, lawTerms := none }
  agreementComplete := some true
  outsideFacts := false
  outsideFactsClear := none
  survivorElsewhere := false
  agreesToBeSued := none
  filed := .ymd 2026 4 30

example : check nonstockMergerRules clubs = .valid := by decide
example : check nonstockMergerRules { clubs with bodyApproved := false } = .defective ["255b.resolution"] := by decide
example : check nonstockMergerRules { clubs with agreementFinal := some false } = .deferToCounsel ["255b.final-form"] := by decide
example : check nonstockMergerRules { clubs with agreementFinal := some false, ratifiedBeforeEffective := some false } =
    .defective ["255b.final-form"] := by decide
example : check nonstockMergerRules { clubs with vote := none } = .deferToCounsel ["255c.majority"] := by decide
example : check nonstockMergerRules { clubs with vote := some halfVote } = .defective ["255c.majority"] := by decide
example : check nonstockMergerRules { clubs with vote := some (voteAt nineteenDays) } = .defective ["255c.notice"] := by decide
example : check nonstockMergerRules { clubs with vote := some (voteAt silentAnnual) } = .defective ["255c.notice"] := by decide
example : check nonstockMergerRules { clubs with filed := .ymd 2026 4 29 } = .defective ["255c.order"] := by decide
/-- Not knowing whether the board ratified it later is a question. -/
example : check nonstockMergerRules { clubs with resolved := .ymd 2026 5 1, filed := .ymd 2026 5 2 } =
    .deferToCounsel ["255c.order"] := by decide
/-- The governing body acted after the notice, then after the members. -/
example : check nonstockMergerRules { clubs with resolved := .ymd 2026 4 11 } = .deferToCounsel ["255c.order"] := by decide
example : check nonstockMergerRules { clubs with resolved := .ymd 2026 5 1, filed := .ymd 2026 5 2, ratifiedBeforeEffective := some false } =
    .defective ["255c.order"] := by decide
example : check nonstockMergerRules { clubs with noticeHasAgreementOrSummary := some false } =
    .defective ["255c.notice-content"] := by decide
example : check nonstockMergerRules { clubs with noticeHasAgreementOrSummary := none } =
    .deferToCounsel ["255c.notice-content"] := by decide
example : check nonstockMergerRules { clubs with noticeHasAgreementOrSummary := none, vote := some (voteAt waivedNotice) } =
    .valid := by decide
/-- The charter asks for two thirds of the members, or for a vote of one class. -/
example : check nonstockMergerRules { clubs with charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.nonstock-vote"] := by decide
example : check nonstockMergerRules { clubs with charterVote := some (.atLeast 1 2) } = .valid := by decide
example : check nonstockMergerRules { clubs with charterVote := some (.atLeast 1 2), vote := some tooManyVotes } =
    .defective ["255c.majority", "102b4.nonstock-vote"] := by decide
example : check nonstockMergerRules { clubs with charterVote := some .majority, vote := none } =
    .deferToCounsel ["255c.majority"] := by decide
example : check nonstockMergerRules { clubs with charterClassVotes := [⟨.majority, ⟨10, 5, 5, 0⟩⟩] } =
    .defective ["102b4.nonstock-vote"] := by decide
example : check nonstockMergerRules { clubs with charterClassVotes := [⟨.majority, ⟨10, 6, 4, 0⟩⟩] } = .valid := by decide
example : check nonstockMergerRules { clubs with membersVote := false, vote := none, bodyYes := 4, charterVote := some .majority } =
    .valid := by decide
/-- A class vote of the charter counts even if somebody says that no member may vote. -/
example : check nonstockMergerRules
    { clubs with membersVote := false, vote := none, bodyYes := 4, charterClassVotes := [⟨.majority, ⟨10, 5, 5, 0⟩⟩] } = .defective ["102b4.nonstock-vote"] := by decide
/-- Members sign instead of meeting: not if the charter forbids it, and within 60 days. -/
example : check nonstockMergerRules { clubs with vote := some (bySigning false), noticeHasAgreementOrSummary := none } =
    .valid := by decide
example : check nonstockMergerRules { clubs with vote := some (bySigning true) } = .defective ["228b.permitted"] := by decide
def slowSigning (last : Day) : DealVote :=
  { bySigning false with route := .consent { firstDelivered := .ymd 2026 2 20, sufficientOn := last, charterForbids := false } }
example : check nonstockMergerRules { clubs with vote := some (slowSigning (.ymd 2026 4 21)) } = .valid := by decide
example : check nonstockMergerRules { clubs with vote := some (slowSigning (.ymd 2026 4 22)) } =
    .defective ["228c.sixty-days"] := by decide
/-- §213 does not apply to members (§114(b)(2)): a record date long after the resolution is no breach. -/
def lateRecordDate : Consent :=
  { firstDelivered := .ymd 2026 4 1, sufficientOn := .ymd 2026 4 20, charterForbids := false,
    recordFixed := some (.ymd 2026 3 2, .ymd 2026 3 31) }
example : check nonstockMergerRules { clubs with vote := some { bySigning false with route := .consent lateRecordDate } } =
    .valid := by decide
/-- Where only the governing body has votes, papers signed by members do not matter. -/
example : check nonstockMergerRules { clubs with membersVote := false, vote := some (bySigning true), bodyYes := 4 } =
    .valid := by decide
example : check nonstockMergerRules { clubs with membersVote := false, noticeHasAgreementOrSummary := none, bodyYes := 4 } =
    .valid := by decide
/-- No member votes: a majority of the whole governing body, so four of six. -/
example : check nonstockMergerRules { clubs with membersVote := false, vote := none } = .defective ["255d.whole-body"] := by decide
example : check nonstockMergerRules { clubs with membersVote := false, vote := none, bodyYes := 4 } = .valid := by decide
example : check nonstockMergerRules { clubs with membersVote := false, vote := none, bodyYes := 7 } =
    .defective ["255d.whole-body"] := by decide
example : check nonstockMergerRules { clubs with membersVote := false, vote := none, bodyYes := 4, filed := .ymd 2026 3 1 } =
    .deferToCounsel ["255b.resolution"] := by decide
example : check nonstockMergerRules { clubs with
    membersVote := false, vote := none, bodyYes := 4, filed := .ymd 2026 3 1, ratifiedBeforeEffective := some false } = .defective ["255b.resolution"] := by decide
example : check nonstockMergerRules { clubs with keepsCharity := none } = .deferToCounsel ["255g.charity"] := by decide
example : check nonstockMergerRules { clubs with keepsCharity := some false } = .defective ["255g.charity"] := by decide
example : check nonstockMergerRules { clubs with agreementComplete := some false } = .defective ["255b.contents"] := by decide
example : check nonstockMergerRules { clubs with outsideFacts := true, outsideFactsClear := some true } = .valid := by decide
example : check nonstockMergerRules { clubs with outsideFacts := true, outsideFactsClear := some false } =
    .defective ["255b.outside-facts"] := by decide
example : check nonstockMergerRules { clubs with other.approved := some false } = .defective ["255c.other-side"] := by decide
/-- A partner from elsewhere: its own law counts, and as the survivor it can still be sued in Delaware. -/
def abroadPartner : MergerPartner := { delawareCorporation := false, approved := some true, lawAllows := some true, lawTerms := some true }
example : check nonstockMergerRules { clubs with other := abroadPartner, survivorElsewhere := true, agreesToBeSued := some true } =
    .valid := by decide
example : check nonstockMergerRules { clubs with other := abroadPartner, survivorElsewhere := true, agreesToBeSued := some false } =
    .defective ["256d.service"] := by decide
example : check nonstockMergerRules { clubs with other := { abroadPartner with lawAllows := some false } } =
    .defective ["256a.other-law-allows"] := by decide
example : check nonstockMergerRules { clubs with other := { abroadPartner with lawTerms := none } } =
    .deferToCounsel ["256b7.other-law-terms"] := by decide

/-! ## §390(i): a corporation without stock moves abroad -/

def clubMoves : NonstockTransfer where
  abroad := true
  bodyResolved := true
  resolved := .ymd 2026 3 2
  decision := .voted vote
  charity := true
  attorneyGeneralTold := .on (.ymd 2026 4 20)
  effective := .ymd 2026 4 30
  planLeftOut := false
  newGeneralPartners := 0
  approvingGeneralPartners := 0
  charterVote := none
  charterClassVotes := []
  incorporated := .ymd 2010 1 1
  mergerClauses := []

example : check nonstockTransferRules clubMoves = .valid := by decide
example : check nonstockTransferRules { clubMoves with abroad := false } = .defective ["390a.abroad"] := by decide
example : check nonstockTransferRules { clubMoves with bodyResolved := false } = .defective ["390i.body"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .voted halfVote } = .defective ["390i.members"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .notKnown } = .deferToCounsel ["390i.members"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .voted (voteAt nineteenDays) } = .defective ["390i.notice"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .voted (voteAt silentAnnual) } = .defective ["390i.notice"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .voted { vote with nonvotingNotified := false } } =
    .defective ["390i.notice"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .voted (bySigning true) } = .defective ["228b.permitted"] := by decide
/-- The body alone: four of six are a majority, three are not. -/
example : check nonstockTransferRules { clubMoves with decision := .bodyAlone 6 4 } = .valid := by decide
example : check nonstockTransferRules { clubMoves with decision := .bodyAlone 6 3 } = .defective ["390i.body-alone"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .bodyAlone 6 7 } = .defective ["390i.body-alone"] := by decide
example : check nonstockTransferRules { clubMoves with decision := .bodyAlone 6 4, resolved := .ymd 2026 5 1 } =
    .defective ["390i.order"] := by decide
example : check nonstockTransferRules { clubMoves with effective := .ymd 2026 4 29, charity := false } = .defective ["390i.order"] := by decide
/-- Between the notice and the vote: open. -/
example : check nonstockTransferRules { clubMoves with resolved := .ymd 2026 4 11 } = .deferToCounsel ["390i.order"] := by decide
example : check nonstockTransferRules { clubMoves with attorneyGeneralTold := .on (.ymd 2026 4 21) } =
    .defective ["390i.attorney-general"] := by decide
example : check nonstockTransferRules { clubMoves with attorneyGeneralTold := .never } = .defective ["390i.attorney-general"] := by decide
example : check nonstockTransferRules { clubMoves with attorneyGeneralTold := .unknown } =
    .deferToCounsel ["390i.attorney-general"] := by decide
example : check nonstockTransferRules { clubMoves with charity := false, attorneyGeneralTold := .unknown } = .valid := by decide
/-- What §390 asks of companies with stock too. -/
example : check nonstockTransferRules { clubMoves with planLeftOut := true } = .defective ["390b.plan"] := by decide
example : check nonstockTransferRules { clubMoves with outsideFactsClear := some false } = .defective ["390j.outside-facts"] := by decide
example : check nonstockTransferRules { clubMoves with newGeneralPartners := 1 } = .defective ["390b.general-partners"] := by decide
example : check nonstockTransferRules { clubMoves with charterVote := some (.atLeast 1 1) } = .defective ["102b4.transfer-vote"] := by decide
def clubClause : MergerClause := { agreementSince := none, saysOtherwise := false, met := some false }
example : check nonstockTransferRules { clubMoves with mergerClauses := [clubClause] } = .defective ["390k.merger-clauses"] := by decide
example : check nonstockTransferRules { clubMoves with mergerClauses := [clubClause], incorporated := .ymd 2023 8 1 } = .valid := by decide

/-! ## §262: can a small holder demand more money? -/

/-- A private company is sold for cash by written consent; a holder of 1% who did not sign follows every step. -/
def claim : AppraisalClaim where
  deal := .merger
  charterGrants := false
  ofSubsidiary := some true
  listed := false
  recordHolders := 40
  pay := [.cash]
  survivesWithoutVote := false
  heldThroughout := true
  votedFor := false
  demandedOn := .ymd 2026 5 21
  demandWritten := true
  beneficial := none
  window := .noMeeting (some (.ymd 2026 5 1)) none
  effective := .ymd 2026 5 1
  petitionFiled := .on (.ymd 2026 8 29)
  asOf := .ymd 2026 12 1
  withdrawn := false
  listedAtClosing := false
  sharesClaimed := 10
  classOutstanding := 1000
  dealValueClaimed := 500000

example : check appraisalRules claim = .valid := by decide
/-- Selling the assets instead of the company gives no such right, unless the charter does. -/
example : check appraisalRules { claim with deal := .assetSale } = .defective ["262b.deal"] := by decide
example : check appraisalRules { claim with ofMergingCompany := false } = .defective ["262b.own-shares"] := by decide
example : check appraisalRules { claim with electronicElsewhere := true } = .defective ["262d.electronic"] := by decide
example : check appraisalRules { claim with deal := .assetSale, charterGrants := true } = .valid := by decide
example : check appraisalRules { claim with deal := .charterAmendment } = .defective ["262b.deal"] := by decide
example : check appraisalRules { claim with deal := .holdingCompany } = .defective ["262b.deal"] := by decide
example : check appraisalRules { claim with deal := .conversion } = .valid := by decide
example : check appraisalRules { claim with deal := .transfer } = .valid := by decide
example : check appraisalRules { claim with deal := .tenderMerger } = .valid := by decide
example : check appraisalRules { claim with deal := .shortForm } = .valid := by decide
/-- In a merger with a 90% parent, the parent's own stockholders have no such right. If its charter gives it, that is open. -/
example : check appraisalRules { claim with deal := .shortForm, ofSubsidiary := some false } =
    .defective ["262b3.subsidiary"] := by decide
example : check appraisalRules { claim with deal := .shortForm, ofSubsidiary := none } =
    .deferToCounsel ["262b3.subsidiary"] := by decide
example : check appraisalRules { claim with deal := .shortForm, charterGrants := true } = .valid := by decide
example : check appraisalRules { claim with deal := .shortForm, ofSubsidiary := some false, charterGrants := true } =
    .deferToCounsel ["262b3.subsidiary"] := by decide
example : check appraisalRules { claim with deal := .shortForm, ofSubsidiary := none, charterGrants := true } =
    .deferToCounsel ["262b3.subsidiary"] := by decide
example : check appraisalRules { claim with ofSubsidiary := none } = .valid := by decide

/-- A widely held class: no appraisal for stock, appraisal for cash. -/
def swap : AppraisalClaim := { claim with recordHolders := 2001, pay := [.survivorShares, .marketShares, .cashForFractions] }
example : check appraisalRules swap = .defective ["262b1.market-out"] := by decide
example : check appraisalRules { swap with recordHolders := 2000 } = .valid := by decide
example : check appraisalRules { swap with recordHolders := 40, listed := true } = .defective ["262b1.market-out"] := by decide
example : check appraisalRules { swap with pay := [.survivorShares, .cash] } = .valid := by decide
/-- A listed corporation becomes an LLC: units are not stock. -/
example : check appraisalRules { swap with deal := .conversion, pay := [.other] } = .valid := by decide
example : check appraisalRules { swap with charterGrants := true } = .valid := by decide
example : check appraisalRules { swap with deal := .shortForm } = .valid := by decide

example : check appraisalRules { claim with survivesWithoutVote := true, pay := [] } = .defective ["262b1.survivor"] := by decide
example : check appraisalRules { claim with survivesWithoutVote := true, pay := [], charterGrants := true } = .valid := by decide
example : check appraisalRules { claim with survivesWithoutVote := true } = .valid := by decide

example : check appraisalRules { claim with votedFor := true } = .defective ["262a.not-voted"] := by decide
example : check appraisalRules { claim with heldThroughout := false } = .defective ["262a.held"] := by decide
/-- Shares of a Nevada corporation that merges into a Delaware one. -/
example : check appraisalRules { claim with delawareCorporation := some false } = .defective ["262a.delaware"] := by decide
example : check appraisalRules { claim with delawareCorporation := none } = .deferToCounsel ["262a.delaware"] := by decide
example : check appraisalRules { claim with demandWritten := false } = .defective ["262d.demand"] := by decide

/-- The 20th day after the notice, then the 21st. -/
example : check appraisalRules { claim with demandedOn := .ymd 2026 5 22 } = .defective ["262d2.in-time"] := by decide
example : check appraisalRules { claim with demandedOn := .ymd 2026 5 1 } = .valid := by decide
example : check appraisalRules { claim with demandedOn := .ymd 2026 4 30 } = .deferToCounsel ["262d2.in-time"] := by decide
example : check appraisalRules { claim with window := .noMeeting none none } = .deferToCounsel ["262d2.in-time"] := by decide
/-- The closing of an offer gives more time only under §251(h), not in another merger that followed an offer. -/
example : check appraisalRules { claim with demandedOn := .ymd 2026 5 22,
                                            window := .noMeeting (some (.ymd 2026 5 1)) (some (.ymd 2026 5 22)) } =
    .defective ["262d2.in-time"] := by decide
example : check appraisalRules { claim with demandedOn := .ymd 2026 5 22,
                                            window := .noMeeting (some (.ymd 2026 5 1)) (some (.ymd 2026 5 21)) } =
    .defective ["262d2.in-time"] := by decide
/-- 21 days after the notice, and nobody said when the offer closed: only §251(h) makes that matter. -/
def afterOffer (closed : Option Day) : AppraisalClaim :=
  { claim with deal := .tenderMerger, demandedOn := .ymd 2026 5 22, window := .noMeeting (some (.ymd 2026 5 1)) closed }
example : check appraisalRules (afterOffer none) = .deferToCounsel ["262d2.in-time"] := by decide
example : check appraisalRules (afterOffer (some (.ymd 2026 5 22))) = .valid := by decide
example : check appraisalRules (afterOffer (some (.ymd 2026 5 21))) = .defective ["262d2.in-time"] := by decide
/-- With a meeting, before the vote. -/
def atMeeting (vote : Day) (noticed : Bool) : AppraisalClaim := { claim with window := .meeting vote noticed }
example : check appraisalRules (atMeeting (.ymd 2026 5 22) true) = .valid := by decide
example : check appraisalRules (atMeeting (.ymd 2026 5 21) true) = .deferToCounsel ["262d1.in-time"] := by decide
example : check appraisalRules (atMeeting (.ymd 2026 5 20) true) = .defective ["262d1.in-time"] := by decide
example : check appraisalRules (atMeeting (.ymd 2026 5 20) false) = .deferToCounsel ["262d1.in-time"] := by decide

def proof : BeneficialProof := ⟨true, true, true, true⟩
example : check appraisalRules { claim with beneficial := some proof } = .valid := by decide
example : check appraisalRules { claim with beneficial := some { proof with namesRecordHolder := false } } =
    .defective ["262d3.beneficial"] := by decide
example : check appraisalRules { claim with beneficial := some { proof with evidenceAttached := false } } =
    .defective ["262d3.beneficial"] := by decide
example : check appraisalRules { claim with beneficial := some { proof with statesTrueCopy := false } } =
    .defective ["262d3.beneficial"] := by decide
example : check appraisalRules { claim with beneficial := some { proof with givesAddress := false } } =
    .defective ["262d3.beneficial"] := by decide

/-- The petition: the 120th day after closing is August 29. -/
example : check appraisalRules { claim with petitionFiled := .on (.ymd 2026 8 30) } = .defective ["262e.petition"] := by decide
example : check appraisalRules { claim with petitionFiled := .on (.ymd 2026 4 30) } = .deferToCounsel ["262e.petition"] := by decide
/-- Filed the day before the deal took effect: open, even while there is time to file again. -/
example : check appraisalRules { claim with petitionFiled := .on (.ymd 2026 4 30), asOf := .ymd 2026 8 29 } =
    .deferToCounsel ["262e.petition"] := by decide
example : check appraisalRules { claim with petitionFiled := .never } = .defective ["262e.petition"] := by decide
example : check appraisalRules { claim with petitionFiled := .never, asOf := .ymd 2026 8 29 } = .valid := by decide
example : check appraisalRules { claim with petitionFiled := .never, asOf := .ymd 2026 8 30 } = .defective ["262e.petition"] := by
  decide
example : check appraisalRules { claim with withdrawn := true } = .defective ["262k.withdrawn"] := by decide
/-- A merger that a bankruptcy court directs (§303(b)). Whether a right from the charter survives is not said. -/
example : check appraisalRules { claim with bankruptcyOrder := some true } = .defective ["303b.no-appraisal"] := by decide
example : check appraisalRules { claim with bankruptcyOrder := none } = .deferToCounsel ["303b.no-appraisal"] := by decide
example : check appraisalRules { claim with bankruptcyOrder := some true, charterGrants := true } =
    .deferToCounsel ["303b.no-appraisal"] := by decide
example : check appraisalRules { claim with bankruptcyOrder := some true, deal := .conversion } =
    .deferToCounsel ["303b.no-appraisal"] := by decide

/-- A listed class: 10 of 1,000 shares is exactly 1%, which does not exceed it. -/
def listedClaim : AppraisalClaim := { claim with listed := true, listedAtClosing := true }
example : check appraisalRules listedClaim = .defective ["262g.small-claims"] := by decide
example : check appraisalRules { listedClaim with sharesClaimed := 11 } = .valid := by decide
example : check appraisalRules { listedClaim with dealValueClaimed := 1000000 } = .defective ["262g.small-claims"] := by decide
example : check appraisalRules { listedClaim with dealValueClaimed := 1000001 } = .valid := by decide
example : check appraisalRules { listedClaim with deal := .shortForm } = .valid := by decide

/-- **Whoever voted for the deal has to live with the price**, whatever the other facts. -/
theorem no_appraisal_after_yes (c : AppraisalClaim) (h : c.votedFor = true) :
    ∃ b, check appraisalRules c = .defective b ∧ "262a.not-voted" ∈ b := by
  refine check_broken (r := appraisalRules[5]) (by simp [appraisalRules]) ?_
  simp [appraisalRules, Rule.dec, h]

/-! ### The corporation's notice -/

def noticeAhead : AppraisalNotice where
  sent := .ymd 2026 4 10
  saysAvailable := true
  givesStatute := true
  toEveryHolder := some true
  path := .meeting (.ymd 2026 4 30) true (some (.ymd 2026 5 11))
  recordDate := none
  effective := .ymd 2026 5 1

example : check appraisalNoticeDuties noticeAhead = .valid := by decide
example : check appraisalNoticeDuties { noticeAhead with sent := .ymd 2026 4 11 } = .defective ["262d1.twenty-days"] := by decide
example : check appraisalNoticeDuties { noticeAhead with saysAvailable := false } = .defective ["262d.content"] := by decide
example : check appraisalNoticeDuties { noticeAhead with givesStatute := false } = .defective ["262d.content"] := by decide
example : check appraisalNoticeDuties { noticeAhead with path := .meeting (.ymd 2026 4 30) true (some (.ymd 2026 5 12)) } =
    .defective ["262d.follow-up"] := by decide
example : check appraisalNoticeDuties { noticeAhead with path := .meeting (.ymd 2026 4 30) true (some (.ymd 2026 4 30)) } =
    .deferToCounsel ["262d.follow-up"] := by decide
example : check appraisalNoticeDuties { noticeAhead with path := .meeting (.ymd 2026 4 30) true none } =
    .deferToCounsel ["262d.follow-up"] := by decide
example : check appraisalNoticeDuties { noticeAhead with path := .meeting (.ymd 2026 4 30) false none } = .valid := by decide

/-- Only the holders with more than 1% were told. -/
example : check appraisalNoticeDuties { noticeAhead with toEveryHolder := some false } = .defective ["262d.to-all"] := by decide
example : check appraisalNoticeDuties { noticeAhead with toEveryHolder := none } = .deferToCounsel ["262d.to-all"] := by decide

/-- After a sale by written consent: ten days, and the record date is the effective date. -/
def noticeAfter : AppraisalNotice :=
  { noticeAhead with sent := .ymd 2026 5 11, path := .noMeeting true none none (some true), recordDate := some (.ymd 2026 5 1) }

example : check appraisalNoticeDuties noticeAfter = .valid := by decide
example : check appraisalNoticeDuties { noticeAfter with sent := .ymd 2026 5 12 } = .defective ["262d2.ten-days"] := by decide
example : check appraisalNoticeDuties { noticeAfter with recordDate := some (.ymd 2026 5 2) } =
    .defective ["262d2.record-date"] := by decide
example : check appraisalNoticeDuties { noticeAfter with path := .noMeeting false (some (.ymd 2026 5 11)) none (some true) } =
    .defective ["262d2.effective-date"] := by decide
example : check appraisalNoticeDuties { noticeAfter with sent := .ymd 2026 5 1, path := .noMeeting false (some (.ymd 2026 5 11)) none (some true) } =
    .defective ["262d2.effective-date"] := by decide
/-- It explains the right, and not that the vote is already over. -/
example : check appraisalNoticeDuties { noticeAfter with path := .noMeeting true none none (some false) } =
    .defective ["262d2.approval"] := by decide
example : check appraisalNoticeDuties { noticeAfter with path := .noMeeting true none } = .deferToCounsel ["262d2.approval"] := by decide
/-- Sent ahead without the effective date: a second notice follows. -/
def noticeBefore : AppraisalNotice :=
  { noticeAhead with sent := .ymd 2026 4 30, path := .noMeeting false (some (.ymd 2026 5 11)) none (some true), recordDate := some (.ymd 2026 4 20) }
example : check appraisalNoticeDuties noticeBefore = .valid := by decide
example : check appraisalNoticeDuties { noticeBefore with recordDate := some (.ymd 2026 4 19) } =
    .defective ["262d2.record-date"] := by decide
example : check appraisalNoticeDuties { noticeBefore with path := .noMeeting false (some (.ymd 2026 5 12)) none (some true) } =
    .defective ["262d.follow-up"] := by decide
example : check appraisalNoticeDuties { noticeBefore with path := .noMeeting false (some (.ymd 2026 4 30)) none (some true) } = .valid := by decide
example : check appraisalNoticeDuties { noticeBefore with path := .noMeeting false none none (some true) } = .deferToCounsel ["262d.follow-up"] := by
  decide
example : check appraisalNoticeDuties { noticeBefore with recordDate := some (.ymd 2026 4 30) } = .valid := by decide
/-- A record date after the notice. -/
example : check appraisalNoticeDuties { noticeBefore with recordDate := some (.ymd 2026 5 1) } =
    .deferToCounsel ["262d2.record-date"] := by decide
/-- The first notice went out so early that the second may wait more than 20 days. Then it goes only to those who demanded
appraisal, and to nobody if nobody did. May 11 is the last day for it. -/
def early (sent : Day) (second : Option Day) (demands : Option Bool) : AppraisalNotice :=
  { noticeAhead with sent := sent, path := .noMeeting false second demands (some true) }
example : check appraisalNoticeDuties (early (.ymd 2026 4 20) (some (.ymd 2026 5 12)) (some false)) = .valid := by decide
example : check appraisalNoticeDuties (early (.ymd 2026 4 20) none (some false)) = .valid := by decide
example : check appraisalNoticeDuties (early (.ymd 2026 4 20) (some (.ymd 2026 5 12)) none) =
    .deferToCounsel ["262d.follow-up"] := by decide
example : check appraisalNoticeDuties (early (.ymd 2026 4 20) (some (.ymd 2026 5 12)) (some true)) =
    .defective ["262d.follow-up"] := by decide
/-- One day later, and all holders have to get the second notice. -/
example : check appraisalNoticeDuties (early (.ymd 2026 4 21) (some (.ymd 2026 5 12)) (some false)) =
    .defective ["262d.follow-up"] := by decide

/-! ### Changing one's mind: 60 days after May 1 is June 30 -/

def secondThoughts : AppraisalWithdrawal where
  effective := .ymd 2026 5 1
  withdrawnOn := .ymd 2026 6 30
  written := true
  corporationApproves := false
  casePending := true
  joinedCase := false
  courtApproves := false

example : check appraisalWithdrawalRules secondThoughts = .valid := by decide
example : check appraisalWithdrawalRules { secondThoughts with written := false } = .defective ["262k.written"] := by decide
example : check appraisalWithdrawalRules { secondThoughts with withdrawnOn := .ymd 2026 7 1, casePending := false } =
    .defective ["262k.sixty-days"] := by decide
example : check appraisalWithdrawalRules { secondThoughts with withdrawnOn := .ymd 2026 7 1, casePending := false, corporationApproves := true } =
    .valid := by decide
example : check appraisalWithdrawalRules { secondThoughts with withdrawnOn := .ymd 2026 7 1, corporationApproves := true } =
    .defective ["262k.court"] := by decide
example : check appraisalWithdrawalRules { secondThoughts with joinedCase := true } = .defective ["262k.court"] := by decide
example : check appraisalWithdrawalRules { secondThoughts with joinedCase := true, courtApproves := true } = .valid := by decide

/-! ## §261(a)(2) -/

def settlement : RepresentativeAct where
  agreementAppoints := true
  adopted := .on (.ymd 2026 4 30)
  actedOn := .ymd 2026 4 30
  withinAuthority := some true

example : check representativeRules settlement = .valid := by decide
example : check representativeRules { settlement with agreementAppoints := false } = .defective ["261a2.appointed"] := by decide
example : check representativeRules { settlement with actedOn := .ymd 2026 4 29 } = .defective ["261a2.adopted"] := by decide
example : check representativeRules { settlement with adopted := .never } = .defective ["261a2.adopted"] := by decide
example : check representativeRules { settlement with withinAuthority := some false } = .defective ["261a2.authority"] := by decide
example : check representativeRules { settlement with withinAuthority := none } = .deferToCounsel ["261a2.authority"] := by decide
/-- The survivor names another representative after the merger. -/
example : check representativeRules { settlement with terms := .changedWithConsent (some true) } = .valid := by decide
example : ∀ t ∈ [RepresentativeTerms.changedThoughForbidden, .changedWithConsent (some false)],
    check representativeRules { settlement with terms := t } = .defective ["261a2.changed-later"] := by decide
example : ∀ t ∈ [RepresentativeTerms.changedAgreementSilent, .changedWithConsent none],
    check representativeRules { settlement with terms := t } = .deferToCounsel ["261a2.changed-later"] := by decide

/-! ## §203(b): does the three-year wait concern us? -/

/-- A listed company that never opted out or in. -/
def covered : TakeoverFacts where
  becameInterested := .ymd 2025 1 10
  deal := .ymd 2026 1 10
  optedOutAtStart := false
  optOut := none
  optedIn := none
  publicNow := true
  publicThen := true
  privateByHolder := some false
  privateThenByHolder := some false
  accidentOrCompeting := some false

example : check takeoverExemptionRules covered = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules { covered with accidentOrCompeting := none } = .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules { covered with accidentOrCompeting := some true } = .valid := by decide

/-- A merger was announced on 2 March. The holder proposes another one the day after. -/
def counterBid : CompetingDeal where
  first := .merger
  firstKnown := .on (.ymd 2026 3 2)
  proposed := .ymd 2026 3 3
  stillPending := some true
  firstBidderClean := some true
  olderDirectors := 4
  notOpposed := 3
example : check competingDealRules counterBid = .valid := by decide
example : check competingDealRules { counterBid with first := .other } = .defective ["203b6.big-deal"] := by decide
example : check competingDealRules { counterBid with proposed := .ymd 2026 3 2 } = .deferToCounsel ["203b6.after-news"] := by decide
example : check competingDealRules { counterBid with proposed := .ymd 2026 3 1 } = .defective ["203b6.after-news"] := by decide
example : check competingDealRules { counterBid with firstKnown := .never } = .defective ["203b6.after-news"] := by decide
example : check competingDealRules { counterBid with firstKnown := .unknown } = .deferToCounsel ["203b6.after-news"] := by decide
example : check competingDealRules { counterBid with stillPending := some false } = .defective ["203b6.pending"] := by decide
example : check competingDealRules { counterBid with firstBidderClean := some false } = .defective ["203b6.first-bidder"] := by decide
example : check competingDealRules { counterBid with notOpposed := 2 } = .defective ["203b6.older-directors"] := by decide
example : check competingDealRules { counterBid with olderDirectors := 0, notOpposed := 0 } =
    .defective ["203b6.older-directors"] := by decide
example : check competingDealRules { counterBid with notOpposed := 5 } = .defective ["203b6.older-directors"] := by decide

example : check bigDealNoticeDuties ⟨.on (.ymd 2026 3 1), .ymd 2026 3 21, .ymd 2026 3 2⟩ = .valid := by decide
example : check bigDealNoticeDuties ⟨.on (.ymd 2026 3 2), .ymd 2026 3 21, .ymd 2026 3 2⟩ = .defective ["203b6.twenty-days"] := by decide
example : check bigDealNoticeDuties ⟨.never, .ymd 2026 3 21, .ymd 2026 3 2⟩ = .defective ["203b6.twenty-days"] := by decide
example : check bigDealNoticeDuties ⟨.never, .ymd 2026 3 21, .ymd 2026 3 1⟩ = .deferToCounsel ["203b6.twenty-days"] := by decide
example : check bigDealNoticeDuties ⟨.unknown, .ymd 2026 3 21, .ymd 2026 3 2⟩ = .deferToCounsel ["203b6.twenty-days"] := by decide

example : check takeoverClauseRules ⟨false, false⟩ = .valid := by decide
example : check takeoverClauseRules ⟨true, false⟩ = .defective ["203d.greater-vote"] := by decide
example : check takeoverClauseRules ⟨false, true⟩ = .defective ["203b3.board-hands-off"] := by decide
example : check takeoverExemptionRules { covered with optedOutAtStart := true } = .valid := by decide
/-- Not listed today, or not when the holder crossed 15%. -/
example : check takeoverExemptionRules { covered with publicNow := false } = .valid := by decide
example : check takeoverExemptionRules { covered with publicThen := false } = .valid := by decide
example : check takeoverExemptionRules { covered with publicNow := false, privateByHolder := none } =
    .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules { covered with publicNow := false, privateByHolder := some true } =
    .defective ["203b.exempt"] := by decide

/-- (7): private when the holder came, public later, then delisted by a holder. The delisting does not undo (7). -/
def delisted (thenByHolder : Option Bool) : TakeoverFacts :=
  { covered with publicNow := false, publicThen := false, privateByHolder := some true, privateThenByHolder := thenByHolder }
example : check takeoverExemptionRules (delisted (some false)) = .valid := by decide
example : check takeoverExemptionRules (delisted (some true)) = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules (delisted none) = .deferToCounsel ["203b.exempt"] := by decide
/-- Never public: nobody needs to ask about the past. -/
example : check takeoverExemptionRules { delisted none with privateByHolder := some false } = .valid := by decide

/-- A private company that chose to be governed: bound toward whoever came later. -/
def optedInOn (d : Day) : TakeoverFacts :=
  { covered with publicNow := false, publicThen := false, optedIn := some d, optInStands := some true }
example : check takeoverExemptionRules (optedInOn (.ymd 2025 1 9)) = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules (optedInOn (.ymd 2025 1 10)) = .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules (optedInOn (.ymd 2025 1 11)) = .valid := by decide

/-- The provision is gone by the time of the deal, or nobody knows. A listed company is not helped by that. -/
def optInGone (stands : Option Bool) : TakeoverFacts := { optedInOn (.ymd 2025 1 9) with optInStands := stands }
example : check takeoverExemptionRules (optInGone (some false)) = .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules (optInGone none) = .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules { optInGone (some false) with publicNow := true } = .defective ["203b.exempt"] := by decide

/-- A listed company opts out by a vote: it works a year later, and only toward those who came after. -/
def optedOutBy (yes : Nat) (d : Day) (private_ : Bool) : TakeoverFacts :=
  { covered with optOut := some { vote := ⟨100, yes, 0, 0⟩, day := d, alwaysPrivate := private_ } }
example : check takeoverExemptionRules (optedOutBy 51 (.ymd 2025 1 9) false) = .valid := by decide
example : check takeoverExemptionRules (optedOutBy 50 (.ymd 2025 1 9) false) = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules (optedOutBy 101 (.ymd 2025 1 9) false) = .defective ["203b.exempt"] := by decide
/-- Once the opt-out works, nobody needs to know why the company is no longer listed. -/
example : check takeoverExemptionRules { optedOutBy 51 (.ymd 2025 1 9) false with publicNow := false, privateByHolder := none } =
    .valid := by decide
/-- The holder came first, long ago: waiting out the year does not help. -/
example : check takeoverExemptionRules { optedOutBy 51 (.ymd 2025 1 10) false with deal := .ymd 2027 1 10 } =
    .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules { optedOutBy 51 (.ymd 2025 1 9) false with deal := .ymd 2026 1 9 } =
    .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules { optedOutBy 51 (.ymd 2025 1 9) false with deal := .ymd 2026 1 8 } =
    .defective ["203b.exempt"] := by decide
/-- A company that was never public opts out at once, and toward everybody. -/
example : check takeoverExemptionRules (optedOutBy 51 (.ymd 2026 1 9) true) = .valid := by decide
example : check takeoverExemptionRules (optedOutBy 51 (.ymd 2026 1 11) true) = .defective ["203b.exempt"] := by decide

/-- Governed by choice since 2010, then the stockholders opt out. It works for holders who come after that, a year later. -/
def changedItsMind (out became deal : Day) : TakeoverFacts :=
  { covered with
    optedIn := some (.ymd 2010 1 1), optInStands := some true, becameInterested := became, deal := deal
    optOut := some { vote := ⟨100, 80, 0, 0⟩, day := out, alwaysPrivate := false } }
example : check takeoverExemptionRules (changedItsMind (.ymd 2020 1 10) (.ymd 2022 1 10) (.ymd 2024 6 1)) = .valid := by decide
example : check takeoverExemptionRules (changedItsMind (.ymd 2020 1 10) (.ymd 2020 1 11) (.ymd 2021 1 11)) = .valid := by decide
example : check takeoverExemptionRules (changedItsMind (.ymd 2020 1 10) (.ymd 2020 1 11) (.ymd 2021 1 10)) =
    .deferToCounsel ["203b.exempt"] := by decide
/-- Within the year the old choice stands, listed or not, and whatever is said about never having made one. -/
def withinTheYear : TakeoverFacts :=
  { changedItsMind (.ymd 2020 1 10) (.ymd 2020 1 11) (.ymd 2021 1 9) with publicNow := false, publicThen := false }
example : check takeoverExemptionRules withinTheYear = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules { withinTheYear with
    optOut := some { vote := ⟨100, 80, 0, 0⟩, day := .ymd 2020 1 10, alwaysPrivate := true } } = .defective ["203b.exempt"] := by
  decide
/-- The holder came between the two: no help from the opt-out. If the company is private, whether (4) helps is unclear. -/
def between : TakeoverFacts := changedItsMind (.ymd 2020 1 10) (.ymd 2020 1 10) (.ymd 2022 6 1)
example : check takeoverExemptionRules between = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules { between with publicThen := false } = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules { between with publicNow := false } = .deferToCounsel ["203b.exempt"] := by decide
/-- An opt-out that failed, or that came before the choice to be governed, changes nothing. -/
def lateHolder (yes : Nat) (out : Day) : TakeoverFacts :=
  { changedItsMind out (.ymd 2022 1 10) (.ymd 2024 6 1) with
    publicNow := false, optOut := some { vote := ⟨100, yes, 0, 0⟩, day := out, alwaysPrivate := false } }
example : check takeoverExemptionRules (lateHolder 50 (.ymd 2020 1 10)) = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules (lateHolder 80 (.ymd 2009 12 31)) = .defective ["203b.exempt"] := by decide
example : check takeoverExemptionRules (lateHolder 80 (.ymd 2010 1 1)) = .deferToCounsel ["203b.exempt"] := by decide
example : check takeoverExemptionRules (lateHolder 80 (.ymd 2010 1 2)) = .valid := by decide

/-- The answer feeds the rule on the combination itself. -/
example : check combinationRules { goodCombination with othersYes := 0, exempt := covered.exempt } =
    .defective ["203a.moratorium"] := by decide
example : check combinationRules { goodCombination with othersYes := 0, exempt := { covered with publicNow := false }.exempt } =
    .valid := by decide

/-! ## §122 -/

/-- An investor gets a veto on new debt, in a contract. -/
def sideLetter : StockholderContract where
  board := goodBoard
  withStockholder := true
  boardSetConsideration := true
  fitsCharter := some true
  lawfulInCharter := some true

example : check stockholderContractRules sideLetter = .valid := by decide
example : check stockholderContractRules { sideLetter with board := badBoard } = .defective ["141b.vote"] := by decide
example : check stockholderContractRules { sideLetter with withStockholder := false } = .defective ["122.contract-parties"] := by
  decide
example : check stockholderContractRules { sideLetter with boardSetConsideration := false } =
    .defective ["122.contract-consideration"] := by decide
example : check stockholderContractRules { sideLetter with fitsCharter := some false } = .defective ["122.contract-charter"] := by
  decide
example : check stockholderContractRules { sideLetter with fitsCharter := none } = .deferToCounsel ["122.contract-charter"] := by
  decide
example : check stockholderContractRules { sideLetter with lawfulInCharter := some false } = .defective ["122.contract-lawful"] := by
  decide
example : check stockholderContractRules { sideLetter with lawfulInCharter := none } = .deferToCounsel ["122.contract-lawful"] := by
  decide

example : check guarantyRules { whollyOwnedFamily := true, helpsOwnBusiness := none } = .valid := by decide
example : check guarantyRules { whollyOwnedFamily := false, helpsOwnBusiness := some true } = .valid := by decide
example : check guarantyRules { whollyOwnedFamily := false, helpsOwnBusiness := none } = .deferToCounsel ["122.guaranty"] := by decide
example : check guarantyRules { whollyOwnedFamily := false, helpsOwnBusiness := some false } = .defective ["122.guaranty"] := by
  decide

/-- Money goes to a school, or to a friend of the president. -/
example : check spendingPowerRules ⟨.gift .publicWelfare⟩ = .valid := by decide
example : check spendingPowerRules ⟨.gift .charitable⟩ = .valid := by decide
example : check spendingPowerRules ⟨.gift .scientific⟩ = .valid := by decide
example : check spendingPowerRules ⟨.gift .educational⟩ = .valid := by decide
example : check spendingPowerRules ⟨.gift .nationalEmergency⟩ = .valid := by decide
example : check spendingPowerRules ⟨.gift .another⟩ = .deferToCounsel ["122.donation"] := by decide
example : check spendingPowerRules ⟨.loan (some true)⟩ = .valid := by decide
example : check spendingPowerRules ⟨.loan (some false)⟩ = .deferToCounsel ["122.lending"] := by decide
example : check spendingPowerRules ⟨.loan none⟩ = .deferToCounsel ["122.lending"] := by decide
example : check spendingPowerRules ⟨.lifeInsurance .insider true⟩ = .valid := by decide
example : check spendingPowerRules ⟨.lifeInsurance .insider false⟩ = .deferToCounsel ["122.life-insurance"] := by decide
/-- A founder who only holds shares: is the money meant to buy them? -/
example : check spendingPowerRules ⟨.lifeInsurance (.stockholderOnly (some true)) true⟩ = .valid := by decide
example : check spendingPowerRules ⟨.lifeInsurance (.stockholderOnly (some true)) false⟩ = .deferToCounsel ["122.life-insurance"] := by decide
example : check spendingPowerRules ⟨.lifeInsurance (.stockholderOnly (some false)) true⟩ = .deferToCounsel ["122.life-insurance"] := by decide
example : check spendingPowerRules ⟨.lifeInsurance (.stockholderOnly none) true⟩ = .deferToCounsel ["122.life-insurance"] := by decide
example : check spendingPowerRules ⟨.lifeInsurance .another true⟩ = .deferToCounsel ["122.life-insurance"] := by decide

/-- The fund on the board may invest in competitors. -/
def fundWaiver : OpportunityWaiver := { inCharter := false, board := some goodBoard, specified := some true }
example : check opportunityWaiverRules fundWaiver = .valid := by decide
example : check opportunityWaiverRules { fundWaiver with board := some badBoard } = .defective ["141b.vote"] := by decide
example : check opportunityWaiverRules { fundWaiver with board := none } = .defective ["122.opportunity-source"] := by decide
example : check opportunityWaiverRules { fundWaiver with board := none, inCharter := true } = .valid := by decide
example : check opportunityWaiverRules { fundWaiver with board := some badBoard, inCharter := true } = .valid := by decide
example : check opportunityWaiverRules { fundWaiver with specified := some false } = .defective ["122.opportunity-specified"] := by
  decide
example : check opportunityWaiverRules { fundWaiver with specified := none } = .deferToCounsel ["122.opportunity-specified"] := by
  decide

/-! ## Sections added to complete the chapter -/

example : check afterFormChangeRules ⟨.outOfCorporation, .owedByIt, some true⟩ = .valid := by decide
example : ∀ c ∈ [(FormChange.intoCorporation, OldRight.owedByIt, "265f.debts"), (.intoCorporation, .ownedByIt, "265f.property"),
      (.intoCorporation, .personalLiability, "265e.persons"), (.outOfCorporation, .owedByIt, "266h.debts"),
      (.outOfCorporation, .ownedByIt, "266h.property"), (.outOfCorporation, .personalLiability, "266e.persons"),
      (.fromAbroad, .owedByIt, "388i.debts"), (.fromAbroad, .ownedByIt, "388i.property"), (.fromAbroad, .personalLiability, "388e.persons"),
      (.toAbroad, .owedByIt, "390f.debts"), (.toAbroad, .ownedByIt, "390f.property"), (.toAbroad, .personalLiability, "390d.persons"),
      (.intoCorporation, .goesOn (some false), "265g.goes-on"), (.outOfCorporation, .goesOn (some false), "266f.goes-on"),
      (.intoDelawareEntity, .goesOn (some false), "266f.goes-on"), (.fromAbroad, .goesOn (some false), "388j.goes-on"),
      (.toAbroad, .goesOn (some false), "390d.goes-on"), (.intoCorporation, .age, "265d.age"), (.fromAbroad, .age, "388d.age"),
      (.outOfCorporation, .oldLaw, "266e.law"), (.fromAbroad, .oldLaw, "388f.law"), (.toAbroad, .oldLaw, "390d.law")],
    check afterFormChangeRules ⟨c.1, c.2.1, some false⟩ = .deferToCounsel [c.2.2] ∧ check afterFormChangeRules ⟨c.1, c.2.1, some true⟩ = .valid := by decide
/-- Somebody agreed otherwise, or nobody knows. -/
example : ∀ c ∈ [(FormChange.intoCorporation, "265g.exception"), (.outOfCorporation, "266f.exception"), (.intoDelawareEntity, "266f.exception"),
      (.fromAbroad, "388j.exception"), (.toAbroad, "390d.exception")], ∀ o ∈ [none, some true],
    check afterFormChangeRules ⟨c.1, .goesOn o, some true⟩ = .deferToCounsel [c.2] := by decide
/-- What the four laws do not say. -/
example : ∀ c ∈ [(FormChange.outOfCorporation, "266h.age"), (.intoDelawareEntity, "266h.age"), (.toAbroad, "390f.age")],
    check afterFormChangeRules ⟨c.1, .age, some true⟩ = .deferToCounsel [c.2] := by decide
example : ∀ c ∈ [(FormChange.intoCorporation, "265e.law"), (.intoDelawareEntity, "266h.law")],
    check afterFormChangeRules ⟨c.1, .oldLaw, some true⟩ = .deferToCounsel [c.2] := by decide

/-! ## §271: the price of a sale of the assets, and dropping it -/

example : check assetSalePriceRules ⟨[.money, .securities], some true⟩ = .valid := by decide
example : check assetSalePriceRules ⟨[], some true⟩ = .defective ["271a.price"] := by decide
example : check assetSalePriceRules ⟨[.debtsTakenOver], some true⟩ = .valid := by decide
example : check assetSalePriceRules ⟨[.otherProperty], none⟩ = .deferToCounsel ["271a.board-view"] := by decide

example : check assetSaleDroppedRules ⟨true, some false⟩ = .valid := by decide
example : check assetSaleDroppedRules ⟨false, some false⟩ = .defective ["271b.board"] := by decide
example : check assetSaleDroppedRules ⟨true, some true⟩ = .deferToCounsel ["271b.contract"] := by decide

/-! ## §251(c): must the stockholders vote -/

def target : MergerVoteNeeded := { merges := true, exemption := .none, charterAsks := false }
example : check mergerVoteNeededRules target = .valid := by decide
example : check mergerVoteNeededRules { target with merges := false } = .defective ["251c.who-votes"] := by decide
example : check mergerVoteNeededRules { target with merges := false, charterAsks := true } = .valid := by decide
example : check mergerVoteNeededRules { target with merges := false, charterAsks := none } = .deferToCounsel ["251c.who-votes"] := by decide
example : check mergerVoteNeededRules { target with exemption := .claimed (some true) } = .defective ["251c.who-votes"] := by decide
example : check mergerVoteNeededRules { target with exemption := .claimed (some false) } = .valid := by decide
example : check mergerVoteNeededRules { target with exemption := .claimed none } = .deferToCounsel ["251c.who-votes"] := by decide

/-! ## §§259, 261(a)(1): old claims after a merger, and the premium of a failed one -/

example : check claimAfterMergerRules ⟨.debt, true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.debt, false, true⟩ = .defective ["259a.debts"] := by decide
example : check claimAfterMergerRules ⟨.debt, true, false⟩ = .deferToCounsel ["259a.debts"] := by decide
example : check claimAfterMergerRules ⟨.pendingSuit, true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.pendingSuit, false, true⟩ = .defective ["261b.lawsuits"] := by decide
example : check claimAfterMergerRules ⟨.pendingSuit, true, false⟩ = .deferToCounsel ["261b.lawsuits"] := by decide

example : check claimAfterMergerRules ⟨.owedToIt, true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.owedToIt, false, true⟩ = .defective ["259a.rights"] := by decide
example : check claimAfterMergerRules ⟨.owedToIt, true, false⟩ = .deferToCounsel ["259a.rights"] := by decide
/-- The survivor sells the building of the company that disappeared, then too early. -/
example : check claimAfterMergerRules ⟨.property, true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.property, false, true⟩ = .defective ["259a.rights"] := by decide
/-- A mortgage on that building, before and after the merger. -/
example : check claimAfterMergerRules ⟨.lien (some false), true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.lien (some false), false, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.lien (some false), true, false⟩ = .deferToCounsel ["259a.liens"] := by decide
example : check claimAfterMergerRules ⟨.lien (some true), true, true⟩ = .deferToCounsel ["259a.liens"] := by decide
example : check claimAfterMergerRules ⟨.lien none, true, true⟩ = .deferToCounsel ["259a.liens"] := by decide
/-- The member of the old association, then somebody who bought shares last year. -/
example : check claimAfterMergerRules ⟨.membersLiability true, true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.membersLiability false, true, true⟩ = .defective ["254e.members-liability"] := by decide
example : check claimAfterMergerRules ⟨.membersLiability true, true, false⟩ = .deferToCounsel ["254e.members-liability"] := by decide
example : check claimAfterMergerRules ⟨.membersLiability false, false, true⟩ = .deferToCounsel ["254e.members-liability"] := by decide
/-- The surviving bank as trustee. -/
example : check claimAfterMergerRules ⟨.trusteeOffice true (some false), true, true⟩ = .valid := by decide
example : check claimAfterMergerRules ⟨.trusteeOffice true (some true), true, true⟩ = .defective ["259b.trustee"] := by decide
example : check claimAfterMergerRules ⟨.trusteeOffice true (some false), false, true⟩ = .defective ["259b.trustee"] := by decide
example : check claimAfterMergerRules ⟨.trusteeOffice true none, true, true⟩ = .deferToCounsel ["259b.trustee"] := by decide
example : check claimAfterMergerRules ⟨.trusteeOffice false (some false), true, true⟩ = .deferToCounsel ["259b.trustee"] := by decide
example : check claimAfterMergerRules ⟨.trusteeOffice true (some false), true, false⟩ = .deferToCounsel ["259b.trustee"] := by decide
/-- Acme, Inc. gets a holding company that is also called Acme, Inc. -/
example : check claimAfterMergerRules ⟨.oldCertificates true true, true, true⟩ = .valid := by decide
example : ∀ c ∈ [ClaimAfterMerger.mk (.oldCertificates true false) true true, ⟨.oldCertificates false true, true, true⟩, ⟨.oldCertificates true true, false, true⟩],
    check claimAfterMergerRules c = .deferToCounsel ["251g.old-certificates"] := by decide

def premium : LostPremium := { agreementSays := true, otherAtFault := true }
example : check lostPremiumRules premium = .valid := by decide
example : check lostPremiumRules { premium with agreementSays := none } = .deferToCounsel ["261a1.agreement"] := by decide
example : check lostPremiumRules { premium with agreementSays := false } = .defective ["261a1.agreement"] := by decide
example : check lostPremiumRules { premium with otherAtFault := false } = .defective ["261a1.fault"] := by decide
example : check lostPremiumRules { premium with ordinaryMerger := false } = .deferToCounsel ["261a1.kind"] := by decide

example : check penaltyForHoldersRules ⟨some false⟩ = .defective ["261a1.retained"] := by decide
example : check penaltyForHoldersRules ⟨some true⟩ = .deferToCounsel ["261a1.retained"] := by decide
example : check penaltyForHoldersRules ⟨none⟩ = .deferToCounsel ["261a1.retained"] := by decide

/-! ## §203(c)(5): who is an interested stockholder -/

/-- 12,000,000 shares and warrants for 1,700,000 new ones, of 90,000,000: 14.94%. -/
def fund : InterestedHolder := { owned := 12000000, canAcquire := 1700000, outstanding := 90000000, onlyByCompany := false }
example : check interestedHolderRules fund = .defective ["203c5.fifteen"] := by decide
example : check interestedHolderRules { fund with owned := 15, canAcquire := 0, outstanding := 100 } = .valid := by decide
example : check interestedHolderRules { fund with owned := 1499, canAcquire := 0, outstanding := 10000 } = .defective ["203c5.fifteen"] := by decide
example : check interestedHolderRules { fund with owned := 10, canAcquire := 6, outstanding := 100 } = .valid := by decide
example : check interestedHolderRules { fund with hadItBefore := true } = .valid := by decide
example : check interestedHolderRules { fund with owned := 20, canAcquire := 0, outstanding := 100, companyOrSubsidiary := true } =
    .defective ["203c5.outsider"] := by decide
/-- 16% since long before the holding company was put on top, then 16% only because it was. -/
example : check interestedHolderRules { fund with owned := 16, canAcquire := 0, outstanding := 100, onlyByHoldingMerger := true } =
    .defective ["251g.not-by-merger"] := by decide
def passive : InterestedHolder := { owned := 158, outstanding := 1000, onlyByCompany := true, boughtSince := false }
example : check interestedHolderRules passive = .defective ["203c5.not-passive"] := by decide
example : check interestedHolderRules { passive with boughtSince := true } = .valid := by decide
example : check interestedHolderRules { passive with boughtSince := none } = .deferToCounsel ["203c5.not-passive"] := by decide
example : check interestedHolderRules { passive with onlyByCompany := none } = .deferToCounsel ["203c5.not-passive"] := by decide

/-! ## §124(1): compensation for a cancelled contract -/

example : check cancelledContractRules ⟨.expectedProfit⟩ = .defective ["124.compensation"] := by decide
example : check cancelledContractRules ⟨.loss⟩ = .deferToCounsel ["124.compensation"] := by decide

/-! ## §203(c)(1) to (3) and (b)(5): what counts, and with whom -/

example : check coveredDealRules ⟨.mergerWithHolder, some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.mergerCausedByHolder (some false), some true⟩ = .defective ["203c3i.merger"] := by decide
/-- A small sale can come with a pledge, which has no lower limit. -/
example : check coveredDealRules ⟨.assets 9 100 100 false, none⟩ = .deferToCounsel ["203c3ii.assets"] := by decide
example : check coveredDealRules ⟨.mergerCausedByHolder none, some true⟩ = .deferToCounsel ["203c3i.merger"] := by decide
example : check coveredDealRules ⟨.assets 10 100 1000 false, some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.assets 10 1000 100 false, some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.assets 9 99 99 false, some true⟩ = .defective ["203c3ii.assets"] := by decide
example : check coveredDealRules ⟨.assets 9 91 91 false, some true⟩ = .defective ["203c3ii.assets"] := by decide
example : check coveredDealRules ⟨.assets 10 100 100 true, some true⟩ = .defective ["203c3ii.assets"] := by decide
example : check coveredDealRules ⟨.assets 0 0 0 false, some true⟩ = .defective ["203c3ii.assets"] := by decide
example : check coveredDealRules ⟨.stock .company (some true), some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.stock .company (some false), some true⟩ = .defective ["203c3iii.stock"] := by decide
example : check coveredDealRules ⟨.stock .subsidiary (some false), some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.stock .olderRightOrHoldingMerger (some false), some true⟩ = .defective ["203c3iii.stock"] := by decide
example : check coveredDealRules ⟨.stock .olderRightOrHoldingMerger (some true), some true⟩ = .deferToCounsel ["203c3iii.stock"] := by decide
example : check coveredDealRules ⟨.partGrows (some false), some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.partGrows (some true), some true⟩ = .defective ["203c3iv.part"] := by decide
example : check coveredDealRules ⟨.benefit (some false), some true⟩ = .valid := by decide
example : check coveredDealRules ⟨.benefit (some true), some true⟩ = .defective ["203c3v.benefit"] := by decide

example : check countedTogetherRules ⟨.control (some true), some true⟩ = .valid := by decide
example : check countedTogetherRules ⟨.control (some false), some true⟩ = .defective ["203c1.affiliate"] := by decide
example : check countedTogetherRules ⟨.control (some false), some false⟩ = .deferToCounsel ["203c1.affiliate"] := by decide
example : check countedTogetherRules ⟨.family false, none⟩ = .deferToCounsel ["203c2.associate"] := by decide
example : check countedTogetherRules ⟨.twentyPercent (some false), some true⟩ = .valid := by decide
example : check countedTogetherRules ⟨.twentyPercent (some true), some true⟩ = .defective ["203c1.affiliate"] := by decide
example : check countedTogetherRules ⟨.roleOrClassStake, some true⟩ = .valid := by decide
example : check countedTogetherRules ⟨.trust (some false), some true⟩ = .defective ["203c2.associate"] := by decide
example : check countedTogetherRules ⟨.family true, some true⟩ = .valid := by decide
example : check countedTogetherRules ⟨.family false, some true⟩ = .defective ["203c2.associate"] := by decide

example : check accidentalHolderRules ⟨some true, some true, some true⟩ = .valid := by decide
example : check accidentalHolderRules ⟨some false, some true, some true⟩ = .defective ["203b5.accident"] := by decide
example : check accidentalHolderRules ⟨some true, some false, some true⟩ = .defective ["203b5.sold"] := by decide
example : check accidentalHolderRules ⟨some true, some true, some false⟩ = .defective ["203b5.otherwise"] := by decide

/-- After a tender offer nobody had to vote on the agreement: §261(a)(2) does not say what counts then. -/
example : check representativeRules { settlement with adopted := .never, noVoteNeeded := true } = .deferToCounsel ["261a2.adopted"] := by decide

/-- From a corporation into a Delaware LLC. -/
example : check afterFormChangeRules ⟨.intoDelawareEntity, .owedByIt, some true⟩ = .valid := by decide
example : check afterFormChangeRules ⟨.intoDelawareEntity, .personalLiability, some true⟩ = .deferToCounsel ["266h.persons"] := by decide
example : check afterFormChangeRules ⟨.outOfCorporation, .personalLiability, some true⟩ = .valid := by decide

end GovLean.Tests.Deals
