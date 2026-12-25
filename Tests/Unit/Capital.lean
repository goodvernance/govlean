import GovLean.US.DE.DGCL.Capital

/-!
# Tests: capital, buybacks, dividends and classes of stock

For each limit, the last value that passes and the first that fails. All facts are invented.
-/

namespace GovLean.Tests.Capital
open GovLean.US.DE

def board : BoardAct := { total := 3, inOffice := 3, form := .meeting 3 2, consentRestricted := false }
/-- A board of three where only one director turned up. -/
def noQuorum : BoardAct := { board with form := .meeting 1 1 }

/-- Assets of $300,000, debts of $99,000, capital of $1,000: a surplus of $200,000. -/
def money : CapitalPosition := .ofDollars 300000 99000 1000 (some true)
example : money.surplus = 200000 * 10000 := by decide

/-! ## Can the company buy back my departing co-founder's shares? -/

/-- 2,000,000 shares of common stock at $0.10, for exactly the surplus. -/
def buyback : ShareBuyback where
  board := board
  on := .ymd 2026 6 1
  kind := .purchase
  shares := 2000000
  price := 1000
  position := money
  preferred := false
  preferredOutstanding := true
  charterAllows := some true

example : check buybackRules buyback = .valid := by decide
/-- One share more than the surplus pays for, then one unit more of debt. -/
example : check buybackRules { buyback with shares := 2000001 } = .defective ["160a1.capital"] := by decide
example : check buybackRules { buyback with position := { money with liabilities := money.liabilities + 1 } } =
    .defective ["160a1.capital"] := by decide
example : check buybackRules { buyback with position := { money with capital := money.capital + 1 } } =
    .defective ["160a1.capital"] := by decide
/-- Figures nobody checked never give a certain breach. -/
example : check buybackRules { buyback with shares := 2000001, position := { money with checked := none } } =
    .deferToCounsel ["160a1.capital"] := by decide
/-- Shares handed back for nothing, by a company that has nothing. -/
example : check buybackRules { buyback with price := 0, position := .ofDollars 0 5 1 none } = .valid := by decide

example : check buybackRules { buyback with charterAllows := none } = .deferToCounsel ["102b1.buyback-charter"] := by decide
example : check buybackRules { buyback with charterAllows := some false } = .defective ["102b1.buyback-charter"] := by decide
example : check buybackRules { buyback with board := noQuorum } = .defective ["141b.quorum"] := by decide

/-- The company could redeem these shares at that price, or at one unit less. -/
example : check buybackRules { buyback with callPrice := some 1000 } = .valid := by decide
example : check buybackRules { buyback with callPrice := some 999 } = .defective ["160a2.call-price"] := by decide

/-- Out of capital: no surplus, common stock only, 100 shares at $1 that represent $100 of the $1,000 of capital. -/
def fromCapital : ShareBuyback := { buyback with
  shares := 100
  price := 10000
  position := .ofDollars 2000 1000 1000 (some true)
  preferredOutstanding := false
  retired := true
  freedCapital := 1000000 }
example : check buybackRules fromCapital = .valid := by decide
/-- The shares must be retired, and must not stand behind preferred stock. -/
example : check buybackRules { fromCapital with retired := false } = .defective ["160a1.capital"] := by decide
example : check buybackRules { fromCapital with preferredOutstanding := true } = .defective ["160a1.capital"] := by decide
example : check buybackRules { fromCapital with preferredOutstanding := true, preferred := true } = .valid := by decide
/-- One unit more than the shares' own capital: the statute is not clear, so a question. -/
example : check buybackRules { fromCapital with freedCapital := 999999 } = .deferToCounsel ["160a1.capital"] := by decide
/-- Every dollar left after the debts, then one share more. -/
example : check buybackRules { fromCapital with shares := 1000, freedCapital := 10000000 } = .valid := by decide
example : check buybackRules { fromCapital with shares := 1001, freedCapital := 10010000 } =
    .defective ["160a1.capital"] := by decide
example : check buybackRules { fromCapital with shares := 1000, freedCapital := 1000000 } =
    .deferToCounsel ["160a1.capital"] := by decide

/-- Preferred stock redeemable at $0.10 from 1 June to 30 June. -/
def terms : RedemptionTerms where
  stated := true
  price := 1000
  opens := .ymd 2026 6 1
  closes := some (.ymd 2026 6 30)
  votingSharesLeft := 1
def redeem (t : RedemptionTerms) : ShareBuyback := { buyback with kind := .redemption t }

example : check buybackRules (redeem terms) = .valid := by decide
example : check buybackRules { redeem terms with on := .ymd 2026 6 30 } = .valid := by decide
example : check buybackRules { redeem terms with on := .ymd 2026 7 1 } = .defective ["151b.redemption-terms"] := by decide
example : check buybackRules { redeem terms with on := .ymd 2026 5 31 } = .defective ["151b.redemption-terms"] := by decide
example : check buybackRules (redeem { terms with price := 1001 }) = .defective ["151b.redemption-terms"] := by decide
example : check buybackRules (redeem { terms with stated := false }) = .defective ["160a3.redeemable"] := by decide
/-- The limit on the price of a purchase is not one on a redemption. -/
example : check buybackRules { redeem terms with callPrice := some 999 } = .valid := by decide
/-- The last voting share. -/
example : check buybackRules (redeem { terms with votingSharesLeft := 0 }) =
    .defective ["151b.voting-stock-left"] := by decide
example : check buybackRules (redeem { terms with votingSharesLeft := 0, excepted := some true }) = .valid := by decide
example : check buybackRules (redeem { terms with votingSharesLeft := 0, excepted := none }) =
    .deferToCounsel ["151b.voting-stock-left"] := by decide
/-- The board did not act. Shares that the company chose to redeem need it; if the holder or an event forced it, or nobody
knows, that is a question. -/
def unapproved (t : RedemptionTerms) : ShareBuyback := { redeem t with board := noQuorum }
example : check buybackRules (redeem { terms with companyChose := some true }) = .valid := by decide
example : check buybackRules (unapproved { terms with companyChose := some true }) = .defective ["141b.quorum"] := by decide
example : check buybackRules (unapproved { terms with companyChose := some false }) = .deferToCounsel ["141b.quorum"] := by decide
example : check buybackRules (unapproved terms) = .deferToCounsel ["141b.quorum"] := by decide

/-! ## Shares that do not vote -/

def vote (b : HeldBlock) : HeldVoteCount := ⟨.ymd 2026 6 1, [{ holder := .other, counted := true }, b]⟩

example : check heldVoteRules (vote { holder := .other, counted := true }) = .valid := by decide
example : check heldVoteRules (vote { holder := .other, counted := false, tookPart := some true }) =
    .defective ["212a.nobody-left-out"] := by decide
/-- The holder stayed away, or nobody knows. -/
example : check heldVoteRules (vote { holder := .other, counted := false, tookPart := some false }) = .valid := by decide
example : check heldVoteRules (vote { holder := .other, counted := false }) = .deferToCounsel ["212a.nobody-left-out"] := by
  decide
example : check heldVoteRules (vote { holder := .company, counted := false }) = .valid := by decide
example : check heldVoteRules (vote { holder := .company, counted := true }) = .defective ["160c.own-shares"] := by decide
example : check heldVoteRules (vote { holder := .company, counted := true, fiduciary := true }) = .valid := by decide
/-- Half of a corporation is not a majority; one vote more is. -/
example : check heldVoteRules (vote { holder := .corporation 50 100 (some false), counted := true }) = .valid := by decide
example : check heldVoteRules (vote { holder := .corporation 51 100 (some false), counted := true }) =
    .defective ["160c.own-shares"] := by decide
/-- A corporation controlled without a majority is a question, an LLC is not. -/
example : check heldVoteRules (vote { holder := .corporation 50 100 (some true), counted := true }) =
    .deferToCounsel ["160c.own-shares"] := by decide
example : check heldVoteRules (vote { holder := .corporation 50 100 (some true), counted := false, tookPart := some true }) =
    .deferToCounsel ["212a.nobody-left-out"] := by decide
example : check heldVoteRules (vote { holder := .entity 0 100 (some true), counted := true }) =
    .defective ["160c.own-shares"] := by decide
example : check heldVoteRules (vote { holder := .entity 50 100 (some false), counted := true }) = .valid := by decide
example : check heldVoteRules (vote { holder := .entity 51 100 (some false), counted := true }) =
    .defective ["160c.own-shares"] := by decide
example : check heldVoteRules (vote { holder := .entity 50 100 none, counted := true }) =
    .deferToCounsel ["160c.own-shares"] := by decide
/-- Counted, although the holder took no part: a proxy may be missing from the record. -/
example : check heldVoteRules (vote { holder := .other, counted := true, tookPart := some false }) =
    .deferToCounsel ["216.took-part"] := by decide
example : check heldVoteRules (vote { holder := .other, counted := true, tookPart := some true }) = .valid := by decide
/-- Shares held for somebody else: a controlled corporation may vote them, for a controlled LLC the text is unclear. -/
example : check heldVoteRules (vote { holder := .corporation 51 100 (some true), counted := true, fiduciary := true }) =
    .valid := by decide
example : check heldVoteRules (vote { holder := .entity 100 100 (some true), counted := true, fiduciary := true }) =
    .deferToCounsel ["160c.own-shares"] := by decide
example : check heldVoteRules (vote { holder := .entity 50 100 (some false), counted := true, fiduciary := true }) =
    .valid := by decide

/-- Called for redemption: both the notice and the money by the day of the vote. -/
def called (notice money : Event) (counted : Bool) : HeldVoteCount :=
  vote { holder := .other, counted, tookPart := some true, redemptionNotice := notice, redemptionMoney := money }
example : check heldVoteRules (called (.on (.ymd 2026 6 1)) (.on (.ymd 2026 6 1)) false) = .valid := by decide
example : check heldVoteRules (called (.on (.ymd 2026 6 1)) (.on (.ymd 2026 6 1)) true) =
    .defective ["160d.called-shares"] := by decide
example : check heldVoteRules (called (.on (.ymd 2026 6 2)) (.on (.ymd 2026 6 1)) true) = .valid := by decide
example : check heldVoteRules (called (.on (.ymd 2026 6 1)) (.on (.ymd 2026 6 2)) true) = .valid := by decide
example : check heldVoteRules (called (.on (.ymd 2026 6 1)) .never false) = .defective ["212a.nobody-left-out"] := by decide
example : check heldVoteRules (called .never (.on (.ymd 2026 6 1)) false) = .defective ["212a.nobody-left-out"] := by decide

/-! ## Can we pay a dividend? -/

/-- $200,000 in cash, exactly the surplus. -/
def dividend : DividendDeclaration where
  board := board
  declared := .ymd 2026 6 1
  paid := .ymd 2026 6 1
  form := .paidOut (200000 * 10000)
  position := money
  netProfits := some 0
  charterAllows := some true

example : check dividendRules dividend = .valid := by decide
example : check dividendRules { dividend with form := .paidOut (200000 * 10000 + 1) } = .defective ["170a.funds"] := by decide
example : check dividendRules { dividend with form := .paidOut (200000 * 10000 + 1), position := { money with checked := none } } =
    .deferToCounsel ["170a.funds"] := by decide
example : check dividendRules { dividend with paid := .ymd 2026 5 31 } = .defective ["170a.declared-first"] := by decide
example : check dividendRules { dividend with charterAllows := none } = .deferToCounsel ["170a.charter"] := by decide
example : check dividendRules { dividend with charterAllows := some false } = .defective ["170a.charter"] := by decide
example : check dividendRules { dividend with preferredOwed := 1 } = .defective ["151c.preferred-first"] := by decide
example : check dividendRules { dividend with board := noQuorum } = .defective ["141b.quorum"] := by decide
/-- Partly from surplus and partly from profits: enough together, but the statute speaks of a company with no surplus. -/
example : check dividendRules { dividend with form := .paidOut (200000 * 10000 + 1), netProfits := some 1 } =
    .deferToCounsel ["170a.funds"] := by decide

/-- No surplus: assets of $1,500 against debts of $1,000 and capital of $1,000, and profits of $300 all paid out. The
preferred stock stands for $200 of capital, which is still there afterwards. -/
def fromProfits : DividendDeclaration := { dividend with
  form := .paidOut 3000000
  position := .ofDollars 1500 1000 1000 (some true)
  netProfits := some 3000000
  preferredCapital := 2000000 }
example : check dividendRules fromProfits = .valid := by decide
example : check dividendRules { fromProfits with netProfits := some 2999999 } = .defective ["170a.funds"] := by decide
/-- Nobody gave the profits. -/
example : check dividendRules { fromProfits with netProfits := none } = .deferToCounsel ["170a.funds"] := by decide
/-- At exactly no surplus profits may be used; with one unit of surplus that is a question. -/
example : check dividendRules { fromProfits with position := .ofDollars 2000 1000 1000 (some true) } = .valid := by decide
example : check dividendRules { fromProfits with position := { fromProfits.position with assets := 20000001 } } =
    .deferToCounsel ["170a.funds"] := by decide
/-- The capital behind the preferred stock is just whole before the dividend, then one unit short. -/
example : check dividendRules { fromProfits with preferredCapital := 5000000 } = .valid := by decide
example : check dividendRules { fromProfits with preferredCapital := 5000001 } =
    .defective ["170a.preferred-capital"] := by decide
example : check dividendRules { fromProfits with preferredCapital := 5000001, position := { fromProfits.position with checked := none } } =
    .deferToCounsel ["170a.preferred-capital"] := by decide
/-- Without preferred stock there is no such capital to make whole, even if the debts exceed the assets. -/
example : check dividendRules { fromProfits with preferredCapital := 0, position := .ofDollars 900 1000 1000 (some true) } =
    .valid := by decide
/-- More than what is left after the debts. §170 does not forbid it; other laws may. -/
example : check dividendRules { fromProfits with form := .paidOut 5000001, netProfits := some 5000001, preferredCapital := 0 } =
    .valid := by decide

/-- Partly paid shares: $0.25 paid of $1. A dividend of $0.10 on full shares gives them $0.025. -/
def partly (onPartly : Nat) : DividendDeclaration := { dividend with partlyPaid := some ⟨2500, 10000, 1000, onPartly⟩ }
example : check dividendRules (partly 250) = .valid := by decide
example : check dividendRules (partly 249) = .defective ["156.partly-paid-dividend"] := by decide
example : check dividendRules (partly 251) = .defective ["156.partly-paid-dividend"] := by decide
example : check dividendRules (partly 1000) = .defective ["156.partly-paid-dividend"] := by decide
/-- A third of $0.1000 cannot be paid to the unit: either rounding passes. -/
example : check dividendRules { dividend with partlyPaid := some ⟨1, 3, 1000, 333⟩ } = .valid := by decide
example : check dividendRules { dividend with partlyPaid := some ⟨1, 3, 1000, 334⟩ } = .valid := by decide

/-- 1,000 new shares with a total par value of 1,000, the last ones available. -/
def inStock (named : Option Nat) : DividendDeclaration := { dividend with form := .newShares 1000 1000 named 1500 500 }
example : check dividendRules (inStock (some 1000)) = .valid := by decide
example : check dividendRules (inStock (some 999)) = .defective ["173.capital-named"] := by decide
example : check dividendRules (inStock none) = .defective ["173.capital-named"] := by decide
/-- The amount named must be there as surplus. -/
example : check dividendRules (inStock (some (200000 * 10000))) = .valid := by decide
example : check dividendRules (inStock (some (200000 * 10000 + 1))) = .defective ["170a.funds"] := by decide
example : check dividendRules { dividend with form := .newShares 1000 1000 (some 1000) 1499 500 } =
    .deferToCounsel ["161.dividend-shares"] := by decide
example : check dividendRules { dividend with form := .newShares 1000 1000 (some 1000) 1000 500 } =
    .deferToCounsel ["161.dividend-shares"] := by decide
example : check dividendRules { dividend with form := .newShares 1000 1000 (some 1000) 999 0 } =
    .defective ["161.dividend-shares"] := by decide
/-- A split needs shares, but no surplus and no capital. -/
example : check dividendRules { dividend with form := .split 1000 1000 0, position := .ofDollars 0 5 1 none } = .valid := by decide
/-- It is not a dividend, so unpaid preferred dividends do not stop it. -/
example : check dividendRules { dividend with form := .split 1000 1000 0, preferredOwed := 1 } = .valid := by decide
example : check dividendRules { dividend with form := .split 9000 9000 0, partlyPaid := some ⟨50, 100, 9, 9⟩ } = .valid := by decide
/-- Partly paid shares that get none, or half: §156 is about dividends and does not say. -/
example : check dividendRules { dividend with form := .split 9000 9000 0, partlyPaid := some ⟨50, 100, 10, 0⟩ } =
    .deferToCounsel ["156.partly-paid-dividend"] := by decide
example : check dividendRules { dividend with form := .split 9000 9000 0, partlyPaid := some ⟨50, 100, 10, 5⟩ } =
    .deferToCounsel ["156.partly-paid-dividend"] := by decide
example : check dividendRules { inStock (some 1000) with partlyPaid := some ⟨50, 100, 9, 9⟩ } =
    .defective ["156.partly-paid-dividend"] := by decide
example : check dividendRules { inStock (some 1000) with preferredOwed := 1 } = .defective ["151c.preferred-first"] := by decide
example : check dividendRules { dividend with form := .split 1000 999 0 } = .defective ["161.dividend-shares"] := by decide

/-! ## Am I personally liable for it? -/

def claim : DirectorPayoutClaim where
  paid := .ymd 2020 6 1
  claimed := .ymd 2026 6 1
  unlawful := 100
  amount := 100
  stance := .tookPart
  careless := some true
  reliedInGoodFaith := some false
  byCreditors := false
  dissolvedOrInsolvent := false

example : check directorPayoutRules claim = .valid := by decide
example : check directorPayoutRules { claim with claimed := .ymd 2026 6 2 } = .defective ["174a.six-years"] := by decide
example : check directorPayoutRules { claim with claimed := .ymd 2020 5 31 } = .defective ["174a.six-years"] := by decide
example : check directorPayoutRules { claim with amount := 101 } = .defective ["174a.amount"] := by decide
example : check directorPayoutRules { claim with careless := some false } = .defective ["174a.fault"] := by decide
example : check directorPayoutRules { claim with careless := none } = .deferToCounsel ["174a.fault"] := by decide
example : check directorPayoutRules { claim with reliedInGoodFaith := some true } = .defective ["172.no-reliance"] := by decide
example : check directorPayoutRules { claim with reliedInGoodFaith := none } = .deferToCounsel ["172.no-reliance"] := by decide
example : check directorPayoutRules { claim with byCreditors := true } = .defective ["174a.creditors"] := by decide
example : check directorPayoutRules { claim with byCreditors := true, dissolvedOrInsolvent := true } = .valid := by decide
example : check directorPayoutRules { claim with stance := .awayOrAgainst (some true) } =
    .defective ["174a.no-dissent"] := by decide
example : check directorPayoutRules { claim with stance := .awayOrAgainst (some false) } = .valid := by decide
example : check directorPayoutRules { claim with stance := .awayOrAgainst none } =
    .deferToCounsel ["174a.no-dissent"] := by decide

/-! ## Capital: setting, raising, reducing it -/

/-- Shares with a total par value of 100, sold for 1,000 in cash, all but par to surplus. -/
def decision : CapitalDecision where
  board := board
  par := 100
  price := 1000
  capital := 100
  inDollars := true
  forCash := true
  issued := .ymd 2026 6 1
  decided := .ymd 2026 6 1

example : check capitalDecisionRules decision = .valid := by decide
example : check capitalDecisionRules { decision with capital := 99 } = .defective ["154.at-least-par"] := by decide
/-- With some shares without par value, par alone is not enough. With none that has one, any amount is. -/
example : check capitalDecisionRules { decision with noParPrice := some 500 } = .defective ["154.at-least-par"] := by decide
example : check capitalDecisionRules { decision with noParPrice := some 500, capital := 101 } = .valid := by decide
example : check capitalDecisionRules { decision with par := 0, noParPrice := some 1000, capital := 0 } = .valid := by decide
example : check capitalDecisionRules { decision with capital := 1000 } = .valid := by decide
example : check capitalDecisionRules { decision with capital := 1001 } = .defective ["154.part-of-price"] := by decide
example : check capitalDecisionRules { decision with inDollars := false } = .defective ["154.in-dollars"] := by decide
example : check capitalDecisionRules { decision with decided := .ymd 2026 6 2 } = .defective ["154.in-time"] := by decide
example : check capitalDecisionRules { decision with forCash := false, decided := .ymd 2026 7 31 } = .valid := by decide
example : check capitalDecisionRules { decision with forCash := false, decided := .ymd 2026 8 1 } =
    .defective ["154.in-time"] := by decide
example : check capitalDecisionRules { decision with board := noQuorum } = .defective ["141b.quorum"] := by decide
example : { decision with noParPrice := some 500 }.default = 600 := by decide
example : decision.default = 100 := by decide

def increase : CapitalIncrease := { board, position := money, amount := 200000 * 10000 }
example : check capitalIncreaseRules increase = .valid := by decide
example : check capitalIncreaseRules { increase with amount := 200000 * 10000 + 1 } = .defective ["154.increase"] := by decide
example : check capitalIncreaseRules { increase with amount := 200000 * 10000 + 1, position := { money with checked := none } } =
    .deferToCounsel ["154.increase"] := by decide
example : check capitalIncreaseRules { increase with board := noQuorum } = .defective ["141b.quorum"] := by decide

def retirement : ShareRetirement where
  board := board
  shares := 100
  heldByCompany := 100
  reducesCapital := true
  reductionResolved := true
  reissueForbidden := some false

example : check retirementRules retirement = .valid := by decide
example : check retirementRules { retirement with shares := 101 } = .defective ["243a.held-by-company"] := by decide
example : check retirementRules { retirement with reductionResolved := false } = .defective ["243c.reduction"] := by decide
example : check retirementRules { retirement with reductionResolved := false, reducesCapital := false } = .valid := by decide
example : check retirementRules { retirement with board := noQuorum } = .defective ["141b.quorum"] := by decide
example : check retirementDuties retirement = .valid := by decide
example : check retirementDuties { retirement with reissueForbidden := some true } = .defective ["243b.certificate"] := by decide
example : check retirementDuties { retirement with reissueForbidden := none } = .deferToCounsel ["243b.certificate"] := by decide
example : check retirementDuties { retirement with reissueForbidden := some true, certificateFiled := true } = .valid := by decide

/-- 100 of capital taken off, with just enough left for the debts. -/
def cut (way : CapitalCut) (amount : Nat) : CapitalReduction :=
  { board, way, amount, assetsAfter := 500, debts := 500, checked := some true }
example : check capitalReductionRules (cut (.retiredShares 100) 100) = .valid := by decide
example : check capitalReductionRules (cut (.retiredShares 100) 101) = .defective ["244a.amount"] := by decide
example : check capitalReductionRules (cut (.buyback 60 40) 100) = .valid := by decide
example : check capitalReductionRules (cut (.buyback 60 40) 101) = .defective ["244a.amount"] := by decide
example : check capitalReductionRules (cut (.conversion 80 50 30) 100) = .valid := by decide
example : check capitalReductionRules (cut (.conversion 80 50 30) 101) = .defective ["244a.amount"] := by decide
example : check capitalReductionRules (cut (.toSurplus 60 40 0) 100) = .valid := by decide
example : check capitalReductionRules (cut (.toSurplus 60 40 0) 101) = .defective ["244a.amount"] := by decide
/-- Some of the capital of shares without par value, but not all of it. -/
example : check capitalReductionRules (cut (.toSurplus 0 0 100) 99) = .valid := by decide
example : check capitalReductionRules (cut (.toSurplus 0 0 100) 100) = .defective ["244a.amount"] := by decide
example : check capitalReductionRules { cut (.retiredShares 100) 100 with debts := 501 } = .defective ["244b.debts"] := by decide
/-- A founder still owes money for shares, and the board wants to let that go by reducing the capital. -/
example : check capitalReductionRules { cut (.retiredShares 100) 100 with releasesUnpaid := some true } = .deferToCounsel ["244b.unpaid-shares"] := by decide
example : check capitalReductionRules { cut (.retiredShares 100) 100 with releasesUnpaid := none } = .deferToCounsel ["244b.unpaid-shares"] := by decide
example : check capitalReductionRules { cut (.retiredShares 100) 100 with checked := none } =
    .deferToCounsel ["244b.debts"] := by decide
example : check capitalReductionRules { cut (.retiredShares 100) 100 with debts := 501, checked := none } =
    .deferToCounsel ["244b.debts"] := by decide
example : check capitalReductionRules { cut (.retiredShares 100) 100 with board := noQuorum } =
    .defective ["141b.quorum"] := by decide

/-! ## A new series of preferred stock -/

/-- 1,000 shares of Series A, the last ones left, issued on the day the certificate took effect. -/
def seriesA : SeriesCreation where
  board := board
  resolved := .ymd 2026 6 1
  boardMaySetTerms := true
  shares := 1000
  classAuthorized := 5000
  taken := 4000
  effective := .on (.ymd 2026 6 1)
  copiesResolution := true
  statesNumber := true
  issued := .ymd 2026 6 1

example : check seriesCreationRules seriesA = .valid := by decide
example : check seriesCreationRules { seriesA with boardMaySetTerms := false } = .defective ["151a.board-power"] := by decide
example : check seriesCreationRules { seriesA with effective := .never } = .defective ["151g.filed-first"] := by decide
example : check seriesCreationRules { seriesA with issued := .ymd 2026 5 31 } = .defective ["151g.filed-first"] := by decide
example : check seriesCreationRules { seriesA with resolved := .ymd 2026 6 2 } = .defective ["151g.filed-first"] := by decide
example : check seriesCreationRules { seriesA with copiesResolution := false } = .defective ["151g.content"] := by decide
example : check seriesCreationRules { seriesA with statesNumber := false } = .defective ["151g.content"] := by decide
/-- One share more than is free: a question. More than the whole class: a breach. -/
example : check seriesCreationRules { seriesA with taken := 4001 } = .deferToCounsel ["151g.series-fits"] := by decide
example : check seriesCreationRules { seriesA with shares := 5000 } = .deferToCounsel ["151g.series-fits"] := by decide
example : check seriesCreationRules { seriesA with shares := 5001, taken := 0 } = .defective ["151g.series-fits"] := by decide
example : check seriesCreationRules { seriesA with board := noQuorum } = .defective ["141b.quorum"] := by decide

/-- Series A has 400 shares outstanding, and other series have 3,000 of the 5,000 authorized. -/
def update (change : SeriesChange) : SeriesUpdate :=
  { board, change, classAuthorized := 5000, takenByOthers := 3000, everIssued := 500, outstanding := 400, filed := true }
example : check seriesUpdateRules (update (.resize 2000 false (some true))) = .valid := by decide
example : check seriesUpdateRules (update (.resize 2001 false (some true))) = .deferToCounsel ["151g.ceiling"] := by decide
example : check seriesUpdateRules (update (.resize 5000 false (some true))) = .deferToCounsel ["151g.ceiling"] := by decide
example : check seriesUpdateRules (update (.resize 5001 false (some true))) = .defective ["151g.ceiling"] := by decide
example : check seriesUpdateRules (update (.resize 400 false (some true))) = .valid := by decide
example : check seriesUpdateRules (update (.resize 399 false (some true))) = .defective ["151g.floor"] := by decide
example : check seriesUpdateRules (update (.resize 2000 true (some true))) = .defective ["151g.permitted"] := by decide
example : check seriesUpdateRules { update (.resize 2000 false (some true)) with filed := false } = .defective ["151g.change-filed"] := by
  decide
example : check seriesUpdateRules { update (.resize 2000 false (some true)) with board := noQuorum } = .defective ["141b.quorum"] := by
  decide
/-- The certificate does not mention the board resolution, or nobody looked. -/
example : check seriesUpdateRules (update (.resize 2000 false (some false))) = .defective ["151g.resize-content"] := by decide
example : check seriesUpdateRules (update (.resize 2000 false none)) = .deferToCounsel ["151g.resize-content"] := by decide

/-- Shares were issued once, but none is outstanding: the series can go, its terms cannot change. -/
def bought (change : SeriesChange) : SeriesUpdate := { update change with outstanding := 0 }
example : check seriesUpdateRules (bought (.eliminate true true)) = .valid := by decide
example : check seriesUpdateRules { bought (.eliminate true true) with outstanding := 1 } =
    .defective ["151g.no-holders"] := by decide
example : check seriesUpdateRules (bought (.eliminate false true)) = .defective ["151g.eliminate-content"] := by decide
example : check seriesUpdateRules (bought (.eliminate true false)) = .defective ["151g.eliminate-content"] := by decide
example : check seriesUpdateRules (bought (.newTerms true true false false false)) =
    .defective ["151g.no-holders"] := by decide
def fresh (change : SeriesChange) : SeriesUpdate := { bought change with everIssued := 0 }
example : check seriesUpdateRules (fresh (.newTerms true true false false false)) = .valid := by decide
example : check seriesUpdateRules (fresh (.newTerms true true true true false)) = .valid := by decide
example : check seriesUpdateRules (fresh (.newTerms true true true false false)) =
    .defective ["151g.change-content"] := by decide
example : check seriesUpdateRules (fresh (.newTerms false true false false false)) =
    .defective ["151g.change-content"] := by decide
example : check seriesUpdateRules (fresh (.newTerms true false false false false)) =
    .defective ["151g.change-content"] := by decide
example : check seriesUpdateRules (fresh (.newTerms true true false false true)) = .defective ["151g.permitted"] := by decide

/-! ## Terms that depend on an outside fact -/

example : check outsideFormulaRules ⟨.stockResolution, some true⟩ = .valid := by decide
example : check outsideFormulaRules ⟨.stockResolution, some false⟩ = .defective ["152c.formula"] := by decide
example : check outsideFormulaRules ⟨.stockResolution, none⟩ = .deferToCounsel ["152c.formula"] := by decide
example : check outsideFormulaRules ⟨.optionResolution, some true⟩ = .valid := by decide
example : check outsideFormulaRules ⟨.optionResolution, some false⟩ = .defective ["157d.formula"] := by decide
example : check outsideFormulaRules ⟨.optionResolution, none⟩ = .deferToCounsel ["157d.formula"] := by decide
example : check outsideFormulaRules ⟨.stockTerms, some true⟩ = .valid := by decide
example : check outsideFormulaRules ⟨.stockTerms, some false⟩ = .defective ["151a.formula"] := by decide
example : check outsideFormulaRules ⟨.stockTerms, none⟩ = .deferToCounsel ["151a.formula"] := by decide

/-- The preferred stock is to be paid first. Where is that written? -/
example : check classRightRules ⟨some .charter⟩ = .valid := by decide
example : check classRightRules ⟨some (.boardResolution (some true) (some true))⟩ = .valid := by decide
example : check classRightRules ⟨some (.boardResolution (some false) (some true))⟩ = .defective ["151a.class-right"] := by decide
example : check classRightRules ⟨some (.boardResolution none (some true))⟩ = .deferToCounsel ["151a.class-right"] := by decide
example : check classRightRules ⟨some (.boardResolution (some true) (some false))⟩ = .defective ["151g.class-right-filed"] := by decide
example : check classRightRules ⟨some (.boardResolution (some true) none)⟩ = .deferToCounsel ["151g.class-right-filed"] := by decide
example : check classRightRules ⟨some .elsewhere⟩ = .defective ["151a.class-right"] := by decide
example : check classRightRules ⟨none⟩ = .deferToCounsel ["151a.class-right"] := by decide

/-! ## Conversion, and fractions of a share -/

/-- 10 preferred shares at 3 for 2 give 15 common shares, the last ones available. -/
def conversion : ShareConversion where
  stated := true
  allowedBy := [.holder, .event]
  trigger := .holder
  sharesIn := 10
  rate := (3, 2)
  sharesOut := 15
  unissued := 15
  neededByAll := some 15
  committed := some 0
  treasuryHeld := some 0

example : check shareConversionRules conversion = .valid := by decide
example : check shareConversionRules { conversion with sharesOut := 14 } = .defective ["151e.rate"] := by decide
example : check shareConversionRules { conversion with sharesOut := 16, unissued := 16, neededByAll := some 16 } = .defective ["151e.rate"] := by decide
/-- 11 shares give 16 and a half: 16 whole ones. -/
example : check shareConversionRules { conversion with sharesIn := 11, sharesOut := 16, unissued := 16, neededByAll := some 16 } = .valid := by decide
/-- Rounded up to 17: a question. 18 is wrong either way, and so is 15. -/
example : check shareConversionRules { conversion with sharesIn := 11, sharesOut := 17, unissued := 17, neededByAll := some 17 } =
    .deferToCounsel ["151e.rate"] := by decide
example : check shareConversionRules { conversion with sharesIn := 11, sharesOut := 18, unissued := 18, neededByAll := some 18 } =
    .defective ["151e.rate"] := by decide
example : check shareConversionRules { conversion with sharesIn := 11, sharesOut := 15 } = .defective ["151e.rate"] := by decide
example : check shareConversionRules { conversion with stated := false } = .defective ["151e.stated"] := by decide
example : check shareConversionRules { conversion with trigger := .event } = .valid := by decide
example : check shareConversionRules { conversion with trigger := .company } = .defective ["151e.trigger"] := by decide
example : check shareConversionRules { conversion with unissued := 14 } = .defective ["161.conversion-shares"] := by decide
/-- Five more shares, all promised to others; then one too many of those. Nobody knows how many are promised. -/
example : check shareConversionRules { conversion with unissued := 20, committed := some 5 } = .valid := by decide
example : check shareConversionRules { conversion with unissued := 20, committed := some 6 } =
    .deferToCounsel ["161.conversion-shares"] := by decide
example : check shareConversionRules { conversion with committed := none } = .deferToCounsel ["161.conversion-shares"] := by decide
example : check shareConversionRules { conversion with unissued := 14, committed := none, neededByAll := none } =
    .defective ["161.conversion-shares"] := by decide
/-- Other holders convert too: 20 shares for all of them, or 21. Nobody knows, or the total leaves this holder out. -/
example : check shareConversionRules { conversion with unissued := 20, neededByAll := some 20 } = .valid := by decide
example : check shareConversionRules { conversion with unissued := 20, neededByAll := some 21 } =
    .defective ["161.conversion-shares"] := by decide
example : check shareConversionRules { conversion with neededByAll := none } = .deferToCounsel ["161.conversion-shares"] := by
  decide
example : check shareConversionRules { conversion with neededByAll := some 14 } =
    .deferToCounsel ["161.conversion-shares"] := by decide
/-- The company adds shares of its own: exactly enough with those left, one short, nobody said, all of them its own. -/
example : check shareConversionRules { conversion with unissued := 10, treasuryHeld := some 5 } = .valid := by decide
example : check shareConversionRules { conversion with unissued := 10, treasuryHeld := some 4 } =
    .defective ["161.conversion-shares"] := by decide
example : check shareConversionRules { conversion with unissued := 10, treasuryHeld := none } =
    .deferToCounsel ["161.conversion-shares"] := by decide
example : check shareConversionRules { conversion with treasuryHeld := none } = .valid := by decide
example : check shareConversionRules { conversion with unissued := 0, treasuryHeld := some 15, committed := none } = .valid := by
  decide
/-- One share at 1 for 10 gives a fraction only, and no new share. -/
example : check shareConversionRules { conversion with
    sharesIn := 1, rate := (1, 10), sharesOut := 0, unissued := 0, neededByAll := none, committed := none } = .valid := by decide

example : check fractionRules .issued = .valid := by decide
example : check fractionRules .soldForOwners = .valid := by decide
example : check fractionRules .dropped = .defective ["155.not-dropped"] := by decide
example : check fractionRules .roundedUp = .deferToCounsel ["155.not-dropped"] := by decide
def inCash (fair : Option Bool) (valued : Day) : FractionHandling := .cash fair valued (.ymd 2026 6 1)
example : check fractionRules (inCash (some true) (.ymd 2026 6 1)) = .valid := by decide
example : check fractionRules (inCash (some false) (.ymd 2026 6 1)) = .defective ["155.fair-value"] := by decide
example : check fractionRules (inCash none (.ymd 2026 6 1)) = .deferToCounsel ["155.fair-value"] := by decide
example : check fractionRules (inCash (some true) (.ymd 2026 5 31)) = .deferToCounsel ["155.value-date"] := by decide
example : check fractionRules (.scrip true true) = .valid := by decide
example : check fractionRules (.scrip false true) = .defective ["155.scrip"] := by decide
example : check fractionRules (.scrip true false) = .defective ["155.scrip"] := by decide

/-- Half a share votes. A voucher for half a share does not, unless it says so. -/
example : check fractionRightsRules ⟨.rightsOfFraction⟩ = .valid := by decide
example : check fractionRightsRules ⟨.rightsOfScrip (some true)⟩ = .valid := by decide
example : check fractionRightsRules ⟨.rightsOfScrip (some false)⟩ = .defective ["155.fraction-rights"] := by decide
example : check fractionRightsRules ⟨.rightsOfScrip none⟩ = .deferToCounsel ["155.fraction-rights"] := by decide
/-- Two vouchers for half a share each, exchanged for a full one: a day before the limit, on it, and without a limit. -/
example : check fractionRightsRules ⟨.fullShare (some (.ymd 2026 6 2)) (.ymd 2026 6 1) (some false)⟩ = .valid := by decide
example : check fractionRightsRules ⟨.fullShare (some (.ymd 2026 6 1)) (.ymd 2026 6 1) (some false)⟩ = .defective ["155.scrip-expired"] := by decide
example : check fractionRightsRules ⟨.fullShare none (.ymd 2036 6 1) (some false)⟩ = .valid := by decide
/-- The company may have sold the shares instead. -/
example : check fractionRightsRules ⟨.fullShare none (.ymd 2026 6 1) (some true)⟩ = .deferToCounsel ["155.scrip-sold"] := by decide
example : check fractionRightsRules ⟨.fullShare none (.ymd 2026 6 1) none⟩ = .deferToCounsel ["155.scrip-sold"] := by decide

/-! ## Certificates, and shares without one -/

def onPaper (signers offices : Nat) (bearer showsTerms showsPaid : Bool) : StockRecord :=
  { form := .certificate signers offices bearer showsTerms showsPaid (some true), severalClasses := true, partlyPaid := true }
example : check stockRecordRules (onPaper 2 2 false true true) = .valid := by decide
/-- A founder who is both president and secretary signs twice: a question. Once: a breach. -/
example : check stockRecordRules (onPaper 1 2 false true true) = .deferToCounsel ["158.two-officers"] := by decide
example : check stockRecordRules (onPaper 1 1 false true true) = .defective ["158.two-officers"] := by decide
example : check stockRecordRules (onPaper 2 2 true true true) = .defective ["158.no-bearer"] := by decide
example : check stockRecordRules (onPaper 2 2 false false true) = .defective ["151f.certificate-terms"] := by decide
example : check stockRecordRules (onPaper 2 2 false true false) = .defective ["156.amount-paid"] := by decide
example : check stockRecordRules { onPaper 2 2 false false false with severalClasses := false, partlyPaid := false } =
    .valid := by decide
/-- The certificate does not say how many shares it stands for. -/
example : check stockRecordRules { onPaper 2 2 false true true with form := .certificate 2 2 false true true (some false) } =
    .defective ["158.number-shown"] := by decide
example : check stockRecordRules { onPaper 2 2 false true true with form := .certificate 2 2 false true true none } =
    .deferToCounsel ["158.number-shown"] := by decide

def online (resolved oldReturned : Bool) (noticeSent : Option Bool) (booksShowPaid : Bool) : StockRecord :=
  { form := .uncertificated resolved oldReturned noticeSent booksShowPaid, severalClasses := true }
example : check stockRecordRules (online true true (some true) false) = .valid := by decide
example : check stockRecordRules (online false true (some true) false) = .defective ["158.form"] := by decide
example : check stockRecordRules (online true false (some true) false) = .defective ["158.form"] := by decide
example : check stockRecordRules (online true true (some false) false) = .defective ["151f.notice"] := by decide
example : check stockRecordRules (online true true none false) = .deferToCounsel ["151f.notice"] := by decide
/-- One class, fully paid, no restrictions: nothing to tell. Any of the three calls for the notice. -/
example : check stockRecordRules { online true true none false with severalClasses := false } = .valid := by decide
example : check stockRecordRules { online true true none true with severalClasses := false, partlyPaid := true } =
    .deferToCounsel ["151f.notice"] := by decide
example : check stockRecordRules { online true true none false with severalClasses := false, restricted := true } =
    .deferToCounsel ["151f.notice"] := by decide
example : check stockRecordRules { online true true (some true) false with partlyPaid := true } =
    .defective ["156.amount-paid"] := by decide

/-- A dividend goes to everybody, or only to those with a paper certificate. -/
example : check paperAndPaperlessRules ⟨.same⟩ = .valid := by decide
example : check paperAndPaperlessRules ⟨.different (some true) (some false)⟩ = .defective ["151f.same-rights"] := by decide
example : check paperAndPaperlessRules ⟨.different (some true) (some true)⟩ = .deferToCounsel ["151f.same-rights"] := by decide
example : check paperAndPaperlessRules ⟨.different (some true) none⟩ = .deferToCounsel ["151f.same-rights"] := by decide
example : check paperAndPaperlessRules ⟨.different (some false) (some false)⟩ = .deferToCounsel ["151f.same-rights"] := by decide
example : check paperAndPaperlessRules ⟨.different none (some false)⟩ = .deferToCounsel ["151f.same-rights"] := by decide

/-- A holder asks for a certificate, and the board never said that there are none. -/
def wantsPaper : CertificateRequest := { resolvedWithoutPaper := some false, alreadyGiven := false }
example : check certificateRequestRules wantsPaper = .valid := by decide
example : check certificateRequestRules { wantsPaper with alreadyGiven := true } = .defective ["158.none-yet"] := by decide
example : check certificateRequestRules { wantsPaper with resolvedWithoutPaper := none } = .deferToCounsel ["158.right-to-paper"] := by decide
example : check certificateRequestRules { wantsPaper with resolvedWithoutPaper := some true, oldPaperStillOut := some false } =
    .defective ["158.right-to-paper"] := by decide
example : check certificateRequestRules { wantsPaper with resolvedWithoutPaper := some true, oldPaperStillOut := some true } =
    .deferToCounsel ["158.right-to-paper"] := by decide
example : check certificateRequestRules { wantsPaper with resolvedWithoutPaper := some true } = .deferToCounsel ["158.right-to-paper"] := by decide

/-! ## Paying for shares -/

example : check sharePaymentRules ⟨1000, 1000, some false, some true⟩ = .valid := by decide
example : check sharePaymentRules ⟨1000, 999, some false, some true⟩ = .defective ["152d.received"] := by decide
example : check sharePaymentRules ⟨1000, 1000, none, some true⟩ = .deferToCounsel ["152d.no-fraud"] := by decide
example : check sharePaymentRules ⟨1000, 1000, some true, some true⟩ = .deferToCounsel ["152d.no-fraud"] := by decide
/-- A laptop came instead of the cash that the board had asked for. -/
example : check sharePaymentRules ⟨1000, 1000, some false, some false⟩ = .defective ["152a.form"] := by decide
example : check sharePaymentRules ⟨1000, 1000, some false, none⟩ = .deferToCounsel ["152a.form"] := by decide

/-- The company sells all 100 shares it holds at half their par value. -/
def treasury : TreasurySale where
  held := 100
  sale := {
    board := board
    resolved := .ymd 2026 6 1
    issuedOn := .ymd 2026 6 1
    shares := 100
    price := 50
    par := some 100
    authorized := 1000
    alreadyIssued := 1000
    committed := 0
    recipient := "Buyer"
    authority := .board { shares := 100, usedBefore := 0, period := (.ymd 2026 6 1, .ymd 2026 6 30), price := 50 } }
example : check treasurySaleRules treasury = .valid := by decide
/-- A new issue at that price, with no shares left, would fail. -/
example : check issuanceRules treasury.sale = .defective ["153a.par", "161.authorized"] := by decide
example : check treasurySaleRules { treasury with held := 99 } = .defective ["153c.held"] := by decide
/-- The charter lets the stockholders set the price: may the board set it all the same? -/
example : check treasurySaleRules { treasury with sale := { treasury.sale with priceLeftToBoard := some false } } =
    .deferToCounsel ["153c.board-price"] := by decide
example : check treasurySaleRules { treasury with sale := { treasury.sale with priceLeftToBoard := none } } =
    .deferToCounsel ["153c.board-price"] := by decide
example : check treasurySaleRules { treasury with sale := { treasury.sale with price := 49 } } = .defective ["152a.terms"] := by
  decide
/-- A delegate may be given a minimum price below par here. -/
example : check treasurySaleRules { treasury with sale := { treasury.sale with
    authority := .delegated { maxShares := some 100, period := some (.ymd 2026 6 1, .ymd 2026 6 30), minPrice := some 50,
                              delegate := "CEO", limitsSetByDelegate := false, usedBefore := 0 }
    recipientInBody := some false } } = .valid := by decide

/-- 51 of 100 votes set a price at par, by written consent. -/
def byHolders : StockholderPrice where
  reserved := true
  poll := ⟨100, 51, 0, 0⟩
  route := .consent { firstDelivered := .ymd 2026 6 1, sufficientOn := .ymd 2026 6 1, charterForbids := false }
  approved := 100
  charged := 100
  par := some 100

example : check stockholderPriceRules byHolders = .valid := by decide
example : check stockholderPriceRules { byHolders with reserved := false } = .defective ["153d.reserved"] := by decide
example : check stockholderPriceRules { byHolders with poll := ⟨100, 50, 0, 0⟩ } = .defective ["153d.majority"] := by decide
example : check stockholderPriceRules { byHolders with poll := ⟨100, 101, 0, 0⟩ } = .defective ["153d.majority"] := by decide
/-- The charter asks for two thirds of 99 votes: 66 reach it, 65 do not. -/
example : check stockholderPriceRules { byHolders with poll := ⟨99, 66, 0, 0⟩, greaterVote := some (.atLeast 2 3) } = .valid := by
  decide
example : check stockholderPriceRules { byHolders with poll := ⟨99, 65, 0, 0⟩, greaterVote := some (.atLeast 2 3) } =
    .defective ["153d.greater-vote"] := by decide
example : check stockholderPriceRules { byHolders with charged := 101 } = .defective ["153b.price-followed"] := by decide
example : check stockholderPriceRules { byHolders with par := some 101 } = .defective ["153a.stockholder-price-par"] := by
  decide
example : check stockholderPriceRules { byHolders with par := some 101, treasury := true } = .valid := by decide
example : check stockholderPriceRules { byHolders with par := none, approved := 0, charged := 0 } = .valid := by decide
example : check stockholderPriceRules { byHolders with route := .consent {
    firstDelivered := .ymd 2026 6 1, sufficientOn := .ymd 2026 6 1, charterForbids := true } } =
    .defective ["228a.permitted"] := by decide
/-- At a meeting: notice of 10 days passes, 9 does not. -/
def atMeeting (held : Day) : StockholderPrice := { byHolders with
  route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 6 1, held, special := true, purposeStated := true } }
example : check stockholderPriceRules (atMeeting (.ymd 2026 6 11)) = .valid := by decide
example : check stockholderPriceRules (atMeeting (.ymd 2026 6 10)) = .defective ["222b.notice"] := by decide

/-! ## Shares not paid in full -/

/-- The rest of the price, called on 30 days' notice. -/
def call : ShareCall where
  board := board
  price := 100
  before := 40
  call := 60
  noticeGiven := .ymd 2026 6 1
  due := .ymd 2026 7 1
  saysWhenAndWhere := true
  sentToAll := true
  boardFoundNeed := some true

example : check shareCallRules call = .valid := by decide
example : check shareCallRules { call with boardFoundNeed := some false } = .defective ["163.necessities"] := by decide
example : check shareCallRules { call with boardFoundNeed := none } = .deferToCounsel ["163.necessities"] := by decide
example : check shareCallRules { call with call := 61 } = .defective ["163.balance"] := by decide
example : check shareCallRules { call with before := 41 } = .defective ["163.balance"] := by decide
example : check shareCallRules { call with due := .ymd 2026 6 30 } = .defective ["163.thirty-days"] := by decide
example : check shareCallRules { call with saysWhenAndWhere := false } = .defective ["163.notice-content"] := by decide
example : check shareCallRules { call with sentToAll := false } = .defective ["163.every-holder"] := by decide
example : check shareCallRules { call with board := noQuorum } = .defective ["141b.quorum"] := by decide

/-- Seven days after the advertisement and twenty after the letter; five shares at 10 pay the 41 due, four would not. -/
def sale : DelinquentSale where
  properlyCalled := some true
  due := .ymd 2026 7 1
  sold := .ymd 2026 7 22
  publicSale := true
  advertised := .on (.ymd 2026 7 15)
  mailed := .on (.ymd 2026 7 2)
  noticesComplete := true
  owed := 41
  sharesSold := 5
  pricePerShare := 10

example : check delinquentSaleRules sale = .valid := by decide
example : check delinquentSaleRules { sale with properlyCalled := some false } = .defective ["164.proper-call"] := by decide
example : check delinquentSaleRules { sale with properlyCalled := none } = .deferToCounsel ["164.proper-call"] := by decide
example : check delinquentSaleRules { sale with due := .ymd 2026 7 21 } = .valid := by decide
example : check delinquentSaleRules { sale with due := .ymd 2026 7 22 } = .defective ["164.overdue"] := by decide
example : check delinquentSaleRules { sale with publicSale := false } = .defective ["164.public-sale"] := by decide
example : check delinquentSaleRules { sale with advertised := .on (.ymd 2026 7 16) } = .defective ["164.advertised"] := by
  decide
example : check delinquentSaleRules { sale with advertised := .never } = .defective ["164.advertised"] := by decide
example : check delinquentSaleRules { sale with mailed := .on (.ymd 2026 7 3) } = .defective ["164.mailed"] := by decide
example : check delinquentSaleRules { sale with mailed := .never } = .defective ["164.mailed"] := by decide
example : check delinquentSaleRules { sale with noticesComplete := false } = .defective ["164.notice-content"] := by decide
example : check delinquentSaleRules { sale with owed := 40 } = .deferToCounsel ["164.no-more-than-needed"] := by decide

/-- A year and a day after the company sued. -/
def forfeiture : ShareForfeiture where
  noBidder := true
  sued := .on (.ymd 2026 8 1)
  collected := false
  forfeited := .ymd 2027 8 2

example : check forfeitureRules forfeiture = .valid := by decide
example : check forfeitureRules { forfeiture with forfeited := .ymd 2027 8 1 } = .deferToCounsel ["164.one-year"] := by decide
example : check forfeitureRules { forfeiture with forfeited := .ymd 2027 7 31 } = .defective ["164.one-year"] := by decide
example : check forfeitureRules { forfeiture with sued := .never } = .deferToCounsel ["164.one-year"] := by decide
example : check forfeitureRules { forfeiture with noBidder := false } = .defective ["164.no-bidder"] := by decide
example : check forfeitureRules { forfeiture with collected := true } = .defective ["164.not-collected"] := by decide

/-- A creditor claims the unpaid 60 of 100, on the last day. -/
def unpaid : UnpaidShareClaim where
  holder := .original
  price := 100
  paid := 40
  amount := 60
  assets := some 999
  creditorClaims := some 1000
  judgmentUnpaid := true
  issued := .ymd 2020 6 1
  claimed := .ymd 2026 6 1

example : check unpaidShareRules unpaid = .valid := by decide
example : check unpaidShareRules { unpaid with amount := 61 } = .defective ["162a.balance"] := by decide
/-- A share that is fully paid owes nothing. -/
example : check unpaidShareRules { unpaid with paid := 100, amount := 0 } = .defective ["162a.balance"] := by decide
example : check unpaidShareRules { unpaid with assets := some 1000 } = .defective ["162a.assets-short"] := by decide
/-- Nobody has seen the accounts. -/
example : check unpaidShareRules { unpaid with assets := none } = .deferToCounsel ["162a.assets-short"] := by decide
example : check unpaidShareRules { unpaid with creditorClaims := none } = .deferToCounsel ["162a.assets-short"] := by decide
example : check unpaidShareRules { unpaid with judgmentUnpaid := false } = .defective ["162b.judgment-first"] := by decide
example : check unpaidShareRules { unpaid with judgmentUnpaid := false, byReceiver := true } =
    .deferToCounsel ["162b.judgment-first"] := by decide
example : check unpaidShareRules { unpaid with holder := .buyer (some true) } = .valid := by decide
example : check unpaidShareRules { unpaid with holder := .buyer (some false) } = .defective ["162c.good-faith-buyer"] := by
  decide
example : check unpaidShareRules { unpaid with holder := .buyer none } = .deferToCounsel ["162c.good-faith-buyer"] := by decide
example : check unpaidShareRules { unpaid with holder := .lender } = .defective ["162d.lender"] := by decide
example : check unpaidShareRules { unpaid with holder := .fiduciary } = .defective ["162d.fiduciary"] := by decide
example : check unpaidShareRules { unpaid with claimed := .ymd 2026 6 2 } = .defective ["162e.six-years"] := by decide

/-! ## Sections added to complete the chapter -/

example : check directorContributionRules ⟨true, some true⟩ = .valid := by decide
example : check directorContributionRules ⟨false, some true⟩ = .defective ["174b.held-liable"] := by decide
example : check directorContributionRules ⟨true, some false⟩ = .defective ["174b.concurred"] := by decide

/-- The director paid 240. Those who knew received 300 together, this one 100: a third. -/
def subrogation : DirectorSubrogation :=
  { heldLiable := true, directorPaid := 240, knew := true, received := 100, receivedByAllWhoKnew := 300, asked := 80 }
example : check directorSubrogationRules subrogation = .valid := by decide
example : check directorSubrogationRules { subrogation with asked := 81 } = .defective ["174c.proportion"] := by decide
example : check directorSubrogationRules { subrogation with received := 301, asked := 1 } = .defective ["174c.proportion"] := by decide
example : check directorSubrogationRules { subrogation with directorPaid := 900, asked := 101 } = .deferToCounsel ["174c.proportion"] := by decide
example : check directorSubrogationRules { subrogation with heldLiable := false } = .defective ["174c.held-liable"] := by decide
example : check directorSubrogationRules { subrogation with knew := false } = .defective ["174c.knew"] := by decide

/-- Served five days before the hearing. -/
def lost : LostCertificateSuit where
  refused := true
  ownerOrRepresentative := true
  lossShown := true
  goodReasonAgainst := false
  bondGiven := true
  complaintComplete := true
  served := .on (.ymd 2026 3 1)
  hearing := some (.ymd 2026 3 6)
example : check lostCertificateSuitRules lost = .valid := by decide
example : check lostCertificateSuitRules { lost with refused := false } = .defective ["168a.refused"] := by decide
example : check lostCertificateSuitRules { lost with ownerOrRepresentative := false } = .defective ["168a.owner"] := by decide
example : check lostCertificateSuitRules { lost with lossShown := false } = .defective ["168b.lost"] := by decide
example : check lostCertificateSuitRules { lost with goodReasonAgainst := true } = .defective ["168b.no-cause"] := by decide
example : check lostCertificateSuitRules { lost with bondGiven := false } = .deferToCounsel ["168b.bond"] := by decide
example : check lostCertificateSuitRules { lost with complaintComplete := false } = .deferToCounsel ["168a.complaint"] := by decide
example : check lostCertificateSuitRules { lost with served := .on (.ymd 2026 3 2) } = .deferToCounsel ["168a.five-days"] := by decide
example : check lostCertificateSuitRules { lost with served := .never } = .deferToCounsel ["168a.five-days"] := by decide

/-- A bond of $100,000: a claim for as much, and for one dollar more. -/
example : check reissueClaimRules ⟨true, 100000, 100000⟩ = .valid := by decide
example : check reissueClaimRules ⟨true, 100000, 100001⟩ = .defective ["168b.liability-cap"] := by decide
example : check reissueClaimRules ⟨false, 100000, 1⟩ = .deferToCounsel ["168b.liability-cap"] := by decide

example : check membershipRedemptionRules ⟨some true, some true, some true⟩ = .valid := by decide
example : check membershipRedemptionRules ⟨some true, some false, some true⟩ = .defective ["160a3b.charter"] := by decide
example : check membershipRedemptionRules ⟨some true, some true, some false⟩ = .defective ["160a3b.as-charter"] := by decide
/-- In a nonprofit a membership gives no share of anything, and the rule says nothing. -/
example : check membershipRedemptionRules ⟨some false, some false, some false⟩ = .deferToCounsel ["160a3b.interest"] := by decide
example : check membershipRedemptionRules ⟨none, some false, some true⟩ = .deferToCounsel ["160a3b.interest", "160a3b.charter"] := by decide

example : check pledgeEntryDuties ⟨true, some true, some true⟩ = .valid := by decide
example : check pledgeEntryDuties ⟨true, some true, some false⟩ = .defective ["159.pledge"] := by decide
example : check pledgeEntryDuties ⟨true, some false, some false⟩ = .valid := by decide
example : check pledgeEntryDuties ⟨false, some true, some false⟩ = .valid := by decide

example : check foreignReportGapRules ⟨some false, false⟩ = .valid := by decide
example : check foreignReportGapRules ⟨some true, false⟩ = .deferToCounsel ["375.two-years"] := by decide
example : check foreignReportGapRules ⟨some true, true⟩ = .defective ["375.two-years"] := by decide

example : check foreignBankingRules ⟨some true, some true⟩ = .valid := by decide
example : check foreignBankingRules ⟨some true, some false⟩ = .defective ["379a.banking"] := by decide
example : check foreignBankingRules ⟨some false, some false⟩ = .valid := by decide

def trustee : ForeignFiduciary := { fromTheUnitedStates := true, allowedByItsPapers := true, named := true, homeLawGivesSame := true }
example : check foreignFiduciaryRules trustee = .valid := by decide
example : check foreignFiduciaryRules { trustee with fromTheUnitedStates := false } = .deferToCounsel ["380.home"] := by decide
example : check foreignFiduciaryRules { trustee with allowedByItsPapers := false } = .defective ["380.papers"] := by decide
example : check foreignFiduciaryRules { trustee with named := false } = .deferToCounsel ["380.named"] := by decide
example : check foreignFiduciaryRules { trustee with homeLawGivesSame := false } = .defective ["380.same-right"] := by decide

end GovLean.Tests.Capital
