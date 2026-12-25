import Tests.Unit.Controls
import GovLean.US.DE.DGCL.Bylaws

/-!
# Boundaries

For every limit in a rule, the last value that passes and the first that fails. For every condition
without a number, one act that lacks it. Each test runs the rule list itself, not a helper, and
names the one rule that must trip.

`scripts/mutate.py` measures whether these tests notice a wrong rule: it alters each rule in a copy
of the project and expects the build to fail.

The tests pin what the rules say today. They do not show that the rules match the statute. All
facts here are invented.
-/

namespace GovLean.Tests
open GovLean.US.DE

/-- The day `k` days before `d`. -/
def before (d : Day) (k : Int) : Day := ⟨d.n - k⟩

/-- The day `k` days after `d`. -/
def after (d : Day) (k : Int) : Day := ⟨d.n + k⟩

/-! ## §141: the board -/

/-- More votes in favor than directors present. -/
example : check boardRules { goodBoard with form := .meeting 3 4 } = .defective ["141b.size"] := by decide
/-- More directors in office than seats. -/
example : check boardRules { goodBoard with inOffice := 6 } = .defective ["141b.size"] := by decide
/-- More directors present than in office. -/
example : check boardRules { goodBoard with inOffice := 3 } = .defective ["141b.size"] := by decide

def board6 : BoardAct := { total := 6, inOffice := 6, form := .meeting 4 3, consentRestricted := false }

/-- Four of six is a quorum; three of six is not. -/
example : check boardRules board6 = .valid := by decide
example : check boardRules { board6 with form := .meeting 3 3 } = .defective ["141b.quorum"] := by decide
/-- Vacancies do not lower the quorum: three directors in office out of six seats cannot meet. -/
example : check boardRules { board6 with inOffice := 3, form := .meeting 3 3 } =
    .defective ["141b.quorum"] := by decide

/-- A quorum of one third is allowed, and two of six then meet it. One of six does not. -/
example : check boardRules { board6 with form := .meeting 2 2, quorum := some (.atLeast 1 3) } = .valid := by
  decide
example : check boardRules { board6 with form := .meeting 1 1, quorum := some (.atLeast 1 3) } =
    .defective ["141b.quorum"] := by decide
/-- A quorum of one quarter is below the floor, even when that many attend. -/
example : check boardRules { total := 8, inOffice := 8, form := .meeting 2 2, quorum := some (.atLeast 1 4),
                             consentRestricted := false } = .defective ["141b.quorum-floor"] := by decide
/-- If five of the eight attend, or all sign, a quorum is there without that clause. Four are only half. -/
def lowQuorum (form : BoardForm) : BoardAct := { total := 8, inOffice := 8, form, quorum := some (.atLeast 1 4), consentRestricted := false }
example : check boardRules (lowQuorum (.meeting 5 5)) = .valid := by decide
example : check boardRules (lowQuorum (.meeting 4 4)) = .defective ["141b.quorum-floor"] := by decide
example : check boardRules (lowQuorum (.writtenConsent 8)) = .valid := by decide

/-- Three of five present carry the vote. -/
example : check boardRules { goodBoard with form := .meeting 5 3 } = .valid := by decide
/-- A greater vote of three quarters of those present: three of four meet it, three of five do not. -/
example : check boardRules { goodBoard with greaterVote := some (.atLeast 3 4) } = .valid := by decide
example : check boardRules { goodBoard with form := .meeting 5 3, greaterVote := some (.atLeast 3 4) } =
    .defective ["141b.vote"] := by decide
/-- A greater vote of two thirds of the whole board of five: four meet it, three do not. -/
example : check boardRules { goodBoard with form := .meeting 4 4, greaterVoteWhole := some (.atLeast 2 3) } =
    .valid := by decide
example : check boardRules { goodBoard with greaterVoteWhole := some (.atLeast 2 3) } =
    .defective ["141b.vote"] := by decide

/-- Consent by all five directors. -/
example : check boardRules { goodBoard with form := .writtenConsent 5 } = .valid := by decide
/-- With one seat vacant, the four in office are all the members. -/
example : check boardRules { goodBoard with inOffice := 4, form := .writtenConsent 4 } = .valid := by decide
/-- Three in office out of five seats are still a quorum and can act by consent. Two are not. -/
example : check boardRules { goodBoard with inOffice := 3, form := .writtenConsent 3 } = .valid := by decide
example : check boardRules { goodBoard with inOffice := 2, form := .writtenConsent 2 } =
    .defective ["case.consent-quorum"] := by decide
/-- The bylaws ask for two thirds of the whole board: four signatures of five reach it, three do not. -/
example : check boardRules { goodBoard with inOffice := 4, form := .writtenConsent 4,
                                            greaterVoteWhole := some (.atLeast 2 3) } = .valid := by decide
example : check boardRules { goodBoard with inOffice := 3, form := .writtenConsent 3,
                                            greaterVoteWhole := some (.atLeast 2 3) } =
    .defective ["141b.vote"] := by decide
example : check boardRules { goodBoard with form := .writtenConsent 5, consentRestricted := true } =
    .defective ["141f.consent"] := by decide
/-- Nobody in office, nobody signed. -/
example : check boardRules { goodBoard with inOffice := 0, form := .writtenConsent 0 } =
    .defective ["141f.consent", "case.consent-quorum"] := by decide

/-! ## §141(c)(2): committees -/

example : check committeeRules { under_c2 := true, matter := .ordinary, authorized := true } = .valid := by
  decide
example : check committeeRules { under_c2 := true, matter := .electOrRemoveDirectors, authorized := true } =
    .valid := by decide
example : check committeeRules { under_c2 := true, matter := .ordinary, authorized := false } =
    .defective ["141c2.scope"] := by decide
example : check committeeRules { under_c2 := true, matter := .stockholderMatter, authorized := true } =
    .defective ["141c2.reserved"] := by decide
example : check committeeRules { under_c2 := true, matter := .bylaws, authorized := true } =
    .defective ["141c2.reserved"] := by decide

/-! ## §157: granting options -/

/-- 1,000 options at $0.50 on common stock with a par value of $0.0001, approved and granted on the same day. -/
def grant : OptionGrant where
  board := goodBoard
  resolved := .ymd 2026 3 2
  grantedOn := .ymd 2026 3 2
  shares := 1000
  strike := 5000
  exercise := (.ymd 2026 3 2, some (.ymd 2036 3 1))
  termsStated := true
  par := some 1
  treasury := some false
  authorized := 10000
  alreadyIssued := 8000
  committed := 1000
  charterAllows := some true
  recipient := "VP"
  authority := .board { shares := 1000, usedBefore := 0, period := (.ymd 2026 3 2, .ymd 2026 3 31) }

/-- On the first day allowed, for all the shares resolved, with the last share available. -/
example : check optionRules grant = .valid := by decide
example : check optionRules { grant with resolved := .ymd 2026 3 3 } = .defective ["157b.board-first"] := by decide
example : check optionRules { grant with committed := 1001 } = .deferToCounsel ["157.enough-shares"] := by decide
example : check optionRules { grant with charterAllows := none } = .deferToCounsel ["157a.charter"] := by decide
example : check optionRules { grant with charterAllows := some false } = .defective ["157a.charter"] := by decide
example : check optionRules { grant with termsStated := false } = .defective ["157b.exercise-terms"] := by decide
example : check optionRules { grant with board := { goodBoard with form := .writtenConsent 4 } } =
    .defective ["141f.consent"] := by decide
/-- At par, and one unit below. -/
example : check optionRules { grant with par := some 5000 } = .valid := by decide
example : check optionRules { grant with par := some 5001 } = .defective ["157e.par"] := by decide
example : check optionRules { grant with par := none, strike := 0 } = .valid := by decide
/-- Below par with shares that the company holds itself; nobody knows where the shares come from. -/
example : check optionRules { grant with par := some 5001, treasury := some true, treasuryHeld := some 1000 } = .valid := by
  decide
example : check optionRules { grant with par := some 5001, treasury := none } = .deferToCounsel ["157e.par"] := by decide
example : check optionRules { grant with treasury := none } = .valid := by decide
/-- Its own shares: exactly enough although no unissued share is left, one short, and nobody counted them. -/
def ownShares (held : Option Nat) : OptionGrant := { grant with alreadyIssued := 10000, treasury := some true, treasuryHeld := held }
example : check optionRules (ownShares (some 1000)) = .valid := by decide
example : check optionRules (ownShares (some 999)) = .deferToCounsel ["157.enough-shares"] := by decide
example : check optionRules (ownShares none) = .deferToCounsel ["157.enough-shares"] := by decide
example : check optionRules { ownShares (some 1000) with treasury := some false } = .deferToCounsel ["157.enough-shares"] := by
  decide

/-- The board's own number and period: one share more, an earlier grant under the same resolution, the last day, a day late, a day early. -/
def grantBy (t : GrantTerms) : OptionGrant := { grant with authority := .board t }
example : check optionRules { grant with shares := 1001, committed := 0 } = .defective ["157b.numbers"] := by decide
example : check optionRules (grantBy ⟨1000, 1, (.ymd 2026 3 2, .ymd 2026 3 31), none, none, none⟩) = .defective ["157b.numbers"] := by decide
example : check optionRules { grant with grantedOn := .ymd 2026 3 31 } = .valid := by decide
example : check optionRules { grant with grantedOn := .ymd 2026 4 1 } = .defective ["157b.numbers"] := by decide
example : check optionRules (grantBy ⟨1000, 0, (.ymd 2026 3 3, .ymd 2026 3 31), none, none, none⟩) = .defective ["157b.numbers"] := by decide

/-- The price and the exercise period that the board resolved, when they were entered. -/
def resolvedTerms (strike : Option Nat) (exercise : Option (Day × Option Day)) : OptionGrant :=
  grantBy { shares := 1000, usedBefore := 0, period := (.ymd 2026 3 2, .ymd 2026 3 31), strike, exercise }
example : check optionRules (resolvedTerms (some 5000) (some (.ymd 2026 3 2, some (.ymd 2036 3 1)))) = .valid := by decide
example : check optionRules (resolvedTerms (some 5001) none) = .defective ["157b.exercise-terms"] := by decide
example : check optionRules (resolvedTerms (some 4999) none) = .defective ["157b.exercise-terms"] := by decide
/-- The right starts a day before the board allowed, or ends a day after. A day shorter is a question. -/
example : check optionRules (resolvedTerms none (some (.ymd 2026 3 3, some (.ymd 2036 3 1)))) =
    .defective ["157b.exercise-terms"] := by decide
example : check optionRules (resolvedTerms none (some (.ymd 2026 3 2, some (.ymd 2036 2 29)))) =
    .defective ["157b.exercise-terms"] := by decide
example : check optionRules (resolvedTerms none (some (.ymd 2026 3 1, some (.ymd 2036 3 1)))) =
    .deferToCounsel ["157b.exercise-terms"] := by decide
example : check optionRules (resolvedTerms none (some (.ymd 2026 3 2, some (.ymd 2036 3 2)))) =
    .deferToCounsel ["157b.exercise-terms"] := by decide
/-- A right without a last day: allowed, but not if the board set one. -/
def endless (g : OptionGrant) : OptionGrant := { g with exercise := (.ymd 2026 3 2, none) }
example : check optionRules (endless grant) = .valid := by decide
example : check optionRules (endless (resolvedTerms none (some (.ymd 2026 3 2, none)))) = .valid := by decide
example : check optionRules (endless (resolvedTerms none (some (.ymd 2026 3 2, some (.ymd 2036 3 1))))) =
    .defective ["157b.exercise-terms"] := by decide
example : check optionRules (resolvedTerms none (some (.ymd 2026 3 2, none))) = .deferToCounsel ["157b.exercise-terms"] := by
  decide
/-- Warrants are sold for $0.10 a share, as the board resolved, for one unit less, or without a word on it from the board. -/
def soldFor (resolved : Option Nat) (paid : Nat) : OptionGrant :=
  { resolvedTerms none none with optionPrice := paid, authority := .board {
      shares := 1000, usedBefore := 0, period := (.ymd 2026 3 2, .ymd 2026 3 31), optionPrice := resolved } }
example : check optionRules (soldFor (some 1000) 1000) = .valid := by decide
example : check optionRules (soldFor (some 1000) 999) = .defective ["157b.option-price"] := by decide
example : check optionRules (soldFor (some 1000) 0) = .defective ["157b.option-price"] := by decide
example : check optionRules (soldFor none 1000) = .deferToCounsel ["157b.option-price"] := by decide

def grantLimits : GrantDelegation where
  maxShares := some 5000
  grantPeriod := some (.ymd 2026 3 2, .ymd 2026 12 31)
  exercisePeriod := some (.ymd 2026 3 2, .ymd 2036 3 1)
  minStrike := some 5000
  delegate := "CEO"
  limitsSetByDelegate := false
  usedBefore := 4000
def grantUnder (d : GrantDelegation) : OptionGrant := { grant with authority := .delegated d, recipientInBody := some false }

/-- Every limit met exactly, then missed by one. -/
example : check optionRules (grantUnder grantLimits) = .valid := by decide
example : check optionRules (grantUnder { grantLimits with usedBefore := 4001 }) = .defective ["157c.within-limits"] := by decide
example : check optionRules (grantUnder { grantLimits with minStrike := some 5001 }) = .defective ["157c.within-limits"] := by
  decide
example : check optionRules { grantUnder grantLimits with grantedOn := .ymd 2026 12 31 } = .valid := by decide
example : check optionRules { grantUnder grantLimits with grantedOn := .ymd 2027 1 1 } =
    .defective ["157c.within-limits"] := by decide
example : check optionRules (grantUnder { grantLimits with grantPeriod := some (.ymd 2026 3 3, .ymd 2026 12 31) }) =
    .defective ["157c.within-limits"] := by decide
example : check optionRules { grantUnder grantLimits with exercise := (.ymd 2026 3 1, some (.ymd 2036 3 1)) } =
    .defective ["157c.within-limits"] := by decide
example : check optionRules { grantUnder grantLimits with exercise := (.ymd 2026 3 2, some (.ymd 2036 3 2)) } =
    .defective ["157c.within-limits"] := by decide
example : check optionRules (endless (grantUnder grantLimits)) = .defective ["157c.within-limits"] := by decide
/-- The delegate sets the terms within the limits: the board need not state them. -/
example : check optionRules { grantUnder grantLimits with termsStated := false } = .valid := by decide
/-- Each limit left out, and limits left to the delegate. -/
example : check optionRules (grantUnder { grantLimits with maxShares := none }) = .defective ["157c.limits-fixed"] := by decide
example : check optionRules (grantUnder { grantLimits with grantPeriod := none }) = .defective ["157c.limits-fixed"] := by decide
example : check optionRules (grantUnder { grantLimits with exercisePeriod := none }) = .defective ["157c.limits-fixed"] := by
  decide
example : check optionRules (grantUnder { grantLimits with minStrike := none }) = .defective ["157c.limits-fixed"] := by decide
example : check optionRules (grantUnder { grantLimits with limitsSetByDelegate := true }) =
    .defective ["157c.limits-fixed"] := by decide
/-- The least that holders must pay for the options themselves. The law asks for this limit only "if any". -/
example : check optionRules { grantUnder { grantLimits with minOptionPrice := some 1000 } with optionPrice := 1000 } = .valid := by decide
example : check optionRules { grantUnder { grantLimits with minOptionPrice := some 1000 } with optionPrice := 999 } =
    .defective ["157c.option-price"] := by decide
example : check optionRules { grantUnder grantLimits with recipient := "CEO" } = .defective ["157c.no-self-grant"] := by decide
/-- A committee grants options to one of its members. Without a delegation nobody decides for the board. -/
example : check optionRules { grantUnder grantLimits with recipientInBody := some true } =
    .deferToCounsel ["157c.no-self-grant"] := by decide
example : check optionRules { grantUnder grantLimits with recipientInBody := none } =
    .deferToCounsel ["157c.no-self-grant"] := by decide
example : check optionRules { grant with recipientInBody := some true } = .valid := by decide
/-- The delegate may go below par, although this grant does not. -/
example : check optionRules { grantUnder { grantLimits with minStrike := some 99 } with par := some 100 } =
    .defective ["157e.par"] := by decide

/-! ## §141(k): removing a director -/

/-- 51 of 100 votes, by written consent, without cause. -/
def removal : DirectorRemoval where
  poll := ⟨100, 51, 0, 0⟩
  cause := some false
  classified := false
  route := .consent { firstDelivered := .ymd 2026 3 2, sufficientOn := .ymd 2026 3 2, charterForbids := false }

def atMeeting (p : Poll) : DirectorRemoval := { removal with
  poll := p
  route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 3 2, held := .ymd 2026 4 1, special := true,
                      purposeStated := true } }

example : check removalRules removal = .valid := by decide
example : check removalRules { removal with poll := ⟨100, 50, 0, 0⟩ } = .defective ["141k.majority"] := by decide
/-- A majority of those present is not a majority of the shares. -/
example : check removalRules (atMeeting ⟨100, 50, 10, 0⟩) = .defective ["141k.majority"] := by decide
example : check removalRules (atMeeting ⟨100, 51, 49, 0⟩) = .valid := by decide
/-- More votes than there are. -/
example : check removalRules (atMeeting ⟨100, 60, 50, 0⟩) = .defective ["141k.majority"] := by decide
example : check removalRules { removal with route := .consent { firstDelivered := .ymd 2026 3 2, sufficientOn := .ymd 2026 3 2,
                                                                charterForbids := true } } =
    .defective ["228a.permitted"] := by decide
example : check removalRules { atMeeting ⟨100, 51, 49, 0⟩ with
    route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 3 2, held := .ymd 2026 3 11, special := true,
                        purposeStated := true } } = .defective ["222b.notice"] := by decide

/-- A director elected by one class: without cause only that class votes, for cause everyone does. -/
example : check removalRules { removal with classPoll := some ⟨20, 0, 0, 0⟩ } = .defective ["141k.majority"] := by decide
example : check removalRules { removal with poll := ⟨100, 11, 0, 0⟩, classPoll := some ⟨20, 11, 0, 0⟩ } = .valid := by decide
example : check removalRules { removal with classPoll := some ⟨20, 0, 0, 0⟩, cause := some true } = .valid := by decide
/-- Cause claimed but not settled: a question if the two votes differ. -/
example : check removalRules { removal with classPoll := some ⟨20, 0, 0, 0⟩, cause := none } =
    .deferToCounsel ["141k.majority"] := by decide

example : check removalRules { removal with classified := true } = .defective ["141k.cause"] := by decide
example : check removalRules { removal with classified := true, cause := none } = .deferToCounsel ["141k.cause"] := by decide
example : check removalRules { removal with classified := true, cause := some true } = .valid := by decide
example : check removalRules { removal with classified := true, charterAllowsWithoutCause := true } = .valid := by decide

/-- Three seats, cumulative voting: a quarter of the votes cannot keep the director, one more vote can. -/
example : check removalRules { atMeeting ⟨100, 75, 25, 0⟩ with cumulativeSeats := some 3 } = .valid := by decide
example : check removalRules { atMeeting ⟨100, 74, 26, 0⟩ with cumulativeSeats := some 3 } =
    .defective ["141k.cumulative"] := by decide
example : check removalRules { atMeeting ⟨100, 74, 26, 0⟩ with cumulativeSeats := some 3, cause := some true } = .valid := by
  decide
/-- 25 of 95 votes cast would have won a seat, but not if everyone had voted. -/
example : check removalRules { atMeeting ⟨100, 70, 25, 0⟩ with cumulativeSeats := some 3 } =
    .deferToCounsel ["141k.cumulative"] := by decide
/-- By consent, holders who did not sign may have been for keeping the director. -/
example : check removalRules { removal with cumulativeSeats := some 3 } = .deferToCounsel ["141k.cumulative"] := by decide
example : check removalRules { removal with poll := ⟨100, 75, 0, 0⟩, cumulativeSeats := some 3 } = .valid := by decide

/-- The charter asks for two thirds of 99 votes: 66 reach it, 65 do not. -/
example : check removalRules { removal with poll := ⟨99, 66, 0, 0⟩, charterVote := some (.atLeast 2 3) } = .valid := by decide
example : check removalRules { removal with poll := ⟨99, 65, 0, 0⟩, charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.removal-vote"] := by decide

/-! ## §§152, 153, 161: issuing stock -/

/-- Issued on the day of the resolution. -/
example : check issuanceRules { goodIssuance with issuedOn := .ymd 2026 1 5 } = .valid := by decide
/-- Issued the day before the resolution. -/
example : check issuanceRules { goodIssuance with resolved := .ymd 2026 2 2 } =
    .defective ["152a.board-first"] := by decide

/-- The board itself resolved 1,000 shares at $5.00 between 10 January and 1 March. -/
def boardTerms : Terms :=
  { shares := 1000, usedBefore := 0, period := (.ymd 2026 1 10, .ymd 2026 3 1), price := 50000 }

def boardIssuance : Issuance := { goodIssuance with authority := .board boardTerms }

/-- Exactly the number resolved, inside the period, at the price. -/
example : check issuanceRules boardIssuance = .valid := by decide
example : check issuanceRules { boardIssuance with shares := 1001 } = .defective ["152a.terms"] := by decide
example : check issuanceRules { boardIssuance with price := 49999 } = .defective ["152a.terms"] := by decide
/-- First and last day of the period, then the day before and the day after. -/
example : check issuanceRules { boardIssuance with issuedOn := .ymd 2026 1 10 } = .valid := by decide
example : check issuanceRules { boardIssuance with issuedOn := .ymd 2026 3 1 } = .valid := by decide
example : check issuanceRules { boardIssuance with issuedOn := .ymd 2026 1 9 } =
    .defective ["152a.terms"] := by decide
example : check issuanceRules { boardIssuance with issuedOn := .ymd 2026 3 2 } =
    .defective ["152a.terms"] := by decide

/-- At par, and one unit below par. -/
example : check issuanceRules { boardIssuance with par := some 50000 } = .valid := by decide
example : check issuanceRules { boardIssuance with par := some 50001 } = .defective ["153a.par"] := by decide
/-- Stock without par value has no minimum. -/
example : check issuanceRules { boardIssuance with par := none, price := 0,
                                                   authority := .board { boardTerms with price := 0 } } = .valid := by
  decide

def limits : Delegation :=
  { maxShares := some 50000, period := some (.ymd 2026 1 5, .ymd 2026 12 31), minPrice := some 40000,
    delegate := "CEO", limitsSetByDelegate := false, usedBefore := 0 }

def delegated (d : Delegation) : Issuance := { goodIssuance with authority := .delegated d }

example : check issuanceRules (delegated limits) = .valid := by decide
/-- Each of the three limits left out, and limits left to the delegate. -/
example : check issuanceRules (delegated { limits with maxShares := none }) =
    .defective ["152b.limits-fixed"] := by decide
example : check issuanceRules (delegated { limits with minPrice := none }) =
    .defective ["152b.limits-fixed"] := by decide
example : check issuanceRules (delegated { limits with limitsSetByDelegate := true }) =
    .defective ["152b.limits-fixed"] := by decide

/-- The 1,000 shares reach the cap exactly, then pass it by one. -/
example : check issuanceRules (delegated { limits with usedBefore := 49000 }) = .valid := by decide
example : check issuanceRules (delegated { limits with usedBefore := 49001 }) =
    .defective ["152b.within-limits"] := by decide
/-- Last day of the period, and the day after. -/
example : check issuanceRules { goodIssuance with issuedOn := .ymd 2026 12 31 } = .valid := by decide
example : check issuanceRules { goodIssuance with issuedOn := .ymd 2027 1 1 } =
    .defective ["152b.within-limits"] := by decide
/-- At the minimum price, and one unit below. -/
example : check issuanceRules { goodIssuance with price := 40000 } = .valid := by decide
example : check issuanceRules { goodIssuance with price := 39999 } =
    .defective ["152b.within-limits"] := by decide

/-- A period that opens on 10 January: the first day, and the day before. -/
example : check issuanceRules { delegated { limits with period := some (.ymd 2026 1 10, .ymd 2026 12 31) } with
    issuedOn := .ymd 2026 1 10 } = .valid := by decide
example : check issuanceRules { delegated { limits with period := some (.ymd 2026 1 10, .ymd 2026 12 31) } with
    issuedOn := .ymd 2026 1 9 } = .defective ["152b.within-limits"] := by decide

/-- The delegate's minimum equals par, then falls one unit short of it. -/
example : check issuanceRules { goodIssuance with par := some 40000 } = .valid := by decide
example : check issuanceRules { goodIssuance with par := some 40001 } = .defective ["152e.minimum"] := by
  decide

/-- The issuance uses the last authorized share, then needs one more. -/
example : check issuanceRules { goodIssuance with alreadyIssued := 9999000, committed := 0 } = .valid := by
  decide
example : check issuanceRules { goodIssuance with alreadyIssued := 9999001, committed := 0 } =
    .defective ["161.authorized"] := by decide
/-- Issued, committed and new shares add up to the authorized number exactly. -/
example : check issuanceRules { goodIssuance with committed := 1999000 } = .valid := by decide
/-- One share must come out of those committed to others: a question for counsel. -/
example : check issuanceRules { goodIssuance with committed := 1999001 } =
    .deferToCounsel ["161.authorized"] := by decide
/-- Every share that is left is committed to others. -/
example : check issuanceRules { goodIssuance with committed := 2000000 } =
    .defective ["161.authorized"] := by decide
/-- The charter leaves the price to the stockholders, or nobody has looked. -/
example : check issuanceRules { goodIssuance with priceLeftToBoard := some false } = .defective ["153d.board-price"] := by decide
example : check issuanceRules { goodIssuance with priceLeftToBoard := none } = .deferToCounsel ["153d.board-price"] := by decide

/-! ## §§213, 222: record date and notice -/

def held : Day := .ymd 2026 5 12

/-- A special meeting on 12 May 2026, no record date fixed, notice given `k` days ahead. -/
def noticed (k : Int) : Meeting :=
  { recordFixed := none, noticeGiven := before held k, held := held, special := true, purposeStated := true }

/-- The same meeting with notice 30 days ahead and a record date `k` days ahead, fixed 70 days ahead. -/
def recorded (k : Int) : Meeting := { noticed 30 with recordFixed := some (before held 70, before held k) }

/-- A record date 60 days before the meeting is the earliest allowed, and 10 days the latest. -/
example : check meetingRules (recorded 60) = .valid := by decide
example : check meetingRules (recorded 61) = .defective ["213a.window"] := by decide
example : check meetingRules (recorded 10) = .valid := by decide
example : check meetingRules (recorded 9) = .defective ["213a.window"] := by decide

/-- A record date on the day of the resolution, and the day before it. -/
example : check meetingRules { noticed 30 with recordFixed := some (before held 40, before held 40) } =
    .valid := by decide
example : check meetingRules { noticed 30 with recordFixed := some (before held 40, before held 41) } =
    .defective ["213a.not-backdated"] := by decide

/-- Notice 10 to 60 days ahead. -/
example : check meetingRules (noticed 10) = .valid := by decide
example : check meetingRules (noticed 9) = .defective ["222b.notice"] := by decide
example : check meetingRules (noticed 60) = .valid := by decide
example : check meetingRules (noticed 61) = .defective ["222b.notice"] := by decide
/-- No notice and no stated purpose, but everyone waived (§229). -/
example : check meetingRules { noticed 0 with purposeStated := false, waivedByAll := true } = .valid := by
  decide

/-- A special meeting must state its purpose; an annual meeting need not. -/
example : check meetingRules { noticed 30 with purposeStated := false } = .defective ["222a.purpose"] := by
  decide
example : check meetingRules { noticed 30 with special := false, purposeStated := false } = .valid := by
  decide

/-! ## §216: quorum and vote -/

/-- Everyone is present, then one vote more than exists. -/
example : check ordinaryVoteRules { poll := ⟨100, 60, 40, 0⟩ } = .valid := by decide
example : check ordinaryVoteRules { poll := ⟨100, 60, 41, 0⟩ } = .defective ["216.count"] := by decide
example : check ordinaryVoteRules { poll := ⟨100, 60, 30, 0⟩, presentNotEntitled := 11 } =
    .defective ["216.count"] := by decide

/-- 51 of 100 are a quorum; 50 are not. -/
example : check ordinaryVoteRules { poll := ⟨100, 30, 21, 0⟩ } = .valid := by decide
example : check ordinaryVoteRules { poll := ⟨100, 30, 20, 0⟩ } = .defective ["216.quorum"] := by decide
/-- With a quorum of one third: 33 of 99 are enough, 32 are not. -/
example : check ordinaryVoteRules { poll := ⟨99, 20, 13, 0⟩, quorum := some (.atLeast 1 3) } = .valid := by
  decide
example : check ordinaryVoteRules { poll := ⟨99, 20, 12, 0⟩, quorum := some (.atLeast 1 3) } =
    .defective ["216.quorum"] := by decide
/-- A quorum of one quarter is below the floor, even when that many attend. With a majority present nothing turns on it. -/
example : check ordinaryVoteRules { poll := ⟨100, 20, 5, 0⟩, quorum := some (.atLeast 1 4) } =
    .defective ["216.quorum-floor"] := by decide
example : check ordinaryVoteRules { poll := ⟨100, 40, 10, 0⟩, quorum := some (.atLeast 1 4) } =
    .defective ["216.quorum-floor"] := by decide
example : check ordinaryVoteRules { poll := ⟨100, 40, 10, 0⟩, presentNotEntitled := 1, quorum := some (.atLeast 1 4) } = .valid := by decide

/-- 31 to 29 carries; a tie does not. -/
example : check ordinaryVoteRules { poll := ⟨100, 31, 29, 0⟩ } = .valid := by decide
example : check ordinaryVoteRules { poll := ⟨100, 30, 30, 0⟩ } = .defective ["216.vote"] := by decide
/-- Where the bylaws require two thirds of those present: 40 of 60, then 39 of 60. -/
example : check ordinaryVoteRules { poll := ⟨90, 40, 20, 0⟩, required := some (.ofPresent (.atLeast 2 3)) } =
    .valid := by decide
example : check ordinaryVoteRules { poll := ⟨90, 39, 21, 0⟩, required := some (.ofPresent (.atLeast 2 3)) } =
    .defective ["216.vote"] := by decide
/-- Where the bylaws ask for a majority of the votes cast: 26 to 25 with 9 abstaining carries, though 26 of
60 is not a majority of those present. A tie still fails. -/
example : check ordinaryVoteRules { poll := ⟨100, 26, 25, 9⟩, required := some (.ofCast .majority) } =
    .valid := by decide
example : check ordinaryVoteRules { poll := ⟨100, 26, 25, 9⟩ } = .defective ["216.vote"] := by decide
example : check ordinaryVoteRules { poll := ⟨100, 26, 26, 9⟩, required := some (.ofCast .majority) } =
    .defective ["216.vote"] := by decide
/-- Two thirds of the votes cast, with 10 abstaining: 40 of 60, then 39 of 60. -/
example : check ordinaryVoteRules { poll := ⟨90, 40, 20, 10⟩, required := some (.ofCast (.atLeast 2 3)) } =
    .valid := by decide
example : check ordinaryVoteRules { poll := ⟨90, 39, 21, 10⟩, required := some (.ofCast (.atLeast 2 3)) } =
    .defective ["216.vote"] := by decide
/-- Everyone abstains. Zero is two thirds of zero, but nothing was approved. -/
example : check ordinaryVoteRules { poll := ⟨90, 0, 0, 60⟩, required := some (.ofCast (.atLeast 2 3)) } =
    .defective ["216.vote"] := by decide
/-- Where the bylaws ask for a majority of the votes outstanding: 51 of 100, then 50. -/
example : check ordinaryVoteRules { poll := ⟨100, 51, 0, 0⟩, required := some (.ofOutstanding .majority) } =
    .valid := by decide
example : check ordinaryVoteRules { poll := ⟨100, 50, 5, 0⟩, required := some (.ofOutstanding .majority) } =
    .defective ["216.vote"] := by decide

/-! ## §§214, 216(3): electing directors -/

/-- One vote elects an unopposed nominee; none does not. -/
example : check electionRules { directorVote with seats := 1, candidates := [{ yes := 1, no := 799 }] } = .valid := by
  decide
example : check electionRules { directorVote with seats := 1, candidates := [{ yes := 0, no := 799 }] } =
    .defective ["216.elected"] := by decide
/-- One vote more wins the last seat. In a tie nobody has it, and leaving it empty is right. -/
example : check electionRules { directorVote with
    seats := 1, candidates := [{ yes := 301 }, { yes := 300, declared := false }] } = .valid := by decide
example : check electionRules { directorVote with
    seats := 1, candidates := [{ yes := 300 }, { yes := 300, declared := false }] } =
    .defective ["216.elected"] := by decide
example : check electionRules { directorVote with
    seats := 1, candidates := [{ yes := 300, declared := false }, { yes := 300, declared := false }] } =
    .valid := by decide
/-- A tie for first place does no harm when there are seats for both. -/
example : check electionRules { directorVote with
    seats := 2, candidates := [{ yes := 300 }, { yes := 300 }, { yes := 299, declared := false }] } = .valid := by
  decide
/-- A nominee who won is declared not elected. -/
example : check electionRules { directorVote with
    seats := 1, candidates := [{ yes := 1, no := 799, declared := false }] } =
    .defective ["216.not-elected"] := by decide
/-- A majority of the votes cast: 401 to 399, then 400 to 400. -/
example : check electionRules { directorVote with
    seats := 1, required := some (.ofCast .majority), candidates := [{ yes := 401, no := 399 }] } = .valid := by decide
example : check electionRules { directorVote with
    seats := 1, required := some (.ofCast .majority), candidates := [{ yes := 400, no := 400 }] } =
    .defective ["216.elected"] := by decide
/-- A rival who fails the bylaw's majority does not block a candidate with fewer votes who meets it. -/
example : check electionRules { directorVote with
    seats := 1, required := some (.ofCast .majority)
    candidates := [{ yes := 390, no := 400, declared := false }, { yes := 380, no := 10 }] } = .valid := by decide
/-- 800 votes present: 800 on one candidate, then 801. -/
example : check electionRules { directorVote with candidates := [{ yes := 700, no := 60, abstain := 40 }] } =
    .valid := by decide
example : check electionRules { directorVote with candidates := [{ yes := 700, no := 60, abstain := 41 }] } =
    .defective ["216.ballots"] := by decide
/-- Three seats, so 2,400 votes to cumulate, then one too many. -/
example : check electionRules { cumulated with candidates := [{ yes := 2400 }] } = .valid := by decide
example : check electionRules { cumulated with candidates := [{ yes := 2401 }] } =
    .defective ["216.ballots"] := by decide
/-- Straight voting: each candidate is within 800, but one seat gives 800 votes in all. -/
example : check electionRules { directorVote with
    seats := 1, candidates := [{ yes := 500 }, { yes := 301, declared := false }] } =
    .defective ["216.ballots"] := by decide
/-- Cumulating 201 of 800 votes wins one of three seats against 599; 200 against 600 ties and does not. -/
example : check electionRules { cumulated with
    candidates := [{ yes := 603 }, { yes := 599 }, { yes := 599 }, { yes := 599, declared := false }] } =
    .defective ["216.elected"] := by decide
example : (⟨603, 0, 0, true⟩ : Candidate) ∈ ({ cumulated with
    candidates := [{ yes := 603 }, { yes := 599 }, { yes := 599 }, { yes := 599 }] } : Election).candidates ∧
    ({ cumulated with candidates := [{ yes := 603 }, { yes := 599 }, { yes := 599 }, { yes := 599 }] } :
      Election).Wins ⟨603, 0, 0, true⟩ := by decide
example : ¬ ({ cumulated with candidates := [{ yes := 600 }, { yes := 600 }, { yes := 600 }, { yes := 600 }] } :
    Election).Wins ⟨600, 0, 0, true⟩ := by decide
/-- Holders who may not vote on these seats still count for the quorum: 401 and 100 of 1,000. -/
example : check electionRules { directorVote with
    present := 401, presentNotEntitled := 100, seats := 1, candidates := [{ yes := 401 }] } = .valid := by decide
example : check electionRules { directorVote with
    present := 400, presentNotEntitled := 100, seats := 1, candidates := [{ yes := 400 }] } =
    .defective ["216.quorum"] := by decide
/-- A quorum of one third set by the bylaws: 334 of 1,000, then 333. -/
example : check electionRules { directorVote with
    quorum := some (.atLeast 1 3), present := 334, seats := 1, candidates := [{ yes := 334 }] } = .valid := by decide
example : check electionRules { directorVote with
    quorum := some (.atLeast 1 3), present := 333, seats := 1, candidates := [{ yes := 333 }] } =
    .defective ["216.quorum"] := by decide

/-! ## §§213(b), 228: written consent -/

def goodConsent : Consent :=
  { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5, charterForbids := false }

example : check consentRules goodConsent = .valid := by decide
example : check consentRules { goodConsent with charterForbids := true } =
    .defective ["228a.permitted"] := by decide

/-- The sixtieth day after the first delivery, and the sixty-first. -/
example : check consentRules { goodConsent with sufficientOn := after goodConsent.firstDelivered 60 } =
    .valid := by decide
example : check consentRules { goodConsent with sufficientOn := after goodConsent.firstDelivered 61 } =
    .defective ["228c.sixty-days"] := by decide
/-- Enough consents the day before the first one arrived: the record contradicts itself. -/
example : check consentRules { goodConsent with sufficientOn := before goodConsent.firstDelivered 1 } =
    .defective ["228c.sixty-days"] := by decide

/-- A record date on the day of the resolution, 10 days after it, 11 days after it, and before it. -/
example : check consentRules { goodConsent with recordFixed := some (.ymd 2026 3 1, .ymd 2026 3 1) } =
    .valid := by decide
example : check consentRules { goodConsent with recordFixed := some (.ymd 2026 3 1, .ymd 2026 3 11) } =
    .valid := by decide
example : check consentRules { goodConsent with recordFixed := some (.ymd 2026 3 1, .ymd 2026 3 12) } =
    .defective ["213b.window"] := by decide
example : check consentRules { goodConsent with recordFixed := some (.ymd 2026 3 2, .ymd 2026 3 1) } =
    .defective ["213b.window"] := by decide

/-- Notice to those who did not consent: given, not given, unknown, and not owed. -/
example : check consentDuties { goodConsent with noticeToOthers := some true } = .valid := by decide
example : check consentDuties { goodConsent with noticeToOthers := some false } =
    .defective ["228e.notice"] := by decide
example : check consentDuties goodConsent = .deferToCounsel ["228e.notice"] := by decide
example : check consentDuties { goodConsent with unanimous := true } = .valid := by decide

/-! ## §211(b): electing directors by consent -/

def goodElection : ConsentElection :=
  { outstanding := 100, signed := 51, directorships := 5, vacant := 5, filled := 5, charterForbids := false,
    cumulativeVoting := false, higherVote := none }

example : check consentElectionRules goodElection = .valid := by decide
example : check consentElectionRules { goodElection with charterForbids := true } =
    .defective ["211b.permitted"] := by decide
/-- Exactly half signed: not a majority, so the answer is left to counsel. -/
example : check consentElectionRules { goodElection with signed := 50 } =
    .deferToCounsel ["211b.enough-votes"] := by decide
/-- More signatures than votes. -/
example : check consentElectionRules { goodElection with signed := 101 } =
    .defective ["211b.enough-votes"] := by decide
/-- A two-thirds vote in the bylaws: 67 of 100 meet it, 66 are left to counsel. -/
example : check consentElectionRules { goodElection with signed := 67, higherVote := some (.atLeast 2 3) } =
    .valid := by decide
example : check consentElectionRules { goodElection with signed := 66, higherVote := some (.atLeast 2 3) } =
    .deferToCounsel ["211b.enough-votes"] := by decide

/-- A less than unanimous consent replaces the annual meeting only if every seat was vacant and is
filled. -/
example : check consentElectionRules { goodElection with vacant := 4 } =
    .defective ["211b.in-lieu"] := by decide
example : check consentElectionRules { goodElection with filled := 4 } =
    .defective ["211b.in-lieu"] := by decide
/-- A unanimous consent needs neither. -/
example : check consentElectionRules { goodElection with signed := 100, vacant := 0, filled := 0 } =
    .valid := by decide

/-! ## §223: filling vacancies -/

/-- Three of four directors in office fill the seat; two of four do not. -/
example : check vacancyRules { classSeat := false, electorsInOffice := 4, yes := 3,
                               otherwiseProvided := false } = .valid := by decide
example : check vacancyRules { classSeat := false, electorsInOffice := 4, yes := 2,
                               otherwiseProvided := false } = .defective ["223a1.vote"] := by decide
/-- A sole remaining director. -/
example : check vacancyRules { classSeat := false, electorsInOffice := 1, yes := 1,
                               otherwiseProvided := false } = .valid := by decide
/-- More votes than directors. -/
example : check vacancyRules { classSeat := false, electorsInOffice := 1, yes := 2,
                               otherwiseProvided := false } = .defective ["223a1.vote"] := by decide
/-- A class seat: both directors elected by the class, then one of the two. -/
example : check vacancyRules { classSeat := true, electorsInOffice := 2, yes := 2,
                               otherwiseProvided := false } = .valid := by decide
example : check vacancyRules { classSeat := true, electorsInOffice := 2, yes := 1,
                               otherwiseProvided := false } = .defective ["223a2.vote"] := by decide
/-- The bylaws give the power to the stockholders. -/
example : check vacancyRules { classSeat := false, electorsInOffice := 4, yes := 4,
                               otherwiseProvided := true } = .defective ["223a.power"] := by decide

/-! ## §242(b): charter amendments -/

example : check amendmentRules { goodAmendment with setsForthAmendment := false } =
    .defective ["242b1.resolution"] := by decide
example : check amendmentRules { goodAmendment with declaresAdvisable := false } =
    .defective ["242b1.resolution"] := by decide

/-- The board resolved on the day notice went out, then the day after. -/
example : check amendmentRules { goodAmendment with resolved := before held 30, route := .meeting (noticed 30) } =
    .valid := by decide
example : check amendmentRules { goodAmendment with resolved := before held 29, route := .meeting (noticed 30) } =
    .defective ["242b1.order"] := by decide
/-- Everyone waived notice, so there is no notice for the resolution to precede. -/
example : check amendmentRules { goodAmendment with resolved := before held 5,
                                                    route := .meeting { noticed 30 with waivedByAll := true } } =
    .valid := by decide
/-- Filed on the day of the meeting. -/
example : check amendmentRules { goodAmendment with filed := held } = .valid := by decide
/-- By consent: enough consents on the day of the resolution, then the day before it. -/
example : check amendmentRules { goodAmendment with
    route := .consent { goodConsent with firstDelivered := .ymd 2026 3 2, sufficientOn := .ymd 2026 3 2 } } =
    .valid := by decide
example : check amendmentRules { goodAmendment with
    route := .consent { goodConsent with firstDelivered := .ymd 2026 3 1, sufficientOn := .ymd 2026 3 1 } } =
    .defective ["242b1.order"] := by decide

/-- The notice left the amendment out. A consent has no notice to check. -/
example : check amendmentRules { goodAmendment with noticeSetsForthAmendment := false } =
    .defective ["242b1.notice-content"] := by decide
example : check amendmentRules { goodAmendment with noticeSetsForthAmendment := false,
                                                    route := .consent goodConsent } = .valid := by decide

/-- One vote more than exists, overall and in a class. -/
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 600, 401, 0⟩ } =
    .defective ["242b1.count"] := by decide
example : check amendmentRules { goodAmendment with
    classes := [{ name := "Series A", poll := ⟨200, 150, 51, 0⟩, changesAuthorized := true,
                  changesPar := false, adverse := some false }] } = .defective ["242b1.count"] := by decide

/-- 501 of 1,000 outstanding. (500 is in `Controls`.) -/
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 501, 100, 50⟩ } = .valid := by
  decide

/-- A two-thirds vote in the charter: 667 of 1,000, then 666. -/
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 667, 100, 50⟩,
                                                    charterVote := some (.atLeast 2 3) } = .valid := by decide
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 666, 100, 50⟩,
                                                    charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.charter-vote"] := by decide
/-- A class vote required by the charter: 101 of 200, then 100, then a class with no shares. -/
example : check amendmentRules { goodAmendment with
    charterClassVotes := [{ needed := .majority, poll := ⟨200, 101, 0, 0⟩ }] } = .valid := by decide
example : check amendmentRules { goodAmendment with
    charterClassVotes := [{ needed := .majority, poll := ⟨200, 100, 0, 0⟩ }] } =
    .defective ["102b4.charter-vote"] := by decide
example : check amendmentRules { goodAmendment with
    charterClassVotes := [{ needed := .majority, poll := ⟨0, 0, 0, 0⟩ }] } = .valid := by decide

/-- One class of 200 votes, of which `yes` are in favor. -/
def seriesA (yes : Nat) : ClassEffect :=
  { name := "Series A", poll := ⟨200, yes, 0, 0⟩, changesAuthorized := false, changesPar := false,
    adverse := some false }

/-- Each of the three triggers of a class vote, with 101 of 200 and then with 100. -/
example : check amendmentRules { goodAmendment with classes := [{ seriesA 101 with changesAuthorized := true }] } =
    .valid := by decide
example : check amendmentRules { goodAmendment with classes := [{ seriesA 100 with changesAuthorized := true }] } =
    .defective ["242b2.class-vote"] := by decide
example : check amendmentRules { goodAmendment with classes := [{ seriesA 101 with changesPar := true }] } =
    .valid := by decide
example : check amendmentRules { goodAmendment with classes := [{ seriesA 100 with changesPar := true }] } =
    .defective ["242b2.class-vote"] := by decide
example : check amendmentRules { goodAmendment with classes := [{ seriesA 101 with adverse := some true }] } =
    .valid := by decide
example : check amendmentRules { goodAmendment with classes := [{ seriesA 100 with adverse := some true }] } =
    .defective ["242b2.class-vote"] := by decide
/-- No trigger, no vote needed. -/
example : check amendmentRules { goodAmendment with classes := [seriesA 0] } = .valid := by decide
/-- With the opt-out, a change in authorized shares needs no class vote. A change in par value still
does. -/
example : check amendmentRules { goodAmendment with
    classes := [{ seriesA 0 with changesAuthorized := true, authorizedOptOut := true }] } = .valid := by decide
example : check amendmentRules { goodAmendment with
    classes := [{ seriesA 0 with changesPar := true, authorizedOptOut := true }] } =
    .defective ["242b2.class-vote"] := by decide

/-- Altering a two-thirds clause: 667 of 1,000, then 666. -/
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 667, 100, 50⟩,
                                                    protections := [.stock (.atLeast 2 3)] } = .valid := by decide
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 666, 100, 50⟩,
                                                    protections := [.stock (.atLeast 2 3)] } =
    .defective ["242b4.supermajority"] := by decide
/-- A clause protecting a class: 200 of 300, then 199. -/
example : check amendmentRules { goodAmendment with
    protections := [.cls (.atLeast 2 3) ⟨300, 200, 0, 0⟩] } = .valid := by decide
example : check amendmentRules { goodAmendment with
    protections := [.cls (.atLeast 2 3) ⟨300, 199, 0, 0⟩] } = .defective ["242b4.supermajority"] := by decide
/-- A board-level clause: four of five directors. (Three of five is in `Controls`.) -/
example : check amendmentRules { goodAmendment with
    board := { goodBoard with form := .meeting 4 4 }, protections := [.board (.atLeast 4 5)] } = .valid := by
  decide

/-- Two open questions are both reported, in the order of the rules. -/
example : check amendmentRules { goodAmendment with classesComplete := none,
                                                    classes := [{ seriesA 0 with adverse := none }] } =
    .deferToCounsel ["242b2.classes-complete", "242b2.class-vote"] := by decide

/-! ## §242(d)(1): amendments by the board alone -/

example : check boardOnlyRules { rename with change := .other } = .defective ["242d1.kind"] := by decide
/-- A forward split of a class divided into series. -/
example : check boardOnlyRules { rename with change := .forwardSplit true true true } =
    .defective ["242d1.kind"] := by decide
/-- A forward split that raises the authorized shares more than in proportion. -/
example : check boardOnlyRules { rename with change := .forwardSplit true false false } =
    .defective ["242d1.kind"] := by decide
example : check boardOnlyRules { rename with charterRequiresVote := true } =
    .defective ["242d1.charter"] := by decide
example : check boardOnlyRules { rename with setsForthAmendment := false } =
    .defective ["242d1.resolution"] := by decide
example : check boardOnlyRules { rename with declaresAdvisable := false } =
    .defective ["242d1.resolution"] := by decide
/-- Filed on the day of the resolution, then the day before. -/
example : check boardOnlyRules { rename with filed := rename.resolved } = .valid := by decide
example : check boardOnlyRules { rename with filed := before rename.resolved 1 } =
    .defective ["242d1.resolution"] := by decide

/-! ## §242(d)(2): listed classes -/

example : check listedAmendmentRules { listedOk with charterRequiresMore := true } =
    .defective ["242d2.charter"] := by decide
example : check listedAmendmentRules { listedOk with listed := false } =
    .defective ["242d2A.listed"] := by decide
example : check listedAmendmentRules { listedOk with meetsHolderMinimum := false } =
    .defective ["242d2A.listed"] := by decide
/-- The same votes collected by written consent. -/
example : check listedAmendmentRules { listedOk with
    base := { listedOk.base with route := .consent goodConsent } } = .defective ["242d2B.meeting"] := by decide
/-- Another class is affected: the shortcut does not say what happens. -/
example : check listedAmendmentRules { listedOk with
    base := { listedOk.base with classes := [seriesA 200], classesComplete := some true } } =
    .deferToCounsel ["242d2.other-votes"] := by decide

/-- 501 of 1,000 present, then 500. -/
example : check listedAmendmentRules (listed ⟨1000, 300, 201, 0⟩ ⟨1000, 300, 201, 0⟩) = .valid := by decide
example : check listedAmendmentRules (listed ⟨1000, 300, 200, 0⟩ ⟨1000, 300, 201, 0⟩) =
    .defective ["242d2B.quorum"] := by decide
/-- The class needs its own quorum: 201 of 400, then 200. -/
example : check listedAmendmentRules (listed ⟨1000, 300, 250, 0⟩ ⟨400, 150, 51, 0⟩) = .valid := by decide
example : check listedAmendmentRules (listed ⟨1000, 300, 250, 0⟩ ⟨400, 150, 50, 0⟩) =
    .defective ["242d2B.quorum"] := by decide
/-- One class vote more than exists. -/
example : check listedAmendmentRules (listed ⟨1000, 300, 250, 0⟩ ⟨400, 300, 101, 0⟩) =
    .defective ["242d2B.quorum"] := by decide
/-- A quorum of one quarter is below the floor. -/
example : check listedAmendmentRules { listedOk with quorum := some (.atLeast 1 4) } =
    .defective ["242d2B.quorum"] := by decide
example : check listedAmendmentRules { listedOk with classQuorum := some (.atLeast 1 4) } =
    .defective ["242d2B.quorum"] := by decide

/-- 301 to 300 carries; a tie does not. -/
example : check listedAmendmentRules (listed ⟨1000, 301, 300, 0⟩ ⟨1000, 300, 250, 0⟩) = .valid := by decide
example : check listedAmendmentRules (listed ⟨1000, 300, 300, 0⟩ ⟨1000, 300, 250, 0⟩) =
    .defective ["242d2B.cast"] := by decide
/-- The same for the class. -/
example : check listedAmendmentRules (listed ⟨1000, 300, 250, 0⟩ ⟨400, 151, 150, 0⟩) = .valid := by decide
example : check listedAmendmentRules (listed ⟨1000, 300, 250, 0⟩ ⟨400, 150, 150, 0⟩) =
    .defective ["242d2C.class"] := by decide
/-- No class vote with the opt-out, or for a reverse split. -/
example : check listedAmendmentRules
    { listed ⟨1000, 300, 250, 0⟩ ⟨400, 150, 150, 0⟩ with authorizedOptOut := true } = .valid := by decide
example : check listedAmendmentRules
    { listed ⟨1000, 300, 250, 0⟩ ⟨400, 0, 0, 0⟩ with change := .combineShares } = .valid := by decide

/-! ## §251: mergers -/

example : check mergerRules { goodMerger with declaresAdvisable := false, ratifiedBeforeEffective := some false } =
    .defective ["251b.advisable"] := by decide

/-- Not final and never ratified, not final and nothing said about a ratification, final enough unknown, and not final but
ratified in time. -/
example : check mergerRules { goodMerger with agreementFinal := some false, ratifiedBeforeEffective := some false } =
    .defective ["147.final-form"] := by decide
example : check mergerRules { goodMerger with agreementFinal := some false } =
    .deferToCounsel ["147.final-form"] := by decide
example : check mergerRules { goodMerger with agreementFinal := none } =
    .deferToCounsel ["147.final-form"] := by decide
example : check mergerRules { goodMerger with agreementFinal := some false, ratifiedBeforeEffective := some true } =
    .valid := by decide

/-- Notice 20 days ahead, then 19. -/
example : check mergerRules { goodMerger with route := .meeting (noticed 20) } = .valid := by decide
example : check mergerRules { goodMerger with route := .meeting (noticed 19) } =
    .defective ["251c.twenty-days"] := by decide

/-- The board approved on the day notice went out, then the day after: the statute does not say. -/
example : check mergerRules { goodMerger with resolved := before held 30, route := .meeting (noticed 30) } =
    .valid := by decide
example : check mergerRules { goodMerger with resolved := before held 29, route := .meeting (noticed 30) } =
    .deferToCounsel ["251c.order"] := by decide
/-- Filed on the day of the meeting, then the day before. -/
example : check mergerRules { goodMerger with filed := held } = .valid := by decide
example : check mergerRules { goodMerger with filed := before held 1 } = .defective ["251c.order"] := by
  decide

/-- Not knowing whether the board ratified it later is a question. -/
example : check mergerRules { goodMerger with
    route := .consent { goodConsent with firstDelivered := .ymd 2026 3 1, sufficientOn := .ymd 2026 3 1 } } =
    .deferToCounsel ["251c.order"] := by decide
/-- By consent: enough consents the day before the board approved. -/
example : check mergerRules { goodMerger with
    route := .consent { goodConsent with firstDelivered := .ymd 2026 3 1, sufficientOn := .ymd 2026 3 1 }, ratifiedBeforeEffective := some false } =
    .defective ["251c.order"] := by decide

/-- The board approved after the consents, and ratified before the filing took effect. A ratification does
not help a filing that came before the vote. -/
example : check mergerRules { goodMerger with
    route := .consent { goodConsent with firstDelivered := .ymd 2026 3 1, sufficientOn := .ymd 2026 3 1 },
    ratifiedBeforeEffective := some false } = .defective ["251c.order"] := by decide
example : check mergerRules { goodMerger with
    route := .consent { goodConsent with firstDelivered := .ymd 2026 3 1, sufficientOn := .ymd 2026 3 1 },
    ratifiedBeforeEffective := some true } = .deferToCounsel ["251c.order"] := by decide
example : check mergerRules { goodMerger with filed := before held 1, ratifiedBeforeEffective := some true } =
    .defective ["251c.order"] := by decide

/-- No notice, no stated purpose and no copy of the agreement, but everyone waived (§229). -/
example : check mergerRules { goodMerger with
    noticeHasAgreementOrSummary := false,
    route := .meeting { noticed 0 with purposeStated := false, waivedByAll := true } } = .valid := by decide

example : check mergerRules { goodMerger with noticeHasAgreementOrSummary := false } =
    .defective ["251c.notice-content"] := by decide

/-- 500 of 1,000 outstanding. (501 is `goodMerger` in `Controls`.) -/
example : check mergerRules { goodMerger with electorate := ⟨1000, 500, 499, 0⟩ } =
    .defective ["251c.majority"] := by decide
/-- One vote more than exists. -/
example : check mergerRules { goodMerger with electorate := ⟨1000, 600, 401, 0⟩ } =
    .defective ["251c.majority"] := by decide
/-- A two-thirds vote in the charter: 667 of 1,000, then 666. -/
example : check mergerRules { goodMerger with electorate := ⟨1000, 667, 333, 0⟩,
                                              charterVote := some (.atLeast 2 3) } = .valid := by decide
example : check mergerRules { goodMerger with electorate := ⟨1000, 666, 334, 0⟩,
                                              charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.merger-vote"] := by decide
/-- Approved by written consent. -/
example : check mergerRules { goodMerger with route := .consent goodConsent } = .valid := by decide

/-! ## §251(f): mergers without a stockholder vote -/

/-- A survivor with 1,000 common shares outstanding that issues 200 more. -/
def small : SmallMerger :=
  { shell with noSharesIssued := false, survives := some true, amendsCharter := false, sharesUnchanged := true,
               commonOutstandingBefore := 1000, commonIssued := 200 }

/-- Exactly 20%, then one share more. -/
example : check smallMergerRules small = .valid := by decide
example : check smallMergerRules { small with commonIssued := 201 } = .defective ["251f.3"] := by decide
example : check smallMergerRules { small with amendsCharter := true } = .defective ["251f.1"] := by decide
example : check smallMergerRules { small with sharesUnchanged := false } = .defective ["251f.2"] := by decide
/-- The shares become "the same" shares of a sister company, and ours is the one that disappears. -/
example : check smallMergerRules { small with survives := some false } = .defective ["251f.survives"] := by decide
example : check smallMergerRules { small with survives := none } = .deferToCounsel ["251f.survives"] := by decide
example : check smallMergerRules { small with survives := some false, noSharesIssued := true } = .valid := by decide
example : check smallMergerRules { small with charterRequiresVote := true } =
    .defective ["251f.charter"] := by decide
example : check smallMergerRules { small with declaresAdvisable := false, ratifiedBeforeEffective := some false } =
    .defective ["251f.advisable"] := by decide
/-- Filed on the day of the approval, then the day before. -/
example : check smallMergerRules { small with filed := small.resolved } = .valid := by decide
example : check smallMergerRules { small with filed := before small.resolved 1, ratifiedBeforeEffective := some false } =
    .defective ["251f.advisable"] := by decide
/-- Not knowing whether the board ratified it later is a question. -/
example : check smallMergerRules { small with filed := before small.resolved 1 } = .deferToCounsel ["251f.advisable"] := by decide
/-- A ratification leaves a late approval open, and a missing declaration of advisability too. -/
example : check smallMergerRules { small with filed := before small.resolved 1, ratifiedBeforeEffective := some true } =
    .deferToCounsel ["251f.advisable"] := by decide
example : check smallMergerRules { small with declaresAdvisable := false, ratifiedBeforeEffective := some true } =
    .deferToCounsel ["251f.advisable"] := by decide
example : check smallMergerRules { small with agreementFinal := some false, ratifiedBeforeEffective := some false } =
    .defective ["251f.final-form"] := by decide
example : check smallMergerRules { small with agreementFinal := some false } =
    .deferToCounsel ["251f.final-form"] := by decide
example : check smallMergerRules { small with agreementFinal := some false, ratifiedBeforeEffective := some true } =
    .valid := by decide

/-! ## §203: business combinations -/

/-- The holder became interested on 10 January 2025 with 20% and no approval of any kind. -/
def blocked : Combination := { goodCombination with othersYes := 0 }

example : check combinationRules blocked = .defective ["203a.moratorium"] := by decide
/-- Two years and a day later: still inside the three years. -/
example : check combinationRules { blocked with combination := .ymd 2027 1 11 } =
    .defective ["203a.moratorium"] := by decide
/-- The day the holder became interested, when the hour decides, and the day after. (The day before is in `Controls`.) -/
example : check combinationRules { blocked with combination := .ymd 2025 1 10 } =
    .deferToCounsel ["203a.moratorium"] := by decide
example : check combinationRules { blocked with combination := .ymd 2025 1 11 } =
    .defective ["203a.moratorium"] := by decide
/-- The day before the third anniversary, and the anniversary, when the hour decides. (The day after is in `Controls`.) -/
example : check combinationRules { blocked with combination := .ymd 2028 1 9 } =
    .defective ["203a.moratorium"] := by decide
example : check combinationRules { blocked with combination := .ymd 2028 1 10 } =
    .deferToCounsel ["203a.moratorium"] := by decide

/-- (a)(1): the board approved beforehand. -/
example : check combinationRules { blocked with priorBoardApproval := true } = .valid := by decide
/-- (a)(2): 85% of the voting stock, then one share short. -/
example : check combinationRules { blocked with ownedOnCrossing := 850 } = .valid := by decide
example : check combinationRules { blocked with ownedOnCrossing := 849 } =
    .defective ["203a.moratorium"] := by decide
/-- All of it, then more than there is: the figures do not fit together. -/
example : check combinationRules { blocked with ownedOnCrossing := 1000 } = .valid := by decide
example : check combinationRules { blocked with ownedOnCrossing := 1001 } =
    .deferToCounsel ["203a.moratorium"] := by decide
/-- Votes, not shares: 86 of 90 shares with one vote, while others hold 10 shares with ten votes each. -/
example : check combinationRules { blocked with votingStock := 190, ownedOnCrossing := 86 } =
    .defective ["203a.moratorium"] := by decide
/-- (a)(3): the two-thirds vote without the board's approval. (534 and 533 of 800 are in `Controls`.) -/
example : check combinationRules { goodCombination with boardApproved := false } =
    .defective ["203a.moratorium"] := by decide
/-- An exemption in (b): attested, or not yet looked at. -/
example : check combinationRules { blocked with exempt := some true } = .valid := by decide
example : check combinationRules { blocked with exempt := none } =
    .deferToCounsel ["203a.moratorium"] := by decide

/-! ## §204: ratification -/

/-- Each of the five statements left out. -/
example : check ratificationRules { goodRatification with statesAct := false } =
    .defective ["204b1.contents"] := by decide
example : check ratificationRules { goodRatification with statesDate := false } =
    .defective ["204b1.contents"] := by decide
example : check ratificationRules { goodRatification with statesShares := some false } =
    .defective ["204b1.contents"] := by decide
example : check ratificationRules { goodRatification with statesFailure := false } =
    .defective ["204b1.contents"] := by decide
example : check ratificationRules { goodRatification with statesApproval := false } =
    .defective ["204b1.contents"] := by decide
/-- No putative stock was issued, so there are no shares to state. -/
example : check ratificationRules { goodRatification with statesShares := none } = .valid := by decide

/-- No stockholder vote is needed if the act needed none, or if no valid stock is outstanding. -/
example : check ratificationRules { goodRatification with stockholderVoteNeeded := false, route := none,
                                                          groups := [], groupsComplete := none } = .valid := by
  decide
example : check ratificationRules { goodRatification with noValidStock := true, route := none,
                                                          groups := [], groupsComplete := none } = .valid := by
  decide
/-- A meeting was held but no group is recorded as having voted. -/
example : check ratificationRules { goodRatification with groups := [] } =
    .defective ["204c.submit"] := by decide
/-- Groups are recorded as approving, but there was neither a meeting nor a consent. -/
example : check ratificationRules { goodRatification with route := none } =
    .defective ["204c.submit"] := by decide
example : check ratificationRules { goodRatification with groupsComplete := none } =
    .deferToCounsel ["204d4.groups-complete"] := by decide

/-- An act that broke §203 takes two thirds of the votes that the 15% holder does not own (§204(d)(4)c). -/
example : check ratificationRules { goodRatification with brokeTakeoverLaw := .yes 900 600 } = .valid := by decide
example : check ratificationRules { goodRatification with brokeTakeoverLaw := .yes 900 599 } = .defective ["204d4c.takeover-vote"] := by decide
example : check ratificationRules { goodRatification with brokeTakeoverLaw := .yes 0 0 } = .defective ["204d4c.takeover-vote"] := by decide
example : check ratificationRules { goodRatification with brokeTakeoverLaw := .yes 9 10 } = .defective ["204d4c.takeover-vote"] := by decide
example : check ratificationRules { goodRatification with brokeTakeoverLaw := .unknown } = .deferToCounsel ["204d4c.takeover-vote"] := by decide
/-- The breach of §203 alone calls for that vote, even if no other law asked for one. -/
def onlyTakeover (t : TakeoverFailure) : Ratification :=
  { goodRatification with stockholderVoteNeeded := false, groups := [], groupsComplete := none, brokeTakeoverLaw := t }
example : check ratificationRules (onlyTakeover (.yes 900 600)) = .valid := by decide
example : check ratificationRules (onlyTakeover (.yes 60 10)) = .defective ["204d4c.takeover-vote"] := by decide
example : check ratificationRules (onlyTakeover .unknown) = .deferToCounsel ["204d4c.takeover-vote"] := by decide
example : check ratificationRules { onlyTakeover (.yes 900 600) with route := none } = .defective ["204c.submit"] := by decide
example : check ratificationRules { onlyTakeover (.yes 60 10) with noValidStock := true, route := none } = .valid := by decide
/-- The same votes, but collected by written consent. -/
example : check ratificationRules { goodRatification with
    brokeTakeoverLaw := .yes 900 600
    route := some (.consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5, charterForbids := false }) } =
    .defective ["204d4c.takeover-vote"] := by decide
/-- A vote that nobody had to hold cannot spoil the ratification, however short the notice and small the vote. -/
example : check ratificationRules { goodRatification with
    stockholderVoteNeeded := false, route := some (.meeting (noticed 5)), resolved := .ymd 2030 1 1, groups := goodRatification.groups.map fun g => { g with poll := { g.poll with yes := 0 } } } = .valid := by decide
/-- Notice 20 days ahead, then 19, then without the purpose. -/
example : check ratificationRules { goodRatification with route := some (.meeting (noticed 20)) } =
    .valid := by decide
example : check ratificationRules { goodRatification with route := some (.meeting (noticed 19)) } =
    .defective ["204d1.notice"] := by decide
example : check ratificationRules { goodRatification with
    route := some (.meeting { noticed 20 with purposeStated := false }) } =
    .defective ["204d1.notice"] := by decide
/-- The board resolved on the day notice went out, then the day after. -/
example : check ratificationRules { goodRatification with resolved := before held 20,
                                                          route := some (.meeting (noticed 20)) } = .valid := by
  decide
example : check ratificationRules { goodRatification with resolved := before held 19,
                                                          route := some (.meeting (noticed 20)) } =
    .defective ["204d.order"] := by decide

/-- No notice and no stated purpose, but everyone waived. -/
example : check ratificationRules { goodRatification with
    route := some (.meeting { noticed 0 with purposeStated := false, waivedByAll := true }) } = .valid := by
  decide
/-- By consent: enough consents the day before the board resolved. -/
example : check ratificationRules { goodRatification with route := some (.consent
    { goodConsent with firstDelivered := .ymd 2026 3 1, sufficientOn := .ymd 2026 3 1 }) } =
    .defective ["204d.order"] := by decide

/-- One vote more than exists. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 600, 401, 0⟩, needed := .ofOutstanding .majority }] } =
    .defective ["204d4.vote"] := by decide
/-- 501 of 1,000 outstanding, then 500. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 501, 0, 0⟩, needed := .ofOutstanding .majority }] } = .valid := by decide
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 500, 0, 0⟩, needed := .ofOutstanding .majority }] } =
    .defective ["204d4.vote"] := by decide
/-- A vote of those present with a quorum of one third: 333 of 999 present, then 332. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨999, 170, 163, 0⟩, needed := .atMeeting (.atLeast 1 3) (.ofPresent .majority) }] } = .valid := by
  decide
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨999, 170, 162, 0⟩, needed := .atMeeting (.atLeast 1 3) (.ofPresent .majority) }] } =
    .defective ["204d4.vote"] := by decide
/-- A tie among those present. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 300, 300, 0⟩, needed := .atMeeting .majority (.ofPresent .majority) }] } =
    .defective ["204d4.vote"] := by decide

/-- An act that needs a majority of the votes cast: 300 to 299 with 100 abstaining, then a tie. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 300, 299, 100⟩, needed := .atMeeting .majority (.ofCast .majority) }] } =
    .valid := by decide
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 300, 300, 100⟩, needed := .atMeeting .majority (.ofCast .majority) }] } =
    .defective ["204d4.vote"] := by decide
/-- By written consent the same act needs a majority of all votes: 501 of 1,000, then 500. -/
example : check ratificationRules { goodRatification with
    route := some (.consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5,
                              charterForbids := false })
    groups := [{ poll := ⟨1000, 501, 0, 0⟩, needed := .atMeeting .majority (.ofCast .majority) }] } =
    .valid := by decide
example : check ratificationRules { goodRatification with
    route := some (.consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5,
                              charterForbids := false })
    groups := [{ poll := ⟨1000, 500, 0, 0⟩, needed := .atMeeting .majority (.ofCast .majority) }] } =
    .defective ["204d4.vote"] := by decide

/-! ## Every act carries the rules of the board, the meeting and the consent

A board that did not carry the vote, a meeting noticed 9 days ahead, and a consent the charter
forbids, each inside a larger act. -/

def lostVote : BoardAct := { goodBoard with form := .meeting 4 2 }

example : check amendmentRules { goodAmendment with board := lostVote } = .defective ["141b.vote"] := by decide
example : check boardOnlyRules { rename with board := lostVote } = .defective ["141b.vote"] := by decide
example : check listedAmendmentRules { listedOk with base := { listedOk.base with board := lostVote } } =
    .defective ["141b.vote"] := by decide
example : check mergerRules { goodMerger with board := lostVote } = .defective ["141b.vote"] := by decide
example : check smallMergerRules { small with board := lostVote } = .defective ["141b.vote"] := by decide
example : check issuanceRules { goodIssuance with board := lostVote } = .defective ["141b.vote"] := by decide
example : check ratificationRules { goodRatification with board := lostVote } =
    .defective ["141b.vote"] := by decide

example : check amendmentRules { goodAmendment with route := .meeting (noticed 9) } =
    .defective ["222b.notice"] := by decide
example : check listedAmendmentRules { listedOk with
    base := { listedOk.base with route := .meeting (noticed 9) } } = .defective ["222b.notice"] := by decide
example : check mergerRules { goodMerger with route := .meeting (noticed 9) } =
    .defective ["222b.notice", "251c.twenty-days"] := by decide
/-- Notice 61 days ahead meets the 20-day minimum of §204(d)(1) but not the 60-day maximum of §222(b). -/
example : check ratificationRules { goodRatification with route := some (.meeting (noticed 61)) } =
    .defective ["222b.notice"] := by decide

def forbidden : Route := .consent { goodConsent with charterForbids := true }

example : check amendmentRules { goodAmendment with route := forbidden } =
    .defective ["228a.permitted"] := by decide
example : check mergerRules { goodMerger with route := forbidden } = .defective ["228a.permitted"] := by decide
example : check ratificationRules { goodRatification with route := some forbidden } =
    .defective ["228a.permitted"] := by decide

/-! ## §109(b): the text of the bylaws -/

/-- Bylaws that are silent on every point leave the statute in place. -/
example : check bylawRules {} = .valid := by decide
/-- A bylaw on something that has nothing to do with the company. -/
example : check bylawRules { aboutCompany := some false } = .defective ["109b.subject"] := by decide
example : check bylawRules { aboutCompany := none } = .deferToCounsel ["109b.subject"] := by decide

example : check bylawRules { removalVote := some (.ofOutstanding .majority) } = .valid := by decide
/-- Two thirds: void without the charter, valid with it, open if the charter is unknown. -/
def twoThirdsToRemove : BylawText := { removalVote := some (.ofOutstanding (.atLeast 2 3)) }
example : check bylawRules { twoThirdsToRemove with removalVoteInCharter := some false } =
  .defective ["109b.removal-vote"] := by decide
example : check bylawRules { twoThirdsToRemove with removalVoteInCharter := some true } = .valid := by decide
example : check bylawRules twoThirdsToRemove = .deferToCounsel ["109b.removal-vote"] := by decide
/-- Less than a majority of all the shares: no charter can allow it. -/
example : check bylawRules { removalVote := some (.ofPresent .majority), removalVoteInCharter := some true } =
  .defective ["109b.removal-vote"] := by decide
example : check bylawRules { removalVote := some (.ofCast (.atLeast 2 3)), removalVoteInCharter := some true } =
  .defective ["109b.removal-vote"] := by decide
/-- "At least half" is one share short of a majority. -/
example : check bylawRules { removalVote := some (.ofOutstanding (.atLeast 1 2)), removalVoteInCharter := some true } =
  .defective ["109b.removal-vote"] := by decide
/-- No vote can be larger than all the shares, and a fraction needs a denominator. -/
example : check bylawRules { removalVote := some (.ofOutstanding (.atLeast 1 1)), removalVoteInCharter := some true } =
  .valid := by decide
example : check bylawRules { removalVote := some (.ofOutstanding (.atLeast 4 3)), removalVoteInCharter := some true } =
  .defective ["109b.removal-vote"] := by decide
example : check bylawRules { removalVote := some (.ofOutstanding (.atLeast 0 0)), removalVoteInCharter := some true } =
  .defective ["109b.removal-vote"] := by decide

def onlyForCause : BylawText := { removalForCauseOnly := true, classified := some true, charterAllowsWithoutCause := some false }
example : check bylawRules onlyForCause = .valid := by decide
example : check bylawRules { onlyForCause with charterAllowsWithoutCause := none } = .deferToCounsel ["109b.removal-cause"] := by decide
example : check bylawRules { onlyForCause with charterAllowsWithoutCause := some true } = .defective ["109b.removal-cause"] := by decide
example : check bylawRules { removalForCauseOnly := true, classified := some false } =
  .defective ["109b.removal-cause"] := by decide
example : check bylawRules { removalForCauseOnly := true } = .deferToCounsel ["109b.removal-cause"] := by decide
example : check bylawRules { classified := some false } = .valid := by decide

example : check bylawRules { consentBarred := true, consentBarredInCharter := some true } = .valid := by decide
example : check bylawRules { consentBarred := true, consentBarredInCharter := some false } =
  .defective ["109b.consent-barred"] := by decide
example : check bylawRules { consentBarred := true } = .deferToCounsel ["109b.consent-barred"] := by decide
example : check bylawRules { consentBarredInCharter := some false } = .valid := by decide
example : check bylawRules { consentsWait := true, consentsWaitInCharter := some true } = .valid := by decide
example : check bylawRules { consentsWait := true, consentsWaitInCharter := some false } = .defective ["109b.consents-wait"] := by decide
example : check bylawRules { consentsWait := true } = .deferToCounsel ["109b.consents-wait"] := by decide
example : check bylawRules { consentDays := some 60 } = .valid := by decide
example : check bylawRules { consentDays := some 59 } = .deferToCounsel ["109b.consent-days"] := by decide
example : check bylawRules { consentDays := some 59, consentDaysInCharter := some false } = .defective ["109b.consent-days"] := by decide
example : check bylawRules { consentDays := some 60, consentDaysInCharter := some false } = .valid := by decide
example : check bylawRules { consentDays := some 59, consentDaysInCharter := some true } = .valid := by decide
/-- 60 days is what §228(c) says. The charter may shorten it, and nothing may lengthen it. -/
example : check bylawRules { consentDays := some 61, consentDaysInCharter := some true } = .defective ["109b.consent-days"] := by decide
example : check bylawRules { shiftsFees := true } = .defective ["109b.fees"] := by decide

def smallQuorum : BylawText := { boardQuorum := some (.ofSeats (.atLeast 1 3)), charterForbidsLowQuorum := some false }
example : check bylawRules smallQuorum = .valid := by decide
example : check bylawRules { smallQuorum with charterForbidsLowQuorum := none } = .deferToCounsel ["109b.low-quorum"] := by decide
example : check bylawRules { smallQuorum with charterForbidsLowQuorum := some true } = .defective ["109b.low-quorum"] := by decide
/-- "More than half" and "51 of 100" are never low. "At least half" is, on a board of four. -/
example : check bylawRules { boardQuorum := some (.ofSeats .majority) } = .valid := by decide
example : check bylawRules { boardQuorum := some (.ofSeats (.atLeast 51 100)) } = .valid := by decide
example : check bylawRules { boardQuorum := some (.ofSeats (.atLeast 1 2)) } = .deferToCounsel ["109b.low-quorum"] := by decide
example : check bylawRules { boardQuorum := some (.ofSeats (.atLeast 32 100)) } = .defective ["109b.board-quorum"] := by decide
example : check bylawRules { boardQuorum := some (.ofSeats (.atLeast 0 0)) } = .defective ["109b.board-quorum"] := by decide
example : check bylawRules { smallQuorum with boardQuorum := some (.ofInOffice .majority true) } = .valid := by decide
example : check bylawRules { boardQuorum := some (.ofInOffice .majority true) } = .deferToCounsel ["109b.low-quorum"] := by decide
example : check bylawRules { boardQuorum := some (.ofInOffice .majority false) } = .defective ["109b.board-quorum"] := by decide
example : check bylawRules { boardActsWithoutQuorum := true } = .deferToCounsel ["109b.board-quorum-kept"] := by decide
example : check bylawRules { boardConsentByFewer := true } = .defective ["109b.board-consent"] := by decide

example : check bylawRules { stockholderQuorum := some (.atLeast 1 3) } = .valid := by decide
example : check bylawRules { stockholderQuorum := some (.atLeast 33 100) } = .defective ["109b.quorum"] := by decide
example : check bylawRules { stockholderQuorum := some (.atLeast 0 0) } = .defective ["109b.quorum"] := by decide
example : check bylawRules { quorumOfThosePresent := true } = .defective ["109b.quorum"] := by decide
example : check bylawRules { notice := some (10, 60) } = .valid := by decide
example : check bylawRules { notice := some (9, 60) } = .defective ["109b.notice"] := by decide
example : check bylawRules { notice := some (10, 61) } = .defective ["109b.notice"] := by decide
example : check bylawRules { adjournedWithoutNotice := some 30 } = .valid := by decide
example : check bylawRules { adjournedWithoutNotice := some 31 } = .defective ["109b.adjournment"] := by decide
example : check bylawRules { recordDate := some (10, 60) } = .valid := by decide
example : check bylawRules { recordDate := some (9, 60) } = .defective ["109b.record-date"] := by decide
example : check bylawRules { recordDate := some (10, 61) } = .defective ["109b.record-date"] := by decide

example : check bylawRules { onlyBoardAmends := true } = .defective ["109b.amend"] := by decide
example : check bylawRules { boardAmended := true, boardAmendsInCharter := some true } = .valid := by decide
example : check bylawRules { boardAmended := true, boardAmendsInCharter := some false } = .defective ["109b.board-amends"] := by decide
example : check bylawRules { boardAmended := true } = .deferToCounsel ["109b.board-amends"] := by decide
example : check bylawRules { boardAmendsInCharter := some false } = .valid := by decide
example : check bylawRules { exculpates := true, exculpatesInCharter := some true } = .valid := by decide
example : check bylawRules { exculpates := true, exculpatesInCharter := some false } = .defective ["109b.exculpation"] := by decide
example : check bylawRules { exculpates := true } = .deferToCounsel ["109b.exculpation"] := by decide
example : check bylawRules { exculpatesInCharter := some false } = .valid := by decide

end GovLean.Tests
