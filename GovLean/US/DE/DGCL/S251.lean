import GovLean.US.DE.DGCL.S242

/-! # §251: mergers (approval by one constituent corporation), and §203 -/

namespace GovLean.US.DE

/-- For a party that disappears, taxes and reports come first: see `taxes-before-deal-duties`. -/
structure Merger where
  board : BoardAct
  /-- Day the board approved the agreement. -/
  resolved : Day
  declaresAdvisable : Bool
  /-- The agreement was in final or substantially final form when the board approved it
  (§147). The statute does not define "substantially final", so this is a judgment.
  Whoever attests should know §268: where all shares are cashed out, the agreement need not cover
  the survivor's charter (a), and disclosure schedules are not part of the agreement unless it says that they are (b). -/
  agreementFinal : Option Bool
  /-- After approving the agreement, and before the filing took effect, the board adopted a resolution ratifying it (§147). Blank
  means not known. -/
  ratifiedBeforeEffective : Option Bool := none
  /-- Notice contains a copy of the agreement or a brief summary (§251(c)). -/
  noticeHasAgreementOrSummary : Bool
  route : Route
  electorate : Poll
  /-- Enough votes to pass the merger were promised in advance, the agreement forces a vote even if the board changes its mind, and the
  board has no way out if its duties call for one. -/
  lockedUp : Bool := false
  /-- A greater stockholder vote the charter requires for mergers (§102(b)(4)). -/
  charterVote : Option (Threshold .outstanding)
  /-- Votes the charter requires from particular classes or series for a merger. -/
  charterClassVotes : List RequiredVote
  filed : Day
deriving DecidableEq, Repr

def mergerCore : List (Rule Merger) := [
  -- Whether a later ratification (§147) also makes up for the missing declaration is not settled.
  .split "251b.advisable" (dgcl "251" "(b)"
      "shall adopt a resolution approving an agreement of merger or consolidation and declaring its advisability")
    "The board resolution approves the agreement and declares it advisable."
    (·.declaresAdvisable = true) (fun m => m.declaresAdvisable = false ∧ m.ratifiedBeforeEffective = some false) (fun _ h h' => by simp [h.1] at h'),
  .split "147.final-form" (dgcl "147" ""
      "may be approved by the board of directors in final form or in substantially final form")
    "The agreement was final or substantially final when approved, or was ratified before the filing took effect."
    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)
    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h),
  -- A ratification under §147 satisfies what the chapter asks about the sequence in which the board acts. It does not move the vote
  -- of the stockholders. A board that acts after the notice but before the vote: the section does not say, so it is left open.
  .split "251c.order" (dgcl "251" "(c)"
      "The agreement required by subsection (b) of this section shall be submitted to the stockholders of each constituent corporation at an annual or special meeting for the purpose of acting on the agreement.")
    "The board acted first (before notice went out), then the stockholders, then the filing. A ratification may cure a late approval (§147)."
    (fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧ a.route.day ≤ a.filed)
    (fun a => ¬ a.route.day ≤ a.filed ∨ (¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))
    (fun _ hq h => by simp [h] at hq),
  .dec "251c.twenty-days" (dgcl "251" "(c)" "at least 20 days prior to the date of the meeting")
    "Notice of a merger meeting was given at least 20 days ahead, or waived by everyone."
    (fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ 20 ≤ m.noticeGiven.until m.held),
  .dec "251c.purpose" (dgcl "251" "(c)"
      "Due notice of the time, place and purpose of the meeting shall be given to each holder of stock, whether voting or nonvoting")
    "The notice states the purpose, even for an annual meeting, unless notice was waived."
    (fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ m.purposeStated = true),
  .dec "251c.notice-content" (dgcl "251" "(c)"
      "The notice shall contain a copy of the agreement or a brief summary thereof.")
    "The notice contained the agreement or a brief summary, unless notice was waived."
    (fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ a.noticeHasAgreementOrSummary = true),
  .dec "102b4.merger-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Greater votes that the charter requires, overall or by class, and that were entered, were reached."
    (fun a => AlsoMeets a.charterVote a.electorate.yes a.electorate.out ∧
      ∀ r ∈ a.charterClassVotes, r.Reached),
  .dec "251c.majority" (dgcl "251" "(c)"
      "a majority of the outstanding stock of the corporation entitled to vote thereon shall be voted for the adoption of the agreement")
    "A majority of all outstanding votes was in favor."
    (fun a => a.electorate.WF ∧
      (Threshold.majority : Threshold .outstanding).Met a.electorate.yes a.electorate.out)
]

def mergerRules : List (Rule Merger) :=
  boardRules.map (·.on Merger.board) ++
  meetingRules.map (·.onSome (·.route.meeting?)) ++
  consentRules.map (·.onSome (·.route.consent?)) ++
  mergerCore

/-! ## §251(f): when no stockholder vote is needed -/

structure SmallMerger where
  /-- The board still has to approve the agreement; only the stockholder vote is dispensed with. -/
  board : BoardAct
  resolved : Day
  filed : Day
  declaresAdvisable : Bool
  /-- As in `Merger`. -/
  agreementFinal : Option Bool
  /-- After approving the agreement, and before the filing took effect, the board adopted a resolution ratifying it (§147). Blank
  means not known. -/
  ratifiedBeforeEffective : Option Bool := none
  /-- The corporation had issued no shares when its board approved the agreement (second sentence). -/
  noSharesIssued : Bool
  amendsCharter : Bool
  /-- Every share outstanding before the merger is the same share of this corporation afterwards. The "same" shares of another company do not
  count. -/
  sharesUnchanged : Bool
  /-- This corporation is the one that goes on, and does not disappear into another. Matters only if it had issued shares. Not used in
  `cross-merger`, where the agreement tells it. -/
  survives : Option Bool
  commonOutstandingBefore : Nat
  /-- Common shares issued, plus those issuable on conversion of what is issued. -/
  commonIssued : Nat
  charterRequiresVote : Bool
deriving DecidableEq, Repr

def smallMergerCore : List (Rule SmallMerger) := [
  -- A ratification under §147 satisfies what the chapter asks about the sequence in which the board acts.
  .split "251f.advisable" (dgcl "251" "(b)"
      "shall adopt a resolution approving an agreement of merger or consolidation and declaring its advisability")
    "The board approved the agreement and declared it advisable, then the filing was made. A ratification may cure a late approval (§147)."
    (fun m => m.declaresAdvisable = true ∧ m.resolved ≤ m.filed)
    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)
    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq),
  .split "251f.final-form" (dgcl "147" ""
      "may be approved by the board of directors in final form or in substantially final form")
    "The agreement was final or substantially final when approved, or was ratified in time."
    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)
    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h),
  (Rule.attested "251f.survives" (dgcl "251" "(f)" "no vote of stockholders of a constituent corporation surviving a merger shall be necessary")
    "Without a vote of its stockholders, a corporation that has issued stock can only be the one that survives." (·.survives)).when
    (·.noSharesIssued = false),
  (Rule.dec "251f.charter" (dgcl "251" "(f)" "unless required by its certificate of incorporation")
    "The charter does not require a vote." (·.charterRequiresVote = false)).when
    (·.noSharesIssued = false),
  (Rule.dec "251f.1" (dgcl "251" "(f)(1)"
      "the agreement of merger does not amend in any respect the certificate of incorporation of such constituent corporation")
    "The survivor's charter is not amended." (·.amendsCharter = false)).when
    (·.noSharesIssued = false),
  (Rule.dec "251f.2" (dgcl "251" "(f)(2)"
      "is to be an identical outstanding or treasury share of the surviving corporation after the effective date of the merger")
    "The survivor's shares stay identical." (·.sharesUnchanged = true)).when
    (·.noSharesIssued = false),
  (Rule.dec "251f.3" (dgcl "251" "(f)(3)"
      "do not exceed 20% of the shares of common stock of such constituent corporation outstanding immediately prior to the effective date of the merger")
    "New common stock is at most 20% of what was outstanding."
    (fun m => m.commonIssued * 5 ≤ m.commonOutstandingBefore)).when (·.noSharesIssued = false)
]

def smallMergerRules : List (Rule SmallMerger) :=
  boardRules.map (·.on SmallMerger.board) ++ smallMergerCore

/-! ## §203: business combinations with an interested stockholder -/

structure Combination where
  /-- Day the holder reached 15% of the votes and became an interested stockholder. If a merger under §251(g) has since put a holding company on
  top, shares count from the day they were acquired in the old corporation. -/
  becameInterested : Day
  /-- Day of the business combination. §203 covers only the deals listed in (c)(3), such as a merger with the holder, a sale to the
  holder of 10% or more of the assets, or most issues of stock to the holder. -/
  combination : Day
  /-- The board approved the combination, or the share purchase, beforehand (a)(1). -/
  priorBoardApproval : Bool
  /-- Votes of all stock outstanding when the purchase that crossed 15% began (a)(2). Leave out the shares of people who are both
  directors and officers, but not the buyer's own. -/
  votingStock : Nat
  /-- Votes in `votingStock` that an employee stock plan holds. Leave it out only if there is no such plan. -/
  planShares : Option Nat := none
  /-- The employees in the plan can decide confidentially whether its shares are tendered. If not, those shares are left out. -/
  planConfidential : Option Bool := none
  /-- Of the votes in `votingStock`, those that the buyer owned once that purchase closed, alone or with affiliates and associates
  (c)(9). -/
  ownedOnCrossing : Nat
  /-- The combination's own approval under (a)(3). -/
  boardApproved : Bool
  /-- The vote was at a meeting, not by written consent. -/
  atMeeting : Bool
  /-- Outstanding votes not owned by the interested stockholder. -/
  othersOutstanding : Nat
  /-- Votes in `othersOutstanding` cast in favor. -/
  othersYes : Nat
  /-- An exemption in §203(b) applies. A judgment on facts outside this record. -/
  exempt : Option Bool
deriving DecidableEq, Repr

namespace Combination

/-- Outside the "period of 3 years following the time" the holder became interested: before it, or
after the third anniversary. -/
def Elapsed (c : Combination) : Prop :=
  c.combination < c.becameInterested ∨ c.becameInterested.addYears 3 < c.combination
deriving Decidable
def testStock (c : Combination) : Nat :=
  if c.planConfidential = some false then c.votingStock - c.planShares.getD 0 else c.votingStock
def Crossed85 (c : Combination) : Prop :=
  0 < c.testStock ∧ c.ownedOnCrossing ≤ c.testStock ∧ 85 * c.testStock ≤ 100 * c.ownedOnCrossing
deriving Decidable
/-- The buyer may have crossed 85%: it depends on what the employees in the plan can decide, or on how much the plan holds. -/
def PlanMatters (c : Combination) : Prop :=
  (c.planConfidential = none ∧ ∃ p ∈ c.planShares, 0 < p ∧ 85 * (c.votingStock - p) ≤ 100 * c.ownedOnCrossing) ∨
    (c.planConfidential = some false ∧ c.planShares = none)
deriving Decidable
/-- Not certain either way: the plan, a buyer who owns more votes than there are, or a deal on the first day of the period or on
the third anniversary, when the hour decides. -/
def Unclear (c : Combination) : Prop :=
  c.PlanMatters ∨ c.testStock < c.ownedOnCrossing ∨ c.combination = c.becameInterested ∨
    c.combination = c.becameInterested.addYears 3
deriving Decidable
/-- At least 66 2/3 percent of the votes held by everyone else, at a meeting. -/
def OthersApproved (c : Combination) : Prop :=
  c.boardApproved = true ∧ c.atMeeting = true ∧ c.othersYes ≤ c.othersOutstanding ∧
    (Threshold.atLeast 2 3 : Threshold .outstanding).Met c.othersYes ⟨c.othersOutstanding⟩
deriving Decidable

def Permitted (c : Combination) : Prop :=
  c.Elapsed ∨ c.priorBoardApproval = true ∨ c.Crossed85 ∨ c.OthersApproved
deriving Decidable


end Combination

def combinationRules : List (Rule Combination) := [
  .split "203a.moratorium" (dgcl "203" "(a)"
      "a corporation shall not engage in any business combination with any interested stockholder for a period of 3 years following the time that such stockholder became an interested stockholder, unless:")
    "Three years passed, or one of the exceptions (a)(1) to (a)(3) or an exemption in (b) applies."
    (fun c => c.Permitted ∨ c.exempt = some true)
    (fun c => ¬ c.Permitted ∧ c.exempt = some false ∧ ¬ c.Unclear)
    (fun _ ⟨h, he, _⟩ hp => hp.elim h (by simp [he]))
]

end GovLean.US.DE
