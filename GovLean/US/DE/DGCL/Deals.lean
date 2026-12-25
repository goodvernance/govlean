import GovLean.US.DE.DGCL.S251

/-!
# Selling, merging, converting: §§122, 124(1), 203, 251-268, 271, 272, 388, 390

What `S251.lean` leaves out: the sale of all the assets, what a merger agreement says, mergers with other kinds of entities,
the mergers that skip the stockholder vote, conversions and transfers out of Delaware (and in), and appraisal rights.

Outside this file: directors' duties in a sale of the company, court review of the price or of the process, tax,
securities and antitrust law, and the law of any other place.
-/

namespace GovLean.US.DE

/-! ## A stockholder vote on a deal, stated once

§§251(c), 253(a), 255(c), 266(b), 271(a) and 390(b) ask for the same thing: a majority of the outstanding stock, at a meeting
on 20 days' notice. §228 lets a written consent take the place of the meeting. -/

structure DealVote where
  route : Route
  /-- All votes entitled to be cast on the deal, as one group. -/
  electorate : Poll
  /-- Notice of the meeting also went to the holders of stock without a vote, or they all waived it. True if there are none, or for a
  consent. -/
  nonvotingNotified : Bool
deriving DecidableEq, Repr

namespace DealVote

/-- A majority of everything outstanding, not of those who showed up. -/
abbrev Carried (v : DealVote) : Prop :=
  v.electorate.WF ∧ (Threshold.majority : Threshold .outstanding).Met v.electorate.yes v.electorate.out
abbrev TwentyDays (v : DealVote) : Prop :=
  ∀ m ∈ v.route.meeting?, m.waivedByAll = true ∨ 20 ≤ m.noticeGiven.until m.held
abbrev PurposeTold (v : DealVote) : Prop :=
  ∀ m ∈ v.route.meeting?, m.waivedByAll = true ∨ m.purposeStated = true
abbrev NonvotingTold (v : DealVote) : Prop :=
  ∀ m ∈ v.route.meeting?, m.waivedByAll = true ∨ v.nonvotingNotified = true
/-- The board first, then the notice and the vote, then the filing. -/
abbrev InOrder (v : DealVote) (resolved filed : Day) : Prop :=
  ResolvedBeforeNotice resolved v.route ∧ resolved ≤ v.route.day ∧ v.route.day ≤ filed
/-- The vote came before the board, or after the filing. A board that acts between the notice and the vote is left open: these sections do not say
that the notice waits for the board. -/
abbrev OutOfOrder (v : DealVote) (resolved filed : Day) : Prop := v.route.day < resolved ∨ filed < v.route.day
theorem out_not_in {v : DealVote} {resolved filed : Day} (h : v.OutOfOrder resolved filed) : ¬ v.InOrder resolved filed := by
  rintro ⟨_, h1, h2⟩; rcases h with h | h <;> simp only [Day.lt_def, Day.le_def] at * <;> omega

end DealVote

/-- The general rules on meetings and consents, for a deal vote. -/
def dealVoteForm : List (Rule DealVote) :=
  meetingRules.map (·.onSome (·.route.meeting?)) ++ consentRules.map (·.onSome (·.route.consent?))

/-! ## §§271, 272: selling or pledging the assets -/

/-- §272(b)(2): the board sells pledged assets itself, so that the lender does not have to. Amounts in dollars. -/
structure ForeclosureAlternative where
  /-- What the assets are worth. `none` until somebody has valued them. -/
  value : Option Nat
  /-- How much of the debt secured by these assets the sale eliminates. -/
  debtReduced : Nat
  /-- All the debt that these assets secured before the sale. Matters only if they are worth more than `debtReduced`. -/
  totalDebt : Option Nat := none
  /-- The law that governs the pledge or mortgage does not prohibit the sale. -/
  pledgeLawAllows : Option Bool
  /-- The buyer gave value and acted in good faith (§272(c)). Matters only if the assets are worth more than the debt. -/
  buyerInGoodFaith : Option Bool
deriving DecidableEq, Repr

/-- Does §272(b)(2) dispense with the vote? "The total amount of such liabilities or obligations being eliminated or reduced" may
mean the part that goes away or the whole debt that shrinks, so a value between the two is open. If the assets are worth more than
the whole debt, the sale to a buyer in good faith still stands (§272(c)), but it can be stopped beforehand and somebody may owe
damages: an open question, not a yes. -/
def ForeclosureAlternative.excused (f : ForeclosureAlternative) : Option Bool :=
  if f.debtReduced = 0 ∨ f.pledgeLawAllows = some false then some false
  else match f.value with
    | none => none
    | some v =>
      if v ≤ f.debtReduced then f.pledgeLawAllows
      else if f.buyerInGoodFaith = some false ∧ ∃ t ∈ f.totalDebt, t < v then some false else none

inductive SaleKind where
  /-- A sale, lease or exchange to anybody else. -/
  | ordinary
  /-- To an entity the corporation wholly owns and controls (§271(c)). -/
  | toOwnSubsidiary
  /-- The lender enforces its pledge or mortgage without the corporation's consent (§272(b)(1)). -/
  | bySecuredParty
  | insteadOfForeclosure (f : ForeclosureAlternative)
  /-- The assets are only mortgaged or pledged (§272(a)). -/
  | pledge
deriving DecidableEq, Repr

/-- A charter clause that asks for a vote on this sale, such as a veto of the preferred stock. -/
structure SaleClause where
  /-- The vote it asks for, and how that group voted. -/
  vote : RequiredVote
  /-- Day the clause first became effective. -/
  effective : Day
  /-- The clause says expressly that it also covers the sales in §272(b), forced or arranged with a lender. -/
  namesSecuredSales : Bool
deriving DecidableEq, Repr

/-- §272(d): a clause that is recent and does not mention such sales lets them through. -/
def SaleClause.released (c : SaleClause) (k : SaleKind) : Option Bool :=
  if c.effective < .ymd 2023 8 1 ∨ c.namesSecuredSales = true then some false
  else match k with
    | .bySecuredParty => some true
    | .insteadOfForeclosure f => f.excused
    | _ => some false

/-- For a corporation without stock use the check `nonstock-asset-sale`, and read "members" for stockholders and "governing body" for the board. -/
structure AssetSale where
  kind : SaleKind
  /-- What is sold is all or substantially all of the assets, those of wholly owned subsidiaries included (§271(c)). The
  statute does not define "substantially all": a judgment, about quantity and about what the business is. -/
  substantiallyAll : Option Bool
  board : BoardAct
  resolved : Day
  /-- `none`: the stockholders were not asked. -/
  vote : Option DealVote
  /-- Only the clauses whose words cover this sale. -/
  clauses : List SaleClause
  /-- Day the assets changed hands. -/
  closed : Day
deriving DecidableEq, Repr

namespace AssetSale

/-- §271 asks for a decision of the board. §272(a) spares a pledge only the vote of the stockholders and does not say who decides
it for the corporation: an officer may have had the authority, so a flaw in the board's act is a question. -/
def boardNeeded (s : AssetSale) : Option Bool :=
  match s.kind with
  | .bySecuredParty => some false
  | .pledge => none
  | _ => s.substantiallyAll

/-- §271 asks for a vote of the stockholders. -/
def voteNeeded (s : AssetSale) : Option Bool :=
  match s.kind with
  | .toOwnSubsidiary | .bySecuredParty | .pledge => some false
  | .ordinary => s.substantiallyAll
  | .insteadOfForeclosure f =>
    if s.substantiallyAll = some false then some false
    else match f.excused with
      | some true => some false
      | some false => s.substantiallyAll
      | none => none

/-- The statute or the charter asks for a vote, so the form of the vote matters. -/
def voteMatters (s : AssetSale) : Option Bool :=
  if s.voteNeeded = some true ∨ ∃ c ∈ s.clauses, c.released s.kind = some false then some true
  else if s.voteNeeded = none ∨ ∃ c ∈ s.clauses, c.released s.kind = none then none
  else some false

end AssetSale

def assetSaleCore : List (Rule AssetSale) := [
  .split "271a.vote" (dgcl "271" "(a)"
      "when and as authorized by a resolution adopted by the holders of a majority of the outstanding stock of the corporation entitled to vote thereon")
    "Holders of a majority of all outstanding votes approved the sale, or §271 does not ask for their vote."
    (fun s => s.voteNeeded = some false ∨ ∃ v ∈ s.vote, v.Carried)
    (fun s => s.voteNeeded = some true ∧ ¬ ∃ v ∈ s.vote, v.Carried)
    (fun _ ⟨h1, h2⟩ h => h.elim (by simp [h1]) h2),
  (Rule.dec "271a.board-first" (dgcl "271" "(a)"
      "as its board of directors or governing body deems expedient and for the best interests of the corporation")
    "The board decided on the terms before the assets changed hands."
    (fun s => s.resolved ≤ s.closed)).whenKnown AssetSale.boardNeeded,
  -- The statute does not say whether the board or the stockholders go first, only that both precede the sale.
  (Rule.dec "271a.vote-first" (dgcl "271" "(a)"
      "when and as authorized by a resolution adopted by the holders of a majority of the outstanding stock")
    "The stockholders approved before the assets changed hands."
    (fun s => ∀ v ∈ s.vote, v.route.day ≤ s.closed)).whenKnown AssetSale.voteNeeded,
  (Rule.dec "271a.twenty-days" (dgcl "271" "(a)" "at a meeting duly called upon at least 20 days’ notice")
    "Notice of the meeting was given at least 20 days ahead, or waived by everyone."
    (fun s => ∀ v ∈ s.vote, v.TwentyDays)).whenKnown AssetSale.voteNeeded,
  (Rule.dec "271a.notice-content" (dgcl "271" "(a)"
      "The notice of the meeting shall state that such a resolution will be considered.")
    "The notice said that the sale would be voted on, unless notice was waived."
    (fun s => ∀ v ∈ s.vote, v.PurposeTold)).whenKnown AssetSale.voteNeeded,
  .split "102b4.sale-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Every vote that the charter asks for on this sale, such as a veto of the preferred stock, was reached."
    (fun s => ∀ c ∈ s.clauses, c.released s.kind = some true ∨ c.vote.Reached)
    (fun s => ∃ c ∈ s.clauses, c.released s.kind = some false ∧ ¬ c.vote.Reached)
    (fun _ ⟨c, hc, h1, h2⟩ h => (h c hc).elim (by simp [h1]) h2)
]

def assetSaleRules : List (Rule AssetSale) :=
  boardRules.map (fun r => (r.on AssetSale.board).whenKnown AssetSale.boardNeeded) ++
  dealVoteForm.map (fun r => (r.onSome AssetSale.vote).whenKnown AssetSale.voteMatters) ++
  assetSaleCore

/-! ## §271: the price of a sale of the assets, and dropping it -/

inductive SalePrice where
  | money
  /-- Shares or other securities of any corporation, listed or not. -/
  | securities
  | otherProperty
  /-- The buyer takes over debts of the company. -/
  | debtsTakenOver
deriving DecidableEq, Repr

/-- What the company takes for all or most of its assets. For the vote see `asset-sale`. -/
structure AssetSalePrice where
  price : List SalePrice
  /-- The board finds the price and terms good for the company. -/
  boardFindsGood : Option Bool
deriving DecidableEq, Repr

def assetSalePriceRules : List (Rule AssetSalePrice) := [
  .dec "271a.price" (dgcl "271" "(a)"
      "for such consideration, which may consist in whole or in part of money or other property, including shares of stock in, and/or other securities of, any other corporation or corporations")
    "The company gets something: money, shares, other property or relief from debts, in any mix." (·.price ≠ []),
  .attested "271a.board-view" (dgcl "271" "(a)" "as its board of directors or governing body deems expedient and for the best interests of the corporation")
    "The board finds the terms good for the company." (·.boardFindsGood)
]

/-- The stockholders approved a sale of the assets. Can the board drop it without asking them again? -/
structure AssetSaleDropped where
  byBoard : Bool
  /-- A contract gives the buyer or somebody else rights to the sale. -/
  othersHaveRights : Option Bool
deriving DecidableEq, Repr

def assetSaleDroppedRules : List (Rule AssetSaleDropped) := [
  .dec "271b.board" (dgcl "271" "(b)"
      "the board of directors or governing body may abandon such proposed sale, lease or exchange without further action by the stockholders or members")
    "The board decides to drop the sale." (·.byBoard = true),
  -- The board may still drop it, but the company may owe the other side something.
  .split "271b.contract" (dgcl "271" "(b)" "subject to the rights, if any, of third parties under any contract relating thereto")
    "Nobody has rights to the sale under a contract. Otherwise the company may have to answer for it." (·.othersHaveRights = some false)
]

/-! ## §§266, 390: becoming an LLC, or leaving Delaware

§266: conversion into an LLC, a partnership or a trust, of Delaware or elsewhere, or into a corporation of another state or
country. §390: moving to a foreign country, with or without remaining a Delaware corporation as well. The two sections ask
for the same approvals in the same words. -/

inductive ExitLaw where
  | conversion
  | transfer
deriving DecidableEq, Repr

namespace ExitLaw
def pick : ExitLaw → String → String → String
  | .conversion, a, _ => a
  | .transfer, _, b => b
def sec (l : ExitLaw) : String := l.pick "266" "390"
/-- Older corporations keep the protection of clauses written about mergers (§§266(k), 390(k)). -/
def cutoff : ExitLaw → Day
  | .conversion => .ymd 2022 8 1
  | .transfer => .ymd 2023 8 1
end ExitLaw

/-- A clause that restricts mergers, in the charter or in a written agreement between the corporation and stockholders. -/
structure MergerClause where
  /-- `none` for a charter clause; for an agreement, the day it took effect. -/
  agreementSince : Option Day
  /-- The text expressly says that it does not extend to conversions (for §390: to transfers or conversions). -/
  saysOtherwise : Bool
  /-- What the clause asks for was obtained, for example the consent of the preferred stock. -/
  met : Option Bool
deriving DecidableEq, Repr

/-- The clause applies to the conversion as if it were a merger. -/
abbrev MergerClause.Extends (c : MergerClause) (incorporated cutoff : Day) : Prop :=
  incorporated < cutoff ∧ (∀ d ∈ c.agreementSince, d ≤ cutoff) ∧ c.saysOtherwise = false

/-- For stock corporations. For a corporation without stock see `nonstock-conversion` and `nonstock-transfer`. Taxes and reports come first: see
`taxes-before-deal-duties`. -/
structure Exit where
  board : BoardAct
  resolved : Day
  /-- The board resolution approves the move and says into what type of entity (§266) or to which country (§390). -/
  namesDestination : Bool
  /-- The resolution recommends that the stockholders approve. If the board changed its mind later, that does no harm (§146). -/
  recommendsApproval : Bool
  /-- There is a plan of conversion or transfer that the board neither approved together with the resolution nor ratified before the
  certificate took effect (§147). -/
  planLeftOut : Bool
  /-- Stock had been issued when the board adopted the resolution. If not, nobody has to vote. -/
  sharesIssued : Bool
  vote : Option DealVote
  /-- How many stockholders become general partners, because the new entity is a partnership. -/
  newGeneralPartners : Nat
  /-- How many of them approved. -/
  approvingGeneralPartners : Nat
  /-- A greater vote of all stockholders that the charter asks for on this kind of move. -/
  charterVote : Option (Threshold .outstanding)
  /-- Votes that the charter asks for from particular classes or series on this kind of move. -/
  charterClassVotes : List RequiredVote
  incorporated : Day
  mergerClauses : List MergerClause
  /-- Day the certificate was filed. -/
  filed : Day
  /-- The new entity is formed under the law of another place. For a move abroad leave this out: `staysInDelaware` tells it. -/
  leavesDelaware : Option Bool := none
  /-- In the certificate, the corporation agrees that it can be sued in Delaware, appoints the Secretary of State to receive the
  papers, and gives an address to which they are sent on. Needed only if it leaves Delaware. -/
  agreesToBeSued : Option Bool := none
  /-- A term of the plan of conversion or transfer depends on facts outside it, such as a future price: how those facts work on the terms is set out in
  the plan clearly and expressly. Leave it out only if there is no plan or no such term. -/
  outsideFactsClear : Option Bool := some true
deriving DecidableEq, Repr

/-- The vote, if the statute asks for one. If no stock had been issued when the board decided, no vote is necessary (§§266(i),
390(h)), and a flaw in one that was held all the same does no harm. -/
def Exit.neededVote (e : Exit) : Option DealVote := if e.sharesIssued then e.vote else none

def exitCore (l : ExitLaw) : List (Rule Exit) := [
  .dec (l.pick "266b.resolution" "390b.resolution") (dgcl l.sec "(b)" "shall adopt a resolution approving such")
    "The board resolution approves the move, names the destination and, if there are stockholders, recommends that they approve."
    (fun e => e.namesDestination = true ∧ (e.sharesIssued = true → e.recommendsApproval = true)),
  .dec (l.pick "266b.plan" "390b.plan") (dgcl l.sec "(b)"
      "such plan shall be approved together with the resolution approving the")
    "If there is a plan, the board approved it together with the resolution." (·.planLeftOut = false),
  .attested (l.pick "266l.outside-facts" "390j.outside-facts") (dgcl l.sec (l.pick "(l)" "(j)")
      (l.pick "provided that the manner in which such facts shall operate upon the terms of the plan of conversion is clearly and expressly set forth in the plan of conversion"
        "provided that the manner in which such facts shall operate upon the terms of the plan is clearly and expressly set forth in the plan"))
    "If a term of the plan depends on outside facts, the plan says clearly how." (·.outsideFactsClear),
  .split (l.pick "266b.order" "390b.order") (dgcl l.sec "(b)"
      "Such resolution shall be submitted to the stockholders of the corporation at an annual or special meeting.")
    "The board acted first (before notice went out), then the stockholders, then the filing."
    (fun e => e.resolved ≤ e.filed ∧ ∀ v ∈ e.neededVote, v.InOrder e.resolved e.filed)
    (fun e => e.filed < e.resolved ∨ ∃ v ∈ e.neededVote, v.OutOfOrder e.resolved e.filed)
    (by
      rintro e (h | ⟨v, hv, h⟩) ⟨h1, h2⟩
      · simp only [Day.lt_def, Day.le_def] at h h1; omega
      · exact DealVote.out_not_in h (h2 v hv)),
  (Rule.dec (l.pick "266b.vote" "390b.vote") (dgcl l.sec "(b)"
      "If a majority of the outstanding shares of stock of the corporation, entitled to vote thereon shall be voted for the adoption of the resolution")
    "Holders of a majority of all outstanding votes approved, unless no stock had been issued."
    (fun e => ∃ v ∈ e.vote, v.Carried)).when (·.sharesIssued = true),
  .dec (l.pick "266b.twenty-days" "390b.twenty-days") (dgcl l.sec "(b)" "at least 20 days prior to the date of the meeting")
    "Notice of the meeting was given at least 20 days ahead, or waived by everyone."
    (fun e => ∀ v ∈ e.neededVote, v.TwentyDays),
  .dec (l.pick "266b.purpose" "390b.purpose") (dgcl l.sec "(b)" "purpose of the meeting shall be given")
    "The notice states the purpose, even for an annual meeting, unless notice was waived."
    (fun e => ∀ v ∈ e.neededVote, v.PurposeTold),
  .dec (l.pick "266b.nonvoting" "390b.nonvoting") (dgcl l.sec "(b)" "to each holder of stock, whether voting or nonvoting")
    "Holders of stock without a vote got the notice too, unless it was waived."
    (fun e => ∀ v ∈ e.neededVote, v.NonvotingTold),
  .dec (l.pick "266b.general-partners" "390b.general-partners") (dgcl l.sec "(b)"
      "approval of each stockholder of the corporation who will become a general partner of such partnership")
    "Every stockholder who becomes a general partner, and so liable for the debts, approved."
    (fun e => e.newGeneralPartners ≤ e.approvingGeneralPartners),
  (Rule.dec (l.pick "102b4.conversion-vote" "102b4.transfer-vote") (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Greater votes that the charter asks for on this move, overall or by class, were reached."
    (fun e => (∀ v ∈ e.vote, AlsoMeets e.charterVote v.electorate.yes v.electorate.out) ∧
      ∀ r ∈ e.charterClassVotes, r.Reached)).when (·.sharesIssued = true),
  (Rule.attested (l.pick "266c5.service" "390b5.service") (dgcl l.sec (l.pick "(c)(5)" "(b)(5)")
      (l.pick "The agreement of the corporation that it may be served with process in the State of Delaware"
        "the agreement of the corporation that it may be served with process in this State"))
    "If it leaves Delaware, the certificate says that the corporation can still be sued there, and gives an address for the papers."
    (·.agreesToBeSued)).whenKnown (·.leavesDelaware),
  -- Going against an agreement breaks a contract; whether that undoes the move is not said, so only a charter clause is a breach.
  .split (l.pick "266k.merger-clauses" "390k.merger-clauses") (dgcl l.sec "(k)"
      "that restricts, conditions or prohibits the consummation of a merger or consolidation shall be deemed to apply to a")
    "In an older corporation, what the charter and stockholder agreements ask for before a merger was obtained for this move too."
    (fun e => ∀ c ∈ e.mergerClauses, ¬ c.Extends e.incorporated l.cutoff ∨ c.met = some true)
    (fun e => ∃ c ∈ e.mergerClauses, c.Extends e.incorporated l.cutoff ∧ c.agreementSince = none ∧ c.met = some false)
    (fun _ ⟨c, hc, h1, _, h2⟩ h => (h c hc).elim (· h1) (by simp [h2]))
]

def exitRules (l : ExitLaw) : List (Rule Exit) :=
  boardRules.map (·.on Exit.board) ++ dealVoteForm.map (·.onSome Exit.neededVote) ++ exitCore l

/-- §266. -/
def entityConversionRules : List (Rule Exit) := exitRules .conversion

structure ForeignTransfer where
  exit : Exit
  /-- The destination is a foreign country, not a state or territory of the United States. -/
  abroad : Bool
  /-- The corporation also remains a Delaware corporation. -/
  staysInDelaware : Bool
  /-- The board resolution says that it remains one. -/
  resolutionSaysStays : Bool
deriving DecidableEq, Repr

def ForeignTransfer.exitFacts (t : ForeignTransfer) : Exit := { t.exit with leavesDelaware := some (!t.staysInDelaware) }

def abroadRule {α : Type} (abroad : α → Bool) : Rule α :=
  .dec "390a.abroad" (dgcl "390" "(a)(1)"
      "other than the United States, any state, the District of Columbia, or any possession or territory of the United States")
    "The destination is a foreign country. For another state, the way is a conversion under §266." (abroad · = true)

def foreignTransferCore : List (Rule ForeignTransfer) := [
  abroadRule (·.abroad),
  (Rule.dec "390b.stays" (dgcl "390" "(b)"
      "if applicable, that in connection with such transfer, domestication or continuance the corporation’s existence as a corporation of this State is to continue")
    "If the corporation is to remain a Delaware corporation as well, the board resolution says so."
    (·.resolutionSaysStays = true)).when (·.staysInDelaware = true)
]

/-- §390. -/
def foreignTransferRules : List (Rule ForeignTransfer) :=
  (exitRules .transfer).map (·.on ForeignTransfer.exitFacts) ++ foreignTransferCore

/-! ## §§265, 388: an LLC or a foreign company becomes a Delaware corporation -/

structure Arrival where
  /-- Approved the way its own documents and its own law ask for. -/
  approvedAtHome : Option Bool
  approvedOn : Day
  /-- The new certificate of incorporation was approved by the same people as the conversion. -/
  charterSameApproval : Bool
  /-- The certificate of conversion (or domestication) and the certificate of incorporation were filed together, for the
  same effective time. -/
  filedTogether : Bool
  signedByAuthorized : Bool
  /-- Day the certificates took effect. -/
  effective : Day
  /-- It was formed under the law of another country. A company from another state of the United States was not. Matters only for
  §388. -/
  fromAbroad : Option Bool := none
  /-- The plan of conversion (or domestication) orders steps of the new corporation, such as issuing stock or adopting an option plan: the entity
  approved each of them as its own law and documents ask for a step of that kind. Leave it out only if there is no plan, or if it orders
  nothing of the sort. -/
  planStepsApproved : Option Bool := some true
  /-- A term of that plan depends on facts outside it: how those facts work on the terms is set out in the plan clearly and expressly. Leave it out only
  if there is no plan or no such term. -/
  outsideFactsClear : Option Bool := some true
deriving DecidableEq, Repr

/-- §265 for any LLC, partnership, trust or non-Delaware corporation; §388 for an entity from a foreign country. -/
inductive ArrivalLaw where
  | conversion
  | domestication
deriving DecidableEq, Repr

namespace ArrivalLaw
def pick : ArrivalLaw → String → String → String
  | .conversion, a, _ => a
  | .domestication, _, b => b
def sec (l : ArrivalLaw) : String := l.pick "265" "388"
end ArrivalLaw

def arrivalRules (l : ArrivalLaw) : List (Rule Arrival) := [
  .attested (l.pick "265h.approval" "388h.approval") (dgcl l.sec "(h)"
      "shall be approved in the manner provided for by the document, instrument, agreement or other writing, as the case may be, governing the internal affairs of the")
    "The entity approved the move as its own documents and its own law ask for." (·.approvedAtHome),
  -- Within one day nobody can say which came first.
  .split (l.pick "265h.before" "388h.before") (dgcl l.sec "(h)" "Prior to the time a certificate of")
    "That approval came before the certificates took effect."
    (fun a => a.approvedOn < a.effective) (fun a => a.effective < a.approvedOn)
    (fun _ h h' => by simp only [Day.lt_def] at h h'; omega),
  .dec (l.pick "265h.charter" "388h.charter") (dgcl l.sec "(h)"
      "certificate of incorporation shall be approved by the same authorization required to approve the")
    "The new certificate of incorporation was approved by the same people." (·.charterSameApproval = true),
  .attested (l.pick "265k.plan-steps" "388l.plan-steps") (dgcl l.sec (l.pick "(k)" "(l)")
      (l.pick "each of which shall require approval in accordance with all law applicable to the other entity, including any approval required under such applicable law for the authorization of the type of corporate action specified in the plan of conversion"
        "each of which shall require approval in accordance with all applicable non-United States law, including any approval required under non-United States law for the authorization of the type of corporate action specified in the plan of domestication"))
    "Steps of the new corporation that the plan orders were approved as the entity's own law asks for such a step." (·.planStepsApproved),
  .attested (l.pick "265k.outside-facts" "388l.outside-facts") (dgcl l.sec (l.pick "(k)" "(l)")
      "provided that the manner in which such facts shall operate upon the terms of the plan of")
    "If a term of the plan depends on outside facts, the plan says clearly how." (·.outsideFactsClear),
  .dec (l.pick "265b.together" "388b.together") (dgcl l.sec "(b)"
      "Each of the certificates required by this subsection (b) shall be filed simultaneously")
    "Both certificates were filed together, to take effect at the same time." (·.filedTogether = true),
  .dec (l.pick "265i.signed" "388g.signed") (dgcl l.sec (l.pick "(i)" "(g)") "shall be signed by any person who is authorized to sign")
    "Somebody authorized by the entity signed the certificate." (·.signedByAuthorized = true)
]

def toDelawareRules : List (Rule Arrival) := arrivalRules .conversion
def domesticationRules : List (Rule Arrival) :=
  .attested "388b.from-abroad" (dgcl "388" "(b)" "Any non-United States entity may become domesticated as a corporation in this State")
    "The entity comes from another country. One from another state converts under §265." (·.fromAbroad) ::
  arrivalRules .domestication

/-! ## §§265, 266, 388, 390: what a company keeps when it changes its form or its home -/

/-- How the company changed. A merger is something else, see `claim-after-merger`. -/
inductive FormChange where
  /-- §265: another entity became a Delaware corporation. -/
  | intoCorporation
  /-- §266: a Delaware corporation became an entity of another state or country. -/
  | outOfCorporation
  /-- §266: a Delaware corporation became a Delaware LLC, partnership or trust. -/
  | intoDelawareEntity
  /-- §388: an entity from another country became a Delaware corporation. -/
  | fromAbroad
  /-- §390: a Delaware corporation moved to another country. -/
  | toAbroad
deriving DecidableEq, Repr

inductive OldRight where
  /-- A debt, contract or duty of the company. -/
  | owedByIt
  /-- Property, a contract or a claim of the company. -/
  | ownedByIt
  /-- The personal liability of somebody for a debt of the company, from before the change. -/
  | personalLiability
  /-- The company goes on as it is: it need not close down, pay its debts early or hand out its assets. `saidOtherwise`: something asks for that all the
  same. Out of a Delaware corporation, only the resolution on the conversion counts. Into one, an agreement or the law of the other place. For a move
  abroad, an agreement or the charter. -/
  | goesOn (saidOtherwise : Option Bool)
  /-- The company counts its years from the day it was first formed, in whatever form and place. -/
  | age
  /-- What happened before the change is judged by the law that applied before it. -/
  | oldLaw
deriving DecidableEq, Repr

/-- Does something that existed before the change still hold for the company in its new form? Contracts that say otherwise are not looked at, except
for `goesOn`. -/
structure AfterFormChange where
  change : FormChange
  what : OldRight
  /-- The certificate was filed and has taken effect. -/
  inEffect : Option Bool
deriving DecidableEq, Repr

/-- One paragraph of one of the four laws: for these changes and this kind of right, everything stays as it was. -/
def stays (changes : List FormChange) (what : OldRight) (id : String) (cite : Cite) : Rule AfterFormChange :=
  (Rule.confirmed id cite
    (match what with
      | .owedByIt => "The change is in effect. The company in its new form owes what it owed before."
      | .ownedByIt => "The change is in effect. The company in its new form keeps its property and its claims."
      | .personalLiability => "The change is in effect. Whoever was personally liable before it still is."
      | .goesOn _ => "The change is in effect. The company goes on: it need not close down, pay its debts early or hand out its assets."
      | .age => "The change is in effect. The company exists since the day it was first formed, in whatever form and place."
      | .oldLaw => "The change is in effect. What happened before it is judged by the law that applied then.")
    (·.inEffect)).when (fun a => a.change ∈ changes ∧ a.what = what)

/-- What an agreement, the resolution or another law then asks for is outside this chapter: open. -/
def mayHaveToClose (changes : List FormChange) (id : String) (cite : Cite) : Rule AfterFormChange :=
  (Rule.split id cite "Nothing that this law lets decide otherwise makes the company close down." (fun _ => False)).when
    (fun a => a.change ∈ changes ∧ (a.what = .goesOn none ∨ a.what = .goesOn (some true)))

/-- The section keeps the company the same, and does not answer this question in so many words: open. -/
def notSaid (changes : List FormChange) (what : OldRight) (id : String) (cite : Cite) (question : String) : Rule AfterFormChange :=
  (Rule.split id cite question (fun _ => False)).when (fun a => a.change ∈ changes ∧ a.what = what)

def afterFormChangeRules : List (Rule AfterFormChange) := [
  stays [.intoCorporation] .owedByIt "265f.debts" (dgcl "265" "(f)"
    "all debts, liabilities and duties of the other entity that has converted shall remain attached to the corporation of this State to which such other entity has converted"),
  stays [.intoCorporation] .ownedByIt "265f.property" (dgcl "265" "(f)" "shall remain vested in the domestic corporation to which such other entity has converted"),
  stays [.intoCorporation] .personalLiability "265e.persons" (dgcl "265" "(e)" "or the personal liability of any person incurred prior to such conversion"),
  stays [.outOfCorporation, .intoDelawareEntity] .owedByIt "266h.debts" (dgcl "266" "(h)"
    "all debts, liabilities and duties of the corporation that has converted shall remain attached to the other entity or business form to which such corporation has converted"),
  stays [.outOfCorporation, .intoDelawareEntity] .ownedByIt "266h.property" (dgcl "266" "(h)"
    "shall remain vested in the other entity or business form to which such corporation has converted"),
  stays [.outOfCorporation] .personalLiability "266e.persons" (dgcl "266" "(e)" "or the personal liability of any person incurred prior to such conversion"),
  -- §266(e) names only a conversion to an entity from elsewhere. For a Delaware one, §266(h) keeps "all rights of creditors", and does not name
  -- the liability of other people.
  notSaid [.intoDelawareEntity] .personalLiability "266h.persons" (dgcl "266" "(h)"
      "all rights of creditors and all liens upon any property of such corporation shall be preserved unimpaired")
    "Whether somebody else stays personally liable after a change into a Delaware entity is not said in so many words.",
  stays [.fromAbroad] .owedByIt "388i.debts" (dgcl "388" "(i)"
    "all debts, liabilities and duties of the non-United States entity that has been domesticated shall remain attached to the corporation to which such non-United States entity has been domesticated"),
  stays [.fromAbroad] .ownedByIt "388i.property" (dgcl "388" "(i)" "shall remain vested in the corporation to which such non-United States entity has been domesticated"),
  stays [.fromAbroad] .personalLiability "388e.persons" (dgcl "388" "(e)" "or the personal liability of any person therefor"),
  stays [.toAbroad] .owedByIt "390f.debts" (dgcl "390" "(f)" "all debts, liabilities and duties of such corporation shall remain attached to the resulting entity"),
  stays [.toAbroad] .ownedByIt "390f.property" (dgcl "390" "(f)" "shall remain vested in the resulting entity"),
  stays [.toAbroad] .personalLiability "390d.persons" (dgcl "390" "(d)" "the personal liability of any person incurred prior to such transfer, domestication or continuance"),
  stays [.intoCorporation] (.goesOn (some false)) "265g.goes-on" (dgcl "265" "(g)"
    "the converting other entity shall not be required to wind up its affairs or pay its liabilities and distribute its assets, and the conversion shall not be deemed to constitute a dissolution of such other entity"),
  stays [.outOfCorporation, .intoDelawareEntity] (.goesOn (some false)) "266f.goes-on" (dgcl "266" "(f)"
    "the converting corporation shall not be required to wind up its affairs or pay its liabilities and distribute its assets, and the conversion shall not constitute a dissolution of such corporation"),
  stays [.fromAbroad] (.goesOn (some false)) "388j.goes-on" (dgcl "388" "(j)"
    "the domesticating non-United States entity shall not be required to wind up its affairs or pay its liabilities and distribute its assets"),
  stays [.toAbroad] (.goesOn (some false)) "390d.goes-on" (dgcl "390" "(d)"
    "shall not require such corporation to wind up its affairs or pay its liabilities and distribute its assets under this title and shall not be deemed to constitute a dissolution of such corporation"),
  mayHaveToClose [.intoCorporation] "265g.exception" (dgcl "265" "(g)"
    "Unless otherwise agreed for all purposes of the laws of the State of Delaware or as required under applicable non-Delaware law"),
  mayHaveToClose [.outOfCorporation, .intoDelawareEntity] "266f.exception" (dgcl "266" "(f)"
    "Unless otherwise provided in a resolution of conversion adopted in accordance with this section"),
  mayHaveToClose [.fromAbroad] "388j.exception" (dgcl "388" "(j)" "Unless otherwise agreed or otherwise required under applicable non-United States law"),
  mayHaveToClose [.toAbroad] "390d.exception" (dgcl "390" "(d)" "Unless otherwise agreed or otherwise provided in the certificate of incorporation"),
  stays [.intoCorporation] .age "265d.age" (dgcl "265" "(d)"
    "the existence of the corporation shall be deemed to have commenced on the date the other entity commenced its existence in the jurisdiction in which the other entity was first created, formed, incorporated or otherwise came into being"),
  stays [.fromAbroad] .age "388d.age" (dgcl "388" "(d)" "the existence of the corporation shall be deemed to have commenced on the date the non-United States entity commenced its existence"),
  -- §§266(h) and 390(f) call it "the same entity", and name no first day.
  notSaid [.outOfCorporation, .intoDelawareEntity] .age "266h.age" (dgcl "266" "(h)" "be deemed to be the same entity as the corporation")
    "From what day a company counts its years once it is no longer a Delaware corporation is not said in so many words.",
  notSaid [.toAbroad] .age "390f.age" (dgcl "390" "(f)" "the resulting entity shall be deemed to be the same entity as the transferring, domesticating or continuing corporation")
    "From what day a company counts its years once it has moved abroad is not said in so many words.",
  stays [.outOfCorporation] .oldLaw "266e.law" (dgcl "266" "(e)"
    "nor shall it be deemed to affect the choice of law applicable to the corporation with respect to matters arising prior to such conversion"),
  stays [.fromAbroad] .oldLaw "388f.law" (dgcl "388" "(f)" "The filing of a certificate of corporate domestication shall not affect the choice of law applicable to the non-United States entity"),
  stays [.toAbroad] .oldLaw "390d.law" (dgcl "390" "(d)"
    "the choice of law applicable to the corporation with respect to matters arising prior to such transfer, domestication or continuance"),
  -- §265 and, for a new Delaware entity, §266 are silent.
  notSaid [.intoCorporation] .oldLaw "265e.law" (dgcl "265" "(e)" "shall not be deemed to affect any obligations or liabilities of the other entity incurred prior to its conversion")
    "Which law governs what happened before a change into a Delaware corporation is not said in so many words.",
  notSaid [.intoDelawareEntity] .oldLaw "266h.law" (dgcl "266" "(h)" "be deemed to be the same entity as the corporation")
    "Which law governs what happened before a change into another Delaware entity is not said in so many words."
]

/-! ## §251(b), §252: what the merger agreement says, and mergers with other entities -/

structure MergerPapers where
  /-- A consolidation forms a new corporation; in a merger one of the parties survives. -/
  consolidation : Bool
  statesTerms : Bool
  statesHow : Bool
  /-- The surviving or new entity is a Delaware corporation. -/
  survivorDelawareCorp : Bool
  /-- For a merger: the changes to the survivor's charter, or that there are none. For a consolidation: the new charter is
  attached. -/
  coversCharter : Bool
  /-- Every share of this corporation is turned into something other than stock of the survivor. The agreement may then say
  nothing about the survivor's charter (§268(a)). Answer no for a holding company reorganization: §268(a) leaves out §251(g). -/
  allSharesExchanged : Bool
  /-- What becomes of the shares of each corporation, and what their holders get. -/
  statesShareTreatment : Bool
  /-- A term depends on facts outside the agreement, such as a future price or an earn-out. -/
  outsideFacts : Bool
  /-- How those facts work on the terms is set out clearly and expressly. -/
  outsideFactsClear : Option Bool
  signedByAuthorized : Bool
  /-- Notice of the meeting also went to holders without a vote, or they all waived it. True if there are none, or if there was no
  meeting. -/
  nonvotingNotified : Bool
deriving DecidableEq, Repr

/-- The sections on mergers with other kinds of entities repeat these requirements almost word for word. -/
def mergerPaperRules : List (Rule MergerPapers) := [
  .dec "251b1.terms" (dgcl "251" "(b)(1)" "The terms and conditions of the merger or consolidation;")
    "The agreement states the terms and conditions." (·.statesTerms = true),
  .dec "251b2.how" (dgcl "251" "(b)(2)" "The mode of carrying the same into effect;")
    "The agreement states how the merger is carried out." (·.statesHow = true),
  (Rule.dec "251b3.survivor-charter" (dgcl "251" "(b)(3)"
      "if no such amendments or changes are desired, a statement that the certificate of incorporation of the surviving corporation shall be its certificate of incorporation")
    "The agreement states the changes to the survivor's charter, or that there are none, unless every share is bought out (§268(a))."
    (·.coversCharter = true)).when
    (fun p => p.consolidation = false ∧ p.survivorDelawareCorp = true ∧ p.allSharesExchanged = false),
  (Rule.dec "251b4.new-charter" (dgcl "251" "(b)(4)"
      "In the case of a consolidation, that the certificate of incorporation of the resulting corporation shall be as is set forth in an attachment to the agreement")
    "In a consolidation, the charter of the new corporation is attached."
    (·.coversCharter = true)).when (fun p => p.consolidation = true ∧ p.survivorDelawareCorp = true),
  .dec "251b5.shares" (dgcl "251" "(b)(5)" "The manner, if any, of converting the shares of each of the constituent corporations")
    "The agreement states what becomes of the shares and what their holders get." (·.statesShareTreatment = true),
  (Rule.attested "251b.outside-facts" (dgcl "251" "(b)"
      "provided that the manner in which such facts shall operate upon the terms of the agreement is clearly and expressly set forth in the agreement of merger or consolidation")
    "If a term depends on outside facts, the agreement says clearly how." (·.outsideFactsClear)).when
    (·.outsideFacts = true),
  .dec "251b.signed" (dgcl "251" "(b)" "The agreement so adopted shall be executed by an authorized person")
    "Somebody authorized signed the agreement." (·.signedByAuthorized = true),
  .dec "251c.nonvoting" (dgcl "251" "(c)" "shall be given to each holder of stock, whether voting or nonvoting")
    "Holders of stock without a vote got the notice of the meeting too, or waived it." (·.nonvotingNotified = true)
]

/-- How the Delaware corporation itself approved. §251(f) applies to these mergers too (§§252(e), 254(e), 258(c), 263(e), 264(e)). -/
inductive CrossApproval where
  /-- By its board and its stockholders. -/
  | voted (merger : Merger)
  /-- By its board alone: it survives with its charter and its shares unchanged and issues little stock, or it had issued no stock. -/
  | withoutVote (merger : SmallMerger)
deriving DecidableEq, Repr

namespace CrossApproval
def voted? : CrossApproval → Option Merger
  | .voted m => some m
  | .withoutVote _ => none
def withoutVote? : CrossApproval → Option SmallMerger
  | .voted _ => none
  | .withoutVote m => some m
def board : CrossApproval → BoardAct
  | .voted m => m.board
  | .withoutVote m => m.board
def route? (a : CrossApproval) : Option Route := a.voted?.map (·.route)
def meeting? (a : CrossApproval) : Option Meeting := a.route?.bind Route.meeting?
end CrossApproval

/-- A Delaware stock corporation merges with something other than another Delaware corporation: a corporation from elsewhere
(§§252, 258), an association (§254), a partnership (§263) or an LLC (§264). Its own approval is the one in §251. For a tender offer
followed by a merger without a vote, which §252(e) allows with a corporation from elsewhere, see `tender-merger`. Not checked here: a merger with
a Delaware corporation without stock (§257); and a merger of more than two parties. -/
structure CrossMerger where
  approval : CrossApproval
  papers : MergerPapers
  /-- The law of the other party does not prohibit the merger. -/
  otherLawAllows : Option Bool
  /-- The other party approved as its own law and documents ask for. -/
  otherSideApproved : Option Bool
  /-- The agreement contains what the law of the other party asks for. -/
  otherLawTerms : Option Bool
  /-- The surviving or new entity is formed under the law of another place. -/
  survivorElsewhere : Bool
  /-- It agreed to be sued in Delaware, appointed the Secretary of State to receive the papers, and gave an address to which they are sent on. -/
  agreesToBeSued : Bool
  /-- Who goes on is somebody the law allows. In a merger: one of the companies that merge, not a third one. In a consolidation: a new LLC,
  partnership or association, or a new corporation from Delaware or, if only corporations merge, from the place of one of them. Enter null for a new
  corporation from any other place, if only corporations merge. Leave it out only if you know that it is so. -/
  survivorAllowed : Option Bool := some true
  /-- How many stockholders become general partners of a surviving partnership. -/
  newGeneralPartners : Nat
  /-- How many of them approved. -/
  approvingGeneralPartners : Nat
  /-- The other party is a charity: a nonstock corporation or an association with charitable status. Leaving this out means that no
  charity takes part. -/
  otherIsCharity : Bool := false
  /-- That charity does not lose its charitable status by the merger, and the status is not impaired. -/
  otherKeepsCharity : Option Bool := none
deriving DecidableEq, Repr

/-- The agreement says who survives: with an approval by the board alone it has to be this corporation. -/
def CrossMerger.withoutVote? (m : CrossMerger) : Option SmallMerger :=
  m.approval.withoutVote?.map ({ · with survives := some (m.papers.survivorDelawareCorp && !m.papers.consolidation) })

/-- Holders without a vote are owed notice only of a meeting, and only if they did not waive it. -/
def CrossMerger.paperFacts (m : CrossMerger) : MergerPapers :=
  { m.papers with nonvotingNotified := m.papers.nonvotingNotified || m.approval.meeting?.all (·.waivedByAll) }

/-- A charity merges into a stock corporation. The other way round, with the charity as the survivor, §§254(f) and 258(d) permit it.
They speak only of a merger, so for a consolidation into a stock corporation the question stays open. -/
def CrossMerger.charityMergesAway (m : CrossMerger) : Option Bool :=
  if m.otherIsCharity = false ∨ m.papers.survivorDelawareCorp = false then some false
  else if m.papers.consolidation = true then none else some true

/-- Quoted from §252; §§254(b), 258(a), 263(a) and 264(a) say the same of the other kinds of entities. -/
def crossMergerCore : List (Rule CrossMerger) := [
  .attested "252a.other-law-allows" (dgcl "252" "(a)"
      "unless the laws of the jurisdiction or jurisdictions under which such foreign corporation or corporations are organized prohibit such merger or consolidation")
    "The law of the other party allows the merger." (·.otherLawAllows),
  .attested "252b7.other-law-terms" (dgcl "252" "(b)(7)"
      "Such other provisions or facts as shall be required to be set forth in an agreement of merger or consolidation")
    "The agreement contains what the law of the other party asks for." (·.otherLawTerms),
  .attested "252c.other-side" (dgcl "252" "(c)" "in accordance with the laws under which it is organized")
    "The other party approved as its own law asks for." (·.otherSideApproved),
  (Rule.dec "252d.service" (dgcl "252" "(d)"
      "it shall agree that it may be served with process in this State in any proceeding for enforcement of any obligation of any constituent corporation of this State")
    "A survivor from outside Delaware agreed that it can be sued in Delaware, and gave an address for the papers."
    (·.agreesToBeSued = true)).when (·.survivorElsewhere = true),
  .dec "263c.general-partners" (dgcl "263" "(c)"
      "each stockholder of a merging corporation who will become a general partner of the surviving or resulting partnership must approve the agreement of merger or consolidation")
    "Every stockholder who becomes a general partner, and so liable for the debts, approved."
    (fun m => m.newGeneralPartners ≤ m.approvingGeneralPartners),
  -- Who goes on is a fact here, and `null` if the text is silent: under §252 a new corporation from a third place, of which it says only "may".
  .attested "252a.survivor" (dgcl "252" "(a)"
      "The constituent corporations may merge into a single surviving corporation, which may be any 1 of the constituent corporations")
    "One of the companies that merge goes on, not a third one. A new corporation comes from Delaware or, if only corporations merge, from the place of one of them."
    (·.survivorAllowed),
  (Rule.attested "258d.charity" (dgcl "258" "(d)"
      "if the charitable status of such nonstock corporation would thereby be lost or impaired")
    "If a charity merges into this corporation, its charitable status is not lost." (·.otherKeepsCharity)).whenKnown
    CrossMerger.charityMergesAway
]

def crossMergerRules : List (Rule CrossMerger) :=
  boardRules.map (·.on (·.approval.board)) ++
  meetingRules.map (·.onSome (·.approval.meeting?)) ++
  consentRules.map (·.onSome (·.approval.route?.bind Route.consent?)) ++
  mergerCore.map (·.onSome (·.approval.voted?)) ++ smallMergerCore.map (·.onSome CrossMerger.withoutVote?) ++
  mergerPaperRules.map (·.on CrossMerger.paperFacts) ++ crossMergerCore

/-! ## §251(c): must the stockholders vote -/

inductive VoteExemption where
  | none
  /-- §251(f), (g) or (h), §253 or §267. Each has a check of its own that says whether it applies. -/
  | claimed (applies : Option Bool)
deriving DecidableEq, Repr

/-- Does Delaware law make the stockholders of *this* corporation vote on a merger? A stock exchange may ask for a vote of its own. -/
structure MergerVoteNeeded where
  /-- This corporation is one of those that merge. A parent that only signs, pays or issues its shares is not. -/
  merges : Bool
  exemption : VoteExemption
  /-- Its own charter asks for a vote on this kind of deal. -/
  charterAsks : Option Bool
deriving DecidableEq, Repr

namespace MergerVoteNeeded
def LawAsks (m : MergerVoteNeeded) : Option Bool :=
  if m.merges = false then some false else match m.exemption with | .none => some true | .claimed a => a.map (!·)
/-- The law or the charter asks for a vote; unknown if one may and the other does not surely. -/
def Needed (m : MergerVoteNeeded) : Option Bool :=
  if m.LawAsks = some true ∨ m.charterAsks = some true then some true
  else if m.LawAsks = some false ∧ m.charterAsks = some false then some false else Option.none
end MergerVoteNeeded

def mergerVoteNeededRules : List (Rule MergerVoteNeeded) := [
  .attested "251c.who-votes" (dgcl "251" "(c)" "shall be submitted to the stockholders of each constituent corporation at an annual or special meeting")
    "This corporation itself merges and no exception applies, or its charter asks for a vote." (·.Needed)
]

/-! ## §251(d): changing or ending the agreement before the merger takes effect -/

inductive AgreementChange where
  | terminate
  /-- `changesPrice`: what holders get for their shares changes, up or down. `changesCharter`: a term of the survivor's charter
  changes. `adverse`: another change hurts the holders of some class. For `changesPrice` and `adverse`, only the holders of a party
  whose stockholders had already adopted the agreement count. -/
  | amend (changesPrice : Bool) (changesCharter : Bool) (adverse : Option Bool)
deriving DecidableEq, Repr

structure MergerRevision where
  board : BoardAct
  change : AgreementChange
  /-- The boards of all other parties approved the same change; or, for a party without a board, whoever decides for it. Not needed to
  end the agreement: any one board may do that. In a merger with a 90% subsidiary (§253) only the parent's board resolved, and the law does not
  say whether the subsidiary's must join in a change: leave it out if it did not. -/
  otherBoardsApproved : Option Bool := none
  /-- The agreement itself lets the boards do this. In a merger with a 90% subsidiary, the resolution of the parent's board takes the place of the
  agreement (§253(c)). -/
  agreementAllows : Bool
  decided : Day
  /-- The merger's effective day, if it has come or is fixed. -/
  effective : Option Day
  /-- The stockholders of any of the parties, not only of this corporation, had already adopted the agreement. -/
  alreadyVoted : Bool
  /-- Every share of each party whose stockholders vote on the agreement is turned into something other than stock of the survivor; or
  its stock becomes all the stock of the survivor, as with a merger subsidiary of the buyer. A change to the survivor's charter is
  then no amendment of the agreement (§268(a)). Leave out if this is so for some of these parties only. Answer no for a
  consolidation. -/
  allSharesExchanged : Option Bool
  /-- The agreement, or a certificate of merger in its place, had already been filed. -/
  alreadyFiled : Option Bool := none
  /-- A certificate that ends or amends what was filed was filed too, before the merger took effect. Leave out if there is still time
  to do so. -/
  changeFiled : Option Bool := none
deriving DecidableEq, Repr

namespace MergerRevision
def PriceKept (r : MergerRevision) : Prop :=
  match r.change with | .terminate => True | .amend p _ _ => p = false
def CharterKept (r : MergerRevision) : Prop :=
  match r.change with | .terminate => True | .amend _ c _ => c = false ∨ r.allSharesExchanged = some true
def harmless (r : MergerRevision) : Option Bool :=
  match r.change with | .terminate => some true | .amend _ _ a => a.map (!·)
/-- The survivor's charter may be all that changes, and that may be no amendment of the agreement (§268(a)(iii)). The board of the
corporation that is bought out, or somebody it directs, can then decide it (ii). The record does not say whether another, harmless
term changes too, so this is never certain. -/
def MayBeNoAmendment (r : MergerRevision) : Prop :=
  match r.change with
  | .amend false true a => a ≠ some true ∧ r.allSharesExchanged ≠ some false
  | _ => False
instance (r : MergerRevision) : Decidable r.PriceKept := by unfold PriceKept; split <;> infer_instance
instance (r : MergerRevision) : Decidable r.CharterKept := by unfold CharterKept; split <;> infer_instance
instance (r : MergerRevision) : Decidable r.MayBeNoAmendment := by unfold MayBeNoAmendment; split <;> infer_instance
end MergerRevision

def mergerRevisionCore : List (Rule MergerRevision) := [
  -- The sentence is about changes in spite of a vote. Whether the parties may agree on one before any vote it does not say.
  .split "251d.allowed" (dgcl "251" "(d)" "Any agreement of merger or consolidation may contain a provision that")
    "The agreement itself lets the board end or amend it." (·.agreementAllows = true)
    (fun r => r.agreementAllows = false ∧ r.alreadyVoted = true ∧ ¬ r.MayBeNoAmendment)
    (fun _ ⟨h, _⟩ h' => by simp [h] at h'),
  (Rule.split "251d.all-boards" (dgcl "251" "(d)" "the boards of directors of the constituent corporations may amend the agreement")
    "The boards of all parties approved the amendment. One board alone can end the agreement, not change it."
    (·.otherBoardsApproved = some true) (fun r => r.otherBoardsApproved = some false ∧ ¬ r.MayBeNoAmendment)
    (fun _ ⟨h, _⟩ h' => by simp [h] at h')).when (·.change ≠ .terminate),
  -- The limit is a time of day; dates cannot settle a decision taken on the effective day.
  .split "251d.in-time" (dgcl "251" "(d)"
      "at any time prior to the time that the agreement (or a certificate in lieu thereof) filed with the Secretary of State becomes effective")
    "The board decided before the merger took effect."
    (fun r => ∀ e ∈ r.effective, r.decided < e) (fun r => ∃ e ∈ r.effective, e < r.decided)
    (fun _ ⟨e, he, h⟩ h' => by have := h' e he; simp only [Day.lt_def] at h this; omega),
  (Rule.dec "251d1.price" (dgcl "251" "(d)(1)"
      "alter or change the amount or kind of shares, securities, cash, property and/or rights to be received in exchange for or on conversion of all or any of the shares")
    "After the stockholders voted, what they get for their shares did not change." (·.PriceKept)).when
    (·.alreadyVoted = true),
  (Rule.split "251d2.charter" (dgcl "251" "(d)(2)"
      "alter or change any term of the certificate of incorporation of the surviving corporation to be effected by the merger or consolidation")
    "After the stockholders voted, the survivor's charter did not change, unless every share is bought out (§268(a))."
    (·.CharterKept) (fun r => ¬ r.CharterKept ∧ r.allSharesExchanged = some false) (fun _ h => h.1)).when
    (·.alreadyVoted = true),
  (Rule.attested "251d3.adverse" (dgcl "251" "(d)(3)"
      "alter or change any of the terms and conditions of the agreement if such alteration or change would adversely affect the holders of any class or series thereof")
    "After the stockholders voted, no change hurt the holders of any class." (·.harmless)).when
    (·.alreadyVoted = true),
  (Rule.attested "251d.termination-filed" (dgcl "251" "(d)"
      "a certificate of termination or merger or consolidation shall be filed in accordance with § 103 of this title")
    "If the merger papers had been filed, a certificate of termination was filed too." (·.changeFiled)).whenKnown
    (fun r => if r.change = .terminate then r.alreadyFiled else some false),
  -- Never a breach: the sentence speaks of a filed agreement, not of a certificate of merger filed in its place.
  (Rule.confirmed "251d.amendment-filed" (dgcl "251" "(d)"
      "a certificate of amendment of merger or consolidation shall be filed in accordance with § 103 of this title")
    "If the merger papers had been filed, a certificate of amendment was filed too." (·.changeFiled)).whenKnown
    (fun r => if r.change = .terminate then some false else r.alreadyFiled)
]

def mergerRevisionRules : List (Rule MergerRevision) :=
  boardRules.map (·.on MergerRevision.board) ++ mergerRevisionCore

/-! ## §251(g): putting a holding company on top without a vote -/

structure HoldingReorganization where
  board : BoardAct
  /-- Day the board approved the agreement. -/
  resolved : Day
  /-- Day the agreement, or a certificate of merger in its place, was filed. -/
  filed : Day
  /-- The board resolution approves the agreement and declares it advisable. Only the vote is dispensed with. -/
  declaresAdvisable : Bool
  /-- The agreement was in final or substantially final form when the board approved it (§147). The statute does not define
  "substantially final": a judgment. -/
  agreementFinal : Option Bool
  /-- After approving the agreement, and before the filing took effect, the board adopted a resolution ratifying it (§147). Blank
  means not known. -/
  ratifiedBeforeEffective : Option Bool := none
  charterRequiresVote : Bool
  /-- The only parties are the corporation and one subsidiary that it wholly owns, directly or indirectly. -/
  onlyOwnSubsidiary : Bool
  /-- Every share becomes the same share, with the same rights, of the holding company. -/
  sharesIdentical : Bool
  /-- Both corporations are Delaware corporations, and the subsidiary is a Delaware corporation or LLC. -/
  allDelaware : Bool
  /-- From its formation the holding company was wholly owned by the corporation. -/
  holdingWasOwn : Bool
  /-- Its charter and bylaws are those of the corporation, but for the name, the agent and the like (§251(g)(4)). -/
  documentsIdentical : Bool
  /-- Afterwards the corporation, or the entity it merged into, is wholly owned by the holding company, directly or indirectly. -/
  becomesSubsidiary : Bool
  directorsSame : Bool
  /-- The survivor's documents, referring to §251(g), also ask for the approval of the holding company's stockholders on whatever the
  corporation's stockholders had to approve before, by the same vote. Electing and removing directors or managers may be left out. -/
  keepsVotes : Bool
  survivorIsCorporation : Bool
  /-- If it is not: a board with the duties of corporate directors manages it. -/
  boardWithDuties : Bool
  /-- If it is not: its documents, referring to §251(g), also ask for the approval of the holding company's stockholders, by the same vote, before a change
  of its documents that a corporation would have to make in its charter, such as new classes of units. Only for an LLC; `keepsVotes` does not
  cover this. -/
  llcChangesNeedVote : Option Bool := none
  /-- The board determined that the stockholders recognize no gain or loss for federal income tax. -/
  boardFoundTaxFree : Bool
deriving DecidableEq, Repr

def holdingCore : List (Rule HoldingReorganization) := [
  -- A ratification under §147 satisfies what the chapter asks about the sequence in which the board acts.
  .split "251g.advisable" (dgcl "251" "(b)"
      "shall adopt a resolution approving an agreement of merger or consolidation and declaring its advisability")
    "The board approved the agreement and declared it advisable, then the filing was made. A ratification may cure a late approval (§147)."
    (fun m => m.declaresAdvisable = true ∧ m.resolved ≤ m.filed)
    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)
    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq),
  .split "251g.final-form" (dgcl "147" ""
      "may be approved by the board of directors in final form or in substantially final form")
    "The agreement was final or substantially final when approved, or was ratified in time."
    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)
    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h),
  .dec "251g.charter" (dgcl "251" "(g)" "unless expressly required by its certificate of incorporation")
    "The charter does not expressly ask for a vote." (·.charterRequiresVote = false),
  .dec "251g1.parties" (dgcl "251" "(g)(1)" "are the only constituent entities to the merger")
    "The corporation merges with one wholly owned subsidiary and nobody else." (·.onlyOwnSubsidiary = true),
  .dec "251g2.same-shares" (dgcl "251" "(g)(2)"
      "having the same designations, rights, powers and preferences, and the qualifications, limitations and restrictions thereof, as the share of stock of the constituent corporation being converted in the merger")
    "Every share becomes the same share of the holding company." (·.sharesIdentical = true),
  .dec "251g3.delaware" (dgcl "251" "(g)(3)" "The holding company and the constituent corporation are corporations of this State")
    "Everybody involved is from Delaware." (·.allDelaware = true),
  .dec "251g4.same-documents" (dgcl "251" "(g)(4)"
      "contain provisions identical to the certificate of incorporation and bylaws of the constituent corporation immediately prior to the effective time of the merger")
    "The holding company has the same charter and bylaws, but for the name, the agent and the like."
    (·.documentsIdentical = true),
  .dec "251g5.subsidiary" (dgcl "251" "(g)(5)" "becomes or remains a direct or indirect wholly-owned subsidiary of the holding company")
    "The corporation, or its successor, ends up wholly owned by the holding company." (·.becomesSubsidiary = true),
  .dec "251g6.directors" (dgcl "251" "(g)(6)"
      "The directors of the constituent corporation become or remain the directors of the holding company")
    "The holding company has the same directors." (·.directorsSame = true),
  .dec "251g7a.votes" (dgcl "251" "(g)(7)(A)" "the approval of the stockholders of the holding company (or any successor by merger), by the same vote")
    "The survivor's documents keep the stockholders' votes, now cast at the holding company." (·.keepsVotes = true),
  (Rule.dec "251g7b.duties" (dgcl "251" "(g)(7)(B)" "consisting of individuals who are subject to the same fiduciary duties applicable to")
    "If the survivor is an LLC, people with the duties of corporate directors manage it." (·.boardWithDuties = true)).when
    (·.survivorIsCorporation = false),
  (Rule.attested "251g7a.llc-changes" (dgcl "251" "(g)(7)(A)"
      "which amendment would, if adopted by a corporation subject to this chapter, be required to be included in the certificate of incorporation of such corporation, shall, by specific reference to this subsection, require, in addition, the approval of the stockholders of the holding company")
    "If the survivor is an LLC, changes of its documents that would belong in a charter need the holding company's stockholders."
    (·.llcChangesNeedVote)).when (·.survivorIsCorporation = false),
  .dec "251g8.tax" (dgcl "251" "(g)(8)" "do not recognize gain or loss for United States federal income tax purposes as determined by the board of directors")
    "The board determined that the stockholders owe no income tax on the exchange." (·.boardFoundTaxFree = true),
  .dec "251g.holding" (dgcl "251" "(g)" "was at all times a direct or indirect wholly-owned subsidiary of the constituent corporation")
    "From its formation until the merger, the holding company was wholly owned by the corporation." (·.holdingWasOwn = true)
]

def holdingRules : List (Rule HoldingReorganization) := boardRules.map (·.on HoldingReorganization.board) ++ holdingCore

/-! ## §251(h): a tender offer, then a merger without a vote -/

/-- What the buyer holds of one group of stock when the offer closes, in votes. -/
structure TenderCount where
  outstanding : Nat
  /-- Tendered, accepted for good and received in time. -/
  accepted : Nat
  /-- Owned otherwise by the buyer, by whoever owns all of its stock, directly or indirectly, or by a wholly owned subsidiary of
  either. A parent that owns less than all of the buyer does not count. -/
  alreadyOwned : Nat
  /-- Not tendered, but to be exchanged under a written agreement for stock or other equity of the buyer or of one of the owners and
  subsidiaries named under `alreadyOwned`, and handed over before the merger. -/
  rollover : Nat
deriving DecidableEq, Repr

namespace TenderCount
def held (c : TenderCount) : Nat := c.accepted + c.alreadyOwned + c.rollover
abbrev Reaches (c : TenderCount) (t : Threshold .outstanding) : Prop :=
  c.outstanding = 0 ∨ (c.held ≤ c.outstanding ∧ t.Met c.held ⟨c.outstanding⟩)
end TenderCount

/-- The buyer that made the offer, and that merges, is a corporation from outside Delaware (§252(e)). -/
structure ForeignBuyer where
  /-- Its own law does not prohibit the merger, it approved as that law asks, and the agreement contains what that law asks for. -/
  lawFollowed : Option Bool
  /-- The buyer goes on, and the Delaware corporation disappears into it. -/
  survives : Bool
  /-- If so: it agreed to be sued in Delaware, appointed the Secretary of State to receive the papers, and gave an address to which they are sent
  on. -/
  agreesToBeSued : Option Bool := none
deriving DecidableEq, Repr

/-- Seen from the corporation being bought. -/
structure TenderMerger where
  board : BoardAct
  declaresAdvisable : Bool
  /-- The agreement was in final or substantially final form when the board approved it (§147). The statute does not define
  "substantially final": a judgment. If every share is bought out, the agreement need not cover the survivor's charter (§268(a)). -/
  agreementFinal : Option Bool
  /-- After approving the agreement, and before the filing took effect, the board adopted a resolution ratifying it (§147). Blank
  means not known. -/
  ratifiedBeforeEffective : Option Bool := none
  /-- Day the board approved the agreement. -/
  resolved : Day
  /-- Right before signing, a class was listed on a national exchange. -/
  listed : Bool
  /-- Right before signing, the most record holders that any class had. -/
  recordHolders : Nat
  charterRequiresVote : Bool
  /-- The agreement says that the merger may or must go this way. -/
  agreementNamesRoute : Bool
  /-- The agreement says that the merger follows the offer as soon as practicable. -/
  agreementSaysPrompt : Bool
  buyerIsCorporation : Bool
  /-- The offer was for all the stock that could vote on the merger. It may leave out what was held, when it began, by the corporation,
  the buyer, whoever owns all of the buyer, or a wholly owned subsidiary of one of them; and stock to be rolled over. Separate offers
  for separate classes count together. -/
  offerForAll : Bool
  stock : TenderCount
  /-- A greater vote on mergers in the charter. -/
  charterVote : Option (Threshold .outstanding)
  /-- Each class whose vote the charter would ask for, and the fraction. -/
  classes : List (TenderCount × Threshold .outstanding)
  /-- The buyer itself, not another company, merges with the corporation. -/
  buyerMerges : Bool
  /-- Leave it out only if that buyer is a Delaware corporation. -/
  foreignBuyer : Option ForeignBuyer := none
  /-- Holders who did not tender get the same amount and kind as those who did. Stock that the offer may leave out does not count. -/
  samePrice : Bool
  offerClosed : Day
  filed : Day
deriving DecidableEq, Repr

def tenderMergerCore : List (Rule TenderMerger) := [
  -- That the approval comes before the offer closes is inferred from (h)(2): the offer is made "on the terms provided in such agreement of merger".
  -- A ratification under §147 satisfies what the chapter asks about the sequence in which the board acts.
  .split "251h.advisable" (dgcl "251" "(b)"
      "shall adopt a resolution approving an agreement of merger or consolidation and declaring its advisability")
    "The board approved the agreement and declared it advisable before the offer closed. A ratification may cure a late approval (§147)."
    (fun m => m.declaresAdvisable = true ∧ m.resolved ≤ m.offerClosed)
    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.offerClosed) ∧ m.ratifiedBeforeEffective = some false)
    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq),
  .split "251h.final-form" (dgcl "147" ""
      "may be approved by the board of directors in final form or in substantially final form")
    "The agreement was final or substantially final when approved, or was ratified in time."
    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)
    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h),
  .dec "251h.public" (dgcl "251" "(h)"
      "that has a class or series of stock that is listed on a national securities exchange or held of record by more than 2,000 holders immediately prior to the execution of the agreement of merger")
    "The corporation was listed, or had a class with more than 2,000 record holders. Private companies cannot use this way."
    (fun m => m.listed = true ∨ 2000 < m.recordHolders),
  .dec "251h.charter" (dgcl "251" "(h)" "unless expressly required by its certificate of incorporation")
    "The charter does not expressly ask for a vote." (·.charterRequiresVote = false),
  .dec "251h1.agreement" (dgcl "251" "(h)(1)" "Permits or requires such merger to be effected under this subsection")
    "The agreement names this way of merging, and promises the merger as soon as practicable after the offer."
    (fun m => m.agreementNamesRoute = true ∧ m.agreementSaysPrompt = true),
  .dec "251h2.offer" (dgcl "251" "(h)(2)" "A corporation consummates an offer for all of the outstanding stock of such constituent corporation")
    "A corporation made the offer, for all the stock that could vote."
    (fun m => m.buyerIsCorporation = true ∧ m.offerForAll = true),
  .dec "251h3.enough" (dgcl "251" "(h)(3)"
      "equals at least such percentage of the shares of stock of such constituent corporation, and of each class or series thereof, that, absent this subsection, would be required to adopt the agreement of merger")
    "After the offer the buyer held enough to have carried a vote, overall and in every class that would vote."
    (fun m => 0 < m.stock.outstanding ∧ m.stock.Reaches .majority ∧ (∀ t ∈ m.charterVote, m.stock.Reaches t) ∧
      ∀ c ∈ m.classes, c.1.Reaches c.2),
  .dec "251h4.buyer-merges" (dgcl "251" "(h)(4)" "merges with or into such constituent corporation pursuant to such agreement")
    "The corporation that made the offer is the one that merges." (·.buyerMerges = true),
  .dec "251h5.same-price" (dgcl "251" "(h)(5)"
      "the same amount and kind of cash, property, rights or securities to be paid for shares of such class or series of stock of such constituent corporation irrevocably accepted for purchase or exchange in such offer")
    "Holders who did not tender get the same as those who did." (·.samePrice = true),
  .dec "251h.order" (dgcl "251" "(h)(1)" "such merger shall be effected as soon as practicable following the consummation of the offer")
    "The offer closed before the merger was filed." (fun m => m.offerClosed ≤ m.filed),
  (Rule.attested "252e.buyer-law" (dgcl "252" "(c)" "in accordance with the laws under which it is organized")
    "A buyer from outside Delaware may merge under its own law, and did what that law asks for." (·.lawFollowed)).onSome (·.foreignBuyer),
  ((Rule.attested "252e.buyer-service" (dgcl "252" "(d)"
      "it shall agree that it may be served with process in this State in any proceeding for enforcement of any obligation of any constituent corporation of this State")
    "If that buyer survives, it agreed that it can be sued in Delaware, and gave an address for the papers." (·.agreesToBeSued)).when
    (·.survives = true)).onSome (·.foreignBuyer)
]

def tenderMergerRules : List (Rule TenderMerger) := boardRules.map (·.on TenderMerger.board) ++ tenderMergerCore

/-! ## §§253, 267: a parent that holds 90% needs no vote of the subsidiary -/

structure SubsidiaryClass where
  outstanding : Nat
  /-- Shares that the parent itself owns. -/
  owned : Nat
  /-- Shares of this class could vote on the merger, but for this shortcut. -/
  votes : Bool
deriving DecidableEq, Repr

inductive ShortFormParent where
  /-- `vote`: of the parent's own stockholders. `none` if the parent survives, unless its charter asks for a vote. -/
  | delaware (board : BoardAct) (resolved : Day) (vote : Option DealVote)
  /-- A corporation from elsewhere. `approved`: its board resolved to merge and, if the subsidiary survives, the merger was
  approved as its own law asks for. -/
  | foreignCorporation (approved : Option Bool)
  /-- An LLC, a partnership or another entity (§267); whether it approved as its law and documents ask for; and whether a
  stockholder becomes a general partner of the survivor. A limited liability partnership, or limited liability limited partnership, does not
  count. -/
  | otherEntity (approved : Option Bool) (makesGeneralPartner : Bool)
deriving DecidableEq, Repr

namespace ShortFormParent
def board? : ShortFormParent → Option BoardAct
  | .delaware b _ _ => some b
  | _ => none
def resolved? : ShortFormParent → Option Day
  | .delaware _ d _ => some d
  | _ => none
def vote? : ShortFormParent → Option DealVote
  | .delaware _ _ v => v
  | _ => none
def isDelaware : ShortFormParent → Bool
  | .delaware .. => true
  | _ => false
def isCorporation : ShortFormParent → Bool
  | .otherEntity .. => false
  | _ => true
def approvedElsewhere : ShortFormParent → Option Bool
  | .delaware .. => some true
  | .foreignCorporation a | .otherEntity a _ => a
def makesGeneralPartner : ShortFormParent → Bool
  | .otherEntity _ g => g
  | _ => false
end ShortFormParent

/-- For a party that disappears, taxes and reports come first: see `taxes-before-deal-duties`. -/
structure ShortFormMerger where
  parent : ShortFormParent
  classes : List SubsidiaryClass
  /-- Somebody confirmed that `classes` leaves out no class of the subsidiary. -/
  classesComplete : Option Bool
  /-- The subsidiary is a Delaware corporation. Asked only if the parent is not one. -/
  subsidiaryIsDelaware : Option Bool := none
  /-- A greater vote of its stockholders that the charter of a Delaware parent requires for this merger. Leave it out only if there
  is none. -/
  charterVote : Option (Threshold .outstanding) := none
  /-- Votes of particular classes or series that the charter of a Delaware parent requires for this merger. Leave it out only if
  there are none. -/
  charterClassVotes : List RequiredVote := []
  /-- The subsidiary's charter has the clause of §251(g)(7), left by an earlier holding company reorganization. -/
  holdingClause : Bool
  /-- The resolution (for §267, the certificate) says what holders other than the parent get. -/
  statesMinorityTerms : Bool
  parentSurvives : Bool
  /-- If the subsidiary survives: the resolution gives the parent's own holders its stock pro rata. -/
  proRata : Bool
  /-- No law of another place that governs a party prohibits the merger. `some true` if everybody is from Delaware. -/
  otherLawAllows : Option Bool
  /-- The surviving entity is formed under the law of another place. -/
  survivorElsewhere : Bool
  /-- It agreed to be sued in Delaware, appointed the Secretary of State to receive the papers, and gave an address to which they are sent on. -/
  agreesToBeSued : Bool
  /-- A term depends on facts outside the resolution (for §267, outside the certificate), such as a future price: how those facts work on the terms is
  set out there clearly and expressly. Leave it out only if no term does. -/
  outsideFactsClear : Option Bool := some true
  /-- The survivor, a Delaware corporation, gets a new name by the merger: the resolution of the parent's board says so, and so does the certificate.
  Leave it out only if the name stays. For a parent that is not a corporation (§267): the
  certificate says so (§§267(b), 251(e)). -/
  newNameInBoth : Option Bool := some true
  /-- The parent survives, and the merger is to change its charter in more than the name, for example the number of authorized shares. -/
  changesParentCharter : Option Bool := some false
  /-- The parent is a corporation without stock. Read "governing body" for its board. -/
  parentWithoutStock : Bool := false
  /-- A charity without stock takes part, and it does not lose its charitable status, nor is the status impaired. Leave it out only if there is no
  charity. -/
  keepsCharity : Option Bool := some true
  filed : Day
deriving DecidableEq, Repr

def shortFormCore : List (Rule ShortFormMerger) := [
  .dec "253a.ninety" (dgcl "253" "(a)"
      "at least 90% of the outstanding shares of each class of the stock of a corporation or corporations")
    "The parent owns at least 90% of every class that could vote on the merger, not just 90% overall."
    (fun m => (∃ c ∈ m.classes, c.votes = true ∧ 0 < c.outstanding) ∧
      ∀ c ∈ m.classes, c.votes = true → c.owned ≤ c.outstanding ∧ 90 * c.outstanding ≤ 100 * c.owned),
  .confirmed "253a.classes-complete" (dgcl "253" "(a)"
      "of which class there are outstanding shares that, absent this subsection, would be entitled to vote on such merger")
    "Someone confirmed that every class of the subsidiary is listed." (·.classesComplete),
  (Rule.attested "253a.delaware-subsidiary" (dgcl "253" "(a)" "1 or more of such corporations is a corporation of this State")
    "If the parent is not a Delaware corporation, the subsidiary is one." (·.subsidiaryIsDelaware)).when
    (·.parent.isDelaware = false),
  .dec "253a.holding-clause" (dgcl "253" "(a)"
      "other than a corporation which has in its certificate of incorporation the provision required by § 251(g)(7)(A) and (B) of this title")
    "The subsidiary's charter does not carry the clause that a holding company reorganization leaves behind."
    (·.holdingClause = false),
  -- The certificate must show both. That the board acted before its stockholders the section does not say: left open.
  .split "253a.order" (dgcl "253" "(a)"
      "a certificate of such ownership and merger setting forth a copy of the resolution of its board of directors to so merge and the date of the adoption")
    "The parent's board resolved, and its stockholders voted if they had to, before the filing."
    (fun m => ∀ d ∈ m.parent.resolved?, d ≤ m.filed ∧ ∀ v ∈ m.parent.vote?, v.InOrder d m.filed)
    (fun m => ∃ d ∈ m.parent.resolved?, m.filed < d ∨ ∃ v ∈ m.parent.vote?, m.filed < v.route.day)
    (by
      rintro m ⟨d, hd, h | ⟨v, hv, h⟩⟩ h'
      · have := (h' d hd).1; simp only [Day.lt_def, Day.le_def] at h this; omega
      · exact DealVote.out_not_in (.inr h) ((h' d hd).2 v hv)),
  (Rule.dec "253a.minority-terms" (dgcl "253" "(a)"
      "the resolution of the board of directors of the parent corporation shall state the terms and conditions of the merger, including the securities, cash, property, or rights to be issued, paid, delivered or granted")
    "If others hold shares of the subsidiary, the resolution says what they get."
    (·.statesMinorityTerms = true)).when (fun m => ∃ c ∈ m.classes, c.owned < c.outstanding),
  (Rule.dec "253a.parent-vote" (dgcl "253" "(a)"
      "shall state that the proposed merger has been approved by a majority of the outstanding stock of the parent corporation entitled to vote thereon")
    "If the subsidiary is the one that survives, the parent's own stockholders approved by a majority of all votes."
    (fun m => ∃ v ∈ m.parent.vote?, v.Carried)).when
    (fun m => m.parentSurvives = false ∧ m.parent.isDelaware = true),
  (Rule.dec "102b4.short-form-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Greater votes that the parent's charter asks for, overall or by class, and that were entered, were reached."
    (fun m => (∀ t ∈ m.charterVote, ∃ v ∈ m.parent.vote?, v.electorate.WF ∧ t.Met v.electorate.yes v.electorate.out) ∧
      ∀ r ∈ m.charterClassVotes, r.Reached)).when (·.parent.isDelaware = true),
  (Rule.dec "253a.parent-notice" (dgcl "253" "(a)"
      "at a meeting duly called and held after 20 days’ notice of the purpose of the meeting given to each such stockholder")
    "The parent's stockholders had 20 days' notice of that meeting and of its purpose, or waived it."
    (fun m => ∀ v ∈ m.parent.vote?, v.TwentyDays ∧ v.PurposeTold)).when (·.parentSurvives = false),
  (Rule.dec "253a.pro-rata" (dgcl "253" "(a)"
      "the resolution shall include provision for the pro rata issuance of stock of the surviving corporation to the holders of the stock of the parent corporation")
    "If the subsidiary survives, the parent's stockholders get its stock in proportion."
    (·.proRata = true)).when (fun m => m.parentSurvives = false ∧ m.parent.isCorporation = true),
  .attested "253a.other-law-allows" (dgcl "253" "(a)"
      "unless the laws of the jurisdiction or jurisdictions under which the foreign corporation or corporations are organized prohibit such merger")
    "No law of another place that governs a party prohibits the merger." (·.otherLawAllows),
  (Rule.attested "253a.foreign-parent" (dgcl "253" "(a)"
      "in accordance with the laws under which it is organized if the parent corporation is a foreign corporation")
    "If the subsidiary survives a parent corporation from elsewhere, that parent approved as its own law asks for."
    (·.parent.approvedElsewhere)).when (fun m => m.parentSurvives = false ∧ m.parent.isCorporation = true),
  (Rule.attested "253a.foreign-resolution" (dgcl "253" "(a)"
      "setting forth a copy of the resolution of its board of directors to so merge and the date of the adoption")
    "If a parent corporation from elsewhere survives, its board resolved to merge."
    (·.parent.approvedElsewhere)).when (fun m => m.parentSurvives = true ∧ m.parent.isCorporation = true),
  (Rule.attested "267a.authorized" (dgcl "267" "(a)"
      "authorizing such merger in accordance with such entity’s governing documents and the laws of the jurisdiction under which such entity is formed or organized")
    "A parent that is not a corporation approved as its documents and its law ask for."
    (·.parent.approvedElsewhere)).when (·.parent.isCorporation = false),
  .dec "267a.general-partner" (dgcl "267" "(a)"
      "such terms and conditions of the merger may not result in a holder of stock in a corporation becoming a general partner in a surviving entity that is a partnership")
    "No stockholder is made a general partner of the survivor, unless it is a limited liability partnership (or LLLP)."
    (·.parent.makesGeneralPartner = false),
  (Rule.dec "253a2.service" (dgcl "253" "(a)(2)"
      "The terms and conditions of the merger shall obligate the surviving corporation to provide the agreement, and take the actions, required by § 252(d) of this title")
    "A survivor from outside Delaware agreed that it can be sued in Delaware, and gave an address for the papers."
    (·.agreesToBeSued = true)).when (·.survivorElsewhere = true),
  .attested "253a.outside-facts" (dgcl "253" "(a)"
      "provided that the manner in which such facts shall operate upon the terms of the resolution is clearly and expressly set forth in the resolution")
    "If a term depends on outside facts, the resolution says clearly how." (·.outsideFactsClear),
  .attested "253b.name" (dgcl "253" "(b)"
      "it may change its corporate name by the inclusion of a provision to that effect in the resolution of merger adopted by the directors of the parent corporation and set forth in the certificate of ownership and merger")
    "If the survivor gets a new name, both the resolution of the parent's board and the certificate say so." (·.newNameInBoth),
  (Rule.attested "253c.other-changes" (dgcl "253" "(c)"
      "Any merger which effects any changes other than those authorized by this section or made applicable by this subsection shall be accomplished under § 251, § 252, § 257, or § 258 of this title.")
    "If the parent survives, its charter does not change, apart from the name. More than that takes an ordinary merger or an amendment."
    (·.changesParentCharter.map (!·))).when (fun m => m.parentSurvives = true ∧ m.parent.isCorporation = true),
  (Rule.dec "253e.nonstock-parent" (dgcl "253" "(e)"
      "This section shall apply to nonstock corporations if the parent corporation is such a corporation and is the surviving corporation of the merger")
    "A parent without stock can merge this way only if it is the one that survives." (·.parentSurvives = true)).when
    (·.parentWithoutStock = true),
  .attested "253f.charity" (dgcl "253" "(f)" "if the charitable status of such charitable nonstock corporation would thereby be lost or impaired")
    "No charity loses its charitable status by the merger." (fun m => m.keepsCharity)
]

def shortFormRules : List (Rule ShortFormMerger) :=
  boardRules.map (·.onSome (·.parent.board?)) ++ dealVoteForm.map (·.onSome (·.parent.vote?)) ++ shortFormCore

/-! ## §§255-258, 263, 264: mergers of corporations without stock -/

/-- The other company in the merger. -/
structure MergerPartner where
  /-- It is a Delaware corporation, with or without stock. False for a corporation from elsewhere, a partnership, an LLC or an association. -/
  delawareCorporation : Bool
  /-- It approved the merger as its own law and its own documents ask for. -/
  approved : Option Bool
  /-- The law of its home does not prohibit the merger. Not used for a Delaware corporation. -/
  lawAllows : Option Bool
  /-- The agreement contains what the law of its home asks for. Not used for a Delaware corporation. -/
  lawTerms : Option Bool
deriving DecidableEq, Repr

/-- For the Delaware corporation without stock. Not checked: a merger under §267, and a member who becomes a general partner. -/
structure NonstockMerger where
  /-- The governing body adopted a resolution approving the agreement. -/
  bodyApproved : Bool
  resolved : Day
  /-- After approving the agreement, and before the filing took effect, the governing body adopted a resolution ratifying it (§147). Blank
  means not known. -/
  ratifiedBeforeEffective : Option Bool := none
  /-- The agreement was final or substantially final when the governing body approved it (§147). -/
  agreementFinal : Option Bool
  /-- All members of the governing body. -/
  bodySize : Nat
  /-- Members of the governing body who voted yes. -/
  bodyYes : Nat
  /-- Somebody other than the members of the governing body may elect it, or vote on a merger. -/
  membersVote : Bool
  /-- Votes are members, one each unless the documents say otherwise. `nonvotingNotified` is not used. Null if the members have no vote, or nobody knows
  how they voted. -/
  vote : Option DealVote
  /-- The notice of the members' meeting contained the agreement or a brief summary of it. -/
  noticeHasAgreementOrSummary : Option Bool := none
  /-- A greater vote of the members that the charter requires for a merger. Leave it out only if there is none. -/
  charterVote : Option (Threshold .outstanding) := none
  /-- Votes of particular classes of members that the charter requires for a merger. Leave it out only if there are none. -/
  charterClassVotes : List RequiredVote := []
  /-- No charity that merges into another corporation, a partnership or an LLC loses its charitable status by that. `some true` if no party is a
  charity, or if the only one is the survivor. -/
  keepsCharity : Option Bool
  other : MergerPartner
  /-- The agreement states the terms of the merger; how it is carried out; the changes to the charter of a Delaware survivor, or that there are none
  (for a new corporation, its charter is attached); and what becomes of the memberships and shares. Somebody authorized signed it. -/
  agreementComplete : Option Bool
  /-- A term depends on facts outside the agreement, such as a permit. -/
  outsideFacts : Bool
  /-- The agreement says clearly and expressly how those facts work on its terms. Not used if there are none. -/
  outsideFactsClear : Option Bool
  /-- The surviving or new entity is formed under the law of another place. -/
  survivorElsewhere : Bool
  /-- It agreed to be sued in Delaware, appointed the Secretary of State to receive the papers and gave an address for them. Not used for a survivor
  from Delaware. -/
  agreesToBeSued : Option Bool
  filed : Day
deriving DecidableEq, Repr

/-- §228 applies to members too, §213 on record dates does not (§114(b)). -/
def memberConsentRules : List (Rule Consent) := [
  consentRules[1].citing "228b.permitted" (dgcl "228" "(b)"
    "Unless otherwise provided in the certificate of incorporation, any action required by this chapter to be taken at a meeting of the members of a nonstock corporation"),
  consentRules[2]
]

def nonstockMergerCore : List (Rule NonstockMerger) := [
  .split "255b.resolution" (dgcl "255" "(b)"
      "the governing body of each corporation which desires to merge or consolidate shall adopt a resolution approving an agreement of merger or consolidation")
    "The governing body approved the agreement before the filing. A ratification may cure a late approval (§147)."
    (fun m => m.bodyApproved = true ∧ m.resolved ≤ m.filed)
    (fun m => m.bodyApproved = false ∨ (¬ m.resolved ≤ m.filed ∧ m.ratifiedBeforeEffective = some false))
    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq),
  .split "255b.final-form" (dgcl "147" ""
      "may be approved by the board of directors in final form or in substantially final form")
    "The agreement was final or substantially final when approved, or was ratified in time."
    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)
    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h),
  -- `vote` is left out if nobody knows how the members voted.
  (Rule.split "255c.majority" (dgcl "255" "(c)"
      "a majority of the members of each such corporation entitled to vote for the election of the members of the governing body of the corporation")
    "A majority of all members entitled to vote approved, not just of those present."
    (fun m => ∃ v ∈ m.vote, v.Carried) (fun m => ∃ v ∈ m.vote, ¬ v.Carried)
    (fun _ ⟨v, hv, h⟩ ⟨w, hw, h'⟩ => by rw [Option.mem_def] at hv hw; rw [hv] at hw; cases hw; exact h h')).when (·.membersVote = true),
  .dec "102b4.nonstock-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Greater votes of members (§114(a)(4)) that the charter asks for, overall or by class, and that were entered, were reached."
    (fun m => (∀ t ∈ m.charterVote, ∀ v ∈ m.vote, v.electorate.WF ∧ t.Met v.electorate.yes v.electorate.out) ∧
      ∀ r ∈ m.charterClassVotes, r.Reached),
  (Rule.dec "255c.notice" (dgcl "255" "(c)" "at least 20 days prior to the date of the meeting")
    "Voting members had 20 days' notice of the meeting and of its purpose, or waived it."
    (fun m => ∀ v ∈ m.vote, v.TwentyDays ∧ v.PurposeTold)).when (·.membersVote = true),
  (Rule.attested "255c.notice-content" (dgcl "255" "(c)"
      "The notice shall contain a copy of the agreement or a brief summary thereof.")
    "The notice contained the agreement or a brief summary, unless notice was waived."
    (·.noticeHasAgreementOrSummary)).when
    (fun m => m.membersVote = true ∧ ∃ v ∈ m.vote, ∃ x ∈ v.route.meeting?, x.waivedByAll = false),
  (Rule.split "255c.order" (dgcl "255" "(c)"
      "the agreement shall be submitted to the members of each constituent corporation, at an annual or special meeting thereof for the purpose of acting on the agreement")
    "The governing body acted first, then the members, then the filing. A ratification may cure a late approval (§147)."
    (fun m => ∀ v ∈ m.vote, v.InOrder m.resolved m.filed)
    (fun m => ∃ v ∈ m.vote, m.filed < v.route.day ∨ (v.route.day < m.resolved ∧ m.ratifiedBeforeEffective = some false))
    (fun _ ⟨v, hv, h⟩ h' => DealVote.out_not_in (h.elim .inr fun h => .inl h.1) (h' v hv))).when (·.membersVote = true),
  (Rule.dec "255d.whole-body" (dgcl "255" "(d)"
      "has been adopted by a majority of all the members of the governing body thereof")
    "If only the governing body itself has votes, a majority of all its members approved."
    (fun m => m.bodyYes ≤ m.bodySize ∧ m.bodySize < 2 * m.bodyYes)).when (·.membersVote = false),
  -- §§256(g), 257(f), 258(d), 263(f) and 264(f) say the same of the other kinds of entities.
  .attested "255g.charity" (dgcl "255" "(g)"
      "if such charitable nonstock corporation would thereby have its charitable status lost or impaired")
    "No charity loses its charitable status." (·.keepsCharity),
  .attested "255b.contents" (dgcl "255" "(b)" "The agreement shall state:")
    "The agreement states all that the law asks for, and is signed." (·.agreementComplete),
  (Rule.attested "255b.outside-facts" (dgcl "255" "(b)"
      "provided that the manner in which such facts shall operate upon the terms of the agreement is clearly and expressly set forth in the agreement of merger or consolidation")
    "If a term depends on outside facts, the agreement says clearly how." (·.outsideFactsClear)).when (·.outsideFacts = true),
  .attested "255c.other-side" (dgcl "255" "(c)"
      "If the agreement shall be adopted and certified by each constituent corporation in accordance with this section, it shall be filed")
    "The other party approved too, as its own law asks for." (·.other.approved),
  -- §§254(b), 258(a), 263(a) and 264(a) say the same of the other kinds of entities, §§258(b), 263(b) and 264(b) of the terms.
  (Rule.attested "256a.other-law-allows" (dgcl "256" "(a)"
      "unless the laws of the jurisdiction or jurisdictions under which such foreign nonstock corporation or corporations are organized prohibit such merger or consolidation")
    "The law of the other party allows the merger." (·.other.lawAllows)).when (·.other.delawareCorporation = false),
  (Rule.attested "256b7.other-law-terms" (dgcl "256" "(b)(7)"
      "Such other provisions or facts as shall be required to be set forth in an agreement of merger or consolidation")
    "The agreement contains what the law of the other party asks for." (·.other.lawTerms)).when (·.other.delawareCorporation = false),
  (Rule.attested "256d.service" (dgcl "256" "(d)"
      "it shall agree that it may be served with process in this State in any proceeding for enforcement of any obligation of any constituent corporation of this State")
    "A survivor from outside Delaware agreed that it can be sued in Delaware." (·.agreesToBeSued)).when (·.survivorElsewhere = true)
]

def nonstockMergerRules : List (Rule NonstockMerger) :=
  memberConsentRules.map (fun r => ((r.onSome (·.route.consent?)).onSome (·.vote)).when (·.membersVote = true)) ++
  nonstockMergerCore

/-! ## §390(i): a corporation without stock moves abroad -/

/-- Who decides on the move besides the governing body. -/
inductive MembersDecide where
  /-- Members may elect the governing body, or vote on a move abroad, a merger or a closing. Then they vote like stockholders. §390(i) names other holders of
  a membership interest next to them, and does not say whether they vote: if there are any who did not approve, take `notKnown`. -/
  | voted (vote : DealVote)
  /-- Members have such a vote, and nobody knows how they voted, or they were not asked yet. -/
  | notKnown
  /-- No member has such a vote and nobody else holds an interest in the corporation: the governing body decides alone, at a meeting. -/
  | bodyAlone (inOffice : Nat) (yes : Nat)
deriving DecidableEq, Repr

namespace MembersDecide
def vote? : MembersDecide → Option DealVote
  | .voted v => some v
  | .notKnown | .bodyAlone .. => none
def asksMembers (m : MembersDecide) : Bool := match m with
  | .voted _ | .notKnown => true
  | .bodyAlone .. => false
/-- A majority of the members of the governing body in office. -/
def Carried : MembersDecide → Prop
  | .bodyAlone inOffice yes => yes ≤ inOffice ∧ inOffice < 2 * yes
  | .voted v => v.Carried
  | .notKnown => False
instance (m : MembersDecide) : Decidable m.Carried := by
  unfold Carried; split <;> infer_instance
end MembersDecide

/-- Another way out of the statute: §266 for a move to another state. What the certificate says: see `state-paper`. -/
structure NonstockTransfer where
  /-- The destination is a foreign country, not a state or territory of the United States. -/
  abroad : Bool
  /-- The governing body adopted a resolution that approves the move and names the country and, if members vote, recommends that they approve. If the
  corporation stays a Delaware corporation too, the resolution says so. -/
  bodyResolved : Bool
  resolved : Day
  decision : MembersDecide
  /-- The corporation is a charity: a nonprofit that is exempt from tax under §501(c)(3) of the tax code (§114(d)(1)), such as many schools and churches. -/
  charity : Bool
  /-- Day the notice of the move was mailed to the Attorney General of Delaware. Not used if it is no charity. -/
  attorneyGeneralTold : Event
  /-- Day of the move: when the certificate takes effect. -/
  effective : Day
  /-- There is a plan of the move that the governing body neither approved together with the resolution nor ratified before the certificate took effect (§147). -/
  planLeftOut : Bool
  /-- A term of that plan depends on facts outside it, such as a future price: how those facts work on the terms is set out in the plan clearly and expressly.
  Leave it out only if there is no plan or no such term. -/
  outsideFactsClear : Option Bool := some true
  /-- How many members become general partners, because the new entity is a partnership. -/
  newGeneralPartners : Nat
  /-- How many of them approved. -/
  approvingGeneralPartners : Nat
  /-- A greater vote of all members that the charter asks for on this kind of move. -/
  charterVote : Option (Threshold .outstanding)
  /-- Votes that the charter asks for from particular classes or groups of members on this kind of move. -/
  charterClassVotes : List RequiredVote
  incorporated : Day
  /-- For a corporation set up before August 1, 2023: clauses that restrict a merger. -/
  mergerClauses : List MergerClause
deriving DecidableEq, Repr

/-- What §390 asks of every corporation alike, read by the five rules below. They do not look at `board`, which has a place in `Exit` for companies with stock. -/
def NonstockTransfer.asExit (t : NonstockTransfer) : Exit where
  board := { total := 0, inOffice := 0, form := .writtenConsent 0, consentRestricted := false }
  resolved := t.resolved
  namesDestination := t.bodyResolved
  recommendsApproval := t.bodyResolved
  planLeftOut := t.planLeftOut
  sharesIssued := t.decision.asksMembers
  vote := t.decision.vote?
  newGeneralPartners := t.newGeneralPartners
  approvingGeneralPartners := t.approvingGeneralPartners
  charterVote := t.charterVote
  charterClassVotes := t.charterClassVotes
  incorporated := t.incorporated
  mergerClauses := t.mergerClauses
  filed := t.effective
  outsideFactsClear := t.outsideFactsClear

/-- "In all other respects" the move follows the rules for companies with stock (§390(i)). -/
def nonstockTransferShared : List (Rule NonstockTransfer) :=
  ((exitCore .transfer).filter (·.id ∈ ["390b.plan", "390j.outside-facts", "390b.general-partners", "102b4.transfer-vote", "390k.merger-clauses"])).map
    (·.on NonstockTransfer.asExit)

def nonstockTransferCore : List (Rule NonstockTransfer) := [
  .dec "390i.body" (dgcl "390" "(i)"
      "the governing body shall perform all the acts necessary to effect a transfer, domestication or continuance which are required by this section to be performed by the board of directors of a corporation having capital stock")
    "The governing body resolved on the move, named the country and, if members vote, recommended it." (·.bodyResolved = true),
  (Rule.split "390i.members" (dgcl "390" "(i)"
      "shall perform all the acts necessary to effect a transfer, domestication or continuance which are required by this section to be performed by the stockholders of a corporation having capital stock")
    "A majority of all members entitled to vote approved, not just of those present." (·.decision.Carried)
    (fun t => ∃ v ∈ t.decision.vote?, ¬ v.Carried)
    (fun t ⟨v, hv, h⟩ h' => by
      cases hd : t.decision <;> simp_all [MembersDecide.vote?, MembersDecide.Carried])).when (·.decision.asksMembers = true),
  (Rule.dec "390i.body-alone" (dgcl "390" "(i)"
      "upon the adoption of a resolution to transfer or domesticate or continue by the vote of a majority of members of its governing body then in office")
    "If the governing body decides alone, a majority of all its members in office approved." (·.decision.Carried)).when
    (·.decision.asksMembers = false),
  .dec "390i.notice" (dgcl "390" "(b)" "at least 20 days prior to the date of the meeting")
    "Members had 20 days' notice of the meeting and of its purpose, those without a vote too, or waived it."
    (fun t => ∀ v ∈ t.decision.vote?, v.TwentyDays ∧ v.PurposeTold ∧ v.NonvotingTold),
  .split "390i.order" (dgcl "390" "(b)" "Such resolution shall be submitted to the stockholders of the corporation at an annual or special meeting.")
    "The governing body acted first, then the members, then the move took effect."
    (fun t => t.resolved ≤ t.effective ∧ ∀ v ∈ t.decision.vote?, v.InOrder t.resolved t.effective)
    (fun t => t.effective < t.resolved ∨ ∃ v ∈ t.decision.vote?, v.OutOfOrder t.resolved t.effective)
    (by
      rintro t (h | ⟨v, hv, h⟩) ⟨h1, h2⟩
      · simp only [Day.lt_def, Day.le_def] at h h1; omega
      · exact DealVote.out_not_in h (h2 v hv)),
  (Rule.dec "390i.attorney-general" (dgcl "390" "(i)"
      "due notice of the corporation’s intent to effect a transfer, domestication or continuance shall be mailed to the Attorney General of the State of Delaware 10 days prior to the date of the proposed transfer, domestication or continuance")
    "A charity wrote to the Attorney General of Delaware at least 10 days before the move."
    (fun t => ∃ told ∈ t.attorneyGeneralTold.day?, 10 ≤ told.until t.effective)).dated (·.attorneyGeneralTold) |>.when (·.charity = true)
]

/-- §390(i). -/
def nonstockTransferRules : List (Rule NonstockTransfer) :=
  memberConsentRules.map (·.onSome (·.decision.vote?.bind (·.route.consent?))) ++ abroadRule (·.abroad) :: nonstockTransferCore ++ nonstockTransferShared

/-! ## §262: appraisal, a court sets the price

Does one holder have the right, today, to have the Court of Chancery set the fair value of the shares? Every answer other than
`valid` names what is missing. Outside: a waiver by contract, and the value itself. -/

inductive AppraisalDeal where
  /-- A merger under §§251, 252, 254-258, 263 or 264, voted on at a meeting or by consent. Not for members of a nonprofit
  corporation without stock: they have no appraisal rights (§114(c)(2)). -/
  | merger
  /-- After a tender offer, §251(h). -/
  | tenderMerger
  /-- §251(g). -/
  | holdingCompany
  /-- §§253, 267. -/
  | shortForm
  /-- §266. -/
  | conversion
  /-- §390. -/
  | transfer
  | assetSale
  | charterAmendment
deriving DecidableEq, Repr

/-- What the holders have to accept for their shares. Leave out what they could turn down for something else on the list. -/
inductive PayItem where
  /-- Shares of the surviving or resulting *corporation*, or depository receipts for them. Units of an LLC or a partnership are
  `other`. -/
  | survivorShares
  /-- Shares of another corporation that will be listed on a national exchange or have more than 2,000 record holders when the
  deal takes effect, or depository receipts for them. -/
  | marketShares
  | cashForFractions
  | cash
  | other
deriving DecidableEq, Repr

inductive DemandWindow where
  /-- The deal goes to a meeting. `noticed`: the corporation told the holders of their right in time (`appraisalNoticeDuties`). -/
  | meeting (vote : Day) (noticed : Bool)
  /-- By written consent, §251(h), §253 or §267. `notice`: day the notice of this right was given, which for a letter is the
  day it was mailed (see `notice-time`); `offerClosed`: day the tender offer closed, which counts only for §251(h). -/
  | noMeeting (notice : Option Day) (offerClosed : Option Day)
deriving DecidableEq, Repr

/-- What an owner whose shares are held through a broker or nominee adds to the demand (§262(d)(3)). -/
structure BeneficialProof where
  namesRecordHolder : Bool
  evidenceAttached : Bool
  statesTrueCopy : Bool
  givesAddress : Bool
deriving DecidableEq, Repr

def DemandWindow.isMeeting : DemandWindow → Bool
  | .meeting .. => true
  | .noMeeting .. => false

inductive AppraisalWaiver where
  | nothingSigned
  /-- A clear waiver, signed for something of value by a stockholder who knew what it meant, had a lawyer, and had the power to negotiate. -/
  | negotiated
  /-- Any other promise not to ask for an appraisal. -/
  | another
deriving DecidableEq, Repr

structure AppraisalClaim where
  deal : AppraisalDeal
  /-- The shares are those of a corporation that itself merges, converts, moves, sells its assets or amends its charter. False for shares of a parent whose subsidiary merges, even
  if the parent signed the agreement or pays the price. -/
  ofMergingCompany : Bool := true
  /-- That corporation is a Delaware one before the deal. One from elsewhere may give such a right under its own law. -/
  delawareCorporation : Option Bool := some true
  /-- The charter gives appraisal rights for this kind of deal to this class (§262(c)). -/
  charterGrants : Bool
  /-- Only for §§253 and 267: these are shares of a Delaware subsidiary, not of the parent or of a subsidiary from elsewhere. -/
  ofSubsidiary : Option Bool := none
  /-- The class, or depository receipts for it, was listed on a national exchange at the record date for notice of the meeting
  or, without a meeting, for the consent. For §251(h): right before the agreement was signed. -/
  listed : Bool
  /-- Holders of record of the class, on the same day as `listed`. -/
  recordHolders : Nat
  /-- Empty if the shares simply stay as they are. -/
  pay : List PayItem
  /-- The corporation survives the merger, and §251(f) made the vote of its stockholders unnecessary. -/
  survivesWithoutVote : Bool
  /-- Held the shares on the day of the demand and without a break until the deal took effect. -/
  heldThroughout : Bool
  /-- Voted for the deal, or signed a consent to it. What the holder of record did counts, even by mistake and against the instructions of the
  owner behind it (*In re Appraisal of Dell*, Del. Ch. 2016). -/
  votedFor : Bool
  demandedOn : Day
  /-- In writing, saying who the holder is and that an appraisal is demanded. A vote against the deal is no demand. -/
  demandWritten : Bool
  /-- The demand was sent only by e-mail or in another electronic way, and the notice of appraisal rights named no system for demands, or
  a different one. False for a demand on paper. That the company saw the message does not count. -/
  electronicElsewhere : Bool := false
  /-- `none` if the holder is the holder of record. -/
  beneficial : Option BeneficialProof
  window : DemandWindow
  effective : Day
  /-- Day of the first petition for appraisal by anybody entitled to file one, not only this holder. -/
  petitionFiled : Event
  /-- The day for which the question is asked. -/
  asOf : Day
  /-- The holder took the demand back, validly (`appraisalWithdrawalRules`). -/
  withdrawn : Bool
  /-- An agreement signed earlier gives the right up. Look for a "drag-along" clause in the stockholders' agreement. -/
  waiver : AppraisalWaiver := .nothingSigned
  /-- The company whose shares these are is in a federal bankruptcy case, and an order in that case directs the deal. Rare: left out, the answer assumes that it
  is not. -/
  bankruptcyOrder : Option Bool := some false
  /-- Right before the deal took effect, the class was listed on a national exchange. -/
  listedAtClosing : Bool
  /-- Shares of the class entitled to appraisal, all holders together. -/
  sharesClaimed : Nat
  /-- All shares of the class outstanding. -/
  classOutstanding : Nat
  /-- What the deal pays for `sharesClaimed`, in dollars. -/
  dealValueClaimed : Nat
deriving DecidableEq, Repr

namespace AppraisalClaim

abbrev OnlyStock (c : AppraisalClaim) : Prop :=
  ∀ p ∈ c.pay, p = .survivorShares ∨ p = .marketShares ∨ p = .cashForFractions

def InTime (c : AppraisalClaim) : Prop :=
  match c.window with
  | .meeting vote _ => c.demandedOn < vote
  | .noMeeting (some n) o => n ≤ c.demandedOn ∧ (n.until c.demandedOn ≤ 20 ∨ (c.deal = .tenderMerger ∧ ∃ d ∈ o, c.demandedOn ≤ d))
  | .noMeeting none _ => False

/-- Certainly late. Left open: a demand on the day of the vote, before the notice, late when the corporation did not give the
notice that it owed, or late under §251(h) when nobody said when the offer closed. -/
def TooLate (c : AppraisalClaim) : Prop :=
  match c.window with
  | .meeting vote noticed => vote < c.demandedOn ∧ noticed = true
  | .noMeeting (some n) o => 20 < n.until c.demandedOn ∧ (c.deal = .tenderMerger → ∃ d ∈ o, d < c.demandedOn)
  | .noMeeting none _ => False

instance (c : AppraisalClaim) : Decidable c.InTime := by unfold InTime; split <;> infer_instance
instance (c : AppraisalClaim) : Decidable c.TooLate := by unfold TooLate; split <;> infer_instance

theorem late_not_in_time (c : AppraisalClaim) (h : c.TooLate) : ¬ c.InTime := by
  unfold TooLate at h; unfold InTime
  split at h
  · simp only [Day.lt_def] at *; omega
  · obtain ⟨h1, h2⟩ := h
    rintro ⟨_, h3 | ⟨ht, d, hd, h3⟩⟩
    · omega
    · obtain ⟨d', hd', h4⟩ := h2 ht
      simp only [Option.mem_def] at hd hd'
      simp_all only [Option.some.injEq, Day.lt_def, Day.le_def]; omega
  · exact h.elim

end AppraisalClaim

def appraisalRules : List (Rule AppraisalClaim) := [
  .dec "262b.deal" (dgcl "262" "(b)"
      "Appraisal rights shall be available for the shares of any class or series of stock of a constituent, converting, transferring, domesticating or continuing corporation")
    "The deal is a merger, a conversion or a transfer abroad. A sale of assets or a charter amendment counts only if the charter says so."
    (fun c => c.charterGrants = true ∨ c.deal ∈ [.merger, .tenderMerger, .shortForm, .conversion, .transfer]),
  .dec "262b.own-shares" (dgcl "262" "(b)"
      "for the shares of any class or series of stock of a constituent, converting, transferring, domesticating or continuing corporation")
    "The shares are those of a corporation that itself takes part in the deal, not of its parent." (·.ofMergingCompany = true),
  -- If only the charter gives the right, §262(c) says yes, but §253(c) shuts out all of §262 except for the subsidiary: a gap.
  (Rule.split "262b3.subsidiary" (dgcl "262" "(b)(3)"
      "appraisal rights shall be available for the shares of the subsidiary Delaware corporation")
    "In a merger with a 90% parent, the holder owns shares of a Delaware subsidiary, not of the parent."
    (·.ofSubsidiary = some true) (fun c => c.ofSubsidiary = some false ∧ c.charterGrants = false)
    (fun _ ⟨h, _⟩ h' => by simp [h] at h')).when (·.deal = .shortForm),
  -- §§253(d) and 267(c) grant the right without this exception, whose test is a record date for a vote that never happens.
  .dec "262b1.market-out" (dgcl "262" "(b)(1)"
      "were either: (i) listed on a national securities exchange or (ii) held of record by more than 2,000 holders")
    "The class was not widely traded, or its holders have to take something other than stock, such as cash or LLC units."
    (fun c => c.charterGrants = true ∨ c.deal = .shortForm ∨ (c.listed = false ∧ c.recordHolders ≤ 2000) ∨ ¬ c.OnlyStock),
  .dec "262b1.survivor" (dgcl "262" "(b)(1)"
      "no appraisal rights shall be available for any shares of stock of the constituent corporation surviving a merger if the merger did not require for its approval the vote of the stockholders of the surviving corporation as provided in § 251(f) of this title")
    "The holder is not a stockholder of a survivor that needed no vote under §251(f)."
    (fun c => c.survivesWithoutVote = false ∨ c.charterGrants = true ∨ ¬ c.OnlyStock),
  .dec "262a.not-voted" (dgcl "262" "(a)"
      "who has neither voted in favor of the merger, consolidation, conversion, transfer, domestication or continuance nor consented thereto in writing")
    "The holder neither voted for the deal nor signed a consent to it." (·.votedFor = false),
  .dec "262a.held" (dgcl "262" "(a)"
      "who continuously holds such shares through the effective date of the merger, consolidation, conversion, transfer, domestication or continuance")
    "The holder kept the shares from the demand until the deal took effect." (·.heldThroughout = true),
  .attested "262a.delaware" (dgcl "262" "(a)" "Any stockholder of a corporation of this State who holds shares of stock on the date of the making of a demand")
    "The shares are those of a Delaware corporation." (·.delawareCorporation),
  .dec "262d.demand" (dgcl "262" "(d)(1)"
      "A stockholder electing to take such action must do so by a separate written demand as herein provided.")
    "The holder sent a written demand for appraisal. Voting against the deal is not enough." (·.demandWritten = true),
  .dec "262d.electronic" (dgcl "262" "(d)(1)"
      "a demand may be delivered to the corporation by electronic transmission if directed to an information processing system (if any) expressly designated for that purpose in such notice")
    "A demand sent electronically went to the address that the notice of appraisal rights names for demands." (·.electronicElsewhere = false),
  (Rule.split "262d1.in-time" (dgcl "262" "(d)(1)" "shall deliver to the corporation, before the taking of the vote")
    "If a meeting voted on the deal, the demand came before the vote."
    (·.InTime) (·.TooLate) AppraisalClaim.late_not_in_time).when (·.window.isMeeting = true),
  (Rule.split "262d2.in-time" (dgcl "262" "(d)(2)" "within 20 days after the date of giving such notice")
    "If there was no meeting, the demand came within 20 days after the notice of appraisal rights."
    (·.InTime) (·.TooLate) AppraisalClaim.late_not_in_time).when (·.window.isMeeting = false),
  .dec "262d3.beneficial" (dgcl "262" "(d)(3)"
      "the demand made by such beneficial owner reasonably identifies the holder of record of the shares for which the demand is made, is accompanied by documentary evidence of such beneficial owner’s beneficial ownership of stock and a statement that such documentary evidence is a true and correct copy of what it purports to be, and provides an address")
    "An owner through a broker named the holder of record, attached proof with a statement that it is a true copy, and gave an address."
    (fun c => ∀ b ∈ c.beneficial, b.namesRecordHolder = true ∧ b.evidenceAttached = true ∧ b.statesTrueCopy = true ∧
      b.givesAddress = true),
  -- Until somebody files, the right is alive for 120 days: a yes for the day asked about, not for later.
  .split "262e.petition" (dgcl "262" "(e)"
      "Within 120 days after the effective date of the merger, consolidation, conversion, transfer, domestication or continuance, the surviving, resulting or converted entity, or any person who has complied with subsections (a) and (d) of this section and who is otherwise entitled to appraisal rights, may commence an appraisal proceeding by filing a petition in the Court of Chancery")
    "Somebody filed a petition in the Court of Chancery within 120 days after the deal took effect, or there is still time to."
    (fun c => (∃ d ∈ c.petitionFiled.day?, c.effective ≤ d ∧ c.effective.until d ≤ 120) ∨ (c.petitionFiled.day? = none ∧ c.effective.until c.asOf ≤ 120))
    (fun c => c.petitionFiled ≠ .unknown ∧ 120 < c.effective.until c.asOf ∧ ∀ d ∈ c.petitionFiled.day?, 120 < c.effective.until d)
    (fun _ ⟨_, h0, h⟩ h' => h'.elim (fun ⟨d, hd, _, h'⟩ => by have := h d hd; omega) (fun h' => by omega)),
  .dec "262k.withdrawn" (dgcl "262" "(k)"
      "then the right of such person to an appraisal of the shares subject to the withdrawal shall cease")
    "The holder has not taken the demand back." (·.withdrawn = false),
  -- §303(b) speaks of a merger or consolidation, and of a statutory right. Another deal, or a right that the charter gives, is left open.
  .split "303b.no-appraisal" (dgcl "303" "(b)" "in which case, however, no stockholder shall have any statutory right of appraisal of such stockholder’s stock")
    "The company does not merge under an order in a federal bankruptcy case."
    (·.bankruptcyOrder = some false)
    (fun c => c.bankruptcyOrder = some true ∧ c.charterGrants = false ∧ c.deal ∈ [.merger, .tenderMerger, .holdingCompany, .shortForm])
    (fun _ h h' => by simp [h.1] at h'),
  (Rule.dec "262g.small-claims" (dgcl "262" "(g)"
      "(1) the total number of shares entitled to appraisal exceeds 1% of the outstanding shares of the class or series eligible for appraisal, (2) the value of the consideration provided in the merger, consolidation, conversion, transfer, domestication or continuance for such total number of shares exceeds $1 million, or (3) the merger was approved pursuant to § 253 or § 267 of this title")
    "For a listed class, the claims together exceed 1% of the class or $1 million, unless a 90% parent did the merger."
    (fun c => c.classOutstanding < 100 * c.sharesClaimed ∨ 1000000 < c.dealValueClaimed ∨ c.deal = .shortForm)).when
    (·.listedAtClosing = true)
]

/-! ### What the corporation owes the holders -/

inductive AppraisalNoticePath where
  /-- Before a meeting. `update`: day the holders who demanded were told that the deal took effect; `demands`: there are some. -/
  | meeting (held : Day) (demands : Bool) (update : Option Day)
  /-- By consent, §251(h), §253 or §267. `statesEffective`: the first notice gave the effective date; `second`: day of a second
  notice that did; `demands`: somebody demanded appraisal (false only once the time for that is over); `saysApproved`: the first notice says that
  the deal has been approved. -/
  | noMeeting (statesEffective : Bool) (second : Option Day) (demands : Option Bool := none) (saysApproved : Option Bool := none)
deriving DecidableEq, Repr

/-- The deal gives appraisal rights, see `appraisal-claim`. A merger under an order in a federal bankruptcy case gives none (§303(b)). -/
structure AppraisalNotice where
  sent : Day
  /-- The notice says that appraisal rights are available. -/
  saysAvailable : Bool
  /-- It contains a copy of §262 (and of §114, if a party to the deal has no stock), or says where the public can read them free of charge. -/
  givesStatute : Bool
  /-- It went to every holder of record of shares with appraisal rights, also of shares without a vote and, after a written consent, to those who did
  not sign. The day that counts is the record date for the notice of the meeting or, without a meeting, the record date fixed for this notice. If
  none is fixed and the notice goes out before the deal takes effect, it is the evening of the day before the notice. If it goes out on the day the deal takes effect or later,
  it is that day. -/
  toEveryHolder : Option Bool
  path : AppraisalNoticePath
  /-- A record date fixed for this notice, if there is no meeting. -/
  recordDate : Option Day
  effective : Day
deriving DecidableEq, Repr

namespace AppraisalNotice
def held? (n : AppraisalNotice) : Option Day := match n.path with | .meeting h _ _ => some h | _ => none
def noMeeting (n : AppraisalNotice) : Bool := match n.path with | .meeting .. => false | _ => true
/-- Is a later message with the effective date owed? If it may go out more than 20 days after the first notice, only holders who
demanded appraisal need to get it, so it depends on whether there are any. -/
def followUpOwed (n : AppraisalNotice) : Option Bool := match n.path with
  | .meeting _ d _ => some d
  | .noMeeting s _ d _ => if s = true then some false else if n.sent.until n.effective + 10 ≤ 20 then some true else d
/-- Day that message went out. -/
def followUp (n : AppraisalNotice) : Option Day := match n.path with | .meeting _ _ u => u | .noMeeting _ s _ _ => s
def saysApproved (n : AppraisalNotice) : Option Bool := match n.path with | .meeting .. => some true | .noMeeting _ _ _ a => a
def StatesEffective (n : AppraisalNotice) : Prop := match n.path with | .meeting .. => True | .noMeeting s _ _ _ => s = true
instance (n : AppraisalNotice) : Decidable n.StatesEffective := by unfold StatesEffective; split <;> infer_instance
end AppraisalNotice

/-- Duties of the corporation. The statute does not say that breaching them undoes the deal, so they are kept apart. -/
def appraisalNoticeDuties : List (Rule AppraisalNotice) := [
  .dec "262d1.twenty-days" (dgcl "262" "(d)(1)" "not less than 20 days prior to the meeting")
    "Before a meeting, holders were told of their appraisal rights at least 20 days ahead."
    (fun n => ∀ h ∈ n.held?, 20 ≤ n.sent.until h),
  (Rule.dec "262d2.ten-days" (dgcl "262" "(d)(2)" "within 10 days after such effective date")
    "Without a meeting, holders were told before the deal took effect or within 10 days after."
    (fun n => n.effective.until n.sent ≤ 10)).when (·.noMeeting = true),
  .dec "262d.content" (dgcl "262" "(d)(1)"
      "shall include in such notice either a copy of this section")
    "The notice says that appraisal rights are available, and contains §262 (and §114, if a party has no stock) or a free link."
    (fun n => n.saysAvailable = true ∧ n.givesStatute = true),
  -- For a deal without a meeting, (d)(2) says the same.
  .attested "262d.to-all" (dgcl "262" "(d)(1)"
      "shall notify each of its stockholders who was such on the record date for notice of such meeting")
    "The notice went to every holder of shares that have appraisal rights." (·.toEveryHolder),
  .attested "262d2.approval" (dgcl "262" "(d)(2)"
      "of the approval of the merger, consolidation, conversion, transfer, domestication or continuance and that appraisal rights are available")
    "Without a meeting, the notice says that the deal has been approved." (·.saysApproved),
  (Rule.dec "262d2.effective-date" (dgcl "262" "(d)(2)"
      "Such notice may, and, if given on or after the effective date of the merger, consolidation, conversion, transfer, domestication or continuance, shall, also notify such stockholders of the effective date")
    "A notice sent once the deal took effect gives the effective date." (·.StatesEffective)).when
    (fun n => n.effective ≤ n.sent),
  -- Not sent yet: a gap, since the time may still be running. For a deal without a meeting, (d)(2) says the same.
  (Rule.split "262d.follow-up" (dgcl "262" "(d)(1)"
      "Within 10 days after the effective date of such merger, consolidation, conversion, transfer, domestication or continuance, the surviving, resulting or converted entity shall notify each stockholder")
    "Holders who were not told the effective date (after a meeting: those who demanded appraisal) learned it within 10 days after."
    (fun n => ∃ d ∈ n.followUp, n.effective.until d ≤ 10 ∧ (n.noMeeting = true ∨ n.effective ≤ d))
    (fun n => ∃ d ∈ n.followUp, 10 < n.effective.until d)
    (fun _ ⟨d, hd, h⟩ ⟨d', hd', h', _⟩ => by simp only [Option.mem_def] at hd hd'; simp_all; omega)).whenKnown
    (·.followUpOwed),
  -- The statute does not say in words that a record date after the notice is wrong: a gap.
  (Rule.split "262d2.record-date" (dgcl "262" "(d)(2)"
      "may fix, in advance, a record date that shall be not more than 10 days prior to the date the notice is given, provided, that if the notice is given on or after the effective date of the merger, consolidation, conversion, transfer, domestication or continuance, the record date shall be such effective date")
    "A record date for the notice is at most 10 days before it, or the effective date itself if the notice came later."
    (fun n => ∀ r ∈ n.recordDate, (n.effective ≤ n.sent ∧ r = n.effective) ∨
      (n.sent < n.effective ∧ r ≤ n.sent ∧ r.until n.sent ≤ 10))
    (fun n => ∃ r ∈ n.recordDate, (n.effective ≤ n.sent ∧ r ≠ n.effective) ∨ (n.sent < n.effective ∧ 10 < r.until n.sent))
    (fun _ ⟨r, hr, h⟩ h' => by
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h <;> obtain ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ := h' r hr <;>
        first | exact h2 h4 | (simp only [Day.le_def, Day.lt_def] at *; omega))).when
    (·.noMeeting = true)
]

/-- §262(e), (k): the holder changes her mind and takes the price of the deal. -/
structure AppraisalWithdrawal where
  effective : Day
  withdrawnOn : Day
  written : Bool
  /-- The corporation, or its successor, approved in writing. -/
  corporationApproves : Bool
  /-- An appraisal case is pending. -/
  casePending : Bool
  /-- This holder started that case or joined it by name. -/
  joinedCase : Bool
  /-- The court approved the withdrawal. -/
  courtApproves : Bool
deriving DecidableEq, Repr

namespace AppraisalWithdrawal
abbrev Early (w : AppraisalWithdrawal) : Prop := w.effective.until w.withdrawnOn ≤ 60
end AppraisalWithdrawal

def appraisalWithdrawalRules : List (Rule AppraisalWithdrawal) := [
  .dec "262k.written" (dgcl "262" "(k)" "a written withdrawal of such person’s demand for an appraisal")
    "The withdrawal is in writing." (·.written = true),
  .dec "262k.sixty-days" (dgcl "262" "(k)"
      "either within 60 days after such effective date or thereafter with the written approval of the corporation")
    "The holder withdrew within 60 days after the deal took effect, or the corporation agreed in writing."
    (fun w => w.Early ∨ w.corporationApproves = true),
  (Rule.dec "262k.court" (dgcl "262" "(k)"
      "an appraisal proceeding in the Court of Chancery shall not be dismissed as to any person without the approval of the Court")
    "If a case is pending, the court approved, unless the holder never joined it and withdrew within 60 days."
    (fun w => w.courtApproves = true ∨ (w.joinedCase = false ∧ w.Early))).when (·.casePending = true)
]

/-! ## §§259, 261(a)(1): old claims after a merger, and the premium of a failed one -/

inductive OldClaim where
  /-- A debt, a contract or another duty. -/
  | debt
  /-- A lawsuit that was already going on. -/
  | pendingSuit
  /-- The other way round: somebody owes the company that disappeared, and the survivor wants to collect. -/
  | owedToIt
  /-- Land, equipment, a contract, a licence or another right of the company that disappeared, which the survivor wants to use or sell. Whether the
  contract or the licence itself ends with a merger is left out. -/
  | property
  /-- A mortgage or pledge on property of a company that merged. `released`: the lender gave it up. -/
  | lien (released : Option Bool)
  /-- A member of a joint-stock association was personally liable for its debts, and it merged into a corporation. `sameMember`: the claim is
  against that member, not against somebody who bought shares later or another stockholder. -/
  | membersLiability (sameMember : Bool)
  /-- A bank or trust company that merged was a trustee, executor, guardian or the like, and the survivor goes on in its place. `banks`: the companies that
  merged are banks or trust companies. `courtNamedOther`: a court named somebody else. -/
  | trusteeOffice (banks : Bool) (courtNamedOther : Option Bool)
  /-- The old stock certificates stand for the new shares, without an exchange. `holdingMerger`: the merger put a holding company on top under
  §251(g). `sameName`: right after it, the holding company has the name that the corporation had right before. -/
  | oldCertificates (holdingMerger : Bool) (sameName : Bool)
deriving DecidableEq, Repr

/-- After a merger, does a claim against the company that disappeared go on against the one that survived, and does the survivor keep what it had?
Only for that company, not its parent. -/
structure ClaimAfterMerger where
  claim : OldClaim
  /-- The merger has taken effect. -/
  effective : Bool
  /-- The company whose debt, lawsuit, claim or property this is merged itself. One that only sold its assets, or whose shares were bought, still exists
  and still owes; whether the buyer took over the debt by contract is left open. -/
  companyMerged : Bool
deriving DecidableEq, Repr

abbrev ClaimAfterMerger.Merged (c : ClaimAfterMerger) : Prop := c.effective = true ∧ c.companyMerged = true

def claimAfterMergerRules : List (Rule ClaimAfterMerger) := [
  (Rule.split "259a.debts" (dgcl "259" "(a)"
      "all debts, liabilities and duties of the respective constituent corporations shall thenceforth attach to said surviving or resulting corporation")
    "The debtor merged into the other company, which now owes its debts."
    (·.Merged) (·.effective = false) (fun _ h h' => by have := h'.1; simp_all)).when
    (·.claim = .debt),
  (Rule.split "261b.lawsuits" (dgcl "261" "(b)" "shall be prosecuted as if such merger or consolidation had not taken place")
    "The company in the lawsuit merged. The lawsuit goes on as if it had not, or against the survivor."
    (·.Merged) (·.effective = false) (fun _ h h' => by have := h'.1; simp_all)).when (·.claim = .pendingSuit),
  (Rule.split "259a.rights" (dgcl "259" "(a)" "and all property, real, personal and mixed, and all debts due to any of said constituent corporations on whatever account")
    "What the company that disappeared owned, or was owed, now belongs to the survivor, whether or not the agreement lists it."
    (·.Merged) (·.effective = false) (fun _ h h' => by have := h'.1; simp_all)).when (fun c => c.claim = .owedToIt ∨ c.claim = .property),
  -- Before the merger takes effect nothing has changed for the lender.
  (Rule.split "259a.liens" (dgcl "259" "(a)" "all rights of creditors and all liens upon any property of any of said constituent corporations shall be preserved unimpaired")
    "The mortgage or pledge stays on the property after the merger. Only the lender can give it up."
    (fun c => c.companyMerged = true ∧ c.claim = .lien (some false))).when (·.claim matches .lien _),
  (Rule.split "254e.members-liability" (dgcl "254" "(e)"
      "shall remain personal to such stockholder and shall not become the liability of any subsequent transferee")
    "A member who was personally liable before the merger still is. Later buyers and other stockholders are not."
    (fun c => c.companyMerged = true ∧ c.claim = .membersLiability true) (fun c => c.Merged ∧ c.claim = .membersLiability false)
    (fun _ ⟨_, h⟩ h' => by simp [h] at h')).when (·.claim matches .membersLiability _),
  -- For companies that are not banks, (b) says nothing.
  (Rule.split "259b.trustee" (dgcl "259" "(b)" "In the case of a merger of banks or trust companies, without any order or action on the part of any court or otherwise")
    "The surviving bank goes on as trustee without a court order, unless a court named somebody else."
    (fun c => c.Merged ∧ c.claim = .trusteeOffice true (some false))
    (fun c => c.effective = false ∨ ∃ b, c.claim = .trusteeOffice b (some true))
    (by rintro c (h | ⟨b, h⟩) ⟨⟨h1, _⟩, h2⟩ <;> simp_all)).when (·.claim matches .trusteeOffice ..),
  -- Another name, or another merger: §251(g) is silent, and the agreement decides.
  (Rule.split "251g.old-certificates" (dgcl "251" "(g)"
      "shall be represented by the stock certificates that previously represented shares of capital stock of the constituent corporation")
    "After a holding company was put on top, with the same name as the old corporation, the old certificates stand for its shares."
    (fun c => c.Merged ∧ c.claim = .oldCertificates true true)).when (·.claim matches .oldCertificates ..)
]

/-- A party backs out of a merger agreement. Can the other company collect the profit that its stockholders lose, under §261(a)(1)?
Other damages, under general contract law, are not looked at. -/
structure LostPremium where
  /-- The agreement says so. -/
  agreementSays : Option Bool
  /-- The other party broke the agreement or failed to close although it had to. -/
  otherAtFault : Option Bool
  /-- It is a merger between companies, not the creation of a holding company under §251(g). -/
  ordinaryMerger : Bool := true
deriving DecidableEq, Repr

def lostPremiumRules : List (Rule LostPremium) := [
  .split "261a1.kind" (dgcl "261" "(a)" "other than a merger effected pursuant to § 251(g)")
    "The agreement is one of a kind to which this section applies." (·.ordinaryMerger = true),
  .attested "261a1.agreement" (dgcl "261" "(a)(1)" "to such penalties or consequences as are set forth in the agreement of merger or consolidation")
    "The merger agreement makes a party that fails to close pay the lost premium." (·.agreementSays),
  .attested "261a1.fault" (dgcl "261" "(a)(1)" "that fails to perform its obligations under such agreement in accordance with the terms and conditions of such agreement")
    "The other party failed to do what the agreement asks." (·.otherAtFault)
]

/-- A buyer broke a merger agreement and paid the company what the agreement itself provides for this. Can a stockholder make the company pass
the money on? Not for a settlement or for other damages. -/
structure PenaltyForHolders where
  /-- The agreement, or a decision of the board, gives the money to the stockholders. -/
  promisedToHolders : Option Bool
deriving DecidableEq, Repr

def penaltyForHoldersRules : List (Rule PenaltyForHolders) := [
  -- What the company promised its stockholders is contract law, outside this chapter: left open.
  .split "261a1.retained" (dgcl "261" "(a)(1)" "shall be entitled to retain the amount of such payment so received")
    "The company may keep the payment, even if it was measured by what the stockholders lost. Only a promise can change that."
    (fun _ => False) (·.promisedToHolders = some false) (fun _ _ h => h)
]

/-! ## §261(a)(2): one person speaks for the former stockholders -/

inductive RepresentativeTerms where
  | asAdopted
  /-- The agreement says that nobody may change them once the merger has taken effect. -/
  | changedThoughForbidden
  /-- The agreement lets them be changed with the consent of persons that it names. `consented`: they did. -/
  | changedWithConsent (consented : Option Bool)
  /-- The agreement does not say whether they may be changed. -/
  | changedAgreementSilent
deriving DecidableEq, Repr

/-- Does the law bind a former stockholder to what the stockholders' representative did? For the former stockholders of a Delaware corporation,
whatever it merged with, but not for a merger that puts a holding company on top (§251(g)). What a holder signed is not looked at. -/
structure RepresentativeAct where
  /-- The merger agreement appoints the representative, or provides for a later appointment that was then made as it says, and gives it the sole
  authority to act. -/
  agreementAppoints : Bool
  /-- Day the stockholders adopted the agreement by the vote the law asks for. -/
  adopted : Event
  /-- The law asked for no vote of these stockholders, for example after a tender offer (§251(h)). §261(a)(2) does not say what counts then. -/
  noVoteNeeded : Bool := false
  actedOn : Day
  /-- The act is one that the agreement gives to the representative, such as settling a claim about the price. -/
  withinAuthority : Option Bool
  /-- What the agreement says of the representative was changed after the merger took effect, for example to name somebody else. -/
  terms : RepresentativeTerms := .asAdopted
deriving DecidableEq, Repr

def representativeRules : List (Rule RepresentativeAct) := [
  .dec "261a2.appointed" (dgcl "261" "(a)(2)" "as representative of the stockholders of a constituent corporation of this State")
    "The representative was appointed by the merger agreement, or later in the way that it provides." (·.agreementAppoints = true),
  (Rule.split "261a2.adopted" (dgcl "261" "(a)(2)"
      "shall be irrevocable and binding on all such stockholders from and after the adoption of the agreement of merger or consolidation by the requisite vote of such stockholders")
    "The stockholders had adopted that agreement when the representative acted."
    (fun r => ∃ d ∈ r.adopted.day?, d ≤ r.actedOn) (fun r => r.noVoteNeeded = false ∧ ¬ ∃ d ∈ r.adopted.day?, d ≤ r.actedOn) (fun _ h => h.2)).dated (·.adopted),
  .attested "261a2.authority" (dgcl "261" "(a)(2)" "on the terms and subject to the conditions set forth in the agreement")
    "The act is within what the agreement gives the representative." (·.withinAuthority),
  .split "261a2.changed-later" (dgcl "261" "(a)(2)(iii)"
      "may not be amended after the merger or consolidation has become effective or may be amended only with the consent or approval of persons specified in the agreement of merger or consolidation")
    "After the merger took effect, the terms on the representative changed only as the agreement allows."
    (fun r => r.terms = .asAdopted ∨ r.terms = .changedWithConsent (some true))
    (fun r => r.terms = .changedThoughForbidden ∨ r.terms = .changedWithConsent (some false)) (by rintro r (h | h) (h' | h') <;> simp [h] at h')
]

/-! ## §203(b): when the three-year wait does not apply -/

/-- The stockholders' own decision to opt out (§203(b)(3)), in the charter or the bylaws. If the charter had chosen to be governed,
only a change of the charter counts. -/
structure TakeoverOptOut where
  vote : Poll
  /-- Day the charter amendment took effect, or the bylaw was adopted. -/
  day : Day
  /-- The corporation never had a class listed or with more than 2,000 record holders, and never chose to be governed. -/
  alwaysPrivate : Bool
deriving DecidableEq, Repr

namespace TakeoverOptOut
abbrev Passed (o : TakeoverOptOut) : Prop := o.vote.WF ∧ (Threshold.majority : Threshold .outstanding).Met o.vote.yes o.vote.out
def start (o : TakeoverOptOut) : Day := if o.alwaysPrivate then o.day else o.day.addYears 1
/-- Does it free this holder's deal? On the anniversary itself: unclear. -/
def works (o : TakeoverOptOut) (became deal : Day) : Option Bool :=
  if ¬ o.Passed ∨ (¬ o.alwaysPrivate ∧ became ≤ o.day) then some false
  else if o.start < deal then some true else if deal < o.start then some false else none
end TakeoverOptOut

structure TakeoverFacts where
  /-- Day the holder reached 15% and became an interested stockholder. -/
  becameInterested : Day
  /-- Day of the business combination: a deal of the kinds listed in §203(c)(3), such as a merger with the holder, a sale to the
  holder of 10% or more of the assets, or most issues of stock to the holder. -/
  deal : Day
  /-- The original charter opted out (1), or a bylaw of the board did so in the 90 days after February 2, 1988 (2). -/
  optedOutAtStart : Bool
  /-- A later decision of the stockholders to opt out. Leave it out only if there was none. -/
  optOut : Option TakeoverOptOut
  /-- Day a charter provision choosing to be governed by §203 took effect. For the original charter, the incorporation. Give it
  even if it is gone now. Leave it out only if there was none, or if it was deleted, without an `optOut`, before the holder became
  interested. -/
  optedIn : Option Day
  /-- The charter still had that provision at the time of the deal, or only an `optOut` replaced it. Matters only with `optedIn`. -/
  optInStands : Option Bool := none
  /-- At the time of the deal, a class of voting stock is listed on a national exchange or has more than 2,000 record holders. -/
  publicNow : Bool
  /-- When the holder became interested, a class of voting stock was listed or had more than 2,000 record holders. -/
  publicThen : Bool
  /-- The company is not public now because of something an interested stockholder did, such as a delisting, or because of the
  purchase that made somebody one. False if it never was public. -/
  privateByHolder : Option Bool
  /-- When the holder became interested, the company was not public because of something an interested stockholder had done, or
  because of that purchase itself. False if it was not public before. Matters if it has gone public since, or if
  `privateByHolder` is not false. -/
  privateThenByHolder : Option Bool
  /-- One of two exemptions applies. (5): the holder crossed 15% by accident and sold down, see `accidental-holder`. (6), see `competing-deal`: the deal competes with a merger,
  a sale of half the assets or an offer for half the stock that the company announced, comes from somebody who was no interested stockholder or became one with
  the board's approval, and most of the directors from before that time support it or do not oppose it. That a rival deal is pending is not enough. -/
  accidentOrCompeting : Option Bool
deriving DecidableEq, Repr

namespace TakeoverFacts

/-- A corporation that had chosen to be governed waits the year, whatever `alwaysPrivate` says. -/
def votedOut (f : TakeoverFacts) : Option TakeoverOptOut :=
  f.optOut.map fun o => { o with alwaysPrivate := o.alwaysPrivate && f.optedIn.all (o.day < ·) }

def optOutWorks (f : TakeoverFacts) : Option Bool :=
  match f.votedOut with
  | none => some false
  | some o => o.works f.becameInterested f.deal

/-- Paragraph (4), at the time of the deal. -/
def privateNow (f : TakeoverFacts) : Option Bool :=
  if f.publicNow = true then some false else f.privateByHolder.map (!·)

/-- Paragraph (7): private when the holder became interested, and the charter did not then choose to be governed. -/
def privateThen (f : TakeoverFacts) : Option Bool :=
  if f.publicThen = true ∨ f.optedIn.any (· < f.becameInterested) then some false else f.privateThenByHolder.map (!·)

/-- Paragraphs (1) to (4) and (7), leaving aside a choice to be governed that overrides (1) to (4). -/
def leftAlone (f : TakeoverFacts) : Option Bool :=
  if f.optedOutAtStart = true ∨ f.optOutWorks = some true then some true
  else match f.privateNow, f.privateThen with
    | some true, _ | _, some true => some true
    | some false, some false => f.optOutWorks
    | _, _ => none

/-- The corporation chose to be governed before this holder became interested, and that still binds it. A later opt-out ends it
for holders who came after the opt-out. For one who came between the two, the opt-out itself does not help, but whether a
private company is then free under (4) is unclear. The same if the provision was deleted after the holder came. On the same day:
unclear. -/
def governed (f : TakeoverFacts) : Option Bool :=
  match f.optedIn with
  | none => some false
  | some d =>
    if f.becameInterested < d then some false
    else if f.becameInterested = d then none
    else match f.votedOut.filter (fun o => o.Passed ∧ d ≤ o.day) with
      | none => if f.optInStands = some true then some true else none
      | some o =>
        if f.deal < o.start then some true
        else if d < o.day ∧ f.optOutWorks = some true then some false
        else none

def exempt (f : TakeoverFacts) : Option Bool :=
  if f.accidentOrCompeting = some true then some true
  else match f.governed, f.leftAlone with
    | some true, _ => f.accidentOrCompeting
    | _, some false => f.accidentOrCompeting
    | some false, some true => some true
    | _, _ => none

end TakeoverFacts

/-- `TakeoverFacts.exempt` is also the answer to `Combination.exempt` in the rule for §203(a). -/
def takeoverExemptionRules : List (Rule TakeoverFacts) := [
  .attested "203b.exempt" (dgcl "203" "(b)" "The restrictions contained in this section shall not apply if:")
    "The three-year wait does not apply: the company opted out, or it is not listed and has no class with more than 2,000 record holders, and no choice to be covered binds it."
    (·.exempt)
]

/-- **A private company is free of §203.** Not listed, at most 2,000 record holders, never opted in: whatever the other facts,
no combination with a large holder is held up by the three-year wait. -/
theorem private_company_exempt (f : TakeoverFacts) (h1 : f.publicNow = false) (h2 : f.privateByHolder = some false)
    (h3 : f.optedIn = none) (c : Combination) :
    check combinationRules { c with exempt := f.exempt } = .valid := by
  have hl : f.leftAlone = some true := by
    unfold TakeoverFacts.leftAlone; split
    · rfl
    · simp [TakeoverFacts.privateNow, h1, h2]
  have he : f.exempt = some true := by
    unfold TakeoverFacts.exempt TakeoverFacts.governed
    simp [hl, h3]
  rw [check_eq_valid]
  intro r hr
  simp only [combinationRules, List.mem_singleton] at hr
  subst hr
  simp [Rule.split, he]

/-! ## §203(c)(5): who is an interested stockholder -/

/-- Is this person an "interested stockholder", with 15% or more? Holdings that go back to 1987 are not looked at. -/
structure InterestedHolder where
  /-- The "person" is the company itself or a subsidiary in which it holds a majority. -/
  companyOrSubsidiary : Bool := false
  /-- Votes of the shares that the person, affiliates and associates own, or may vote or acquire together with others by agreement.
  Leave out those under `canAcquire`, revocable proxies collected in a public solicitation of ten or more persons, and shares tendered to the
  person but not yet accepted. -/
  owned : Nat
  /-- Votes of new shares that they can get from the company, through warrants, options or conversion, now or later. -/
  canAcquire : Nat := 0
  /-- Votes outstanding, without those new shares. -/
  outstanding : Nat
  /-- An affiliate or associate of the company that had 15% at some time in the last three years, or somebody tied to one in this way (see
  `counted-together`). -/
  hadItBefore : Bool := false
  /-- The person came to 15% only through something the company did, such as a buyback. False if they bought their way there, or have
  less than 15%. -/
  onlyByCompany : Option Bool
  /-- If so: they have acquired more shares with a vote for directors since, by purchase, gift or in any other way. Leave out what came from another act of the company that
  they did not cause. -/
  boughtSince : Option Bool := none
  /-- They have 15% of this company only because a merger under §251(g) put it on top of the old one, where they were not an interested stockholder. -/
  onlyByHoldingMerger : Bool := false
deriving DecidableEq, Repr

namespace InterestedHolder
/-- Shares that the person can get count as owned and as outstanding. Nobody else's do. -/
def Fifteen (h : InterestedHolder) : Prop := 0 < h.outstanding ∧ 15 * (h.outstanding + h.canAcquire) ≤ 100 * (h.owned + h.canAcquire)
deriving Decidable
end InterestedHolder

def interestedHolderRules : List (Rule InterestedHolder) := [
  .dec "203c5.outsider" (dgcl "203" "(c)(5)" "other than the corporation and any direct or indirect majority-owned subsidiary of the corporation")
    "The person is not the company itself or one that it owns by majority." (·.companyOrSubsidiary = false),
  .dec "203c5.fifteen" (dgcl "203" "(c)(5)" "is the owner of 15% or more of the outstanding voting stock of the corporation")
    "The person has 15% or more, counting shares they can still acquire, or is close to the company and had 15% in the last three years."
    (fun h => h.Fifteen ∨ h.hadItBefore = true),
  .split "203c5.not-passive" (dgcl "203" "(c)(5)"
      "any person whose ownership of shares in excess of the 15% limitation set forth herein is the result of action taken solely by the corporation")
    "The person did not cross 15% only because of what the company did or, if so, has acquired more since."
    (fun h => h.onlyByCompany = some false ∨ h.boughtSince = some true)
    (fun h => h.onlyByCompany = some true ∧ h.boughtSince = some false) (by rintro h ⟨h1, h2⟩ (h' | h') <;> simp_all),
  .dec "251g.not-by-merger" (dgcl "251" "(g)"
      "any stockholder who immediately prior to the effective time of the merger was not an interested stockholder within the meaning of § 203 of this title shall not solely by reason of the merger become an interested stockholder of the holding company")
    "The person did not reach 15% only because a holding company was put on top of the old corporation." (·.onlyByHoldingMerger = false)
]

/-- Where stock comes from that the holder gets from the company or from a subsidiary (§203(c)(3)(iii)). -/
inductive StockSource where
  /-- Options, warrants or convertible securities that were outstanding before the holder reached 15% (A), or a merger that puts a holding company
  on top (§251(g)) (B). -/
  | olderRightOrHoldingMerger
  /-- A dividend, or rights to stock, given in proportion to all holders of a class of the company's stock (C), also if a subsidiary issues the stock. Or anything else
  that the company itself gives: an exchange offered to all on the same terms (D), a new issue (E). -/
  | company
  /-- A subsidiary gives its own stock or stock of the company, and not as in the two cases above. -/
  | subsidiary
deriving DecidableEq, Repr

/-- What the interested stockholder and the company, or a subsidiary that it holds by majority, do together. The holder includes its affiliates and
associates, for example a company that it formed for the merger (§203(c)(5), see `counted-together`). -/
inductive HolderDeal where
  | mergerWithHolder
  /-- A merger with somebody who is no affiliate or associate of the holder, caused by the holder. `endsProtection`: §203(a) does not apply to the company that is left. -/
  | mergerCausedByHolder (endsProtection : Option Bool)
  /-- Assets go to the holder, by sale, lease, exchange, mortgage, pledge or in any other way. `value`: their market value, with others in the same series.
  `perShare`: the holder gets no more than its part as a stockholder. -/
  | assets (value allAssets allStock : Nat) (perShare : Bool)
  /-- `grows`: the holder's part of a class, or of the votes, gets larger. -/
  | stock (source : StockSource) (grows : Option Bool)
  /-- Anything else that makes the holder's part of a class larger. `harmless`: only by rounding of fractions, or by a buyback that the holder did
  not cause. -/
  | partGrows (harmless : Option Bool)
  /-- A loan, a guarantee or another financial benefit. `perShare`: no more than its part as a stockholder. -/
  | benefit (perShare : Option Bool)
deriving DecidableEq, Repr

/-- Is the deal a "business combination", so that §203 may stop it for three years? Whether §203 applies to the company and the holder: see
`combination`, `takeover-facts` and `interested-holder`. -/
structure CoveredDeal where
  /-- The kind that fits best. -/
  deal : HolderDeal
  /-- The deal does nothing else of this list: apart from what is entered, the holder's part of the stock does not grow, and the holder gets no loan, guarantee,
  pledge or other financial benefit that other stockholders do not get in proportion. One of the kinds is enough, so without this a "no" is not certain. -/
  nothingElse : Option Bool
deriving DecidableEq, Repr

namespace CoveredDeal
def covered (c : CoveredDeal) : Option Bool :=
  match c.deal with
  | .mergerWithHolder => some true
  | .mergerCausedByHolder ends => ends
  | .assets value all stock perShare => some (!perShare && 0 < value && (all ≤ 10 * value || stock ≤ 10 * value))
  | .stock .company grows => grows
  | .stock .subsidiary _ => some true
  -- Paragraph (iii) lets these pass. If the holder's part grows, paragraph (iv) may still cover them: the text does not settle it.
  | .stock .olderRightOrHoldingMerger grows => if grows = some false then some false else none
  | .partGrows harmless => harmless.map (!·)
  | .benefit perShare => perShare.map (!·)
def isMerger (c : CoveredDeal) : Bool := c.deal matches .mergerWithHolder | .mergerCausedByHolder _
def isAssets (c : CoveredDeal) : Bool := c.deal matches .assets ..
def isStock (c : CoveredDeal) : Bool := c.deal matches .stock ..
def isPart (c : CoveredDeal) : Bool := c.deal matches .partGrows _
def isBenefit (c : CoveredDeal) : Bool := c.deal matches .benefit _
end CoveredDeal

def coveredBy (id : String) (cite : Cite) (summary : String) : Rule CoveredDeal :=
  .split id cite summary (·.covered = some true) (fun c => c.covered = some false ∧ c.nothingElse = some true) (fun _ h h' => by simp [h.1] at h')

def coveredDealRules : List (Rule CoveredDeal) := [
  (coveredBy "203c3i.merger" (dgcl "203" "(c)(3)(i)" "Any merger or consolidation of the corporation or any direct or indirect majority-owned subsidiary of the corporation with (A) the interested stockholder")
    "It is a merger with the holder, or one that the holder caused and that ends the protection of §203.").when (·.isMerger = true),
  (coveredBy "203c3ii.assets" (dgcl "203" "(c)(3)(ii)" "which assets have an aggregate market value equal to 10% or more of either the aggregate market value of all the assets")
    "The holder gets assets worth 10% or more of all the assets, or of all the stock, and not just its part as a stockholder.").when (·.isAssets = true),
  (coveredBy "203c3iii.stock" (dgcl "203" "(c)(3)(iii)" "Any transaction which results in the issuance or transfer by the corporation or by any direct or indirect majority-owned subsidiary of the corporation of any stock")
    "The holder gets stock, and none of the exceptions applies.").when (·.isStock = true),
  (coveredBy "203c3iv.part" (dgcl "203" "(c)(3)(iv)" "which has the effect, directly or indirectly, of increasing the proportionate share of the stock of any class or series")
    "The holder's part of the stock grows, and not only by rounding or by a buyback that it did not cause.").when (·.isPart = true),
  (coveredBy "203c3v.benefit" (dgcl "203" "(c)(3)(v)" "Any receipt by the interested stockholder of the benefit, directly or indirectly (except proportionately as a stockholder of such corporation), of any loans")
    "The holder gets a financial benefit that goes beyond its part as a stockholder.").when (·.isBenefit = true)
]

/-- How another person or entity is tied to a stockholder. -/
inductive TieToHolder where
  /-- One controls the other, or a third person controls both: has the power to direct its management, by votes, contract or otherwise. -/
  | control (yes : Option Bool)
  /-- The other has 20% or more of the votes of the holder, or the holder votes 20% of the other without owning them. Control is then presumed.
  `shownOtherwise`: it is proved that there is none, or the votes are held in good faith as an agent, bank, broker, nominee, custodian or trustee for others who
  have no control. If the holder owns the 20%, control does not matter: take `roleOrClassStake`. -/
  | twentyPercent (shownOtherwise : Option Bool)
  /-- The holder is a director, officer or partner of the other, or owns 20% or more of any class of its voting stock. -/
  | roleOrClassStake
  /-- A trust or an estate. `yes`: the holder has at least 20% of the benefit from it, or manages it as trustee or in a similar role. -/
  | trust (yes : Option Bool)
  /-- The holder's spouse, a relative, or a relative of the spouse. -/
  | family (sameHome : Bool)
deriving DecidableEq, Repr

/-- Does the stock of this other person count with that of the holder, as an "affiliate" or "associate"? Shares about which the two have an agreement, on
voting or buying them, count in any case (§203(c)(9)): see `interested-holder`. -/
structure CountedTogether where
  /-- The closest tie. One is enough. -/
  tie : TieToHolder
  /-- The two have none of the other ties in this list. -/
  noOtherTie : Option Bool
deriving DecidableEq, Repr

namespace CountedTogether
def affiliate (c : CountedTogether) : Option Bool :=
  match c.tie with | .control yes => yes | .twentyPercent shown => shown.map (!·) | _ => none
def associate (c : CountedTogether) : Option Bool :=
  match c.tie with | .roleOrClassStake => some true | .trust yes => yes | .family sameHome => some sameHome | _ => none
def byControl (c : CountedTogether) : Bool := c.tie matches .control _ | .twentyPercent _
end CountedTogether

def tiedBy (id : String) (cite : Cite) (summary : String) (tied : CountedTogether → Option Bool) : Rule CountedTogether :=
  .split id cite summary (tied · = some true) (fun c => tied c = some false ∧ c.noOtherTie = some true) (fun _ h h' => by simp [h.1] at h')

def countedTogetherRules : List (Rule CountedTogether) := [
  (tiedBy "203c1.affiliate" (dgcl "203" "(c)(1)" "controls, or is controlled by, or is under common control with, another person")
    "One controls the other, or somebody controls both. With 20% of the votes, control is presumed." (·.affiliate)).when (·.byControl = true),
  (tiedBy "203c2.associate" (dgcl "203" "(c)(2)" "when used to indicate a relationship with any person, means:")
    "The holder has a leading role or a 20% stake in it, or it is the holder's trust or a relative in the same home." (·.associate)).when (·.byControl = false)
]

/-- Somebody passed 15% by accident. Are their deals free from §203 (§203(b)(5))? -/
structure AccidentalHolder where
  /-- They passed 15% inadvertently. -/
  byAccident : Option Bool
  /-- They sold enough to get below 15%, as soon as was practicable. -/
  soldSoon : Option Bool
  /-- Without this accident they would not have been at 15% at any time in the three years before the deal. -/
  neverOtherwise : Option Bool
deriving DecidableEq, Repr

def accidentalHolderRules : List (Rule AccidentalHolder) := [
  .attested "203b5.accident" (dgcl "203" "(b)(5)" "A stockholder becomes an interested stockholder inadvertently")
    "They passed 15% by accident." (·.byAccident),
  .attested "203b5.sold" (dgcl "203" "(b)(5)" "as soon as practicable divests itself of ownership of sufficient shares so that the stockholder ceases to be an interested stockholder")
    "They sold down below 15% as soon as was practicable." (·.soldSoon),
  .attested "203b5.otherwise" (dgcl "203" "(b)(5)" "have been an interested stockholder but for the inadvertent acquisition of ownership")
    "They would not have been at 15% without this accident." (·.neverOtherwise)
]

/-- The kinds of big deals that open the door for a competing one (§203(b)(6)). -/
inductive BigDeal where
  /-- A merger or consolidation of the company that its stockholders vote on. -/
  | merger
  /-- A sale, lease, pledge or other transfer of assets of the company or of a majority-owned subsidiary to anybody but the company or a
  subsidiary that it owns wholly. They are worth
  at least half of all its assets, or half of all its stock. -/
  | halfOfAssets
  /-- An offer to the stockholders for at least half of the voting stock. -/
  | offerForHalf
  | other
deriving DecidableEq, Repr

/-- A big deal with somebody else is pending, and a 15% holder proposes a competing one. Is the competing deal free from §203 (§203(b)(6))? -/
structure CompetingDeal where
  /-- The big deal that was there first. -/
  first : BigDeal
  /-- Day the first deal was announced to the public or, if earlier, day the company told the 15% holders about it. -/
  firstKnown : Event
  /-- Day the 15% holder proposed the competing deal. -/
  proposed : Day
  /-- On that day the first deal was neither completed nor given up. -/
  stillPending : Option Bool
  /-- The other side of the first deal had less than 15% in the last three years. Or it passed 15% with the approval of the board, or while §203 did
  not apply to the company (see `privateThen` in `takeover-facts`). -/
  firstBidderClean : Option Bool
  /-- Directors in office who were there before anybody passed 15% in the last three years, or whom a majority of those directors recommended or
  chose. -/
  olderDirectors : Nat
  /-- How many of them approve the first deal or do not oppose it. -/
  notOpposed : Nat
deriving DecidableEq, Repr

def competingDealRules : List (Rule CompetingDeal) := [
  .dec "203b6.big-deal" (dgcl "203" "(b)(6)" "The proposed transactions referred to in the preceding sentence are limited to")
    "The first deal is a merger with a stockholder vote, a transfer of half the assets, or an offer for half the stock." (·.first ≠ .other),
  -- Within one day nobody can say which came first.
  (Rule.split "203b6.after-news" (dgcl "203" "(b)(6)" "subsequent to the earlier of the public announcement or the notice required hereunder of a proposed transaction")
    "The competing deal was proposed after the first one was announced or notified."
    (fun c => ∃ d ∈ c.firstKnown.day?, d < c.proposed) (fun c => ∀ d ∈ c.firstKnown.day?, c.proposed < d)
    (by
      rintro c h ⟨d, hd, h'⟩
      have := h d hd
      simp only [Day.lt_def] at this h'; omega)).dated (·.firstKnown),
  .attested "203b6.pending" (dgcl "203" "(b)(6)" "The business combination is proposed prior to the consummation or abandonment of")
    "The first deal was still pending then." (·.stillPending),
  .attested "203b6.first-bidder" (dgcl "203" "(b)(6)" "is with or by a person who either was not an interested stockholder during the previous 3 years or who became an interested stockholder with the approval of the corporation’s board of directors")
    "The first bidder was no 15% holder, or became one with the approval of the board." (·.firstBidderClean),
  .dec "203b6.older-directors" (dgcl "203" "(b)(6)" "is approved or not opposed by a majority of the members of the board of directors then in office (but not less than 1) who were directors prior to any person becoming an interested stockholder during the previous 3 years")
    "Most of the directors from before that time, and at least one, support the first deal or do not oppose it."
    (fun c => 1 ≤ c.notOpposed ∧ c.notOpposed ≤ c.olderDirectors ∧ c.olderDirectors < 2 * c.notOpposed)
]

/-- The company plans a merger with a stockholder vote, or a transfer of half its assets. Did it tell its 15% holders in time? Only for a company to which
§203 applies, see `takeover-facts`. -/
structure BigDealNotice where
  /-- Day all 15% holders ("interested stockholders", see `interested-holder`) were told. -/
  holdersTold : Event
  /-- Day the deal was completed, or is to be. -/
  completed : Day
  today : Day
deriving DecidableEq, Repr

def bigDealNoticeDuties : List (Rule BigDealNotice) := [
  (Rule.split "203b6.twenty-days" (dgcl "203" "(b)(6)" "The corporation shall give not less than 20 days’ notice to all interested stockholders prior to the consummation of any of the transactions")
    "The 15% holders were told at least 20 days before the deal is completed."
    (fun n => InTime n.holdersTold ⟨n.completed.n - 20⟩) (fun n => Missed n.holdersTold ⟨n.completed.n - 20⟩ n.today)
    (fun _ h => h.1)).dated (·.holdersTold)
]

/-- Clauses on votes under §203. -/
structure TakeoverClauses where
  /-- The charter or a bylaw raises a vote that §203 itself asks for: to more than two thirds of the stock of the others for a deal with a 15% holder, or to more
  than a majority of all votes for leaving §203. A charter clause of its own on votes for mergers or large holders (§102(b)(4)) is not meant. -/
  asksMoreVotes : Bool
  /-- The stockholders left §203 by a bylaw, and the board later changed that bylaw. -/
  boardChangedOptOut : Bool
deriving DecidableEq, Repr

def takeoverClauseRules : List (Rule TakeoverClauses) := [
  .dec "203d.greater-vote" (dgcl "203" "(d)" "No provision of a certificate of incorporation or bylaw shall require, for any vote of stockholders required by this section, a greater vote of stockholders than that specified in this section.")
    "No clause raises a vote that §203 asks for." (·.asksMoreVotes = false),
  .dec "203b3.board-hands-off" (dgcl "203" "(b)(3)" "A bylaw amendment adopted pursuant to this paragraph shall not be further amended by the board of directors")
    "The board did not change a bylaw by which the stockholders left §203." (·.boardChangedOptOut = false)
]

/-! ## §122: contracts that need a condition -/

/-- §122(18). Can the stockholder enforce this provision against the corporation? A provision that fails the last two rules is
not enforceable "to the extent" it does; the rest of the contract stands. -/
structure StockholderContract where
  board : BoardAct
  /-- The other side owns stock, of record or beneficially, or is about to. -/
  withStockholder : Bool
  /-- The board determined the least that the corporation gets in return. -/
  boardSetConsideration : Bool
  /-- The provision does not contradict the charter. That the charter or the statute gives the board the power to act is no
  contradiction. -/
  fitsCharter : Option Bool
  /-- The same provision could lawfully stand in a charter (leaving aside §115, on where to sue). That the statute gives the board
  the power to act does not make it unlawful. -/
  lawfulInCharter : Option Bool
deriving DecidableEq, Repr

def stockholderContractCore : List (Rule StockholderContract) := [
  .dec "122.contract-parties" (dgcl "122" "(18)"
      "make contracts with 1 or more current or prospective stockholders (or 1 or more beneficial owners of stock), in its or their capacity as such")
    "The other side is a stockholder, or about to become one." (·.withStockholder = true),
  .dec "122.contract-consideration" (dgcl "122" "(18)" "in exchange for such minimum consideration as determined by the board of directors")
    "The board determined what the corporation gets in return." (·.boardSetConsideration = true),
  .attested "122.contract-charter" (dgcl "122" "(18)"
      "no provision of such contract shall be enforceable against the corporation to the extent such contract provision is contrary to the certificate of incorporation")
    "The provision does not contradict the charter." (·.fitsCharter),
  .attested "122.contract-lawful" (dgcl "122" "(18)"
      "would be contrary to the laws of this State (other than § 115 of this title) if included in the certificate of incorporation")
    "The provision could lawfully stand in a charter." (·.lawfulInCharter)
]

def stockholderContractRules : List (Rule StockholderContract) :=
  boardRules.map (·.on StockholderContract.board) ++ stockholderContractCore

/-- §122(13): the corporation guarantees somebody else's debt. -/
structure Guaranty where
  /-- One owns all the stock of the other, directly or indirectly, or the same company owns all of both. -/
  whollyOwnedFamily : Bool
  /-- The guaranty is necessary or convenient to the corporation's own business. -/
  helpsOwnBusiness : Option Bool
deriving DecidableEq, Repr

inductive GiftPurpose where
  /-- The welfare of the public. -/
  | publicWelfare
  | charitable
  | scientific
  | educational
  /-- Help in a war or another national emergency. -/
  | nationalEmergency
  | another
deriving DecidableEq, Repr

inductive InsuredPerson where
  /-- A director, officer or employee of the company. -/
  | insider
  /-- A stockholder who is none of these. `toBuyShares`: the money is meant to buy that person's shares at death. -/
  | stockholderOnly (toBuyShares : Option Bool)
  | another
deriving DecidableEq, Repr

inductive CompanySpending where
  /-- A donation. -/
  | gift (purpose : GiftPurpose)
  /-- A loan to somebody who is not an officer or employee, see `insider-loan` for those. `ownPurpose`: it serves the company's own purposes. -/
  | loan (ownPurpose : Option Bool)
  /-- Insurance on somebody's life. `paysCompany`: the money goes to the company. -/
  | lifeInsurance (insured : InsuredPerson) (paysCompany : Bool)
deriving DecidableEq, Repr

/-- The company gives money away, lends it, or insures somebody's life. Does the law name this among its powers? A no is not possible: another power
may cover it. Who decides is for `business-decision`. How much is reasonable is not checked. -/
structure SpendingPower where
  spending : CompanySpending
deriving DecidableEq, Repr

def spendingPowerRules : List (Rule SpendingPower) := [
  .split "122.donation" (dgcl "122" "(9)" "Make donations for the public welfare or for charitable, scientific or educational purposes")
    "A gift is for the public, a charity, science, education, or help in a national emergency." (·.spending ≠ .gift .another),
  .split "122.lending" (dgcl "122" "(14)" "Lend money for its corporate purposes")
    "A loan serves the company's own purposes." (fun s => s.spending ≠ .loan none ∧ s.spending ≠ .loan (some false)),
  .confirmed "122.life-insurance" (dgcl "122" "(16)"
      "Provide insurance for its benefit on the life of any of its directors, officers or employees, or on the life of any stockholder for the purpose of acquiring at such stockholder’s death shares of its stock owned by such stockholder")
    "Life insurance pays the company, and covers a director, officer or employee, or a stockholder whose shares it is meant to buy at death."
    (fun s => match s.spending with
      | .lifeInsurance .insider paysCompany => some paysCompany
      | .lifeInsurance (.stockholderOnly toBuyShares) paysCompany => toBuyShares.map (· && paysCompany)
      | .lifeInsurance .another _ => some false
      | _ => some true)
]

/-- §122(17): investors and directors may keep opportunities for themselves. -/
structure OpportunityWaiver where
  inCharter : Bool
  /-- If it is not in the charter: the act of the board. -/
  board : Option BoardAct
  /-- It names particular opportunities, or classes or categories of them, rather than all. -/
  specified : Option Bool
deriving DecidableEq, Repr

def guarantyRules : List (Rule Guaranty) := [
  .split "122.guaranty" (dgcl "122" "(13)"
      "make other contracts of guaranty and suretyship which are necessary or convenient to the conduct, promotion or attainment of the business of the contracting corporation")
    "The debtor is a wholly owned parent, subsidiary or sister company, or the guaranty serves the corporation's own business."
    (fun g => g.whollyOwnedFamily = true ∨ g.helpsOwnBusiness = some true)
    (fun g => g.whollyOwnedFamily = false ∧ g.helpsOwnBusiness = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)
]

def opportunityWaiverCore : List (Rule OpportunityWaiver) := [
  .dec "122.opportunity-source" (dgcl "122" "(17)" "Renounce, in its certificate of incorporation or by action of its board of directors")
    "The waiver is in the charter or was decided by the board." (fun w => w.inCharter = true ∨ w.board.isSome = true),
  .attested "122.opportunity-specified" (dgcl "122" "(17)"
      "specified business opportunities or specified classes or categories of business opportunities")
    "The waiver says which opportunities, or which kinds of them, it covers." (·.specified)
]

def opportunityWaiverRules : List (Rule OpportunityWaiver) :=
  boardRules.map (fun r => (r.onSome OpportunityWaiver.board).when (·.inCharter = false)) ++ opportunityWaiverCore

/-! ## §124(1): compensation for a cancelled contract -/

inductive CancelledClaim where
  /-- Money spent, or other harm that comes from the cancellation. -/
  | loss
  /-- The profit that performing the contract would have brought. -/
  | expectedProfit
deriving DecidableEq, Repr

/-- A court cancelled a contract because the company had no power to make it, in a stockholder's lawsuit (§124(1)). Can a party get this from the
court as compensation? Whether the court may cancel at all is for `contract-cancellation`. -/
structure CancelledContract where
  claim : CancelledClaim
deriving DecidableEq, Repr

def cancelledContractRules : List (Rule CancelledContract) := [
  .split "124.compensation" (dgcl "124" "(1)"
      "anticipated profits to be derived from the performance of the contract shall not be awarded by the court as a loss or damage sustained")
    "The court may allow fair compensation for a loss, but never the profit that was expected."
    (fun _ => False) (·.claim = .expectedProfit) (fun _ _ h => h)
]

end GovLean.US.DE
