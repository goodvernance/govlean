import GovLean.US.DE.DGCL.Issuance
import GovLean.US.DE.DGCL.S242

/-!
# §§151-174, 243, 244: classes of stock, capital, buybacks and dividends

Two questions lead this file. Can the company buy back a departing founder's shares (`buybackRules`)? Can it pay a
dividend (`dividendRules`)? Both turn on one number, the surplus: assets, less debts, less capital.

All money here is in 1/10000 of a dollar, totals included, because a total is compared with a price per share.
`CapitalPosition.ofDollars` converts.

Outside this file: contracts that give or limit the right to buy, tax, securities law, and creditors' law. A payment
that leaves the company unable to pay its debts can be undone under creditors' law even where these rules are met.
-/

namespace GovLean.US.DE

/-! ## Surplus -/

/-- The company's position just before the act. -/
structure CapitalPosition where
  /-- Enter every amount of the form in one and the same unit, the price per share included. If a price has cents, enter all of them in
  cents. -/
  assets : Nat
  /-- All debts. Capital and surplus are not debts (§154). -/
  liabilities : Nat
  /-- The capital account: usually par value times shares issued, see `CapitalDecision.default`. -/
  capital : Nat
  /-- The board compared these figures with what the assets and debts are really worth. The statute does not say how
  to value them; the courts do, see `figuresChecked` in `Rulings.lean`. -/
  checked : Option Bool
deriving DecidableEq, Repr

namespace CapitalPosition

/-- The same, entered in whole dollars. -/
def ofDollars (assets liabilities capital : Nat) (checked : Option Bool) : CapitalPosition :=
  ⟨assets * 10000, liabilities * 10000, capital * 10000, checked⟩

/-- Net assets over capital, or 0. -/
def surplus (p : CapitalPosition) : Nat := p.assets - (p.liabilities + p.capital)

/-- After `cost` is paid out, the net assets still cover the capital. -/
def Covers (p : CapitalPosition) (cost : Nat) : Prop := p.liabilities + p.capital + cost ≤ p.assets
deriving Decidable

/-- Paying something out keeps the capital whole exactly when it comes out of surplus. -/
theorem covers_iff {p : CapitalPosition} {cost : Nat} (h : 0 < cost) : p.Covers cost ↔ cost ≤ p.surplus := by
  unfold Covers surplus; omega

end CapitalPosition

/-! ## §160(a), §151(b): the company buys back or redeems its shares -/

/-- What the charter, or the board resolution that created the series, says about redemption. -/
structure RedemptionTerms where
  /-- It makes these shares redeemable, and says when and at what price. -/
  stated : Bool
  /-- The price per share it gives for that day. -/
  price : Nat
  /-- First day it allows the redemption. If an event triggers it, the day of the event. -/
  opens : Day
  /-- Last day, if there is one. -/
  closes : Option Day := none
  /-- Shares with full voting power that are still outstanding right afterwards. -/
  votingSharesLeft : Nat
  /-- One of the two exceptions of §151(b) covers it: a registered investment company, or a redemption needed to keep or
  get back a government license or franchise, or the membership of a national securities exchange, that depends on who the
  holders are. -/
  excepted : Option Bool := some false
  /-- The company chose to redeem. False if the holder asked for it, or an event that the terms name set it off. -/
  companyChose : Option Bool := none
deriving DecidableEq, Repr

inductive BuybackKind where
  /-- The holder agreed to sell, now or in an earlier contract such as a vesting agreement. -/
  | purchase
  /-- The terms of the shares themselves force or allow it. -/
  | redemption (t : RedemptionTerms)
deriving DecidableEq, Repr

structure ShareBuyback where
  /-- The board's approval of the purchase or redemption, or of the contract that gives the right to buy. If the board did
  nothing because the terms of the shares force the redemption, a meeting with 0 present. -/
  board : BoardAct
  on : Day
  kind : BuybackKind
  shares : Nat
  /-- Paid per share in cash, property or a note, in the same unit as `position`: if the price is $0.22, enter 22 and all assets, debts
  and capital in cents. 0 if the holder only gets other shares of the company, or nothing. -/
  price : Nat
  /-- On the day of payment. If the company pays with a note, on the day it handed over the note. -/
  position : CapitalPosition
  /-- These shares come ahead of another class when assets are distributed (typically preferred stock). -/
  preferred : Bool
  /-- Some shares with such a preference are outstanding. -/
  preferredOutstanding : Bool
  /-- The board resolved to retire the shares once acquired, and to reduce the capital. -/
  retired : Bool := false
  /-- Capital that these shares represent, plus capital not assigned to any class (§244(a)(2)). -/
  freedCapital : Nat := 0
  /-- If the company has a right to redeem these shares now: the price per share. -/
  callPrice : Option Nat := none
  /-- The charter allows it. Preferred stock often comes with a veto on buybacks, so somebody has to look. -/
  charterAllows : Option Bool
  /-- After the payment the company can still pay its debts when they fall due. A surplus does not prove it. -/
  staysSolvent : Option Bool := none
deriving DecidableEq, Repr

namespace ShareBuyback

def cost (b : ShareBuyback) : Nat := b.shares * b.price

def terms? (b : ShareBuyback) : Option RedemptionTerms :=
  match b.kind with
  | .purchase => none
  | .redemption t => some t

/-- A purchase, or a redemption that the company chose, is an act of the board. If the holder or an event forces it, the
statute does not say what the board must still do: a gap. -/
def boardNeeded (b : ShareBuyback) : Option Bool :=
  match b.terms? with
  | none => some true
  | some t => if t.companyChose = some true then some true else none

/-- The exception in (a)(1): these shares may be paid for out of capital. -/
def MayUseCapital (b : ShareBuyback) : Prop :=
  (b.preferred = true ∨ b.preferredOutstanding = false) ∧ b.retired = true
deriving Decidable

/-- Under the exception, the price fits into the surplus and the capital that the retired shares free up. -/
def FitsFreedCapital (b : ShareBuyback) : Prop :=
  b.position.liabilities + b.cost ≤ b.position.assets ∧
    b.position.liabilities + b.position.capital + b.cost ≤ b.position.assets + b.freedCapital
deriving Decidable

def FundsOk (b : ShareBuyback) : Prop :=
  b.cost = 0 ∨ b.position.Covers b.cost ∨ (b.MayUseCapital ∧ b.FitsFreedCapital)
deriving Decidable

/-- Certainly unlawful, on checked figures: the price eats into capital and the exception does not apply, or the price is
more than everything left after the debts, so that no capital remains to pay it from. In between, under the exception,
the statute does not say whether other shares' capital may be used: a gap. -/
def FundsShort (b : ShareBuyback) : Prop :=
  b.position.checked = some true ∧ b.cost ≠ 0 ∧ ¬ b.position.Covers b.cost ∧
    (¬ b.MayUseCapital ∨ b.position.assets < b.position.liabilities + b.cost)
deriving Decidable

theorem funds_exclusive (b : ShareBuyback) (h : b.FundsShort) : ¬ b.FundsOk := by
  obtain ⟨_, h0, hc, h⟩ := h
  rintro (h' | h' | ⟨hm, hf, _⟩)
  · exact h0 h'
  · exact hc h'
  · rcases h with h | h
    · exact h hm
    · omega

end ShareBuyback

def buybackCore : List (Rule ShareBuyback) := [
  .split "160a1.capital" (dgcl "160" "(a)(1)"
      "when the capital of the corporation is impaired or when such purchase or redemption would cause any impairment of the capital of the corporation")
    "The company paid out of surplus, or out of the capital of the shares themselves where the law allows that."
    (·.FundsOk) (·.FundsShort) ShareBuyback.funds_exclusive,
  (Rule.dec "160a2.call-price" (dgcl "160" "(a)(2)"
      "Purchase, for more than the price at which they may then be redeemed, any of its shares which are redeemable at the option of the corporation")
    "If the company could redeem the shares, it did not buy them for more than the redemption price."
    (fun b => ∀ c ∈ b.callPrice, b.price ≤ c)).when (·.terms? = none),
  .dec "160a3.redeemable" (dgcl "160" "(a)(3)a."
      "redeem any of its shares, unless their redemption is authorized by § 151(b) of this title and then only in accordance with such section and the certificate of incorporation")
    "A redemption is provided for in the charter or in the board resolution that created the series."
    (fun b => ∀ t ∈ b.terms?, t.stated = true),
  (Rule.dec "151b.redemption-terms" (dgcl "151" "(b)"
      "at such time or times, price or prices, or rate or rates, and with such adjustments, as shall be stated in the certificate of incorporation or in the resolution or resolutions providing for the issue of such stock")
    "A redemption is made at the time and price stated."
    (fun b => ∀ t ∈ b.terms?, b.price = t.price ∧ t.opens ≤ b.on ∧ ∀ d ∈ t.closes, b.on ≤ d)),
  .split "151b.voting-stock-left" (dgcl "151" "(b)"
      "immediately following any such redemption the corporation shall have outstanding 1 or more shares of 1 or more classes or series of stock, which share, or shares together, shall have full voting powers")
    "After a redemption, at least one share with full voting power is still outstanding."
    (fun b => ∀ t ∈ b.terms?, 0 < t.votingSharesLeft ∨ t.excepted = some true)
    (fun b => ∃ t ∈ b.terms?, t.votingSharesLeft = 0 ∧ t.excepted = some false)
    (fun _ ⟨t, ht, h0, he⟩ h => by have := h t ht; simp [h0, he] at this),
  .attested "102b1.buyback-charter" (dgcl "102" "(b)(1)"
      "any provision creating, defining, limiting and regulating the powers of the corporation, the directors, and the stockholders, or any class of the stockholders")
    "Someone read the charter, and nothing in it stops the buyback, such as a veto of the preferred stock."
    (·.charterAllows)
]

def buybackRules : List (Rule ShareBuyback) := 
  boardRules.map (fun r => (r.on ShareBuyback.board).whenKnown ShareBuyback.boardNeeded) ++ buybackCore

/-! ## §160(a)(3)b: a corporation without stock takes memberships back -/

/-- Not checked: whether the company can afford it. The exception that lets a company pay out of capital is not for corporations without stock
(§160(a)(1)). -/
structure MembershipRedemption where
  /-- The membership gives a share of the profits and losses, or a right to receive assets. In a nonprofit it gives neither, and this rule says nothing. -/
  membershipInterest : Option Bool
  /-- The charter lets the company redeem memberships. A bylaw is not enough. -/
  charterAllows : Option Bool
  /-- It was done at the time, for the price and in the way that the charter says. -/
  asCharterSays : Option Bool
deriving DecidableEq, Repr

def membershipRedemptionRules : List (Rule MembershipRedemption) := [
  .confirmed "160a3b.interest" (dgcl "114" "(d)(2)" "a member’s share of the profits and losses of a nonstock corporation, or a member’s right to receive distributions of the nonstock corporation’s assets")
    "The memberships are membership interests: they give a share of the profits or of the assets." (·.membershipInterest),
  (Rule.attested "160a3b.charter" (dgcl "160" "(a)(3)b." "redeem any of its membership interests, unless their redemption is authorized by the certificate of incorporation")
    "The charter lets the company redeem memberships." (·.charterAllows)).whenKnown (·.membershipInterest),
  (Rule.attested "160a3b.as-charter" (dgcl "160" "(a)(3)b." "and then only in accordance with the certificate of incorporation")
    "They are redeemed the way the charter says." (·.asCharterSays)).whenKnown (·.membershipInterest)
]

/-! ## §160(c), (d): shares that do not vote

`Meetings.lean` adds up eligible votes once it is known who controls whom. These rules test a list of holders against
the statute's own test of control. -/

/-- Who holds a block of shares, seen from the company whose stockholders vote. Holdings are direct and indirect. -/
inductive BlockHolder where
  | other
  | company
  /-- Another corporation: votes to elect its directors that our company holds, out of how many. `controlled`: our company
  controls it in some other way. -/
  | corporation (held total : Nat) (controlled : Option Bool)
  /-- An LLC, a partnership, a trust: the same with its voting power. -/
  | entity (held total : Nat) (controlled : Option Bool)
deriving DecidableEq, Repr

/-- Does (c) let the holder vote? `none`: a corporation that is controlled without a majority. Paragraph (2) asks for
a majority, and it is unclear whether "any other entity" in (3) takes in corporations. -/
def BlockHolder.mayVote : BlockHolder → Option Bool
  | .other => some true
  | .company => some false
  | .corporation held total controlled =>
      if total < 2 * held then some false else if controlled = some false then some true else none
  | .entity held total controlled =>
      if total < 2 * held then some false else controlled.map (!·)

structure HeldBlock where
  holder : BlockHolder
  /-- The votes were counted, for the result or for the quorum. -/
  counted : Bool
  /-- The holder took part: voted, was present, sent a valid proxy (see the check `proxy-vote`) or signed a valid consent. An
  expired proxy does not count. For shares that were counted, leave it out only if the holder took part. -/
  tookPart : Option Bool := none
  /-- Held as a fiduciary for somebody else. Leave it out only if the holder holds the shares for itself. -/
  fiduciary : Bool := false
  /-- For shares called for redemption: day the notice went out. -/
  redemptionNotice : Event := .never
  /-- Day the money to redeem them was irrevocably set aside. -/
  redemptionMoney : Event := .never
deriving DecidableEq, Repr

/-- Section (c) saves the right of "any corporation" to vote as a fiduciary. Whether that covers an LLC or a trust that our
company controls is unclear: `none`. -/
def HeldBlock.mayVote (b : HeldBlock) : Option Bool :=
  match b.fiduciary, b.holder with
  | true, .entity .. => if b.holder.mayVote = some true then some true else none
  | true, _ => some true
  | false, h => h.mayVote

/-- A count of votes on one day. List only shares that carry a vote on the matter. Shares for which an appraisal was demanded carry none once the
deal has taken effect (§262(k), see `shares-under-appraisal`). -/
structure HeldVoteCount where
  day : Day
  blocks : List HeldBlock
deriving DecidableEq, Repr

/-- Called for redemption, and paid for, by the day of the vote. -/
def HeldBlock.CalledBy (b : HeldBlock) (day : Day) : Prop :=
  (∃ n ∈ b.redemptionNotice.day?, n ≤ day) ∧ ∃ m ∈ b.redemptionMoney.day?, m ≤ day
deriving Decidable
/-- Nobody knows whether these shares were called and paid for. -/
def HeldBlock.CallUnknown (b : HeldBlock) : Prop :=
  b.redemptionNotice ≠ .never ∧ b.redemptionMoney ≠ .never ∧ (b.redemptionNotice = .unknown ∨ b.redemptionMoney = .unknown)
deriving Decidable

def heldVoteRules : List (Rule HeldVoteCount) := [
  .split "160c.own-shares" (dgcl "160" "(c)"
      "Shares of a corporation’s capital stock shall neither be entitled to vote nor be counted for quorum purposes if such shares belong to:")
    "Shares held by the company, or by a business it controls, were not counted."
    (fun v => ∀ b ∈ v.blocks, b.counted = true → b.mayVote = some true)
    (fun v => ∃ b ∈ v.blocks, b.counted = true ∧ b.mayVote = some false)
    (fun _ ⟨b, hb, hc, hm⟩ h => by have := h b hb hc; simp [hm] at this),
  (Rule.dec "160d.called-shares" (dgcl "160" "(d)"
      "Shares which have been called for redemption shall not be deemed to be outstanding shares for the purpose of voting or determining the total number of shares entitled to vote on any matter on and after the date on which notice of redemption has been sent to holders thereof and a sum sufficient to redeem such shares has been irrevocably deposited or set aside")
    "Shares called for redemption were not counted once notice was sent and the money set aside."
    (fun v => ∀ b ∈ v.blocks, b.counted = true → ¬ b.CalledBy v.day)).dated (fun v => if ∃ b ∈ v.blocks, b.counted = true ∧ b.CallUnknown then .unknown else .never),
  (Rule.split "212a.nobody-left-out" (dgcl "212" "(a)"
      "each stockholder shall be entitled to 1 vote for each share of capital stock held by such stockholder")
    "All other shares whose holders took part were counted."
    (fun v => ∀ b ∈ v.blocks, b.counted = false → b.CalledBy v.day ∨ b.mayVote = some false ∨ b.tookPart = some false)
    (fun v => ∃ b ∈ v.blocks, b.counted = false ∧ ¬ b.CalledBy v.day ∧ b.mayVote = some true ∧ b.tookPart = some true)
    (fun _ ⟨b, hb, hc, hn, hm, ht⟩ h => by have := h b hb hc; simp [hm, hn, ht] at this)).dated (fun v => if ∃ b ∈ v.blocks, b.counted = false ∧ b.CallUnknown then .unknown else .never),
  .split "216.took-part" (dgcl "216" "(1)" "present in person or represented by proxy")
    "No shares were counted whose holder took no part. If some were, that is left to counsel: there may be a proxy that nobody noted."
    (fun v => ∀ b ∈ v.blocks, b.counted = true → b.tookPart ≠ some false)
]

/-! ## §§170, 173, 151(c), 156: dividends -/

inductive DividendForm where
  /-- Cash, property or the company's own notes, by total value. -/
  | paidOut (amount : Nat)
  /-- New shares. `par`: their total par value, 0 if they have none. `named`: the amount that the board resolved to treat
  as capital. `unissued`: authorized shares not yet issued. `committed`: those already promised to others. -/
  | newShares (shares par : Nat) (named : Option Nat) (unissued committed : Nat)
  /-- A stock split: more shares, and nothing moves to capital. -/
  | split (shares unissued committed : Nat)
deriving DecidableEq, Repr

/-- A dividend on a class in which some shares are only partly paid. -/
structure PartlyPaidShare where
  /-- Paid so far on each share, and the full price. Give the four amounts here in cents: a difference of one unit counts as rounding. -/
  paid : Nat
  price : Nat
  /-- Dividend on a fully paid share, and on a partly paid one. In a stock split: the new shares that each gets. -/
  onFull : Nat
  onPartly : Nat
deriving DecidableEq, Repr

/-- The dividend follows the percentage paid, give or take the rounding of one unit. -/
def PartlyPaidShare.InProportion (s : PartlyPaidShare) : Prop :=
  s.onPartly * s.price < s.onFull * s.paid + s.price ∧ s.onFull * s.paid < s.onPartly * s.price + s.price
deriving Decidable

structure DividendDeclaration where
  board : BoardAct
  declared : Day
  paid : Day
  form : DividendForm
  /-- On the day the board declared the dividend or, if it is paid in the company's own notes, the day they were handed over.
  Not checked here: a surplus that is lost between the declaration and the payment. -/
  position : CapitalPosition
  /-- Net profits of the fiscal year of the declaration plus those of the year before, less what was already paid out of
  them. Count a year with a loss as 0. Matters only if the surplus is too small. A company that uses up an asset such as a mine, a well or a patent, or that
  mainly sells off particular assets, may leave out their depletion (§170(b)). No other company may. -/
  netProfits : Option Nat := none
  /-- Capital represented by the outstanding shares that come first when assets are distributed. Leave it out only if there
  are no such shares. -/
  preferredCapital : Nat := 0
  /-- Dividends that other shares must get first, and that were neither paid nor set aside. Leave it out only if nothing
  is owed. -/
  preferredOwed : Nat := 0
  /-- Shares of the same class that are not fully paid. Leave it out only if there are none. -/
  partlyPaid : Option PartlyPaidShare := none
  /-- The charter allows it: preferred stock often comes with a veto. -/
  charterAllows : Option Bool
deriving DecidableEq, Repr

namespace DividendDeclaration

/-- §173 tells a split apart from "payment of a dividend". -/
def isSplit (d : DividendDeclaration) : Bool := d.form matches .split ..

/-- What the dividend takes out of surplus. New shares take the amount that becomes capital. -/
def charge (d : DividendDeclaration) : Nat :=
  match d.form with
  | .paidOut amount => amount
  | .newShares _ _ named _ _ => named.getD 0
  | .split .. => 0

/-- No surplus at all. Only then does (a)(2) open the net profits. -/
def NoSurplus (d : DividendDeclaration) : Prop := d.position.assets ≤ d.position.liabilities + d.position.capital
deriving Decidable

/-- Paid out of profits. The section does not ask whether the debts are still covered afterwards. Laws that protect creditors do, but they are
outside this chapter. -/
def FromProfits (d : DividendDeclaration) : Prop := ∃ n ∈ d.netProfits, d.NoSurplus ∧ d.charge ≤ n
deriving Decidable

def FundsOk (d : DividendDeclaration) : Prop := d.charge = 0 ∨ d.position.Covers d.charge ∨ d.FromProfits
deriving Decidable

/-- Certainly unlawful, on checked figures: surplus and profits together are too small. If only the two together are
enough, that is a gap: (a)(2) speaks of a company with no surplus. So are profits that are not known. -/
def FundsShort (d : DividendDeclaration) : Prop :=
  d.position.checked = some true ∧ d.netProfits.isSome ∧
    d.position.surplus + d.netProfits.getD 0 < d.charge
deriving Decidable

theorem funds_exclusive (d : DividendDeclaration) (h : d.FundsShort) : ¬ d.FundsOk := by
  obtain ⟨_, _, h⟩ := h
  rintro (h' | h' | ⟨n, hn, _, h'⟩)
  · omega
  · unfold CapitalPosition.Covers at h'; unfold CapitalPosition.surplus at h; omega
  · rw [Option.mem_def.mp hn] at h; simp only [Option.getD_some] at h; omega

/-- The capital behind the preferred stock is whole before the dividend, or profits are not touched. The statute speaks of capital already
diminished, not of a dividend that would itself eat into it. -/
def PreferredWhole (d : DividendDeclaration) : Prop :=
  d.charge = 0 ∨ d.position.Covers d.charge ∨ d.preferredCapital = 0 ∨
    d.position.liabilities + d.preferredCapital ≤ d.position.assets
deriving Decidable
def PreferredDiminished (d : DividendDeclaration) : Prop :=
  d.position.checked = some true ∧ d.charge ≠ 0 ∧ ¬ d.position.Covers d.charge ∧ d.preferredCapital ≠ 0 ∧
    d.position.assets < d.position.liabilities + d.preferredCapital
deriving Decidable

theorem preferred_exclusive (d : DividendDeclaration) (h : d.PreferredDiminished) : ¬ d.PreferredWhole := by
  obtain ⟨_, h0, hc, hp, h⟩ := h
  rintro (h' | h' | h' | h')
  · exact h0 h'
  · exact hc h'
  · exact hp h'
  · omega

/-- §156 speaks of a dividend. A split divides every share, so the same number for each is fine; anything else is a gap. -/
def PartlyPaidTreated (d : DividendDeclaration) : Prop :=
  ∀ s ∈ d.partlyPaid, if d.isSplit then s.onPartly = s.onFull else s.InProportion
deriving Decidable

/-- The board named an amount of capital for new shares, and it is at least their par value. -/
def CapitalNamed (d : DividendDeclaration) : Prop :=
  match d.form with
  | .newShares _ par named _ _ => ∃ c ∈ named, par ≤ c
  | _ => True
instance (d : DividendDeclaration) : Decidable d.CapitalNamed := by unfold CapitalNamed; split <;> infer_instance

/-- `(new shares, authorized but unissued, promised to others)`. -/
def newShares? (d : DividendDeclaration) : Option (Nat × Nat × Nat) :=
  match d.form with
  | .paidOut _ => none
  | .newShares n _ _ u c => some (n, u, c)
  | .split n u c => some (n, u, c)

end DividendDeclaration

def dividendCore : List (Rule DividendDeclaration) := [
  .dec "170a.declared-first" (dgcl "170" "(a)" "may declare and pay dividends upon the shares of its capital stock")
    "The board declared the dividend before it was paid." (fun d => d.declared ≤ d.paid),
  .attested "170a.charter" (dgcl "170" "(a)" "subject to any restrictions contained in its certificate of incorporation")
    "Someone read the charter, and nothing in it stops the dividend, such as a veto of the preferred stock."
    (·.charterAllows),
  .split "170a.funds" (dgcl "170" "(a)"
      "In case there shall be no such surplus, out of its net profits for the fiscal year in which the dividend is declared and/or the preceding fiscal year.")
    "The dividend came out of surplus or, if there was none, out of the net profits of this fiscal year and the one before."
    (·.FundsOk) (·.FundsShort) DividendDeclaration.funds_exclusive,
  .split "170a.preferred-capital" (dgcl "170" "(a)"
      "shall not declare and pay out of such net profits any dividends upon any shares of any classes of its capital stock until the deficiency in the amount of capital represented by the issued and outstanding stock of all classes having a preference upon the distribution of assets shall have been repaired")
    "A dividend out of profits was paid only while the capital behind the preferred stock was whole."
    (·.PreferredWhole) (·.PreferredDiminished) DividendDeclaration.preferred_exclusive,
  (Rule.dec "151c.preferred-first" (dgcl "151" "(c)"
      "When dividends upon the preferred and special stocks, if any, to the extent of the preference to which such stocks are entitled, shall have been paid or declared and set apart for payment, a dividend on the remaining class or classes or series of stock may then be paid")
    "Shares with a prior right to dividends got theirs first, or the money was set aside. A stock split is not a dividend (compare §173)."
    (·.preferredOwed = 0)).when (·.isSplit = false),
  .split "156.partly-paid-dividend" (dgcl "156" ""
      "Upon the declaration of any dividend on fully paid shares, the corporation shall declare a dividend upon partly paid shares of the same class, but only upon the basis of the percentage of the consideration actually paid thereon.")
    "Partly paid shares of the same class got a dividend in proportion to what was paid on them. A stock split that treats them differently is left to counsel."
    (·.PartlyPaidTreated) (fun d => d.isSplit = false ∧ ¬ d.PartlyPaidTreated) (fun _ h => h.2),
  .dec "173.capital-named" (dgcl "173" ""
      "the board of directors shall, by resolution, direct that there be designated as capital in respect of such shares an amount which is not less than the aggregate par value of par value shares being declared as a dividend")
    "For a dividend in new shares, the board resolved how much becomes capital: at least their total par value."
    (·.CapitalNamed),
  .split "161.dividend-shares" (dgcl "161" ""
      "issue or take subscriptions for additional shares of its capital stock up to the amount authorized in its certificate of incorporation")
    "The new shares fit within the authorized shares. If they fit only by using shares promised to others, that is left to counsel."
    (fun d => ∀ s ∈ d.newShares?, s.1 + s.2.2 ≤ s.2.1) (fun d => ∃ s ∈ d.newShares?, s.2.1 < s.1)
    (fun _ ⟨s, hs, h⟩ h' => by have := h' s hs; omega)
]

def dividendRules : List (Rule DividendDeclaration) :=
  boardRules.map (·.on DividendDeclaration.board) ++ dividendCore

/-- No buyback for money passes when the company has no surplus, unless the shares are retired and capital reduced. -/
theorem no_surplus_no_buyback {b : ShareBuyback} (hs : b.position.surplus = 0) (hc : b.cost ≠ 0)
    (hr : b.retired = false) : ¬ Lawful buybackCore b := by
  intro h
  have h1 : b.FundsOk := h _ (List.mem_cons_self ..)
  rcases h1 with h1 | h1 | ⟨⟨_, h1⟩, _⟩
  · exact hc h1
  · exact absurd ((CapitalPosition.covers_iff (Nat.pos_of_ne_zero hc)).mp h1) (by omega)
  · simp [hr] at h1

/-- No lawful buyback leaves the company owing more than it has, whatever the shares and however they are retired. -/
theorem buyback_leaves_debts_covered {b : ShareBuyback} (h : Lawful buybackCore b) (hc : b.cost ≠ 0) :
    b.position.liabilities + b.cost ≤ b.position.assets := by
  have h1 : b.FundsOk := h _ (List.mem_cons_self ..)
  rcases h1 with h1 | h1 | ⟨_, h1, _⟩
  · exact absurd h1 hc
  · unfold CapitalPosition.Covers at h1; omega
  · exact h1

/-- A dividend is never more than the surplus or, failing that, the net profits of two years. -/
theorem dividend_at_most_surplus_or_profits {d : DividendDeclaration} (h : Lawful dividendCore d) :
    d.charge ≤ max d.position.surplus (d.netProfits.getD 0) := by
  have h1 : d.FundsOk :=
    h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rcases h1 with h1 | h1 | ⟨n, hn, _, h1⟩
  · omega
  · unfold CapitalPosition.Covers at h1; unfold CapitalPosition.surplus; omega
  · rw [Option.mem_def.mp hn, Option.getD_some]; omega

/-! ## §§172, 174: claims against directors for an unlawful payment

`valid` here means that the claim stands. Start from a dividend or a buyback that the rules above found unlawful. -/

inductive DirectorStance where
  | tookPart
  /-- Was away or voted no. `recorded`: had the dissent entered in the minutes at the time, or immediately on hearing of
  the payment. -/
  | awayOrAgainst (recorded : Option Bool)
deriving DecidableEq, Repr

structure DirectorPayoutClaim where
  paid : Day
  claimed : Day
  /-- The part of the payment that was unlawful, and what is claimed, both without interest. -/
  unlawful : Nat
  amount : Nat
  stance : DirectorStance
  /-- The violation was willful or negligent. -/
  careless : Option Bool
  /-- The director relied in good faith on the company's records, or on what its officers, its employees, a board committee or an outsider reported. An
  outsider counts only if chosen with reasonable care, and if the director reasonably believed that the matter was within that person's field: see `reliance`. -/
  reliedInGoodFaith : Option Bool
  /-- Creditors bring the claim, not the company. -/
  byCreditors : Bool
  /-- The company is dissolved or insolvent. -/
  dissolvedOrInsolvent : Bool
deriving DecidableEq, Repr

def directorPayoutRules : List (Rule DirectorPayoutClaim) := [
  .attested "174a.fault" (dgcl "174" "(a)" "In case of any wilful or negligent violation of § 160 or § 173 of this title")
    "The directors broke the rule on purpose or through negligence." (·.careless),
  .dec "174a.six-years" (dgcl "174" "(a)"
      "at any time within 6 years after paying such unlawful dividend or after such unlawful stock purchase or redemption")
    "The claim came within six years after the payment."
    (fun c => c.paid ≤ c.claimed ∧ c.claimed ≤ c.paid.addYears 6),
  .dec "174a.amount" (dgcl "174" "(a)"
      "to the full amount of the dividend unlawfully paid, or to the full amount unlawfully paid for the purchase or redemption of the corporation’s stock")
    "The claim is for no more than what was unlawfully paid, interest aside." (fun c => c.amount ≤ c.unlawful),
  .dec "174a.creditors" (dgcl "174" "(a)" "to its creditors in the event of its dissolution or insolvency")
    "Creditors claim only if the company is dissolved or insolvent."
    (fun c => c.byCreditors = true → c.dissolvedOrInsolvent = true),
  .split "174a.no-dissent" (dgcl "174" "(a)"
      "may be exonerated from such liability by causing his or her dissent to be entered on the books containing the minutes of the proceedings of the directors at the time the same was done, or immediately after such director has notice of the same")
    "The director took part, or was away or against and did not have a dissent recorded in time."
    (fun c => c.stance = .tookPart ∨ c.stance = .awayOrAgainst (some false))
    (fun c => c.stance = .awayOrAgainst (some true)) (fun _ h h' => by simp [h] at h'),
  .attested "172.no-reliance" (dgcl "172" ""
      "shall be fully protected in relying in good faith upon the records of the corporation and upon such information, opinions, reports or statements presented to the corporation")
    "The director did not rely in good faith on the company's records, its officers or a well-chosen expert."
    (·.reliedInGoodFaith.map (!·))
]

/-- A director had to pay for an unlawful dividend or buyback (see `director-payout-claim`). May that director ask another director for a part?
How large a part, the statute does not say. -/
structure DirectorContribution where
  /-- The claim against the director who asks succeeded, under §174. -/
  heldLiable : Bool
  /-- The other director voted for the payment or agreed to it. -/
  otherConcurred : Option Bool
deriving DecidableEq, Repr

def directorContributionRules : List (Rule DirectorContribution) := [
  .dec "174b.held-liable" (dgcl "174" "(b)" "Any director against whom a claim is successfully asserted under this section shall be entitled to contribution")
    "The director who asks was held liable for the payment." (·.heldLiable = true),
  .attested "174b.concurred" (dgcl "174" "(b)" "from the other directors who voted for or concurred in the unlawful dividend, stock purchase or stock redemption")
    "The other director voted for the payment or agreed to it." (·.otherConcurred)
]

/-- The same director asks a stockholder who received the unlawful payment to give money back. -/
structure DirectorSubrogation where
  heldLiable : Bool
  /-- What the director paid because of the claim. -/
  directorPaid : Nat
  /-- When receiving the money, the stockholder knew facts that indicated it was unlawful. -/
  knew : Option Bool
  /-- What this stockholder received. -/
  received : Nat
  /-- What all stockholders with that knowledge received together, this one included. -/
  receivedByAllWhoKnew : Nat
  asked : Nat
deriving DecidableEq, Repr

/-- The amount asked is within this stockholder's share of what the director paid. -/
def DirectorSubrogation.InProportion (s : DirectorSubrogation) : Prop :=
  s.received ≤ s.receivedByAllWhoKnew ∧ s.asked * s.receivedByAllWhoKnew ≤ s.directorPaid * s.received
deriving Decidable

def directorSubrogationRules : List (Rule DirectorSubrogation) := [
  .dec "174c.held-liable" (dgcl "174" "(c)" "to be subrogated to the rights of the corporation against stockholders who received the dividend on, or assets for the sale or redemption of, their stock")
    "The director who asks was held liable for the payment." (·.heldLiable = true),
  .attested "174c.knew" (dgcl "174" "(c)" "with knowledge of facts indicating that such dividend, stock purchase or redemption was unlawful under this chapter")
    "The stockholder knew facts that indicated the payment was unlawful." (·.knew),
  -- The statute sets the proportion. Whether more than the stockholder received can be asked, it does not say.
  .split "174c.proportion" (dgcl "174" "(c)" "in proportion to the amounts received by such stockholders respectively")
    "The director asks for no more than this stockholder's proportion of what the director paid."
    (fun s => s.InProportion ∧ s.asked ≤ s.received) (¬ ·.InProportion) (fun _ h h' => h h'.1)
]

/-! ## §154: how much of the price becomes capital -/

structure CapitalDecision where
  board : BoardAct
  /-- Total par value of the shares issued that have one; 0 if none has. -/
  par : Nat
  /-- Price received for shares without par value; `none` if all the shares have one. -/
  noParPrice : Option Nat := none
  /-- Price received for all the shares. -/
  price : Nat
  /-- What the board decided is capital. -/
  capital : Nat
  inDollars : Bool
  forCash : Bool
  issued : Day
  decided : Day
deriving DecidableEq, Repr

namespace CapitalDecision

/-- The capital if the board decides nothing in time: par value, plus the whole price of shares without par value. -/
def default (c : CapitalDecision) : Nat := c.par + c.noParPrice.getD 0

/-- At least par if every share has a par value, more than par if only some have. -/
def AbovePar (c : CapitalDecision) : Prop :=
  c.par = 0 ∨ if c.noParPrice.isSome then c.par < c.capital else c.par ≤ c.capital
deriving Decidable

end CapitalDecision

/-- A decision that breaks these rules leaves the shares valid; the capital is then `CapitalDecision.default`. -/
def capitalDecisionCore : List (Rule CapitalDecision) := [
  .dec "154.at-least-par" (dgcl "154" ""
      "in case any of the shares issued shall be shares having a par value, the amount of the part of such consideration so determined to be capital shall be in excess of the aggregate par value of the shares issued for such consideration having a par value, unless all the shares issued shall be shares having a par value, in which case the amount of the part of such consideration so determined to be capital need be only equal to the aggregate par value of such shares")
    "The capital is at least the total par value, or more than that if some of the shares have no par value." (·.AbovePar),
  .dec "154.part-of-price" (dgcl "154" ""
      "determine that only a part of the consideration which shall be received by the corporation for any of the shares of its capital stock which it shall issue from time to time shall be capital")
    "The capital is no more than the price received for the shares." (fun c => c.capital ≤ c.price),
  .dec "154.in-dollars" (dgcl "154" ""
      "the board of directors shall specify in dollars the part of such consideration which shall be capital")
    "The board gave the capital as an amount in dollars." (·.inDollars = true),
  .dec "154.in-time" (dgcl "154" ""
      "If the board of directors shall not have determined (1) at the time of issue of any shares of the capital stock of the corporation issued for cash or (2) within 60 days after the issue of any shares of the capital stock of the corporation issued for consideration other than cash what part of the consideration for such shares shall be capital")
    "The board decided by the day of issue or, if the price was not in cash, within 60 days after it."
    (fun c => c.issued.until c.decided ≤ if c.forCash = true then 0 else 60)
]

def capitalDecisionRules : List (Rule CapitalDecision) :=
  boardRules.map (·.on CapitalDecision.board) ++ capitalDecisionCore

/-- §154: the board moves surplus into the capital account. -/
structure CapitalIncrease where
  board : BoardAct
  position : CapitalPosition
  amount : Nat
deriving DecidableEq, Repr

def capitalIncreaseCore : List (Rule CapitalIncrease) := [
  .split "154.increase" (dgcl "154" ""
      "directing that a portion of the net assets of the corporation in excess of the amount so determined to be capital be transferred to the capital account")
    "The amount moved into capital is covered by surplus."
    (fun c => c.amount ≤ c.position.surplus)
    (fun c => c.position.checked = some true ∧ c.position.surplus < c.amount) (fun _ ⟨_, h⟩ h' => by omega)
]

def capitalIncreaseRules : List (Rule CapitalIncrease) :=
  boardRules.map (·.on CapitalIncrease.board) ++ capitalIncreaseCore

/-! ## §§243, 244: retiring shares and reducing capital -/

structure ShareRetirement where
  board : BoardAct
  shares : Nat
  /-- Shares issued but not outstanding: those the company holds itself. -/
  heldByCompany : Nat
  /-- The retirement reduces the capital. -/
  reducesCapital : Bool
  /-- The board resolved on that reduction, see `CapitalReduction`. -/
  reductionResolved : Bool
  /-- The charter forbids issuing these shares again, at all or as part of the series. -/
  reissueForbidden : Option Bool
  /-- A certificate was filed that identifies the shares, says they are retired and says they cannot be reissued. -/
  certificateFiled : Bool := false
deriving DecidableEq, Repr

def retirementCore : List (Rule ShareRetirement) := [
  .dec "243a.held-by-company" (dgcl "243" "(a)"
      "may retire any shares of its capital stock that are issued but are not outstanding")
    "The company held the shares it retired." (fun r => r.shares ≤ r.heldByCompany),
  .dec "243c.reduction" (dgcl "243" "(c)"
      "If the capital of the corporation will be reduced by or in connection with the retirement of shares, the reduction of capital shall be effected pursuant to § 244 of this title.")
    "If capital goes down with the retirement, the board resolved to reduce it."
    (fun r => r.reducesCapital = true → r.reductionResolved = true)
]

def retirementRules : List (Rule ShareRetirement) := boardRules.map (·.on ShareRetirement.board) ++ retirementCore

/-- A filing that follows. The statute does not say that the shares are not retired without it. -/
def retirementDuties : List (Rule ShareRetirement) := [
  (Rule.dec "243b.certificate" (dgcl "243" "(b)"
      "a certificate stating that reissuance of the shares (as part of the class or series) is prohibited identifying the shares and reciting their retirement shall be executed, acknowledged and filed")
    "If the charter forbids reissuing the shares, a certificate of retirement was filed."
    (·.certificateFiled = true)).whenKnown (·.reissueForbidden)
]

/-- The four ways to reduce capital. Amounts are the capital that each part represents. -/
inductive CapitalCut where
  | retiredShares (ofShares : Nat)
  | buyback (ofShares unallocated : Nat)
  /-- `newShares`: total par value or stated capital of the new shares issued on the conversion. -/
  | conversion (ofShares unallocated newShares : Nat)
  /-- `abovePar`: capital of the par value shares in excess of their par. `noPar`: capital of shares without par. -/
  | toSurplus (unallocated abovePar noPar : Nat)
deriving DecidableEq, Repr

/-- The amount is available that way. Of the capital of shares without par value only "some" may go, not all. -/
def CapitalCut.Allows : CapitalCut → Nat → Prop
  | .retiredShares s, n => n ≤ s
  | .buyback s u, n => n ≤ s + u
  | .conversion s u new, n => n + new ≤ s + u
  | .toSurplus u a s, n => n ≤ u + a ∨ n < u + a + s
instance (c : CapitalCut) (n : Nat) : Decidable (c.Allows n) := by
  cases c <;> unfold CapitalCut.Allows <;> infer_instance

structure CapitalReduction where
  board : BoardAct
  way : CapitalCut
  amount : Nat
  /-- Assets left after the reduction and any payment made with it. -/
  assetsAfter : Nat
  /-- Debts whose payment is not already provided for in another way. -/
  debts : Nat
  /-- The board compared both figures with what the assets and debts are really worth. -/
  checked : Option Bool
  /-- The resolution treats money that holders still owe on their shares as no longer owed. Leave it out only if it says nothing of the kind. -/
  releasesUnpaid : Option Bool := some false
deriving DecidableEq, Repr

def capitalReductionCore : List (Rule CapitalReduction) := [
  .dec "244a.amount" (dgcl "244" "(a)" "may reduce its capital in any of the following ways")
    "The amount fits one of the four ways to reduce capital." (fun c => c.way.Allows c.amount),
  -- "Sufficient" is about what the assets can really pay, so figures that nobody checked leave it open.
  .split "244b.debts" (dgcl "244" "(b)"
      "no reduction of capital shall be made or effected unless the assets of the corporation remaining after such reduction shall be sufficient to pay any debts of the corporation for which payment has not been otherwise provided")
    "What is left afterwards is enough to pay the debts."
    (fun c => c.debts ≤ c.assetsAfter ∧ c.checked = some true)
    (fun c => c.assetsAfter < c.debts ∧ c.checked = some true) (fun _ ⟨h, _⟩ ⟨h', _⟩ => by omega),
  -- The debt survives; the law does not say that the reduction fails.
  .confirmed "244b.unpaid-shares" (dgcl "244" "(b)" "No reduction of capital shall release any liability of any stockholder whose shares have not been fully paid.")
    "Whoever still owes money on shares goes on owing it." (·.releasesUnpaid.map (!·))
]

def capitalReductionRules : List (Rule CapitalReduction) :=
  boardRules.map (·.on CapitalReduction.board) ++ capitalReductionCore

/-! ## §151(a), (g): a new series created by the board -/

/-- The board creates a class or series under a power given by the charter ("blank check" preferred stock). A series whose
terms are in the charter itself needs none of this, only an amendment, see `S242.lean`. -/
structure SeriesCreation where
  board : BoardAct
  resolved : Day
  /-- The charter expressly lets the board set the terms of new classes or series. -/
  boardMaySetTerms : Bool
  /-- Shares in the new series. -/
  shares : Nat
  /-- Authorized shares of the class. -/
  classAuthorized : Nat
  /-- Shares of the class already given to other series, or issued. -/
  taken : Nat
  /-- Day the certificate of designations became effective. -/
  effective : Event
  /-- The certificate contains a copy of the resolution, and the number of shares. -/
  copiesResolution : Bool
  statesNumber : Bool
  /-- First issue of shares of the series. -/
  issued : Day
deriving DecidableEq, Repr

def seriesCreationCore : List (Rule SeriesCreation) := [
  .dec "151a.board-power" (dgcl "151" "(a)"
      "adopted by the board of directors pursuant to authority expressly vested in it by the provisions of its certificate of incorporation")
    "The charter expressly lets the board set the terms of new series." (·.boardMaySetTerms = true),
  (Rule.dec "151g.filed-first" (dgcl "151" "(g)"
      "shall be executed, acknowledged, filed and shall become effective, in accordance with § 103 of this title")
    "The certificate of designations took effect after the board resolution and before any share was issued."
    (fun s => ∃ d ∈ s.effective.day?, s.resolved ≤ d ∧ d ≤ s.issued)).dated (·.effective),
  .dec "151g.content" (dgcl "151" "(g)"
      "a certificate of designations setting forth a copy of such resolution or resolutions and the number of shares of stock of such class or series as to which the resolution or resolutions apply")
    "The certificate contains the board resolution and the number of shares."
    (fun s => s.effective.day?.isSome = true → s.copiesResolution = true ∧ s.statesNumber = true),
  -- The sentence is about a later increase. That the same ceiling holds for the first number is inferred from it.
  .split "151g.series-fits" (dgcl "151" "(g)" "may be increased (but not above the total number of authorized shares of the class)")
    "The class has enough authorized shares left for the series. If it fits only by using shares given to other series, that is left to counsel."
    (fun s => s.taken + s.shares ≤ s.classAuthorized) (fun s => s.classAuthorized < s.shares) (fun _ h h' => by omega)
]

def seriesCreationRules : List (Rule SeriesCreation) :=
  boardRules.map (·.on SeriesCreation.board) ++ seriesCreationCore

/-! ## §151(g): changing or removing a series that the board created -/

inductive SeriesChange where
  /-- A new number of shares. `forbidden`: the resolution that created the series rules it out. `saysResolved`: the
  certificate states that a board resolution authorized and directed this increase or decrease. -/
  | resize (shares : Nat) (forbidden : Bool) (saysResolved : Option Bool)
  /-- The certificate says that no shares are outstanding, and that none will be issued. -/
  | eliminate (saysNoneOutstanding saysNoneWillBe : Bool)
  /-- New terms before any share was issued. The certificate says that none was, contains the resolution and, if the name
  changes (`renamed`), gives both names. `forbidden`: the charter rules it out. -/
  | newTerms (saysNoneIssued copiesResolution renamed bothNames forbidden : Bool)
deriving DecidableEq, Repr

structure SeriesUpdate where
  board : BoardAct
  change : SeriesChange
  classAuthorized : Nat
  /-- Shares of the class given to other series, or issued outside this one. -/
  takenByOthers : Nat
  /-- Shares of this series ever issued, and those outstanding now. -/
  everIssued : Nat
  outstanding : Nat
  /-- The certificate was filed and is effective. -/
  filed : Bool
deriving DecidableEq, Repr

namespace SeriesUpdate

def size? (u : SeriesUpdate) : Option Nat :=
  match u.change with
  | .resize n .. => some n
  | _ => none

def Permitted (u : SeriesUpdate) : Prop :=
  match u.change with
  | .resize _ forbidden _ | .newTerms _ _ _ _ forbidden => forbidden = false
  | .eliminate .. => True

/-- Terms change only before the first issue. A series goes only when none of its shares is outstanding. -/
def NoHolders (u : SeriesUpdate) : Prop :=
  match u.change with
  | .resize .. => True
  | .eliminate .. => u.outstanding = 0
  | .newTerms .. => u.everIssued = 0

/-- What the certificate must say depends on the change: `ContentOk` for new terms, and one rule each for the other two. -/
def ContentOk (u : SeriesUpdate) : Prop :=
  match u.change with
  | .newTerms noneIssued copy renamed names _ => noneIssued = true ∧ copy = true ∧ (renamed = true → names = true)
  | _ => True

def EliminationStated (u : SeriesUpdate) : Prop :=
  match u.change with
  | .eliminate now later => now = true ∧ later = true
  | _ => True

def resizeStated (u : SeriesUpdate) : Option Bool :=
  match u.change with
  | .resize _ _ saysResolved => saysResolved
  | _ => some true

instance (u : SeriesUpdate) : Decidable u.Permitted := by unfold Permitted; split <;> infer_instance
instance (u : SeriesUpdate) : Decidable u.NoHolders := by unfold NoHolders; split <;> infer_instance
instance (u : SeriesUpdate) : Decidable u.ContentOk := by unfold ContentOk; split <;> infer_instance
instance (u : SeriesUpdate) : Decidable u.EliminationStated := by unfold EliminationStated; split <;> infer_instance

end SeriesUpdate

def seriesUpdateCore : List (Rule SeriesUpdate) := [
  .dec "151g.permitted" (dgcl "151" "(g)" "Unless otherwise provided in any such resolution or resolutions")
    "The charter and the resolution that created the series do not rule out the change." (·.Permitted),
  .split "151g.ceiling" (dgcl "151" "(g)" "may be increased (but not above the total number of authorized shares of the class)")
    "The series is no larger than its class allows. If it fits only by using shares given to other series, that is left to counsel."
    (fun u => ∀ n ∈ u.size?, n + u.takenByOthers ≤ u.classAuthorized) (fun u => ∃ n ∈ u.size?, u.classAuthorized < n)
    (fun _ ⟨n, hn, h⟩ h' => by have := h' n hn; omega),
  .dec "151g.floor" (dgcl "151" "(g)" "decreased (but not below the number of shares thereof then outstanding)")
    "The series is not cut below the shares outstanding." (fun u => ∀ n ∈ u.size?, u.outstanding ≤ n),
  .dec "151g.no-holders" (dgcl "151" "(g)"
      "if no shares of stock have been issued of a class or series of stock established by a resolution of the board of directors, the voting powers, designations, preferences and relative, participating, optional or other rights, if any, or the qualifications, limitations or restrictions thereof, may be amended by a resolution or resolutions adopted by the board of directors")
    "Terms were changed only before any share was issued, or the series removed only with none outstanding." (·.NoHolders),
  .dec "151g.change-filed" (dgcl "151" "(g)"
      "When any certificate filed under this subsection becomes effective, it shall have the effect of amending the certificate of incorporation")
    "The certificate of the change was filed and is effective." (·.filed = true),
  .dec "151g.change-content" (dgcl "151" "(g)"
      "States that no shares of the class or series have been issued")
    "For new terms, the certificate says that no share was issued, copies the resolution and gives any old and new name."
    (·.ContentOk),
  .attested "151g.resize-content" (dgcl "151" "(g)"
      "setting forth a statement that a specified increase or decrease therein had been authorized and directed by a resolution or resolutions likewise adopted by the board of directors")
    "For a new number of shares, the certificate states that a board resolution authorized and directed the change."
    (·.resizeStated),
  .dec "151g.eliminate-content" (dgcl "151" "(g)"
      "that none of the authorized shares of such class or series are outstanding, and that none will be issued subject to the certificate of designations previously filed with respect to such class or series")
    "To remove a series, the certificate says that no share is outstanding and that none will be issued." (·.EliminationStated)
]

def seriesUpdateRules : List (Rule SeriesUpdate) := boardRules.map (·.on SeriesUpdate.board) ++ seriesUpdateCore

/-! ## §§151(a), 152(c), 157(d): a price or a term that depends on something outside the document -/

inductive FormulaIn where
  | stockResolution
  | optionResolution
  | stockTerms
deriving DecidableEq, Repr

/-- For example "at the closing price on the day of the grant". A limit left to the delegate's own decision is caught by
`152b.limits-fixed` and `157c.limits-fixed`. -/
structure OutsideFormula where
  document : FormulaIn
  /-- The document says clearly how the outside fact works on the price or the term. -/
  clear : Option Bool
deriving DecidableEq, Repr

def outsideFormulaRules : List (Rule OutsideFormula) := [
  (Rule.attested "152c.formula" (dgcl "152" "(c)"
      "provided the manner in which such facts shall operate upon the resolution is clearly and expressly set forth in such resolution")
    "A resolution to issue stock that relies on an outside fact says clearly how it works." (·.clear)).when
    (·.document = .stockResolution),
  (Rule.attested "157d.formula" (dgcl "157" "(d)"
      "provided the manner in which such facts shall operate upon the resolution is clearly and expressly set forth in such resolution")
    "A resolution to grant options that relies on an outside fact says clearly how it works." (·.clear)).when
    (·.document = .optionResolution),
  (Rule.attested "151a.formula" (dgcl "151" "(a)"
      "is clearly and expressly set forth in the certificate of incorporation or in the resolution or resolutions providing for the issue of such stock adopted by the board of directors")
    "Terms of stock that rely on an outside fact say clearly how it works." (·.clear)).when
    (·.document = .stockTerms)
]

/-! ## §§151(e), 155: converting shares, and fractions -/

inductive ConversionBy where
  | holder
  | company
  /-- A stated event, such as an IPO. -/
  | event
deriving DecidableEq, Repr

/-- One holder's conversion. If a whole class converts, ask once for each holder: fractions arise holder by holder. -/
structure ShareConversion where
  /-- The charter, or the resolution that created the series, provides for the conversion and states the rate. -/
  stated : Bool
  /-- Who or what may trigger it under those terms, and what did. -/
  allowedBy : List ConversionBy
  trigger : ConversionBy
  /-- Shares that this holder gives up. Each converts into `rate.1 / rate.2` new shares, after the adjustments that the terms provide. -/
  sharesIn : Nat
  rate : Nat × Nat
  /-- Whole shares that this holder gets. -/
  sharesOut : Nat
  /-- Authorized but unissued shares of the class converted into. -/
  unissued : Nat
  /-- New shares that all holders in the same conversion need together, this one included. The same as `sharesOut` if nobody
  else converts. -/
  neededByAll : Option Nat := none
  /-- Those of the unissued shares that are promised to others, not counting this conversion: options, warrants. -/
  committed : Option Nat := none
  /-- Shares that the company already holds itself and delivers here instead of new ones, not promised to others. 0 if none. -/
  treasuryHeld : Option Nat := none
deriving DecidableEq, Repr

/-- Whole shares at the stated rate. What is left over is a fraction, see `fractionRules`. -/
def ShareConversion.AtRate (c : ShareConversion) : Prop :=
  c.sharesOut * c.rate.2 ≤ c.sharesIn * c.rate.1 ∧ c.sharesIn * c.rate.1 < (c.sharesOut + 1) * c.rate.2
deriving Decidable

/-- There was a fraction, and the holder got a whole share for it. As in `fractionRules`, that is a gap. -/
def ShareConversion.RoundedUp (c : ShareConversion) : Prop :=
  c.sharesIn * c.rate.1 < c.sharesOut * c.rate.2 ∧ c.sharesOut * c.rate.2 < c.sharesIn * c.rate.1 + c.rate.2
deriving Decidable

/-- There are shares for the whole conversion, not only for this holder, besides those promised to others. Shares the
company already holds need no authorization, so the lack of unissued ones is certain only once it is known how many it uses. -/
def ShareConversion.Fits (c : ShareConversion) : Prop :=
  c.sharesOut = 0 ∨ ∃ n ∈ c.neededByAll, c.sharesOut ≤ n ∧
    (n ≤ c.treasuryHeld.getD 0 ∨ ∃ p ∈ c.committed, n + p ≤ c.unissued + c.treasuryHeld.getD 0)
deriving Decidable
def ShareConversion.TooMany (c : ShareConversion) : Prop :=
  c.sharesOut ≠ 0 ∧ ∃ t ∈ c.treasuryHeld, c.unissued + t < c.sharesOut ∨ ∃ n ∈ c.neededByAll, c.unissued + t < n
deriving Decidable

theorem ShareConversion.too_many_not_fits (c : ShareConversion) (h : c.TooMany) : ¬ c.Fits := by
  obtain ⟨h0, t, ht, h⟩ := h
  rintro (h' | ⟨n, hn, h1, h2⟩)
  · exact h0 h'
  · rw [Option.mem_def.mp ht, Option.getD_some] at h2
    have h3 : n ≤ c.unissued + t := by rcases h2 with h2 | ⟨p, _, h2⟩ <;> omega
    rcases h with h | ⟨m, hm, h⟩
    · omega
    · cases Option.mem_unique hn hm; omega

def shareConversionRules : List (Rule ShareConversion) := [
  .dec "151e.stated" (dgcl "151" "(e)"
      "as shall be stated in the certificate of incorporation or in the resolution or resolutions providing for the issue of such stock adopted by the board of directors as hereinabove provided")
    "The charter, or the resolution that created the series, provides for the conversion and its rate." (·.stated = true),
  .dec "151e.trigger" (dgcl "151" "(e)"
      "at the option of either the holder or the corporation or upon the happening of a specified event")
    "The conversion was triggered in a way that the terms allow." (fun c => c.trigger ∈ c.allowedBy),
  .split "151e.rate" (dgcl "151" "(e)" "at such price or prices or at such rate or rates of exchange and with such adjustments")
    "The holder got the number of whole shares that the stated rate gives. A fraction (§155) rounded up is left to counsel."
    (·.AtRate) (fun c => ¬ c.AtRate ∧ ¬ c.RoundedUp) (fun _ h h' => h.1 h'),
  .split "161.conversion-shares" (dgcl "161" ""
      "issue or take subscriptions for additional shares of its capital stock up to the amount authorized in its certificate of incorporation")
    "Enough authorized shares were left for all holders in the conversion, besides those the company delivers from its own. If they fit only by using shares promised to others, that is left to counsel."
    (·.Fits) (·.TooMany) ShareConversion.too_many_not_fits
]

/-- What happens to a fraction of a share, for example after a reverse split. -/
inductive FractionHandling where
  | issued
  /-- The company arranged for the fractions to be sold for their owners. -/
  | soldForOwners
  /-- Paid in cash. `fair`: at fair value. `valued`: the day whose value was used, not
  the day somebody worked it out. `entitled`: day it was determined who gets one. -/
  | cash (fair : Option Bool) (valued entitled : Day)
  /-- Scrip or warrants. -/
  | scrip (registered fullShareOnSurrender : Bool)
  /-- Rounded up to a whole share. Not in the statute's list, though nobody loses: a gap. -/
  | roundedUp
  /-- Rounded down, with nothing in return. -/
  | dropped
deriving DecidableEq, Repr

def FractionHandling.cash? : FractionHandling → Option (Option Bool × Day × Day)
  | .cash f v e => some (f, v, e)
  | _ => none

def FractionHandling.ScripOk : FractionHandling → Prop
  | .scrip registered fullShare => registered = true ∧ fullShare = true
  | _ => True
instance (f : FractionHandling) : Decidable f.ScripOk := by unfold FractionHandling.ScripOk; split <;> infer_instance

def fractionRules : List (Rule FractionHandling) := [
  .split "155.not-dropped" (dgcl "155" ""
      "If it does not issue fractions of a share, it shall (1) arrange for the disposition of fractional interests by those entitled thereto, (2) pay in cash the fair value of fractions of a share as of the time when those entitled to receive such fractions are determined or (3) issue scrip or warrants in registered form")
    "Fractions of a share were issued, sold for their owners, paid in cash or replaced by scrip."
    (fun f => f ≠ .dropped ∧ f ≠ .roundedUp) (· = .dropped) (fun _ h h' => h'.1 h),
  (Rule.attested "155.fair-value" (dgcl "155" "" "pay in cash the fair value of fractions of a share")
    "Fractions paid in cash were paid at fair value." (fun f => f.cash?.bind (·.1))).when (·.cash?.isSome = true),
  -- An older value can still be the right one.
  .split "155.value-date" (dgcl "155" "" "as of the time when those entitled to receive such fractions are determined")
    "The fair value is that of the day on which it was determined who gets fractions."
    (fun f => ∀ c ∈ f.cash?, c.2.1 = c.2.2),
  .dec "155.scrip" (dgcl "155" ""
      "issue scrip or warrants in registered form (either represented by a certificate or uncertificated) which shall entitle the holder to receive a full share upon the surrender of such scrip or warrants aggregating a full share")
    "Scrip is registered, and can be exchanged for a full share once it adds up to one."
    (·.ScripOk)
]

/-! ## §155: what a fraction of a share, or scrip, gives -/

inductive FractionClaim where
  /-- The owner of a fraction of a share wants to vote, or wants a part of a dividend or of what is left when the company closes. -/
  | rightsOfFraction
  /-- The owner of scrip or of a warrant for a fraction wants the same. `scripSaysSo`: the scrip itself gives this right. -/
  | rightsOfScrip (scripSaysSo : Option Bool)
  /-- The owner of scrip that adds up to a full share wants that share. `mustExchangeBefore`: the day that the board set when it issued the scrip, if
  it set one. `handedIn`: the day on which the scrip came in. `soldInstead`: the scrip lets the company sell the shares and pay out the
  money, or sets another condition that is not met. -/
  | fullShare (mustExchangeBefore : Option Day) (handedIn : Day) (soldInstead : Option Bool)
deriving DecidableEq, Repr

/-- The company issued fractions of a share, or scrip in place of them. Does the owner have the right that is claimed? -/
structure FractionRights where
  claim : FractionClaim
deriving DecidableEq, Repr

def fractionRightsRules : List (Rule FractionRights) := [
  .attested "155.fraction-rights" (dgcl "155" ""
      "A certificate for a fractional share or an uncertificated fractional share shall, but scrip or warrants shall not unless otherwise provided therein, entitle the holder to exercise voting rights, to receive dividends thereon and to participate in any of the assets of the corporation in the event of liquidation.")
    "A fraction votes and shares in dividends and assets. Scrip does so only if it says so."
    (fun f => match f.claim with | .rightsOfScrip scripSaysSo => scripSaysSo | _ => some true),
  .attested "155.scrip-expired" (dgcl "155" ""
      "subject to the conditions that they shall become void if not exchanged for certificates representing the full shares or uncertificated full shares before a specified date")
    "The scrip was handed in before the day on which it became void, if the board set one."
    (fun f => match f.claim with | .fullShare (some last) handedIn _ => some (handedIn < last) | _ => some true),
  .confirmed "155.scrip-sold" (dgcl "155" ""
      "subject to the conditions that the shares for which scrip or warrants are exchangeable may be sold by the corporation and the proceeds thereof distributed to the holders of scrip or warrants")
    "The scrip does not let the company sell the shares and pay out the money instead, and no other condition of it is unmet."
    (fun f => match f.claim with | .fullShare _ _ soldInstead => soldInstead.map (!·) | _ => some true)
]

/-! ## §151(a), (c), (d): where the special rights of a class are written -/

inductive ClassRightSource where
  /-- The certificate of incorporation, as amended. -/
  | charter
  /-- A resolution of the board that created the stock. `charterAllows`: the charter expressly gives the board the power to set such rights.
  `filed`: a certificate of designations with the resolution was filed with the state and has taken effect (§151(g)). -/
  | boardResolution (charterAllows filed : Option Bool)
  /-- Neither, for example only a term sheet, an agreement or the bylaws. A contract may still bind whoever signed it: see `stockholder-contract`. -/
  | elsewhere
deriving DecidableEq, Repr

/-- Does a class or series of stock have a special right, such as more votes, a dividend before the others, or money first when the company closes?
For a right to convert or redeem see `share-conversion` and `share-buyback`. -/
structure ClassRight where
  /-- Where the right is written. `null`: nobody has looked. -/
  writtenIn : Option ClassRightSource
deriving DecidableEq, Repr

def classRightRules : List (Rule ClassRight) := [
  .attested "151a.class-right" (dgcl "151" "(a)"
      "as shall be stated and expressed in the certificate of incorporation or of any amendment thereto, or in the resolution or resolutions providing for the issue of such stock adopted by the board of directors pursuant to authority expressly vested in it by the provisions of its certificate of incorporation")
    "The right is written in the charter, or in a board resolution that the charter expressly allows."
    (·.writtenIn.bind fun | .charter => some true | .boardResolution charterAllows _ => charterAllows | .elsewhere => some false),
  .attested "151g.class-right-filed" (dgcl "151" "(g)"
      "a certificate of designations setting forth a copy of such resolution or resolutions and the number of shares of stock of such class or series as to which the resolution or resolutions apply shall be executed, acknowledged, filed and shall become effective")
    "If a board resolution created it, a certificate of designations was filed and has taken effect."
    (fun c => match c.writtenIn with | some (.boardResolution _ filed) => filed | _ => some true)
]

/-! ## §151(f): the same rights with and without paper -/

inductive HolderTreatment where
  | same
  /-- One gets more or less than the other. `onlyBecauseOfPaper`: the only reason is that one has a paper certificate and the other has none.
  `otherLawAsks`: another law expressly asks for the difference. -/
  | different (onlyBecauseOfPaper otherLawAsks : Option Bool)
deriving DecidableEq, Repr

/-- Two holders have shares of the same class and series. One has a paper certificate, the other has none. May the company treat them like this? -/
structure PaperAndPaperless where
  treatment : HolderTreatment
deriving DecidableEq, Repr

def paperAndPaperlessRules : List (Rule PaperAndPaperless) := [
  .split "151f.same-rights" (dgcl "151" "(f)"
      "the rights and obligations of the holders of uncertificated stock and the rights and obligations of the holders of certificates representing stock of the same class and series shall be identical")
    "Holders with and without a paper certificate are treated alike, unless another law expressly asks for a difference."
    (·.treatment = .same) (·.treatment = .different (some true) (some false)) (fun _ h h' => by simp [h] at h')
]

/-! ## §§151(f), 156, 158: certificates and shares without one -/

inductive StockForm where
  /-- Paper. `signers`: different people who signed for the company and were officers on that day. It does not matter if one has left since, or if a
  signature is a facsimile. `offices`: offices they signed for. `showsTerms`: gives the terms of every class, or offers them free on request.
  `showsPaid`: gives the price and how much of it was paid. `showsNumber`: says for how many shares it stands. -/
  | certificate (signers offices : Nat) (bearer showsTerms showsPaid : Bool) (showsNumber : Option Bool)
  /-- Shares without a certificate, as on an online cap table. `resolved`: the board resolved that the class has none.
  `oldReturned`: any earlier certificate came back first. `noticeSent`: the holder got the written notice with the same
  information, within a reasonable time. `booksShowPaid`: the company's records give the price and how much was paid. -/
  | uncertificated (resolved oldReturned : Bool) (noticeSent : Option Bool) (booksShowPaid : Bool)
deriving DecidableEq, Repr

structure StockRecord where
  form : StockForm
  /-- The charter authorizes more than one class or series. -/
  severalClasses : Bool
  partlyPaid : Bool := false
  /-- Transfer restrictions or a voting agreement, which a certificate would have to mention. -/
  restricted : Bool := false
deriving DecidableEq, Repr

namespace StockRecord

def certificate? (r : StockRecord) : Option (Nat × Nat × Bool × Bool) :=
  match r.form with
  | .certificate s o b t _ _ => some (s, o, b, t)
  | .uncertificated .. => none

/-- The shares have a certificate, or the board resolved that they have none and any old certificate was returned. -/
def FormOk (r : StockRecord) : Prop :=
  match r.form with
  | .certificate .. => True
  | .uncertificated resolved returned _ _ => resolved = true ∧ returned = true
instance (r : StockRecord) : Decidable r.FormOk := by unfold FormOk; split <;> infer_instance

def notice (r : StockRecord) : Option Bool :=
  match r.form with
  | .certificate .. => some true
  | .uncertificated _ _ sent _ => sent

def showsPaid (r : StockRecord) : Bool :=
  match r.form with
  | .certificate _ _ _ _ shown _ => shown
  | .uncertificated _ _ _ shown => shown

def showsNumber (r : StockRecord) : Option Bool :=
  match r.form with
  | .certificate _ _ _ _ _ shown => shown
  | .uncertificated .. => some true

end StockRecord

/-- Paperwork. A breach is to be corrected; the statute does not say that the shares were not issued. -/
def stockRecordRules : List (Rule StockRecord) := [
  .dec "158.form" (dgcl "158" ""
      "The shares of a corporation shall be represented by certificates, provided that the board of directors of the corporation may provide by resolution or resolutions that some or all of any or all classes or series of its stock shall be uncertificated shares.")
    "The shares have a certificate, or the board resolved that they have none and any old certificate was returned."
    (·.FormOk),
  -- One person who signs for two offices: the text counts officers, and does not say whether that person is one or two.
  .split "158.two-officers" (dgcl "158" ""
      "signed by, or in the name of, the corporation by any 2 authorized officers of the corporation")
    "Two officers signed the certificate. One person signing for two offices is left to counsel."
    (fun r => ∀ c ∈ r.certificate?, 2 ≤ c.1) (fun r => ∃ c ∈ r.certificate?, c.1 < 2 ∧ c.2.1 < 2)
    (fun _ ⟨c, hc, h, _⟩ h' => by have := h' c hc; omega),
  .dec "158.no-bearer" (dgcl "158" "" "A corporation shall not have power to issue a certificate in bearer form.")
    "The certificate names its holder." (fun r => ∀ c ∈ r.certificate?, c.2.2.1 = false),
  .attested "158.number-shown" (dgcl "158" "" "representing the number of shares registered in certificate form")
    "The certificate says for how many shares it stands." (·.showsNumber),
  (Rule.dec "151f.certificate-terms" (dgcl "151" "(f)"
      "shall be set forth in full or summarized on the face or back of the certificate which the corporation shall issue to represent such class or series of stock")
    "With several classes, the certificate gives their terms or offers them free on request."
    (fun r => ∀ c ∈ r.certificate?, c.2.2.2 = true)).when (·.severalClasses = true),
  (Rule.attested "151f.notice" (dgcl "151" "(f)"
      "Within a reasonable time after the issuance or transfer of uncertificated stock, the registered owner thereof shall be given a notice, in writing or by electronic transmission, containing the information required to be set forth or stated on certificates")
    "A holder without a certificate got the same information in a written notice." (·.notice)).when
    (fun r => r.severalClasses = true ∨ r.partlyPaid = true ∨ r.restricted = true),
  (Rule.dec "156.amount-paid" (dgcl "156" ""
      "the total amount of the consideration to be paid therefor and the amount paid thereon shall be stated")
    "For partly paid shares, the certificate or the books give the full price and the amount paid."
    (·.showsPaid = true)).when (·.partlyPaid = true)
]

/-! ## §§152(d), 153(c), 153(d): paying for shares, treasury shares, price set by stockholders -/

/-- Are the shares fully paid? If not they may still be validly issued, but the holder owes the rest, see
`unpaidShareRules`. -/
structure SharePayment where
  price : Nat
  /-- Value received by the company, as the board valued it: money, property, or a benefit such as work done. -/
  received : Nat
  /-- There was actual fraud, so that the board's valuation may be reopened. -/
  fraud : Option Bool
  /-- The buyer paid in the form and the way that the board decided: cash, property, work, or a mix. A laptop instead of cash does not count, unless
  the board accepted it. -/
  formFollowed : Option Bool
deriving DecidableEq, Repr

def sharePaymentRules : List (Rule SharePayment) := [
  .dec "152d.received" (dgcl "152" "(d)"
      "shall be deemed to be fully paid and nonassessable stock upon receipt by the corporation of such consideration")
    "The company received the whole price." (fun s => s.price ≤ s.received),
  .attested "152a.form" (dgcl "152" "(a)" "shall be paid in the form and in the manner that the board of directors shall determine")
    "The buyer paid in the form that the board decided, such as cash, property or work." (·.formFollowed),
  -- Fraud opens the valuation to question. It does not prove that the price was too low: never a breach by itself.
  .confirmed "152d.no-fraud" (dgcl "152" "(d)"
      "In the absence of actual fraud in the transaction, the judgment of the directors as to the value of the consideration (or minimum consideration) received by the corporation for the issuance of stock shall be conclusive.")
    "There was no actual fraud, so the board's valuation stands." (·.fraud.map (!·))
]

/-- The company sells shares that it holds itself. -/
structure TreasurySale where
  sale : Issuance
  /-- Shares issued but held by the company, before the sale. -/
  held : Nat
deriving DecidableEq, Repr

def treasurySaleCore : List (Rule TreasurySale) := [
  .dec "153c.held" (dgcl "153" "(c)" "Treasury shares may be disposed of by the corporation")
    "The company held the shares that it sold." (fun t => t.sale.shares ≤ t.held),
  -- The text lets the board sell treasury shares, "or" the stockholders set the price if the charter says so. It does not say that this excludes the board.
  .confirmed "153c.board-price" (dgcl "153" "(c)" "or may be disposed of for such consideration as determined by the stockholders if the certificate of incorporation so provides")
    "The charter does not let the stockholders set the price." (·.sale.priceLeftToBoard)
]

/-- "In the same manner that shares of stock are issued pursuant to § 152(a) through (d)": so without the par value floor of
§§152(e) and 153(a), without §153(d), which speaks of an issue, and without §161, because these shares are already issued. -/
def treasurySaleRules : List (Rule TreasurySale) :=
  (issuanceRules.filter (fun r => r.id ∉ ["153a.par", "152e.minimum", "153d.board-price", "161.authorized"])).map (·.on TreasurySale.sale) ++
    treasurySaleCore

/-- The stockholders, not the board, set the price of shares. -/
structure StockholderPrice where
  /-- The charter reserves this to the stockholders. -/
  reserved : Bool
  poll : Poll
  /-- A greater vote that the charter requires for it. -/
  greaterVote : Option (Threshold .outstanding) := none
  route : Route
  /-- Price per share approved, and price charged. -/
  approved : Nat
  charged : Nat
  /-- Par value per share; `none` for stock without par value. -/
  par : Option Nat
  /-- The company sells shares that it holds itself, which may go below par. -/
  treasury : Bool := false
deriving DecidableEq, Repr

def stockholderPriceCore : List (Rule StockholderPrice) := [
  .dec "153d.reserved" (dgcl "153" "(d)"
      "If the certificate of incorporation reserves to the stockholders the right to determine the consideration for the issue of any shares")
    "The charter lets the stockholders set the price." (·.reserved = true),
  .dec "153d.majority" (dgcl "153" "(d)" "by a vote of a majority of the outstanding stock entitled to vote thereon")
    "A majority of all outstanding votes was in favor."
    (fun s => s.poll.WF ∧ (Threshold.majority : Threshold .outstanding).Met s.poll.yes s.poll.out),
  .dec "153d.greater-vote" (dgcl "153" "(d)" "unless the certificate requires a greater vote")
    "Any greater vote that the charter requires was reached." (fun s => AlsoMeets s.greaterVote s.poll.yes s.poll.out),
  .dec "153b.price-followed" (dgcl "153" "(b)"
      "for such consideration as is determined from time to time in accordance with § 152 of this title, or by the stockholders if the certificate of incorporation so provides")
    "The shares were sold at the price the stockholders set." (fun s => s.charged = s.approved),
  (Rule.dec "153a.stockholder-price-par" (dgcl "153" "(a)"
      "having a value not less than the par value of the shares so issued, as determined from time to time in accordance with § 152 of this title, or by the stockholders if the certificate of incorporation so provides")
    "The price is at least par value, unless the company sells shares that it held itself (§153(c))."
    (fun s => ∀ p ∈ s.par, p ≤ s.charged)).when (·.treasury = false)
]

def stockholderPriceRules : List (Rule StockholderPrice) :=
  meetingRules.map (·.onSome (·.route.meeting?)) ++ consentRules.map (·.onSome (·.route.consent?)) ++
    stockholderPriceCore

/-! ## §§163, 164: calling in the unpaid part of the price -/

structure ShareCall where
  board : BoardAct
  /-- Per share: the price, what was paid or called before, and this call. -/
  price : Nat
  before : Nat
  call : Nat
  noticeGiven : Day
  due : Day
  /-- The notice says when and where to pay. -/
  saysWhenAndWhere : Bool
  /-- It went to the last known address of every holder of shares not fully paid. -/
  sentToAll : Bool
  /-- The board judged that the business needs this money. -/
  boardFoundNeed : Option Bool := none
deriving DecidableEq, Repr

def shareCallCore : List (Rule ShareCall) := [
  .attested "163.necessities" (dgcl "163" "" "as the necessities of the business may, in the judgment of the board of directors, require")
    "The board judged that the business needs the money." (·.boardFoundNeed),
  .dec "163.balance" (dgcl "163" "" "not exceeding in the whole the balance remaining unpaid on said stock")
    "The call is no more than what is still unpaid." (fun c => c.before + c.call ≤ c.price),
  .dec "163.thirty-days" (dgcl "163" "" "which notice shall be given at least 30 days before the time for such payment")
    "Notice came at least 30 days before the payment was due." (fun c => 30 ≤ c.noticeGiven.until c.due),
  .dec "163.notice-content" (dgcl "163" "" "The directors shall give notice of the time and place of such payments")
    "The notice says when and where to pay." (·.saysWhenAndWhere = true),
  .dec "163.every-holder" (dgcl "163" ""
      "to each holder of or subscriber for stock which is not fully paid at such holder’s or subscriber’s last known address")
    "Notice went to every holder of shares not fully paid." (·.sentToAll = true)
]

def shareCallRules : List (Rule ShareCall) := boardRules.map (·.on ShareCall.board) ++ shareCallCore

/-- The company sells the shares of a holder who did not pay a call. -/
structure DelinquentSale where
  /-- The unpaid amount was properly called in: the call passes the check `share-call`. -/
  properlyCalled : Option Bool := none
  /-- Day the unpaid call was due. -/
  due : Day
  sold : Day
  publicSale : Bool
  /-- Day the sale was advertised in a newspaper of the county of the registered office. -/
  advertised : Event
  /-- Day the notice was mailed to the holder's last known address. -/
  mailed : Event
  /-- Both give the time and place of the sale and the sum due on each share. -/
  noticesComplete : Bool
  /-- What the holder owes in all, with interest and expenses. -/
  owed : Nat
  sharesSold : Nat
  pricePerShare : Nat
deriving DecidableEq, Repr

def delinquentSaleRules : List (Rule DelinquentSale) := [
  .attested "164.proper-call" (dgcl "164" ""
      "fails to pay any installment or call upon such stockholder’s stock which may have been properly demanded by the directors")
    "The directors had properly called for the payment, with the notice that §163 asks for." (·.properlyCalled),
  .dec "164.overdue" (dgcl "164" "" "at the time when such payment is due")
    "The payment was overdue when the shares were sold." (fun s => s.due < s.sold),
  .dec "164.public-sale" (dgcl "164" "" "they shall sell at public sale such part of the shares of such delinquent stockholder")
    "The sale was public." (·.publicSale = true),
  (Rule.dec "164.advertised" (dgcl "164" ""
      "shall be given by advertisement at least 1 week before the sale, in a newspaper of the county in this State where such corporation’s registered office is located")
    "The sale was advertised in a local newspaper at least a week before."
    (fun s => ∃ d ∈ s.advertised.day?, 7 ≤ d.until s.sold)).dated (·.advertised),
  (Rule.dec "164.mailed" (dgcl "164" ""
      "such notice shall be mailed by the corporation to such delinquent stockholder at such stockholder’s last known post-office address, at least 20 days before such sale")
    "Notice was mailed to the holder at least 20 days before the sale."
    (fun s => ∃ d ∈ s.mailed.day?, 20 ≤ d.until s.sold)).dated (·.mailed),
  .dec "164.notice-content" (dgcl "164" "" "Notice of the time and place of such sale and of the sum due on each share")
    "Both notices give the time and place of the sale and the sum due." (·.noticesComplete = true),
  -- How many shares are enough is an estimate made before the sale, so selling more than needed is a question.
  .split "164.no-more-than-needed" (dgcl "164" ""
      "as will pay all demands then due from such stockholder with interest and all incidental expenses")
    "No more shares were sold than needed to pay what was due. Otherwise that is left to counsel."
    (fun s => (s.sharesSold - 1) * s.pricePerShare < s.owed)
]

/-- The company keeps shares that nobody would buy at such a sale. -/
structure ShareForfeiture where
  /-- Nobody offered enough to pay what was due. -/
  noBidder : Bool
  /-- Day the company sued the holder for the money. -/
  sued : Event
  /-- The suit brought in the money. -/
  collected : Bool
  forfeited : Day
deriving DecidableEq, Repr

def forfeitureRules : List (Rule ShareForfeiture) := [
  .dec "164.no-bidder" (dgcl "164" "" "If no bidder can be had to pay the amount due on the stock")
    "The shares were offered, and nobody offered enough." (·.noBidder = true),
  .dec "164.not-collected" (dgcl "164" "" "if the amount is not collected by an action at law")
    "The company did not get the money in court." (·.collected = false),
  -- The text counts the year from the suit. Without a suit, or on the anniversary itself, it gives no clear answer.
  .split "164.one-year" (dgcl "164" "" "within 1 year from the date of the bringing of such action at law")
    "A year had passed since the company sued for the money."
    (fun f => ∃ d ∈ f.sued.day?, d.addYears 1 < f.forfeited) (fun f => ∃ d ∈ f.sued.day?, f.forfeited < d.addYears 1)
    (fun _ ⟨d, hd, h⟩ ⟨e, he, h'⟩ => by
      cases Option.mem_unique hd he
      simp only [Day.lt_def] at h h'; omega)
]

/-! ## §162: claims against holders of shares not fully paid

`valid` here means that the claim stands. -/

inductive UnpaidShareHolder where
  /-- First holder or subscriber, or one who sold the shares to a buyer in good faith. -/
  | original
  /-- `knew`: knew or had notice, when buying, that the price was not fully paid. -/
  | buyer (knew : Option Bool)
  /-- Holds the shares as security for a loan. -/
  | lender
  /-- An executor, trustee or guardian, claimed from personally and not from the estate or trust. -/
  | fiduciary
deriving DecidableEq, Repr

structure UnpaidShareClaim where
  holder : UnpaidShareHolder
  /-- Price of this holder's shares, what was paid on it, and what is claimed. A reduction of the company's capital does not make the unpaid part smaller
  (§244(b)). -/
  price : Nat
  paid : Nat
  amount : Nat
  /-- What the company has. -/
  assets : Option Nat
  /-- What its creditors claim. -/
  creditorClaims : Option Nat
  /-- A judgment against the company was enforced, and came back unpaid. -/
  judgmentUnpaid : Bool
  /-- A receiver or trustee of the insolvent company claims, not a creditor. -/
  byReceiver : Bool := false
  /-- Day the shares were issued or, for a subscription, its date. -/
  issued : Day
  claimed : Day
deriving DecidableEq, Repr

def unpaidShareRules : List (Rule UnpaidShareClaim) := [
  .dec "162a.balance" (dgcl "162" "(a)"
      "the sum necessary to complete the amount of the unpaid balance of the consideration for which such shares were issued or are to be issued by the corporation")
    "Part of the price is unpaid, and the claim is for no more than that." (fun c => c.paid < c.price ∧ c.paid + c.amount ≤ c.price),
  .split "162a.assets-short" (dgcl "162" "(a)" "the assets shall be insufficient to satisfy the claims of its creditors")
    "The company does not have enough to pay its creditors." 
    (fun c => ∃ a ∈ c.assets, ∃ d ∈ c.creditorClaims, a < d) (fun c => ∃ a ∈ c.assets, ∃ d ∈ c.creditorClaims, d ≤ a)
    (fun _ ⟨a, ha, d, hd, h⟩ ⟨a', ha', d', hd', h'⟩ => by simp_all; omega),
  -- (f) also speaks of claims by a receiver or trustee, without saying whether they too need the unpaid judgment.
  .split "162b.judgment-first" (dgcl "162" "(b)"
      "after a writ of execution against the corporation has been returned unsatisfied")
    "The creditor first tried to collect a judgment from the company. A receiver's claim without one is left to counsel."
    (·.judgmentUnpaid = true) (fun c => c.judgmentUnpaid = false ∧ c.byReceiver = false)
    (fun _ ⟨h, _⟩ h' => by simp [h] at h'),
  .split "162c.good-faith-buyer" (dgcl "162" "(c)"
      "in good faith and without knowledge or notice that the full consideration therefor has not been paid shall not be personally liable for any unpaid portion of such consideration")
    "Someone who bought the shares knew that they were not fully paid."
    (fun c => c.holder ≠ .buyer none ∧ c.holder ≠ .buyer (some false)) (·.holder = .buyer (some false))
    (fun _ h h' => h'.2 h),
  .dec "162d.lender" (dgcl "162" "(d)"
      "No person holding shares in any corporation as collateral security shall be personally liable as a stockholder but the person pledging such shares shall be considered the holder thereof and shall be so liable")
    "The claim is not against a lender who holds the shares as security." (·.holder ≠ .lender),
  .dec "162d.fiduciary" (dgcl "162" "(d)"
      "No executor, administrator, guardian, trustee or other fiduciary shall be personally liable as a stockholder")
    "The claim is not against an executor or trustee personally." (·.holder ≠ .fiduciary),
  .dec "162e.six-years" (dgcl "162" "(e)"
      "No liability under this section or under § 325 of this title shall be asserted more than 6 years after the issuance of the stock or the date of the subscription upon which the assessment is sought.")
    "The claim came within six years after the shares were issued." (fun c => c.claimed ≤ c.issued.addYears 6)
]

/-! ## §158: asking for a certificate -/

/-- Does a holder of shares have a right to a paper certificate for them? If one was issued and lost, see `lost-certificate-suit`. -/
structure CertificateRequest where
  /-- The board resolved that shares of this class or series have no certificates. -/
  resolvedWithoutPaper : Option Bool
  /-- Only if it did: these very shares had a certificate before, and it has not come back to the company. -/
  oldPaperStillOut : Option Bool := none
  /-- This holder already has a signed certificate for these shares. -/
  alreadyGiven : Bool
deriving DecidableEq, Repr

def certificateRequestRules : List (Rule CertificateRequest) := [
  .dec "158.none-yet" (dgcl "158" "" "Every holder of stock represented by certificates shall be entitled to have a certificate")
    "The holder has no certificate for these shares yet." (·.alreadyGiven = false),
  -- After the resolution, shares with an old certificate stay certificated until it is returned. Whether a new holder gets a new one is left to counsel.
  .split "158.right-to-paper" (dgcl "158" ""
      "The shares of a corporation shall be represented by certificates, provided that the board of directors of the corporation may provide by resolution or resolutions that some or all of any or all classes or series of its stock shall be uncertificated shares.")
    "Shares have certificates, unless the board resolved that this class has none."
    (·.resolvedWithoutPaper = some false) (fun c => c.resolvedWithoutPaper = some true ∧ c.oldPaperStillOut = some false)
    (fun _ h h' => by simp [h.1] at h')
]

/-! ## §168: a lost certificate, and a company that will not replace it -/

/-- Can the owner have the Court of Chancery order new shares or a new certificate? -/
structure LostCertificateSuit where
  /-- The company refused to replace the certificate. -/
  refused : Bool
  /-- The owner asks, or the owner's legal representative. -/
  ownerOrRepresentative : Option Bool
  /-- The court is satisfied that the certificate was lost, stolen or destroyed. -/
  lossShown : Option Bool
  /-- The company showed a good reason not to replace it. -/
  goodReasonAgainst : Option Bool
  /-- The owner has given the bond that the court set in its order, to cover the company if the old certificate turns up. Not needed to ask or to win,
  only before the new shares are issued. -/
  bondGiven : Option Bool
  /-- The complaint names the company, the number and date of the certificate if the owner can find them out, the number of shares and to whom they were
  issued, and says how the certificate was lost. -/
  complaintComplete : Option Bool := none
  /-- Day the complaint and the court's order were served on the company. -/
  served : Event := .unknown
  /-- Day that the order sets for the company to give its reasons. -/
  hearing : Option Day := none
deriving DecidableEq, Repr

def lostCertificateSuitRules : List (Rule LostCertificateSuit) := [
  .dec "168a.refused" (dgcl "168" "(a)" "If a corporation refuses to issue new uncertificated shares or a new certificate of stock in place of a certificate theretofore issued by it")
    "The company refused to replace the certificate." (·.refused = true),
  .attested "168a.owner" (dgcl "168" "(a)" "the owner of the lost, stolen or destroyed certificate or such owner’s legal representatives may apply to the Court of Chancery")
    "The owner or the owner's legal representative asks." (·.ownerOrRepresentative),
  .attested "168b.lost" (dgcl "168" "(b)" "that the certificate therefor has been lost, stolen or destroyed")
    "The court is satisfied that the certificate was lost, stolen or destroyed." (·.lossShown),
  .attested "168b.no-cause" (dgcl "168" "(b)" "no sufficient cause has been shown why new uncertificated shares or a new certificate should not be issued in place thereof")
    "The company shows no good reason against it." (·.goodReasonAgainst.map (!·)),
  -- A complaint can be completed and a new day set, so a fault in these two steps does not end the claim.
  .confirmed "168a.complaint" (dgcl "168" "(a)" "a statement of the circumstances attending such loss, theft or destruction")
    "The complaint identifies the company, the certificate and the shares, and says how the certificate was lost." (·.complaintComplete),
  .split "168a.five-days" (dgcl "168" "(a)" "shall be served upon the corporation at least 5 days before the time designated in the order")
    "The company got the complaint and the order at least 5 days before the day set in the order."
    (fun l => ∃ s ∈ l.served.day?, ∃ h ∈ l.hearing, 5 ≤ s.until h),
  -- Not a condition of the order: the court sets the bond in it. So a missing bond is a step still to take.
  .confirmed "168b.bond" (dgcl "168" "(b)" "the plaintiff give the corporation a bond in such form and with such security as to the court appears sufficient")
    "The owner gives the bond that the court sets in its order, before the new shares are issued." (·.bondGiven)
]

/-- New shares or a new certificate were issued for a lost one, and somebody now claims money from the company over that. May they claim this much? Whether
there is a claim at all is not checked. -/
structure ReissueClaim where
  /-- They were issued because the Court of Chancery ordered it under §168. False if the company replaced the certificate on its own (§167). -/
  issuedByOrder : Bool
  /-- The amount of the bond that the court asked for. -/
  bond : Nat
  claimed : Nat
deriving DecidableEq, Repr

def reissueClaimRules : List (Rule ReissueClaim) := [
  .split "168b.liability-cap" (dgcl "168" "(b)" "shall be liable in an amount in excess of the amount specified in such bond")
    "After a replacement ordered by the court, the company owes no more than the amount of the bond."
    (fun c => c.issuedByOrder = true ∧ c.claimed ≤ c.bond) (fun c => c.issuedByOrder = true ∧ c.bond < c.claimed) (fun _ ⟨_, h⟩ ⟨_, h'⟩ => by omega)
]

/-! ## §159: shares given as security -/

/-- Must the stock ledger say that a transfer is only a pledge? -/
structure PledgeEntry where
  /-- The shares were transferred as security for a debt, and not for good. -/
  asSecurity : Bool
  /-- Both sides asked the company to note this, when the shares were presented for transfer. -/
  bothAsked : Option Bool
  entrySaysSo : Option Bool
deriving DecidableEq, Repr

def pledgeEntryDuties : List (Rule PledgeEntry) := [
  ((Rule.attested "159.pledge" (dgcl "159" "" "Whenever any transfer of shares shall be made for collateral security, and not absolutely, it shall be so expressed in the entry of transfer")
    "If both sides asked, the entry says that the transfer is only for security." (·.entrySaysSo)).whenKnown (·.bothAsked)).when (·.asSecurity = true)
]

/-! ## §§375, 379, 380: limits on companies from elsewhere -/

/-- Does a registered company from elsewhere keep its right to do business in Delaware, if it does not file its annual reports? -/
structure ForeignReportGap where
  /-- It has filed no annual report within a period of 2 years. -/
  twoYearsWithout : Option Bool
  /-- The Secretary of State has ended its right. -/
  ended : Bool
deriving DecidableEq, Repr

def foreignReportGapRules : List (Rule ForeignReportGap) := [
  -- The Secretary of State has to end the right. Until then the statute does not say that it is gone.
  .split "375.two-years" (dgcl "375" "" "shall terminate the right of the foreign corporation to do business within this State upon failure of the corporation to file an annual report within any 2-year period")
    "The company filed a report within the last 2 years, and its right has not been ended."
    (fun r => r.ended = false ∧ r.twoYearsWithout = some false) (·.ended = true) (fun _ h h' => by simp [h] at h')
]

/-- May a company from elsewhere do banking business in Delaware? -/
structure ForeignBanking where
  /-- It discounts notes, takes deposits, trades in bills of exchange, or issues notes that circulate as money. -/
  banking : Option Bool
  /-- Title 5 allows it: subchapter VII of chapter 7, or chapter 14. -/
  allowedByBankingLaw : Option Bool
deriving DecidableEq, Repr

def foreignBankingRules : List (Rule ForeignBanking) := [
  (Rule.attested "379a.banking" (dgcl "379" "(a)" "No foreign corporation shall, within the limits of this State, by any implication or construction, be deemed to possess the power of discounting bills, notes or other evidence of debt, of receiving deposits")
    "The banking law of Delaware allows it. A clause in the company's own charter is not enough." (·.allowedByBankingLaw)).whenKnown (·.banking)
]

/-- May a corporation from elsewhere serve in Delaware as executor, guardian or trustee? -/
structure ForeignFiduciary where
  /-- It is organized under the law of another state of the United States or of the District of Columbia. -/
  fromTheUnitedStates : Bool
  /-- Its charter or bylaws allow it to act in this way. -/
  allowedByItsPapers : Option Bool
  /-- It is named in a will probated in Delaware, or in a deed of trust, a mortgage or another agreement. -/
  named : Bool
  /-- Its home law gives the same right to Delaware corporations. -/
  homeLawGivesSame : Option Bool
deriving DecidableEq, Repr

def foreignFiduciaryRules : List (Rule ForeignFiduciary) := [
  -- §380 does not speak of companies from other countries.
  .split "380.home" (dgcl "380" "" "organized and doing business under the laws of the District of Columbia or of any state of the United States other than Delaware")
    "The company comes from another state or the District of Columbia." (·.fromTheUnitedStates = true),
  .attested "380.papers" (dgcl "380" "" "duly authorized by its certificate of incorporation or bylaws so to act")
    "Its charter or bylaws allow it to act as executor, guardian or trustee." (·.allowedByItsPapers),
  -- §380 does not speak of a company that a court appoints.
  .split "380.named" (dgcl "380" "" "may be appointed by any last will and testament or other testamentary writing, probated within this State, or by a deed of trust, mortgage or other agreement")
    "A will probated in Delaware, a deed of trust, a mortgage or another agreement names it." (·.named = true),
  .attested "380.same-right" (dgcl "380" "" "confer like powers upon corporations organized and doing business under the laws of this State")
    "The law of its home gives the same right to Delaware corporations." (·.homeLawGivesSame)
]

end GovLean.US.DE
