import GovLean.US.DE.DGCL.Issuance

/-!
# §157: granting options

The grant itself. Buying the shares when the option is exercised is an issuance, see `Issuance.lean`. Outside this file:
the equity plan and its size, tax (§409A), securities law and vesting.
-/

namespace GovLean.US.DE

/-- What the board itself decided when it did not delegate. -/
structure GrantTerms where
  /-- The most shares that options under the resolution may cover. -/
  shares : Nat
  /-- Shares covered by earlier grants under the same resolution. -/
  usedBefore : Nat
  /-- When options may be granted. -/
  period : Day × Day
  /-- The exercise price that the resolution sets, in 1/10000 of a dollar. Enter it if there is one: only then is the
  grant compared with it. -/
  strike : Option Nat := none
  /-- First and last day on which the resolution lets the shares be bought. Enter it too: only then is it compared. -/
  exercise : Option (Day × Option Day) := none
  /-- What the holder pays for the options themselves according to the resolution, in 1/10000 of a dollar for each share they cover. Leave it out if
  the resolution sets no such price. -/
  optionPrice : Option Nat := none
deriving DecidableEq, Repr

/-- A §157(c) resolution letting someone other than the board grant options. Each limit is optional here because
leaving one out is the classic defect. -/
structure GrantDelegation where
  maxShares : Option Nat
  /-- When options may be granted. -/
  grantPeriod : Option (Day × Day)
  /-- When the shares may be bought. -/
  exercisePeriod : Option (Day × Day)
  /-- Minimum price per share on exercise, in 1/10000 of a dollar. -/
  minStrike : Option Nat
  /-- The least that holders have to pay for the options themselves, in 1/10000 of a dollar for each share they cover. Leave it out if the resolution
  sets none. -/
  minOptionPrice : Option Nat := none
  /-- The person or body that may grant. -/
  delegate : String
  /-- A limit was made to depend on the delegate's own determination (barred by §157(d)). -/
  limitsSetByDelegate : Bool
  /-- Shares covered by earlier grants of the delegate under this resolution. -/
  usedBefore : Nat
deriving DecidableEq, Repr

inductive GrantAuthority where
  | board (t : GrantTerms)
  | delegated (d : GrantDelegation)
deriving DecidableEq, Repr

structure OptionGrant where
  board : BoardAct
  /-- Day the board resolution was adopted. -/
  resolved : Day
  grantedOn : Day
  /-- Shares that the options cover. -/
  shares : Nat
  /-- Price per share on exercise, in 1/10000 of a dollar. -/
  strike : Nat
  /-- What the holder pays for the options themselves, in 1/10000 of a dollar for each share they cover. Warrants are often sold. Options for people
  who work for the company cost nothing as a rule, and that is assumed if this is left out. -/
  optionPrice : Nat := 0
  /-- First and last day on which the shares may be bought. No last day if the right never ends. -/
  exercise : Day × Option Day
  /-- The charter or a board resolution states the terms, when the shares may be bought and at what price, and the grant
  follows them. Only counts without a delegation, because a delegate may set these terms within the board's limits. -/
  termsStated : Bool
  /-- Par value per share in the same unit; `none` for stock without par value. -/
  par : Option Nat
  /-- The company will deliver shares that it already holds itself (treasury shares). Those may go below par. -/
  treasury : Option Bool := none
  /-- If so: how many it holds that are not promised to others. -/
  treasuryHeld : Option Nat := none
  authorized : Nat
  alreadyIssued : Nat
  /-- Shares already promised to others (options, warrants, conversions), not counting this grant. -/
  committed : Nat
  /-- The charter allows the grant. Preferred stock often comes with a veto, so somebody has to look: `none` until then. -/
  charterAllows : Option Bool
  /-- Must name the same person the same way as `GrantDelegation.delegate`. -/
  recipient : String
  /-- With a delegation: a body decides, such as a committee, and the recipient sits on it. False if one person decides, or if
  the recipient is not a member. -/
  recipientInBody : Option Bool := none
  authority : GrantAuthority
deriving DecidableEq, Repr

namespace OptionGrant

def delegation (g : OptionGrant) : Option GrantDelegation :=
  match g.authority with
  | .board _ => none
  | .delegated d => some d

def boardTerms (g : OptionGrant) : Option GrantTerms :=
  match g.authority with
  | .board t => some t
  | .delegated _ => none

def TermsFollowed (g : OptionGrant) : Prop :=
  match g.authority with
  | .board t => t.usedBefore + g.shares ≤ t.shares ∧ t.period.1 ≤ g.grantedOn ∧ g.grantedOn ≤ t.period.2
  | .delegated _ => True
instance (g : OptionGrant) : Decidable g.TermsFollowed := by unfold TermsFollowed; split <;> infer_instance

/-- The first period lies within the second. A period without a last day only fits into another one without. -/
def Inside (a b : Day × Option Day) : Prop := b.1 ≤ a.1 ∧ ∀ last ∈ b.2, ∃ d ∈ a.2, d ≤ last
deriving Decidable

/-- Price and exercise period are those of the resolution, as far as it was entered. -/
def TermsKept (g : OptionGrant) : Prop :=
  match g.authority with
  | .board t => (∀ s ∈ t.strike, g.strike = s) ∧ ∀ e ∈ t.exercise, g.exercise = e
  | .delegated _ => True
instance (g : OptionGrant) : Decidable g.TermsKept := by unfold TermsKept; split <;> infer_instance

/-- Another price, or a period that goes beyond the resolution. A shorter period is a gap: the board may have meant the
longest one allowed. -/
def TermsChanged (g : OptionGrant) : Prop :=
  match g.authority with
  | .board t => (∃ s ∈ t.strike, g.strike ≠ s) ∨ ∃ e ∈ t.exercise, ¬ Inside g.exercise e
  | .delegated _ => False
instance (g : OptionGrant) : Decidable g.TermsChanged := by unfold TermsChanged; split <;> infer_instance

theorem kept_not_changed (g : OptionGrant) (h : g.TermsChanged) : ¬ g.TermsKept := by
  unfold TermsChanged at h
  unfold TermsKept
  split at h
  · rintro ⟨h1, h2⟩
    rcases h with ⟨s, hs, h⟩ | ⟨e, he, h⟩
    · exact h (h1 s hs)
    · rw [h2 e he] at h
      exact h ⟨Int.le_refl _, fun d hd => ⟨d, hd, Int.le_refl _⟩⟩
  · exact h.elim

def LimitsFixed (g : OptionGrant) : Prop :=
  ∀ d ∈ g.delegation, d.maxShares.isSome ∧ d.grantPeriod.isSome ∧ d.exercisePeriod.isSome ∧ d.minStrike.isSome ∧
    d.limitsSetByDelegate = false
deriving Decidable

def WithinLimits (g : OptionGrant) : Prop :=
  ∀ d ∈ g.delegation,
    (∀ m ∈ d.maxShares, d.usedBefore + g.shares ≤ m) ∧
    (∀ p ∈ d.grantPeriod, p.1 ≤ g.grantedOn ∧ g.grantedOn ≤ p.2) ∧
    (∀ p ∈ d.exercisePeriod, Inside g.exercise (p.1, some p.2)) ∧
    (∀ m ∈ d.minStrike, m ≤ g.strike)
deriving Decidable

def NotSelf (g : OptionGrant) : Prop := ∀ d ∈ g.delegation, d.delegate ≠ g.recipient
deriving Decidable

/-- The price on exercise is at least par, and so is the lowest price a delegate may set. -/
def AtLeastPar (g : OptionGrant) : Prop :=
  ∀ p ∈ g.par, p ≤ g.strike ∧ ∀ d ∈ g.delegation, ∀ m ∈ d.minStrike, p ≤ m
deriving Decidable

/-- Enough shares to deliver: unissued ones or, if the company uses its own, those it holds. -/
def EnoughShares (g : OptionGrant) : Prop :=
  if g.treasury = some true then ∃ n ∈ g.treasuryHeld, g.shares ≤ n else g.alreadyIssued + g.committed + g.shares ≤ g.authorized
instance (g : OptionGrant) : Decidable g.EnoughShares := by unfold EnoughShares; split <;> infer_instance

end OptionGrant

def optionCore : List (Rule OptionGrant) := [
  .attested "157a.charter" (dgcl "157" "(a)" "Subject to any provisions in the certificate of incorporation")
    "Someone read the charter, and nothing in it stops the grant, such as a veto of the preferred stock."
    (·.charterAllows),
  .dec "157b.board-first" (dgcl "157" "(b)"
      "Rights and options may be issued in 1 or more transactions, in the numbers, at the times and for the consideration as set forth in a resolution of the board of directors.")
    "The board resolution came before the grant." (fun g => g.resolved ≤ g.grantedOn),
  .dec "157b.numbers" (dgcl "157" "(b)"
      "in the numbers, at the times and for the consideration as set forth in a resolution of the board of directors")
    "Without a delegation, the grant stays within the number and time the board resolved." (·.TermsFollowed),
  (Rule.split "157b.exercise-terms" (dgcl "157" "(b)"
      "shall be as stated in the certificate of incorporation, or in a resolution of the board of directors")
    "Without a delegation, the charter or a board resolution says when the shares can be bought and at what price, and the grant says the same."
    (fun g => g.termsStated = true ∧ g.TermsKept) (fun g => g.termsStated = false ∨ g.TermsChanged)
    (fun g h ⟨h1, h2⟩ => h.elim (fun h => by simp [h1] at h) (g.kept_not_changed · h2))).when (·.delegation = none),
  -- A price that the resolution does not mention is a question.
  .split "157b.option-price" (dgcl "157" "(b)" "for the consideration as set forth in a resolution of the board of directors")
    "Without a delegation, holders paid for the options themselves what the board resolved."
    (fun g => ∀ t ∈ g.boardTerms, g.optionPrice = t.optionPrice.getD 0) (fun g => ∃ t ∈ g.boardTerms, ∃ p ∈ t.optionPrice, g.optionPrice ≠ p)
    (fun _ ⟨t, ht, p, hp, h⟩ h' => by have := h' t ht; simp_all),
  .dec "157c.limits-fixed" (dgcl "157" "(c)"
      "provided that the resolution fixes (i) the maximum number of shares issuable upon exercise of the rights or options that may be issued pursuant to such resolution, (ii) a time period during which such rights or options, and a time period during which the shares issuable upon exercise thereof, may be issued, and (iii) the minimum consideration (if any) for which such rights or options may be issued and the minimum consideration for the shares issuable upon exercise thereof")
    "A delegating resolution itself fixes a share cap, a grant period, an exercise period and a minimum exercise price. The delegate does not set them (§157(d))."
    (·.LimitsFixed),
  .dec "157c.within-limits" (dgcl "157" "(c)"
      "provided that the resolution fixes (i) the maximum number of shares issuable upon exercise of the rights or options that may be issued pursuant to such resolution")
    "The delegate stayed within the cap, both periods and the minimum price." (·.WithinLimits),
  .dec "157c.option-price" (dgcl "157" "(c)" "(iii) the minimum consideration (if any) for which such rights or options may be issued")
    "The delegate asked at least the lowest price that the resolution sets for the options themselves, if it sets one."
    (fun g => ∀ d ∈ g.delegation, ∀ m ∈ d.minOptionPrice, m ≤ g.optionPrice),
  .split "157c.no-self-grant" (dgcl "157" "(c)"
      "No such resolution shall permit a person or body to issue rights or options to such person or body.")
    "The delegate did not grant options to itself. A grant to a member of the body that decides is left to counsel."
    (fun g => g.NotSelf ∧ (g.delegation.isSome → g.recipientInBody = some false)) (fun g => ¬ g.NotSelf) (fun _ h h' => h h'.1),
  (Rule.dec "157e.par" (dgcl "157" "(e)"
      "The minimum consideration for which shares of stock of the corporation may be issued upon exercise of such rights or options shall be no less than the consideration (if any) required by § 153 of this title.")
    "The exercise price is at least par value, unless the company delivers shares that it holds itself."
    (·.AtLeastPar)).whenKnown (·.treasury.map (!·)),
  -- §161 limits issuing shares, not promising them. So a shortfall is no breach, but a promise that §161 does not let the company keep is not
  -- one to approve either: left open.
  .split "157.enough-shares" (dgcl "161" ""
      "issue or take subscriptions for additional shares of its capital stock up to the amount authorized in its certificate of incorporation")
    "Enough authorized shares are left to honor the options, or enough of the company's own shares if it delivers those. If not, more are needed before they are exercised."
    (·.EnoughShares)
]

def optionRules : List (Rule OptionGrant) := boardRules.map (·.on OptionGrant.board) ++ optionCore

end GovLean.US.DE
