import GovLean.US.DE.Rulings.Board

/-! # §§152, 153, 161: issuing stock, and delegating its issuance -/

namespace GovLean.US.DE

/-- A §152(b) resolution letting someone other than the board issue stock. Each limit is
optional here because leaving one out is the classic defect. -/
structure Delegation where
  maxShares : Option Nat
  period : Option (Day × Day)
  /-- Minimum consideration per share, in 1/10000 of a dollar. -/
  minPrice : Option Nat
  delegate : String
  /-- A limit was made to depend on the delegate's own determination (barred by §152(c)). -/
  limitsSetByDelegate : Bool
  /-- Shares already issued under this same resolution. -/
  usedBefore : Nat
deriving DecidableEq, Repr

/-- What the board itself decided when it did not delegate: how many, when, at what price. -/
structure Terms where
  /-- The most that may be issued under the resolution. -/
  shares : Nat
  /-- Shares already issued under the same resolution. -/
  usedBefore : Nat
  period : Day × Day
  /-- Price per share, in 1/10000 of a dollar. -/
  price : Nat
deriving DecidableEq, Repr

inductive Authority where
  | board (t : Terms)
  | delegated (d : Delegation)
deriving DecidableEq, Repr

structure Issuance where
  board : BoardAct
  /-- Day the board resolution was adopted. It has to be in writing (*Grimes v. Alteon*, Del. 2002). -/
  resolved : Day
  issuedOn : Day
  shares : Nat
  /-- Consideration per share, in 1/10000 of a dollar. -/
  price : Nat
  /-- Par value per share in the same unit; `none` for stock without par value. -/
  par : Option Nat
  authorized : Nat
  /-- Shares of the class already issued before this issuance. -/
  alreadyIssued : Nat
  /-- Shares subscribed for or otherwise committed (options, warrants, conversions), not counting
  any commitment that this issuance itself satisfies. -/
  committed : Nat
  /-- Must name the same person the same way as `Delegation.delegate`. -/
  recipient : String
  /-- With a delegation: a body decides, such as a committee, and the recipient sits on it. False if one person decides, or if
  the recipient is not a member. -/
  recipientInBody : Option Bool := none
  authority : Authority
  /-- The charter leaves the price of new shares to the board. Rarely, a charter reserves it to the stockholders: enter `false`, and see
  `stockholder-price`. If this is left out, the answer assumes that the board may set it. -/
  priceLeftToBoard : Option Bool := some true
deriving DecidableEq, Repr

namespace Issuance

def delegation (i : Issuance) : Option Delegation :=
  match i.authority with
  | .board _ => none
  | .delegated d => some d

/-- The board's own terms were followed. -/
def TermsFollowed (i : Issuance) : Prop :=
  match i.authority with
  | .board t => t.usedBefore + i.shares ≤ t.shares ∧ t.period.1 ≤ i.issuedOn ∧ i.issuedOn ≤ t.period.2 ∧
      i.price = t.price
  | .delegated _ => True

/-- §152(e): the minimum price fixed by the resolution is itself at least par. -/
def MinimumAtLeastPar (i : Issuance) : Prop :=
  ∀ d ∈ i.delegation, ∀ m ∈ d.minPrice, ∀ p ∈ i.par, p ≤ m
deriving Decidable

instance (i : Issuance) : Decidable i.TermsFollowed := by unfold TermsFollowed; split <;> infer_instance

def LimitsFixed (i : Issuance) : Prop :=
  match i.delegation with
  | none => True
  | some d => d.maxShares.isSome ∧ d.period.isSome ∧ d.minPrice.isSome ∧
      d.limitsSetByDelegate = false

def WithinLimits (i : Issuance) : Prop :=
  match i.delegation with
  | none => True
  | some d =>
      (∀ m ∈ d.maxShares, d.usedBefore + i.shares ≤ m) ∧
      (∀ p ∈ d.period, p.1 ≤ i.issuedOn ∧ i.issuedOn ≤ p.2) ∧
      (∀ m ∈ d.minPrice, m ≤ i.price)

def NotSelf (i : Issuance) : Prop := ∀ d ∈ i.delegation, d.delegate ≠ i.recipient
deriving Decidable

instance (i : Issuance) : Decidable i.LimitsFixed := by unfold LimitsFixed; split <;> infer_instance
instance (i : Issuance) : Decidable i.WithinLimits := by unfold WithinLimits; split <;> infer_instance

end Issuance

def issuanceRules : List (Rule Issuance) :=
  boardRules.map (·.on Issuance.board) ++ [
  .dec "152a.board-first" (dgcl "152" "(a)"
      "Stock may be issued in 1 or more transactions, in the numbers, at the times and for the consideration as set forth in a resolution of the board of directors.")
    "The board resolution came before the issuance." (fun i => i.resolved ≤ i.issuedOn),
  .dec "152a.terms" (dgcl "152" "(a)"
      "in the numbers, at the times and for the consideration as set forth in a resolution of the board of directors")
    "Without a delegation, the issuance stays within the number, time and price the board resolved." (·.TermsFollowed),
  .attested "153d.board-price" (dgcl "153" "(d)"
      "If the certificate of incorporation reserves to the stockholders the right to determine the consideration for the issue of any shares")
    "The charter does not reserve the price of shares to the stockholders." (·.priceLeftToBoard),
  .dec "152b.limits-fixed" (dgcl "152" "(b)"
      "provided the resolution fixes (i) a maximum number of shares that may be issued pursuant to such resolution, (ii) a time period during which such shares may be issued and (iii) the minimum consideration for which such shares may be issued")
    "A delegating resolution fixes a share cap, a period and a minimum price itself."
    (·.LimitsFixed),
  .dec "152b.within-limits" (dgcl "152" "(b)"
      "provided the resolution fixes (i) a maximum number of shares that may be issued pursuant to such resolution, (ii) a time period during which such shares may be issued and (iii) the minimum consideration for which such shares may be issued")
    "The delegate stayed within the cap, the period and the minimum price." (·.WithinLimits),
  .split "152b.no-self-issue" (dgcl "152" "(b)"
      "No such resolution shall permit a person or body to issue stock to such person or body.")
    "The delegate did not issue stock to itself. An issue to a member of the body that decides is left to counsel."
    (fun i => i.NotSelf ∧ (i.delegation.isSome → i.recipientInBody = some false)) (fun i => ¬ i.NotSelf) (fun _ h h' => h h'.1),
  .dec "153a.par" (dgcl "153" "(a)"
      "Shares of stock with par value may be issued for such consideration, having a value not less than the par value of the shares so issued")
    "The price is at least par value." (fun i => ∀ p ∈ i.par, p ≤ i.price),
  .dec "152e.minimum" (dgcl "152" "(e)"
      "The minimum consideration for which shares of stock may be issued by the corporation may not be less than the consideration (if any) required under § 153 of this title.")
    "The minimum price given to a delegate is at least par value." (·.MinimumAtLeastPar),
  .split "161.authorized" (dgcl "161" ""
      "issue or take subscriptions for additional shares of its capital stock up to the amount authorized in its certificate of incorporation")
    "The issuance fits within the authorized shares. If it fits only by eating into shares committed to others, that is left to counsel."
    (fun i => i.alreadyIssued + i.committed + i.shares ≤ i.authorized)
    (fun i => i.authorized < i.alreadyIssued + i.shares ∨
      (0 < i.shares ∧ i.authorized ≤ i.alreadyIssued + i.committed))
    (fun i h hp => by omega)
]

end GovLean.US.DE
