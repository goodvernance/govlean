import GovLean.US.DE.DGCL.Lifecycle

/-! # §§125, 126, 165, 166, 215, 221: degrees, banking, subscriptions for stock, corporations without stock, votes for lenders -/

namespace GovLean.US.DE

/-! ## §126: no banking -/

/-- What a company formed under this chapter plans to do with money. -/
structure MoneyBusiness where
  /-- It takes deposits of money from the public. -/
  takesDeposits : Bool
  /-- It issues notes or other debt meant to circulate as money. -/
  issuesMoney : Bool
deriving DecidableEq, Repr

def moneyBusinessRules : List (Rule MoneyBusiness) := [
  .dec "126a.deposits" (dgcl "126" "(a)" "No corporation organized under this chapter shall possess the power of issuing bills, notes, or other evidences of debt for circulation as money, or the power of carrying on the business of receiving deposits of money.")
    "The company does not take deposits." (·.takesDeposits = false),
  .dec "126a.money" (dgcl "126" "(a)" "No corporation organized under this chapter shall possess the power of issuing bills, notes, or other evidences of debt for circulation as money")
    "The company does not issue debt that circulates as money." (·.issuesMoney = false)
]

/-! ## §§165, 166: promises to buy stock -/

/-- The company holds someone to a promise to buy its stock (a subscription). -/
structure Subscription where
  inWriting : Bool
  /-- Signed by the buyer or the buyer's agent. -/
  signed : Bool
  /-- Day of the subscription. -/
  date : Day
  /-- The company did not exist yet on that day. -/
  beforeFormation : Bool
  /-- Day the buyer tried to back out, if they did. -/
  withdrawnOn : Event := .never
  /-- The subscription itself lets the buyer back out. -/
  allowsWithdrawal : Bool := false
  /-- The company agreed to let the buyer out. -/
  releaseAgreed : Bool := false
  /-- All other subscribers agreed to let the buyer out. By law that is enough only for a promise made before the company
  existed. -/
  othersAgreed : Bool := false
deriving DecidableEq, Repr

namespace Subscription
/-- §165 holds the buyer to a promise made before the company existed. It is silent on promises made later. -/
def Held (s : Subscription) : Prop :=
  s.allowsWithdrawal = false ∧ s.releaseAgreed = false ∧ s.othersAgreed = false ∧
    (s.beforeFormation = true ∧ ∀ d ∈ s.withdrawnOn.day?, d < Lifecycle.monthsAfter s.date 6)
deriving Decidable
def Released (s : Subscription) : Prop :=
  s.allowsWithdrawal = true ∨ s.releaseAgreed = true ∨ (s.othersAgreed = true ∧ s.beforeFormation = true)
deriving Decidable
end Subscription

def subscriptionRules : List (Rule Subscription) := [
  .dec "166.signed" (dgcl "166" "" "unless in writing and signed by the subscriber or by such subscriber’s agent")
    "The promise is in writing and signed by the buyer or their agent." (fun s => s.inWriting = true ∧ s.signed = true),
  ((Rule.split "165.six-months" (dgcl "165" ""
      "shall be irrevocable, except with the consent of all other subscribers or the corporation, for a period of 6 months from its date")
    "The buyer tried to back out within the six months in which a promise made before the company was formed is binding."
    (·.Held) (·.Released) (fun s h h' => by
      obtain ⟨h1, h2, h3, _⟩ := h'
      rcases h with h | h | h <;> simp_all)).dated (·.withdrawnOn)).when (·.withdrawnOn ≠ .never)
]

/-! ## §141(b): who may be a director -/

structure DirectorChoice where
  /-- A human being, not a company or a trust. -/
  naturalPerson : Bool
  ownsStock : Bool := false
  /-- The certificate of incorporation or the bylaws say that directors must own stock. -/
  mustOwnStock : Bool := false
  /-- The person meets every other condition in the certificate of incorporation and the bylaws. True if there is none. -/
  otherwiseQualified : Option Bool
deriving DecidableEq, Repr

def directorChoiceRules : List (Rule DirectorChoice) := [
  .dec "141b.natural-person" (dgcl "141" "(b)" "each of whom shall be a natural person")
    "The director is a human being, not a company." (·.naturalPerson = true),
  .dec "141b.stockholder" (dgcl "141" "(b)" "Directors need not be stockholders unless so required by the certificate of incorporation or the bylaws.")
    "The director owns stock, if the certificate of incorporation or the bylaws ask for it." (fun d => d.mustOwnStock = true → d.ownsStock = true),
  .attested "141b.qualifications" (dgcl "141" "(b)" "The certificate of incorporation or bylaws may prescribe other qualifications for directors.")
    "The director meets the other conditions in the certificate of incorporation and the bylaws." (·.otherwiseQualified)
]

/-! ## §221: votes for lenders -/

/-- Holders of notes, bonds or other debt claim the rights of stockholders. -/
structure LenderRights where
  /-- They want to vote. -/
  vote : Bool
  /-- They want to see the books. -/
  inspect : Bool
  /-- The certificate of incorporation gives them this vote. A note, a contract or a bylaw is not enough. -/
  charterGivesVote : Bool
  /-- The certificate of incorporation gives them this access. -/
  charterGivesInspection : Bool
  /-- The note or a contract with the company promises them access to the books. -/
  contractGivesInspection : Bool := false
deriving DecidableEq, Repr

def lenderRightsRules : List (Rule LenderRights) := [
  .dec "221.vote" (dgcl "221" "" "Every corporation may in its certificate of incorporation confer upon the holders of any bonds, debentures or other obligations issued or to be issued by the corporation the power to vote")
    "The certificate of incorporation gives lenders the vote." (fun r => r.vote = true → r.charterGivesVote = true),
  -- A contract may promise a lender information. It is then a contract right, which this section does not deal with.
  .split "221.inspection" (dgcl "221" "" "may confer upon such holders of bonds, debentures or other obligations the same right of inspection of its books, accounts and other records")
    "The certificate of incorporation gives lenders access to the books. A promise in a contract is left to counsel."
    (fun r => r.inspect = true → r.charterGivesInspection = true)
    (fun r => r.inspect = true ∧ r.charterGivesInspection = false ∧ r.contractGivesInspection = false)
    (fun _ ⟨h1, h2, _⟩ h => by simp [h h1] at h2)
]

/-! ## §125: academic degrees -/

/-- May a corporation formed after April 18, 1945 confer academic or honorary degrees? -/
structure DegreeGranting where
  /-- The charter, or an amendment of it, gives this power. -/
  charterGives : Bool
  /-- Before that document was filed, the Department of Education put its approval on it. For a law school in Delaware, the temporary approval that
  follows from the inspection reports is enough while it is not suspended, but only for standard academic law degrees (§125, second paragraph). -/
  approvedBeforeFiling : Option Bool
deriving DecidableEq, Repr

/-- May a corporation run a private business or trade school? -/
structure TradeSchool where
  /-- Before the charter, or an amendment of it, was filed, the Department of Education put its approval for the school on it. -/
  approvedBeforeFiling : Option Bool
deriving DecidableEq, Repr

def tradeSchoolRules : List (Rule TradeSchool) := [
  .attested "125.trade-school" (dgcl "125" "" "no corporation shall have the power to conduct a private business or trade school unless the certificate of incorporation or an amendment thereof, prior to its being filed in the office of the Secretary of State, shall have endorsed thereon the approval of the Department of Education")
    "The Department of Education approved the document before it was filed." (·.approvedBeforeFiling)
]

def degreeGrantingRules : List (Rule DegreeGranting) := [
  .dec "125.charter" (dgcl "125" "" "shall have power to confer academic or honorary degrees unless the certificate of incorporation or an amendment thereof shall so provide")
    "The charter gives the power to confer degrees." (·.charterGives = true),
  .attested "125.approved" (dgcl "125" "" "shall have endorsed thereon the approval of the Department of Education of this State")
    "The Department of Education approved the document before it was filed, or a law school has the temporary approval." (·.approvedBeforeFiling)
]

end GovLean.US.DE
