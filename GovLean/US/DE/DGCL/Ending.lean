import GovLean.US.DE.DGCL.Lifecycle

/-!
# §§273 to 312: around the end of a company

Short questions that come with a dissolution, a receivership or a return: from which day, who must be told, what must be paid first. The steps themselves are in
`Lifecycle.lean`.
-/

namespace GovLean.US.DE
open Lifecycle

/-! ## §277: taxes first -/

/-- What happens to this Delaware corporation. -/
inductive TaxedDeal where
  /-- It ends in a merger. -/
  | disappearsInMerger
  /-- It survives a merger. The law says "merged", which may or may not mean the survivor too: open if something is owed. -/
  | survivesMerger
  /-- It becomes an LLC or another entity (§266). -/
  | converts
  /-- It moves abroad and is no longer a Delaware corporation (§390). -/
  | leavesDelaware
  /-- It moves abroad and stays a Delaware corporation as well (§390). The rule leaves this out. -/
  | staysInDelawareToo
deriving DecidableEq, Repr

/-- §277: taxes and reports before a merger, a conversion or a move abroad. For a dissolution see `dissolution-filing-duties`. If the Secretary of State certifies the
filing all the same, the step takes effect (last sentence of §277). -/
structure TaxesBeforeDeal where
  deal : TaxedDeal
  /-- Franchise tax still owed, up to the end of the month in which the step takes effect. -/
  franchiseTaxOwed : Nat
  /-- Annual reports not yet filed, the final one for the year of the step included. -/
  reportsMissing : Nat
deriving DecidableEq, Repr

def TaxedDeal.bound : TaxedDeal → Option Bool
  | .disappearsInMerger | .converts | .leavesDelaware => some true
  | .staysInDelawareToo => some false
  | .survivesMerger => none

def taxesBeforeDealDuties : List (Rule TaxesBeforeDeal) := [
  (Rule.dec "277.deal-taxes" (dgcl "277" "(1)"
      "All franchise taxes due to or assessable by the State including all franchise taxes due or which would be due or assessable for the entire calendar month during which such dissolution, merger, transfer or conversion becomes effective have been paid")
    "Before a merger, a conversion or a move that ends the Delaware company, all franchise tax is paid, up to the end of that month."
    (·.franchiseTaxOwed = 0)).whenKnown (·.deal.bound),
  (Rule.dec "277.deal-reports" (dgcl "277" "(2)"
      "All annual franchise tax reports including a final annual franchise tax report for the year in which such dissolution, merger, transfer or conversion becomes effective have been filed")
    "By then all annual reports are filed, including a final one for that year." (·.reportsMissing = 0)).whenKnown (·.deal.bound)
]

/-! ## §273(c): a charity ends a joint venture -/

/-- One of the two halves of a charitable corporation without stock asked the court to end their joint venture (see `joint-venture-petition`). -/
structure CharityPetition where
  /-- Day the petition was filed with the Court of Chancery. -/
  petitionFiled : Day
  /-- Day the Attorney General of Delaware was given a copy. -/
  copySent : Event
  today : Day
deriving DecidableEq, Repr

def charityPetitionDuties : List (Rule CharityPetition) := [
  .split "273c.attorney-general" (dgcl "273" "(c)"
      "the petitioner shall provide a copy of any petition referred to in subsection (a) of this section to the Attorney General of the State of Delaware within 1 week of its filing with the Court of Chancery")
    "The Attorney General got a copy of the petition within 1 week."
    (fun p => InTime p.copySent ⟨p.petitionFiled.n + 7⟩) (fun p => Missed p.copySent ⟨p.petitionFiled.n + 7⟩ p.today) (fun _ h => h.1)
]

/-! ## §275(g), (h): from which day -/

/-- Was the company dissolved by a certain day, by vote or by an end date in its charter? A dissolution that was undone later (§311), one by a court and an early closing
(§274) are not looked at. -/
structure DissolutionDay where
  /-- The day on which the charter ends the company, as last changed. Leave it out only if the charter sets none. -/
  charterEndDate : Option Day
  /-- Day the certificate of dissolution took effect. -/
  certificateEffective : Event
  /-- The day the question is about. -/
  on : Day
deriving DecidableEq, Repr

namespace DissolutionDay
/-- One of the two days came before. -/
def Before (d : DissolutionDay) : Prop := (∃ e ∈ d.charterEndDate, e < d.on) ∨ ∃ e ∈ d.certificateEffective.day?, e < d.on
deriving Decidable
/-- Neither day has come. -/
def NotYet (d : DissolutionDay) : Prop :=
  d.certificateEffective ≠ .unknown ∧ (∀ e ∈ d.charterEndDate, d.on < e) ∧ ∀ e ∈ d.certificateEffective.day?, d.on < e
deriving Decidable
theorem not_yet_not_before (d : DissolutionDay) (h : d.NotYet) : ¬ d.Before := by
  rintro (⟨e, he, h'⟩ | ⟨e, he, h'⟩)
  · have := h.2.1 e he; simp only [Day.lt_def] at *; omega
  · have := h.2.2 e he; simp only [Day.lt_def] at *; omega
end DissolutionDay

def dissolutionDayRules : List (Rule DissolutionDay) := [
  -- On the day itself it depends on the hour.
  .split "275g.end-day" (dgcl "275" "(g)" "A corporation shall be dissolved upon the earlier of:")
    "The end date in the charter had passed, or a certificate of dissolution had taken effect. The earlier of the two counts."
    (·.Before) (·.NotYet) DissolutionDay.not_yet_not_before
]

/-- Legal papers reach the registered agent of a company that is dissolved. Do they still count as handed to the company? If the agent resigned or was replaced before, see
`agent-resignation`. -/
structure AgentAfterDissolution where
  /-- Day the certificate of dissolution took effect. `never`: none was filed. The agent then goes on, even after an end date in the charter. -/
  certificateEffective : Event
  /-- Day the papers reached the agent. -/
  served : Day
deriving DecidableEq, Repr

def agentAfterDissolutionRules : List (Rule AgentAfterDissolution) := [
  (Rule.split "275h.agent" (dgcl "275" "(h)"
      "The authority and responsibilities of the registered agent of a dissolved corporation terminate at the time of the effectiveness of the filing of the certificate of dissolution")
    "The papers reached the agent before the certificate of dissolution took effect. After that day they go to the Secretary of State."
    (fun a => ∀ d ∈ a.certificateEffective.day?, a.served < d) (fun a => ∃ d ∈ a.certificateEffective.day?, d < a.served)
    (fun _ ⟨d, hd, h⟩ h' => by have := h' d hd; simp only [Day.lt_def] at *; omega)).dated (·.certificateEffective)
]

/-! ## §§275(i), 381(d), 382(c): serving a company through the Secretary of State -/

inductive ServedCompany where
  /-- A dissolved Delaware corporation (§275(i)). -/
  | dissolved
  /-- A foreign company that withdrew from Delaware (§381). -/
  | withdrawn
  /-- A foreign company that does business in Delaware and never registered (§382). `addressGiven`: the plaintiff gave the Secretary of State its address. -/
  | neverRegistered (addressGiven : Option Bool)
deriving DecidableEq, Repr

/-- What a plaintiff hands to the Secretary of State to sue such a company. Whether it can be sued in this way: see `service-on-state`. Papers sent electronically follow
the Secretary of State's own rules and are not looked at. -/
structure ServicePapers where
  company : ServedCompany
  /-- Copies of the legal papers handed in. -/
  copies : Nat
  /-- The plaintiff told the Secretary of State under which of these provisions the papers are served. -/
  saysWhichLaw : Bool
  feePaid : Bool
deriving DecidableEq, Repr

def ServedCompany.isNeverRegistered (c : ServedCompany) : Bool := c matches .neverRegistered _
def ServicePapers.addressGiven (p : ServicePapers) : Option Bool := match p.company with | .neverRegistered a => a | _ => none

/-- The same duty of the plaintiff, in three sections. -/
def servicePapersRule (id : String) (cite : Cite) (applies : ServedCompany → Bool) : Rule ServicePapers :=
  (Rule.dec id cite "The plaintiff handed in two copies, said under which provision, and paid the fee."
    (fun p => 2 ≤ p.copies ∧ p.saysWhichLaw = true ∧ p.feePaid = true)).when (fun p => applies p.company = true)

/-- Duties. The statute does not say that a fault undoes the service. -/
def servicePapersDuties : List (Rule ServicePapers) := [
  servicePapersRule "275i.plaintiff" (dgcl "275" "(i)"
    "It shall be the duty of the plaintiff in the event of such service to serve process and any other papers in duplicate, to notify the Secretary of State that service is being effected pursuant to this subsection and to pay the Secretary of State a fee")
    (· matches .dissolved),
  servicePapersRule "381d.plaintiff" (dgcl "381" "(d)"
    "It shall be the duty of the plaintiff in the event of such service to serve process and any other papers in duplicate, to notify the Secretary of State that service is being made pursuant to this subsection, and to pay the Secretary of State a fee")
    (· matches .withdrawn),
  servicePapersRule "382c.plaintiff" (dgcl "382" "(c)"
    "It shall be the duty of the plaintiff in the event of such service to serve process and any other papers in duplicate, to notify the Secretary of State that service is being made pursuant to this subsection, and to pay the Secretary of State a fee")
    (·.isNeverRegistered),
  -- The text takes the address for granted and does not call it a duty.
  (Rule.confirmed "382c.address" (dgcl "382" "(c)" "at the address furnished to the Secretary of State by the plaintiff in such action, suit or proceeding")
    "For a company that never registered, the plaintiff gave its address too." (·.addressGiven)).when (·.company.isNeverRegistered = true)
]

/-! ## §296(a): a receiver or trustee looks at the claims -/

/-- What the receiver or trustee of an insolvent company does with the claims. For the creditor's side see `insolvency-claim`. -/
structure ClaimsReview where
  /-- Day the court's Register told the receiver or trustee which claims were filed. -/
  toldOfClaims : Day
  /-- Day the receiver or trustee had looked at the claims. -/
  inspected : Event
  /-- Every creditor whose claim is disputed was told so right away. True if no claim is disputed, false if one was never told. Null if it only took long: the law gives
  no number of days. -/
  disputesTold : Option Bool
  /-- Every creditor was told what the receiver or trustee decided on the claim. Null as long as nothing is decided. -/
  decisionsTold : Option Bool
  today : Day
deriving DecidableEq, Repr

def claimsReviewDuties : List (Rule ClaimsReview) := [
  .split "296a.thirty-days" (dgcl "296" "(a)" "the trustee or receiver, within 30 days after receiving the notice, shall inspect the claims")
    "The receiver or trustee looked at the claims within 30 days."
    (fun r => InTime r.inspected ⟨r.toldOfClaims.n + 30⟩) (fun r => Missed r.inspected ⟨r.toldOfClaims.n + 30⟩ r.today) (fun _ h => h.1),
  .attested "296a.disputes" (dgcl "296" "(a)" "the trustee or receiver shall forthwith notify the creditors whose claims are disputed of such trustee’s or receiver’s decision")
    "Creditors whose claims are disputed were told right away." (·.disputesTold),
  .attested "296a.notified" (dgcl "296" "(a)" "shall pass upon and allow or disallow the claims, or any part thereof, and notify the claimants of such trustee’s or receiver’s determination")
    "Every creditor was told whether the claim is accepted." (·.decisionsTold)
]

/-! ## §311(f): a company without stock comes back -/

/-- A company without stock undoes its dissolution or, after the end date in its charter, restores the charter. For the certificate see `state-paper`. -/
structure NonstockRevocation where
  /-- An early closing before the company began (§276(b)) counts as `ordinaryDissolution`. `otherwise`: a court dissolved it, or it merged away. -/
  ended : HowItEnded
  /-- Day it was dissolved, or the end date in its charter. -/
  dissolved : Day
  /-- A later end that the Court of Chancery set for the 3 years. If this is left out, the answer assumes that there is none. -/
  courtExtendedTo : Option Day := none
  /-- It was decided in the way in which the dissolution was approved or, after an end date, in the way in which that date could have been changed: by the governing body,
  and by the members if any had a vote on it. -/
  sameWayAsBefore : Option Bool
  filed : Day
  /-- In the meantime another Delaware corporation, or a foreign corporation registered in Delaware, took the name or one too close to it. Whether two
  names are too close can be a judgment. -/
  nameTaken : Option Bool
  newName : Bool
deriving DecidableEq, Repr

def nonstockRevocationRules : List (Rule NonstockRevocation) := [
  .dec "311f.kind" (dgcl "311" "(f)" "a nonstock corporation may revoke the dissolution theretofore effected by it or restore its certificate of incorporation after it has expired by limitation")
    "The company was dissolved by its own decision, or reached the end date in its charter." (·.ended ≠ .otherwise),
  .dec "311f.three-years" (dgcl "311" "(f)" "At any time prior to the expiration of 3 years following the dissolution of a nonstock corporation pursuant to § 276 of this title")
    "It comes back within 3 years, or a longer time set by the court."
    (fun r => r.dissolved ≤ r.filed ∧ r.filed ≤ windUpEnd r.dissolved r.courtExtendedTo),
  .attested "311f.same-way" (dgcl "311" "(f)" "in a manner analogous to that by which the dissolution was authorized")
    "Those who had to approve the dissolution, members with a vote included, approved the return. After an end date: those who could have changed that date."
    (·.sameWayAsBefore),
  -- §311(f) applies subsection (d) to companies without stock.
  .split "311f.name" (dgcl "311" "(d)" "shall not be reinstated under the same name which it bore when its dissolution became effective or it expired by limitation")
    "If another company took the name in the meantime, this one comes back under a new name."
    (fun r => r.nameTaken = some false ∨ r.newName = true) (fun r => r.nameTaken = some true ∧ r.newName = false)
    (by rintro r ⟨h1, h2⟩ (h | h) <;> simp_all)
]

/-! ## §312(e), (g): after a lost charter -/

/-- A company lost its charter and revived it. Does something that it had still belong to it? For its debts and contracts see `revived-liability` and `act-despite-defect`. -/
structure RevivedProperty where
  revived : Bool
  /-- The company got rid of it, by a sale for example, after it lost the charter and before the revival. False for something that it got in that time and still has. -/
  disposedOf : Option Bool
deriving DecidableEq, Repr

def revivedPropertyRules : List (Rule RevivedProperty) := [
  -- Without a revival, or after a sale, the section gives no answer.
  .split "312e.property" (dgcl "312" "(e)"
      "shall be vested in the corporation, after its revival, as if its certificate of incorporation had at all times remained in full force and effect")
    "The charter was revived, and the company had not disposed of the thing before."
    (fun p => p.revived = true ∧ p.disposedOf = some false)
]

/-- §312(g): a certificate of validation (§204) is filed for an act from a time in which the company had lost its charter. -/
structure ValidationTaxes where
  /-- The act comes from a time in which the charter was void or forfeited. -/
  charterWasLostThen : Option Bool
  /-- The annual reports for that time are filed, and the franchise tax with interest is paid, no later than the certificate of validation is filed. -/
  settled : Option Bool
deriving DecidableEq, Repr

def validationTaxesDuties : List (Rule ValidationTaxes) := [
  (Rule.attested "312g.validation" (dgcl "312" "(g)" "are required to be filed and paid at the time of the filing of such certificate of validation")
    "For an act from a time without a charter, the reports and taxes of that time came with the certificate of validation." (·.settled)).whenKnown
    (·.charterWasLostThen)
]

end GovLean.US.DE
