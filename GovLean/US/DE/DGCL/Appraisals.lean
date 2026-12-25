import GovLean.US.DE.DGCL.Deals
import GovLean.US.DE.DGCL.Lifecycle

/-!
# §262(e), (f), (h), (j) to (l): after the demand for an appraisal

An appraisal is the right of a holder to have a court set the fair value of the shares. Who has it, and by when to ask, is in `Deals.lean`. Here:
what the company then owes, what the shares can still do, and the interest and costs. The value itself is for the court.
-/

namespace GovLean.US.DE

open Lifecycle

/-! ## §262(e): how many shares demand an appraisal -/

/-- A holder asks the company how many shares demand an appraisal. Does the company owe an answer, and did it come in time? -/
structure AppraisalStatement where
  /-- Day the deal took effect. -/
  effective : Day
  /-- The person who asks demanded an appraisal in the right way, did not vote for the deal, and kept the shares (see `appraisal-claim`). -/
  demandValid : Option Bool
  /-- They asked in writing, or electronically at the address that the notice of appraisal rights names for this. -/
  askedInWriting : Bool
  /-- Day they asked. -/
  asked : Day
  /-- Day the company received that request. -/
  received : Day
  /-- Last day on which holders could demand an appraisal: with a meeting, the day of the vote; without one, 20 days after the notice or, after a
  tender offer, the day the offer closed if that is later. -/
  demandsEnd : Day
  /-- Day the company gave the statement. -/
  answered : Event
  /-- The statement gives the number of shares for which an appraisal was demanded and that were not voted for the deal (after a tender offer: not
  tendered), and the number of their holders or owners. -/
  complete : Option Bool := none
  today : Day
deriving DecidableEq, Repr

namespace AppraisalStatement
/-- Does the company owe the statement? The section does not speak of a request before the deal takes effect. -/
def owed (s : AppraisalStatement) : Option Bool :=
  if s.demandValid = some false ∨ s.askedInWriting = false ∨ 120 < s.effective.until s.asked then some false
  else if s.asked < s.effective then none
  else s.demandValid
def lastDay (s : AppraisalStatement) : Day := ⟨max s.received.n s.demandsEnd.n + 10⟩
end AppraisalStatement

def appraisalStatementDuties : List (Rule AppraisalStatement) := [
  (Rule.split "262e.statement" (dgcl "262" "(e)"
      "Such statement shall be given to the person within 10 days after such person’s request for such a statement is received by the surviving, resulting or converted entity or within 10 days after expiration of the period for delivery of demands for appraisal under subsection (d) of this section, whichever is later.")
    "Whoever asked in writing within 120 days got the statement within 10 days, counted from the request or from the end of the time for demands, whichever is later."
    (fun s => InTime s.answered s.lastDay) (fun s => Missed s.answered s.lastDay s.today) (fun _ h => h.1)).whenKnown (·.owed),
  (Rule.attested "262e.content" (dgcl "262" "(e)"
      "with respect to which demands for appraisal have been received and the aggregate number of stockholders or beneficial owners holding or owning such shares")
    "The statement gives the number of shares and of holders that demand an appraisal." (·.complete)).whenKnown
    (fun s => if s.answered.day? = none then some false else s.owed)
]

/-! ## §262(f): the list for the court -/

/-- Who asked the court to set the value of the shares. -/
inductive AppraisalPetitioner where
  /-- The company itself, on this day. -/
  | company (petitioned : Day)
  /-- A holder or owner of shares. `served`: day a copy of the petition was officially delivered to the company. -/
  | holder (served : Event)
deriving DecidableEq, Repr

/-- The company gives the court a list of those who demanded an appraisal. -/
structure AppraisalList where
  petitioner : AppraisalPetitioner
  /-- Day the company filed the list with the court. -/
  listFiled : Event
  /-- Somebody swore that the list is right, and it gives the names and addresses of all who demanded an appraisal and have not agreed on a value with the
  company. -/
  complete : Option Bool := none
  today : Day
deriving DecidableEq, Repr

namespace AppraisalList
def petitioned? (l : AppraisalList) : Option Day := match l.petitioner with | .company d => some d | .holder _ => none
def served? (l : AppraisalList) : Option Day := match l.petitioner with | .company _ => none | .holder s => s.day?
end AppraisalList

def appraisalListDuties : List (Rule AppraisalList) := [
  -- The section sets no days for this, so a copy that has not come yet is a question.
  .split "262f.served" (dgcl "262" "(f)" "service of a copy thereof shall be made upon such entity")
    "If somebody else filed the petition, a copy was officially delivered to the company."
    (fun l => l.petitioned?.isSome = true ∨ l.served?.isSome = true),
  .split "262f.list" (dgcl "262" "(f)"
      "which shall within 20 days after such service file in the office of the Register in Chancery in which the petition was filed a duly verified list containing the names and addresses of all persons who have demanded appraisal for their shares")
    "The company filed the list within 20 days after it got the petition."
    (fun l => ∀ s ∈ l.served?, InTime l.listFiled ⟨s.n + 20⟩) (fun l => ∃ s ∈ l.served?, Missed l.listFiled ⟨s.n + 20⟩ l.today)
    (fun _ ⟨s, hs, h⟩ h' => h.1 (h' s hs)),
  ((Rule.dec "262f.own-petition" (dgcl "262" "(f)"
      "If the petition shall be filed by the surviving, resulting or converted entity, the petition shall be accompanied by such a duly verified list.")
    "If the company filed the petition itself, the list came with it."
    (fun l => ∀ p ∈ l.petitioned?, ∃ d ∈ l.listFiled.day?, d ≤ p)).dated (·.listFiled)).when (·.petitioned?.isSome = true),
  (Rule.attested "262f.content" (dgcl "262" "(f)" "and with whom agreements as to the value of their shares have not been reached by such entity")
    "The list is sworn to, and names everybody who demanded an appraisal and has not settled." (·.complete)).when (·.listFiled.day?.isSome = true)
]

/-! ## §262(k), (l): what the shares can do meanwhile -/

inductive AppraisalShareUse where
  /-- To vote the shares, on this day. -/
  | vote (day : Day)
  /-- To receive a dividend or another payment on them. `recordDate`: the day whose holders are paid. -/
  | dividend (recordDate : Day)
  /-- To count as outstanding the new shares that the holder would have got in the deal, for a quorum, a majority or a percentage. -/
  | countNewShares
deriving DecidableEq, Repr

/-- An appraisal was demanded for these shares. Can they still vote or bring a dividend, and do the new shares count? Other reasons are not looked at. -/
structure SharesUnderAppraisal where
  /-- Day the deal took effect. -/
  effective : Day
  /-- An appraisal was demanded for these very shares and, on the day in question, the demand stood: it was not taken back, and somebody had filed a
  petition within 120 days after the deal, or still could. -/
  demandStands : Option Bool
  use : AppraisalShareUse
deriving DecidableEq, Repr

def SharesUnderAppraisal.usedOn (s : SharesUnderAppraisal) : Option Day :=
  match s.use with | .vote d | .dividend d => some d | .countNewShares => none

def sharesUnderAppraisalRules : List (Rule SharesUnderAppraisal) := [
  .split "262k.no-vote-no-dividend" (dgcl "262" "(k)"
      "no person who has demanded appraisal rights with respect to some or all of such person’s shares as provided in subsection (d) of this section shall be entitled to vote such shares for any purpose or to receive payment of dividends or other distributions on such shares")
    "The vote, or the record date of the dividend, came before the deal took effect, or no demand stood for these shares."
    (fun s => ∀ d ∈ s.usedOn, d < s.effective ∨ s.demandStands = some false)
    (fun s => ∃ d ∈ s.usedOn, ¬ d < s.effective ∧ s.demandStands = some true)
    (fun _ ⟨d, hd, h1, h2⟩ h => (h d hd).elim h1 (by simp [h2])),
  (Rule.attested "262l.not-outstanding" (dgcl "262" "(l)"
      "shall have the status of authorized but not outstanding shares of stock or other equity interests of the surviving, resulting or converted entity, unless and until the person that has demanded appraisal is no longer entitled to appraisal")
    "New shares held back for an appraisal count as outstanding only once the holder has lost or given up the right." (·.demandStands.map (!·))).when
    (·.use = .countNewShares)
]

/-! ## §262(h): interest -/

/-- Is this the interest that a holder gets on the value set by the court? For money paid before the judgment see `appraisal-prepayment`. -/
structure AppraisalInterest where
  /-- How far the rate is above the Federal Reserve discount rate (any surcharge included), in hundredths of a percentage point: 500 for 5%. It moves with
  that rate. -/
  aboveDiscount : Nat
  /-- The interest is added to the sum every quarter. -/
  quarterly : Bool
  /-- It runs from the day the deal took effect to the day the judgment is paid. -/
  wholePeriod : Bool
  /-- The court had good cause and set other interest, or none. -/
  courtSetOther : Option Bool
deriving DecidableEq, Repr

def appraisalInterestRules : List (Rule AppraisalInterest) := [
  .confirmed "262h.court" (dgcl "262" "(h)" "Unless the Court in its discretion determines otherwise for good cause shown")
    "The court did not set other interest." (·.courtSetOther.map (!·)),
  (Rule.dec "262h.rate" (dgcl "262" "(h)"
      "shall be compounded quarterly and shall accrue at 5% over the Federal Reserve discount rate (including any surcharge) as established from time to time")
    "The rate is 5% above the discount rate, and the interest is added every quarter." (fun i => i.aboveDiscount = 500 ∧ i.quarterly = true)).whenKnown
    (·.courtSetOther.map (!·)),
  (Rule.dec "262h.period" (dgcl "262" "(h)" "interest from the effective date of the merger, consolidation, conversion, transfer, domestication or continuance through the date of payment of the judgment")
    "The interest runs from the day the deal took effect to the day of payment." (·.wholePeriod = true)).whenKnown (·.courtSetOther.map (!·))
]

/-- The company pays the holders part of the money before the court has decided. Does interest stop on that part? -/
structure AppraisalPrepayment where
  inCash : Bool
  paidOn : Day
  /-- Day the court gave its judgment. -/
  judgment : Event
  /-- Everybody entitled to an appraisal was paid such a sum. -/
  toEverybody : Option Bool
deriving DecidableEq, Repr

def appraisalPrepaymentRules : List (Rule AppraisalPrepayment) := [
  .dec "262h.cash" (dgcl "262" "(h)" "may pay to each person entitled to appraisal an amount in cash, in which case interest shall accrue thereafter as provided herein only upon the sum of")
    "The payment is in cash." (·.inCash = true),
  -- On the day of the judgment it depends on the hour.
  (Rule.split "262h.before-judgment" (dgcl "262" "(h)" "At any time before the entry of judgment in the proceedings")
    "The company paid before the judgment. Interest then runs only on what the court adds, and on interest due until then and not paid."
    (fun p => ∀ j ∈ p.judgment.day?, p.paidOn < j) (fun p => ∃ j ∈ p.judgment.day?, j < p.paidOn)
    (fun _ ⟨j, hj, h⟩ h' => by have := h' j hj; simp only [Day.lt_def] at h this; omega)).dated (·.judgment),
  .confirmed "262h.everybody" (dgcl "262" "(h)" "the surviving, resulting or converted entity may pay to each person entitled to appraisal")
    "Everybody entitled to an appraisal was paid such a sum. If only some were, the law does not say what follows." (·.toEverybody)
]

/-! ## §262(j): costs -/

/-- A holder paid lawyers or experts in the appraisal case, and asks the court to share the cost among all shares in the case. -/
structure AppraisalCosts where
  /-- The holder is on the list that the company filed (see `appraisal-list-duties`). -/
  onList : Bool
  /-- The holder took part in the case. -/
  tookPart : Bool
  /-- The holder had expenses for it. -/
  hadExpenses : Bool
deriving DecidableEq, Repr

def appraisalCostsRules : List (Rule AppraisalCosts) := [
  .dec "262j.who-asks" (dgcl "262" "(j)"
      "Upon application of a person whose name appears on the list filed by the surviving, resulting or converted entity pursuant to subsection (f) of this section who participated in the proceeding and incurred expenses in connection therewith")
    "The holder is on the company's list, took part in the case and had expenses." (fun c => c.onList = true ∧ c.tookPart = true ∧ c.hadExpenses = true),
  .split "262j.court" (dgcl "262" "(j)" "to be charged pro rata against the value of all the shares entitled to an appraisal")
    "The court decides whether all shares in the case bear these expenses, wholly or in part." (fun _ => False)
]

end GovLean.US.DE
