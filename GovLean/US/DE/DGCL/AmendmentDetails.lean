import GovLean.US.DE.DGCL.Basic

/-!
# §§241, 242: what a charter amendment may say, and from when an early one counts

Shared by every way to change the charter: `amendment`, `board-only-amendment`, `listed-amendment`, `early-amendment` and `nonstock-amendment` check the votes and the
order of the steps, and send their users here for the rest.
-/

namespace GovLean.US.DE

inductive StockChange where
  /-- It does not change, split, combine, exchange or cancel stock, or change the rights of holders. Also for a change before any stock was paid for: §241
  does not ask for this. -/
  | nothing
  /-- It does. `saysHow`: it says all that is needed to carry this out, such as the ratio, the moment and what happens to fractions of a share. -/
  | change (saysHow : Option Bool)
deriving DecidableEq, Repr

/-- The number of shares of a class that the charter allows changes. -/
structure AuthorizedChange where
  /-- The new number of authorized shares of the class. -/
  newNumber : Nat
  /-- Shares of the class outstanding, counted as shares and not as votes. If the same amendment splits or combines them: the number after it. -/
  outstanding : Nat
  /-- The class did not vote separately, because the charter lets all stockholders together change this number (§242(b)(2), last sentence). -/
  withoutClassVote : Bool
deriving DecidableEq, Repr

inductive AmendmentMeeting where
  /-- The stockholders approved by written consent, or no vote of theirs was needed. -/
  | noMeeting
  /-- `calledByResolution`: the board resolution on the amendment called this special meeting, or sent the amendment to this annual meeting. -/
  | meeting (calledByResolution : Option Bool)
deriving DecidableEq, Repr

/-- The content of a charter amendment and of the board resolution on it, for every kind of amendment. For the votes and the order of the steps see `amendment`,
`board-only-amendment`, `listed-amendment`, `early-amendment` and `nonstock-amendment`. -/
structure AmendmentDetails where
  /-- Every new clause could stand in a new charter filed on the same day. See `charter-filing` and `documents`. -/
  lawfulInNewCharter : Option Bool
  stock : StockChange
  /-- It changes the number of authorized shares of a class. Leave it out only if it does not. -/
  authorized : Option AuthorizedChange := none
  vote : AmendmentMeeting
deriving DecidableEq, Repr

def amendmentDetailsRules : List (Rule AmendmentDetails) := [
  .attested "242a.lawful-content" (dgcl "242" "(a)"
      "would contain only such provisions as it would be lawful and proper to insert in an original certificate of incorporation filed at the time of the filing of the amendment")
    "The changed charter has only clauses that a new charter filed that day could have (for early changes: §241(a))." (·.lawfulInNewCharter),
  .attested "242a.effecting-provisions" (dgcl "242" "(a)"
      "such provisions as may be necessary to effect such change, exchange, reclassification, subdivision, combination or cancellation")
    "An amendment that changes, splits, combines, exchanges or cancels stock says how that is done."
    (fun a => match a.stock with | .change h => h | .nothing => some true),
  -- The words in brackets belong to the sentence on the opt-out. With a class vote the section says nothing on a lower number.
  .split "242b2.floor" (dgcl "242" "(b)(2)"
      "may be increased or decreased (but not below the number of shares thereof then outstanding) by the affirmative vote of the holders of a majority of the stock of the corporation entitled to vote irrespective of this subsection")
    "The new number of authorized shares is not below the number outstanding."
    (fun a => ∀ c ∈ a.authorized, c.outstanding ≤ c.newNumber)
    (fun a => ∃ c ∈ a.authorized, c.withoutClassVote = true ∧ c.newNumber < c.outstanding)
    (fun _ ⟨c, hc, _, h⟩ h' => by have := h' c hc; omega),
  .attested "242b1.meeting-called" (dgcl "242" "(b)(1)"
      "either calling a special meeting of the stockholders entitled to vote in respect thereof for the consideration of such amendment or directing that the amendment proposed be considered at the next annual meeting of the stockholders")
    "If the stockholders vote at a meeting, the board resolution on the amendment calls it, or sends the amendment to the annual meeting."
    (fun a => match a.vote with | .meeting c => c | .noMeeting => some true)
]

/-- The charter was changed before any stock was paid for (see `early-amendment`). Does the change count for this person on a certain day? -/
structure EarlyAmendmentReach where
  /-- Day the original charter took effect. -/
  charterEffective : Day
  /-- Day the change was filed. -/
  changeFiled : Day
  /-- The change harms this person substantially, for example a creditor who relied on the old text. -/
  harmed : Option Bool
  /-- The day you ask about. -/
  asOf : Day
deriving DecidableEq, Repr

def earlyAmendmentReachRules : List (Rule EarlyAmendmentReach) := [
  .split "241b.reach" (dgcl "241" "(b)"
      "except as to those persons who are substantially and adversely affected by the amendment and as to those persons the amendment shall be effective from the filing date")
    "The change counts from the first day of the charter. For a person whom it seriously harms, it counts from the day it was filed."
    (fun r => r.changeFiled ≤ r.asOf ∨ (r.harmed = some false ∧ r.charterEffective ≤ r.asOf))
    (fun r => r.asOf < r.changeFiled ∧ (r.harmed = some true ∨ r.asOf < r.charterEffective))
    (by
      rintro r ⟨h1, h2⟩ (h | ⟨h3, h4⟩)
      · simp only [Day.lt_def, Day.le_def] at *; omega
      · rcases h2 with h2 | h2
        · simp [h3] at h2
        · simp only [Day.lt_def, Day.le_def] at *; omega)
]

end GovLean.US.DE
