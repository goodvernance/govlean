import GovLean.US.DE.DGCL.Elections

/-!
# §109(b): what bylaws may say

The other modules judge an act. These rules judge the text of the bylaws, before anyone acts on it.

A bylaw gives way to the statute and to the certificate of incorporation (§109(b)); no other document of the
corporation can repair it. For some clauses the statute lets the *charter*, and only the charter, provide
otherwise. There the rule asks what the charter says, and an unknown charter is a gap, never a breach.

The charter gives way to the statute too (§102(b)(1)), so a removal clause that sits in the charter is judged by the
same rules.
-/

namespace GovLean.US.DE

/-- Where the bylaws set the quorum of the board. -/
inductive BoardQuorum where
  /-- A fraction of all seats, vacant ones included. -/
  | ofSeats (t : Threshold .wholeBoard)
  /-- A fraction of the directors then in office. `floor`: never less than one third of all seats. -/
  | ofInOffice (t : Threshold .inOffice) (floor : Bool)
deriving DecidableEq, Repr

/-- What the bylaws say on the points below. `none` or `false`: they are silent, and the statute applies. A clause
that yields to the law ("except as required by law") counts as silent. -/
structure BylawText where
  /-- Every bylaw deals with the business or the affairs of the company, or with rights and powers of the company, its stockholders, directors,
  officers or employees. A bylaw on how stockholders vote in public elections does not. If this is left out, the answer assumes that they all do. -/
  aboutCompany : Option Bool := some true
  /-- The vote the bylaws ask for to remove a director, at a corporation where no class elects its own. -/
  removalVote : Option VoteStandard := none
  /-- The charter asks for that same vote. -/
  removalVoteInCharter : Option Bool := none
  /-- Directors may be removed only for cause. -/
  removalForCauseOnly : Bool := false
  /-- The board is divided into classes under §141(d). Cumulative voting is not enough: it only protects a director whom the votes against
  the removal could elect (§141(k)(2)). -/
  classified : Option Bool := none
  /-- For a board divided into classes: the charter lets stockholders remove directors without cause. -/
  charterAllowsWithoutCause : Option Bool := none
  /-- The directors may remove a director. -/
  boardRemovesDirectors : Bool := false
  /-- The charter gives the directors that same power or, in a company without stock, says that §141(k) does not apply. -/
  boardRemovesInCharter : Option Bool := none
  /-- Stockholders may not act by written consent, or only with the board's leave. -/
  consentBarred : Bool := false
  /-- The charter has that same restriction. -/
  consentBarredInCharter : Option Bool := none
  /-- Consents that are signed and delivered take effect only after a fixed wait. Not for the short time that it takes to count them
  (*Datapoint v. Plaza Securities*, Del. 1985; *Allen v. Prime Computer*, Del. 1988). -/
  consentsWait : Bool := false
  /-- The charter has that same wait. -/
  consentsWaitInCharter : Option Bool := none
  /-- Days allowed to collect the consents, counted from the first. -/
  consentDays : Option Nat := none
  /-- The charter has that same limit. -/
  consentDaysInCharter : Option Bool := none
  /-- A stockholder pays the other side's costs in an internal corporate claim, or in another suit brought as a stockholder. -/
  shiftsFees : Bool := false
  /-- The bylaws bind the board to a decision in advance, and leave it no way out where its duties to the company call for another.
  Not for bylaws on nominating directors or on paying for a campaign, which §§112 and 113 allow. -/
  commitsBoard : Bool := false
  boardQuorum : Option BoardQuorum := none
  /-- The charter does not allow a quorum below a majority of all seats. Asked only if the bylaws set a lower one. -/
  charterForbidsLowQuorum : Option Bool := none
  /-- The board may go on acting after so many directors leave that the quorum is lost. -/
  boardActsWithoutQuorum : Bool := false
  /-- The board may act by the written consent of fewer than all directors. -/
  boardConsentByFewer : Bool := false
  /-- The quorum of stockholders is counted on the shares present, not on those entitled to vote. -/
  quorumOfThosePresent : Bool := false
  stockholderQuorum : Option (Threshold .outstanding) := none
  /-- Shortest and longest notice of a stockholder meeting, in days. -/
  notice : Option (Nat × Nat) := none
  /-- A new notice is needed only if the meeting is adjourned for more than this many days. -/
  adjournedWithoutNotice : Option Nat := none
  /-- Fewest and most days from the record date for the notice to a stockholder meeting. The board may set a later date for voting (§213(a)). -/
  recordDate : Option (Nat × Nat) := none
  /-- The board has changed the bylaws, after the company received some payment for its stock. Before that the board needs no leave. -/
  boardAmended : Bool := false
  /-- The charter gives the board the power to change the bylaws. -/
  boardAmendsInCharter : Option Bool := none
  /-- Only the board may change the bylaws. -/
  onlyBoardAmends : Bool := false
  /-- Directors are not liable for breach of duty. -/
  exculpates : Bool := false
  exculpatesInCharter : Option Bool := none
deriving DecidableEq, Repr

namespace BylawText

/-- The vote asked is a majority of all the shares entitled to vote, which is what §141(k) says. -/
def RemovalByMajority (b : BylawText) : Prop :=
  match b.removalVote with
  | none => True
  | some (.ofOutstanding t) => t.strict = true ∧ 0 < t.den ∧ t.den = 2 * t.num
  | some _ => False
instance (b : BylawText) : Decidable b.RemovalByMajority := by unfold RemovalByMajority; split <;> infer_instance

/-- The vote asked is a larger fraction of all the shares. Only the charter can ask for that (§102(b)(4)). -/
def RemovalRaised (b : BylawText) : Prop :=
  match b.removalVote with
  | some (.ofOutstanding t) => 0 < t.den ∧ t.den < 2 * t.num ∧ t.num ≤ t.den
  | _ => False
instance (b : BylawText) : Decidable b.RemovalRaised := by
  unfold RemovalRaised
  split <;> infer_instance

def QuorumHasFloor (q : BoardQuorum) : Prop :=
  match q with
  | .ofSeats t => 0 < t.den ∧ t.den ≤ 3 * t.num
  | .ofInOffice _ floor => floor = true
instance (q : BoardQuorum) : Decidable (QuorumHasFloor q) := by unfold QuorumHasFloor; cases q <;> infer_instance

/-- Always a majority of all seats or more. -/
def QuorumIsMajority (q : BoardQuorum) : Prop :=
  match q with
  | .ofSeats t => 0 < t.den ∧ if t.strict then t.den ≤ 2 * t.num else t.den < 2 * t.num
  | .ofInOffice .. => False
instance (q : BoardQuorum) : Decidable (QuorumIsMajority q) := by unfold QuorumIsMajority; cases q <;> infer_instance

end BylawText

def bylawRules : List (Rule BylawText) := [
  .attested "109b.subject" (dgcl "109" "(b)"
      "relating to the business of the corporation, the conduct of its affairs, and its rights or powers or the rights or powers of its stockholders, directors, officers or employees")
    "Every bylaw deals with the company: its business, its affairs, or rights and powers in it." (·.aboutCompany),
  .split "109b.removal-vote" (dgcl "141" "(k)"
      "Any director or the entire board of directors may be removed, with or without cause, by the holders of a majority of the shares then entitled to vote at an election of directors")
    "The bylaws let a majority of all the shares remove a director. Only the charter can ask for more (§102(b)(4)); nothing can allow less."
    (fun b => b.RemovalByMajority ∨ (b.RemovalRaised ∧ b.removalVoteInCharter = some true))
    (fun b => ¬ b.RemovalByMajority ∧ (¬ b.RemovalRaised ∨ b.removalVoteInCharter = some false))
    (by
      rintro b ⟨h, h'⟩ (h1 | ⟨h1, h2⟩)
      · exact h h1
      · rcases h' with h' | h'
        · exact h' h1
        · simp [h2] at h'),
  .split "109b.removal-cause" (dgcl "141" "(k)(1)"
      "Unless the certificate of incorporation otherwise provides, in the case of a corporation whose board is classified as provided in subsection (d) of this section, stockholders may effect such removal only for cause")
    "The bylaws limit removal to cause only if the board is divided into classes and the charter does not allow removal without cause."
    (fun b => b.removalForCauseOnly = false ∨ (b.classified = some true ∧ b.charterAllowsWithoutCause = some false))
    (fun b => b.removalForCauseOnly = true ∧ (b.classified = some false ∨ b.charterAllowsWithoutCause = some true))
    (by rintro b ⟨h, h' | h'⟩ (h1 | h1) <;> simp_all),
  .split "109b.consent-barred" (dgcl "228" "(a)" "Unless otherwise provided in the certificate of incorporation")
    "The bylaws restrict action by written consent only if the charter does."
    (fun b => b.consentBarred = false ∨ b.consentBarredInCharter = some true)
    (fun b => b.consentBarred = true ∧ b.consentBarredInCharter = some false)
    (by rintro b ⟨h, h'⟩ (h1 | h1) <;> simp_all),
  .split "109b.consents-wait" (dgcl "228" "(a)" "Unless otherwise provided in the certificate of incorporation")
    "The bylaws make consents wait only if the charter does."
    (fun b => b.consentsWait = false ∨ b.consentsWaitInCharter = some true)
    (fun b => b.consentsWait = true ∧ b.consentsWaitInCharter = some false)
    (by rintro b ⟨h, h'⟩ (h1 | h1) <;> simp_all),
  .split "109b.consent-days" (dgcl "228" "(c)" "within 60 days of the first date on which a consent is so delivered to the corporation")
    "The bylaws leave stockholders 60 days to collect consents. Only the charter can allow less (§228(a)), and nothing can allow more."
    (fun b => ∀ d ∈ b.consentDays, d = 60 ∨ (d < 60 ∧ b.consentDaysInCharter = some true))
    (fun b => ∃ d ∈ b.consentDays, 60 < d ∨ (d < 60 ∧ b.consentDaysInCharter = some false))
    (by rintro b ⟨d, hd, h⟩ h1; rcases h with h | ⟨h, hc⟩ <;> rcases h1 d hd with h2 | ⟨h2, h3⟩ <;> first | omega | simp_all),
  .dec "109b.fees" (dgcl "109" "(b)"
      "The bylaws may not contain any provision that would impose liability on a stockholder for the attorneys’ fees or expenses of the corporation or any other party in connection with an internal corporate claim")
    "The bylaws do not make a stockholder pay the costs of others in internal corporate claims, or in suits they bring as stockholders."
    (·.shiftsFees = false),
  .dec "109b.board-quorum" (dgcl "141" "(b)" "a quorum which in no case shall be less than ⅓ of the total number of directors")
    "The quorum of the board never falls below one third of all seats, however many are vacant."
    (fun b => ∀ q ∈ b.boardQuorum, BylawText.QuorumHasFloor q),
  .split "109b.low-quorum" (dgcl "141" "(b)"
      "Unless the certificate of incorporation provides otherwise, the bylaws may provide that a number less than a majority shall constitute a quorum")
    "The bylaws set a quorum of the board below a majority of all seats only if the charter does not forbid it."
    (fun b => (∀ q ∈ b.boardQuorum, BylawText.QuorumIsMajority q) ∨ b.charterForbidsLowQuorum = some false)
    (fun b => (∃ q ∈ b.boardQuorum, ¬ BylawText.QuorumIsMajority q) ∧ b.charterForbidsLowQuorum = some true)
    (by rintro b ⟨⟨q, hq, h⟩, h'⟩ (h1 | h1); exact h (h1 q hq); simp_all),
  -- The section asks for a quorum at the meeting. It does not say whether the quorum must last until the vote: left open.
  .split "109b.board-quorum-kept" (dgcl "141" "(b)"
      "The vote of the majority of the directors present at a meeting at which a quorum is present shall be the act of the board of directors")
    "The bylaws do not let the board act once its quorum is lost."
    (·.boardActsWithoutQuorum = false),
  .dec "109b.board-consent" (dgcl "141" "(f)" "may be taken without a meeting if all members of the board or committee, as the case may be, consent thereto")
    "The bylaws ask for the consent of every director when the board acts without a meeting."
    (·.boardConsentByFewer = false),
  .dec "109b.quorum" (dgcl "216" "" "in no event shall a quorum consist of less than 1/3 of the shares entitled to vote at the meeting")
    "The bylaws set the quorum of stockholders at one third or more of the shares entitled to vote."
    (fun b => b.quorumOfThosePresent = false ∧ ∀ t ∈ b.stockholderQuorum, 0 < t.den ∧ t.den ≤ 3 * t.num),
  .dec "109b.notice" (dgcl "222" "(b)" "the notice of any meeting shall be given not less than 10 nor more than 60 days before the date of the meeting")
    "The bylaws ask for 10 to 60 days' notice of a stockholder meeting, or a shorter range within it."
    (fun b => ∀ n ∈ b.notice, 10 ≤ n.1 ∧ n.2 ≤ 60),
  .dec "109b.adjournment" (dgcl "222" "(c)" "If the adjournment is for more than 30 days, a notice of the adjourned meeting shall be given")
    "The bylaws ask for a new notice when a meeting is adjourned for more than 30 days."
    (fun b => ∀ d ∈ b.adjournedWithoutNotice, d ≤ 30),
  .dec "109b.record-date" (dgcl "213" "(a)" "which record date shall not be more than 60 nor less than 10 days before the date of such meeting")
    "The bylaws keep the record date 10 to 60 days before a stockholder meeting."
    (fun b => ∀ r ∈ b.recordDate, 10 ≤ r.1 ∧ r.2 ≤ 60),
  .dec "109b.amend" (dgcl "109" "(a)" "shall not divest the stockholders or members of the power, nor limit their power to adopt, amend or repeal bylaws")
    "The bylaws leave stockholders the power to change them."
    (·.onlyBoardAmends = false),
  .split "109b.board-amends" (dgcl "109" "(a)"
      "any corporation may, in its certificate of incorporation, confer the power to adopt, amend or repeal bylaws upon the directors")
    "Once stock was paid for, the board changed the bylaws only if the charter gives it that power."
    (fun b => b.boardAmended = false ∨ b.boardAmendsInCharter = some true)
    (fun b => b.boardAmended = true ∧ b.boardAmendsInCharter = some false)
    (by rintro b ⟨h, h'⟩ (h1 | h1) <;> simp_all),
  .split "109b.exculpation" (dgcl "102" "(b)" "the certificate of incorporation may also contain any or all of the following matters")
    "The bylaws free directors from liability only if the charter does (§102(b)(7)). A bylaw alone gives them no protection."
    (fun b => b.exculpates = false ∨ b.exculpatesInCharter = some true)
    (fun b => b.exculpates = true ∧ b.exculpatesInCharter = some false)
    (by rintro b ⟨h, h'⟩ (h1 | h1) <;> simp_all)
]

/-! ## What the defects do -/

/-- **A removal by a majority of the shares present can fall short of the statute.** At a meeting with a bare quorum,
just over a quarter of the shares would do it. -/
theorem removal_by_those_present_falls_short :
    ∃ p : Poll, p.WF ∧ (VoteStandard.ofPresent .majority).Met p ∧ ¬ (VoteStandard.ofOutstanding .majority).Met p :=
  ⟨⟨1000, 251, 250, 0⟩, by decide, by decide, by decide⟩

/-- **A quorum of the shares present is no quorum rule**: any attendance above zero meets it. -/
theorem quorum_of_those_present_is_always_met {n : Nat} (h : 0 < n) : (Threshold.majority : Threshold .present).Met n ⟨n⟩ := by
  rw [Threshold.majority_met]; show n < n * 2; omega

/-- **A quorum counted on directors in office can be a single director.** With nine seats and eight vacancies, a majority
of those in office is one, where the statute asks for at least three. -/
theorem quorum_in_office_can_be_one :
    (Threshold.majority : Threshold .inOffice).Met 1 ⟨1⟩ ∧ ¬ (Threshold.atLeast 1 3 : Threshold .wholeBoard).Met 1 ⟨9⟩ := by
  decide

/-- **An unknown charter is never held against the company.** With every charter fact unknown, a restriction that the
charter could support is a gap, not a breach. -/
theorem unknown_charter_is_a_gap :
    check bylawRules { removalForCauseOnly := true, consentBarred := true, exculpates := true,
                       removalVote := some (.ofOutstanding (.atLeast 2 3)) } =
      .deferToCounsel ["109b.removal-vote", "109b.removal-cause", "109b.consent-barred", "109b.exculpation"] := by decide

end GovLean.US.DE
