import GovLean.Core.Audit
import GovLean.US.DE.DGCL.Bylaws
import GovLean.US.DE.DGCL.Capital
import GovLean.US.DE.DGCL.Governance
import GovLean.US.DE.DGCL.Holders
import GovLean.US.DE.DGCL.Lifecycle
import GovLean.US.DE.DGCL.Members
import GovLean.US.DE.DGCL.Removal
import GovLean.US.DE.DGCL.S251
import GovLean.US.DE.DGCL.Deals

/-!
# Rules that come from courts, not from the statute

`DGCL/` maps the text of the statute. A condition belongs here only if a court imposes it and the text does not. Each rule quotes the ruling, whose text is in
`sources/rulings/`, and its id starts with `case.`. A ruling that only settles what the words of the statute mean belongs in a comment on the rule for those words.
-/

namespace GovLean.US.DE

/-! ## Directors and their seats -/

/-- §141(b) names three ways in which a term ends, and a smaller board is not among them. The statute does not say what follows for the amendment. -/
def boardSizeRulings : List (Rule BoardSizeChange) := [
  .dec "case.no-ousting" (ruling "Crown EMAK v. Kurz (Del. 2010)" "50" "Section 141(b) does not contemplate that a director’s term can end through board shrinkage.")
    "There is still a seat for every director who stays. A smaller number does not end anybody's term." (fun c => c.staying ≤ c.newNumber)
]

/-- §223(a) says that directors may fill a seat, and is silent on the stockholders. The sentence is a remark: the court cites *Moon v. Moon Motor Car*
(Del. Ch. 1930) for it. That the charter or the bylaws can leave the seat to the directors alone follows from §223(a). -/
def seatFilledByHoldersRulings : List (Rule SeatFilledByHolders) := [
  .attested "case.holders-fill-seats" (ruling "Crown EMAK v. Kurz (Del. 2010)" "54"
      "Stockholders can act in between annual meetings to remove directors, to fill vacancies, or to fill newly created directorships.")
    "Stockholders may fill an empty or new seat, unless the charter or bylaws leave that to the directors alone (§223(a))."
    (·.onlyDirectors.map (!·))
]

/-- §141(k) says that stockholders may remove a director, and is silent on the other directors. Later rulings read the same answer out of that silence
(*Rohe v. Reliance Training*, Del. Ch. 2000). The court left open whether the charter could give
them that power (p. 187). A bylaw under which the board may accept a resignation that a nominee had to sign in advance is something else, and whether it is
valid is not decided (*In re Irrevocable Resignation Bylaw Litigation*, Del. Ch. December 2026). -/
def bylawRulings : List (Rule BylawText) := [
  .split "case.board-removes-nobody" (ruling "Bruch v. National Guarantee (Del. Ch. 1922)" "186" "cannot be removed by his fellow members")
    "The bylaws do not let directors remove a director." (·.boardRemovesDirectors = false)
    (fun b => b.boardRemovesDirectors = true ∧ b.boardRemovesInCharter = some false) (fun _ h h' => by simp [h.1] at h'),
  -- §113, on paying for campaigns, is newer than the ruling. For other bylaws the condition stands, and whether one meets it is for counsel.
  .split "case.duties-first" (ruling "CA v. AFSCME (Del. 2008)" "240"
      "the Bylaw contains no language or provision that would reserve to CA’s directors their full power to exercise their fiduciary duty")
    "The bylaws do not bind the board to a decision that its duties to the company may forbid." (·.commitsBoard = false)
]

/-- §141(k) allows removal for cause, and says nothing on how the director is heard. That the stockholders could have removed the director without a cause
does not save a removal for cause that skipped this (pp. 911-912). -/
def removalRulings : List (Rule DirectorRemoval) := [
  (Rule.attested "case.fair-removal" (ruling "Superwire v. Hampton (Del. Ch. 2002)" "912"
      "A “for cause” removal of a director requires that the individual be given (i) specific charges for his removal, (ii) adequate notice, and (iii) a full opportunity to meet the accusation.")
    "A director removed for cause was told the charges in time and could answer them." (·.fairProcess)).whenKnown (·.cause)
]

/-- §229 speaks of notice where some provision requires it. For special meetings the courts require it: decided in *Lippman v. Kehoe* (Del. Ch.
1915), repeated in this ruling, which was about a regular meeting. The ruling does not speak of bylaws that expressly
do away with it: left open. -/
def boardMeetingCallRulings : List (Rule BoardMeetingCall) := [
  (Rule.split "case.special-notice" (ruling "Klaassen v. Allegro (Del. 2014)" "1045, note 64"
      "Unlike with regular meetings, directors must be given notice of special meetings.")
    "Before a special meeting every director got notice, waived it, or came for more than an objection."
    (fun c => c.noticeGiven = some true ∨ c.cure = .waived ∨ c.cure = .attended)
    (fun c => c.noticeNeeded ≠ some false ∧ c.noticeGiven = some false ∧ c.cure ≠ .waived ∧ c.cure ≠ .attended)
    (by rintro c ⟨_, h2, h3, h4⟩ (h | h | h) <;> simp_all)).whenKnown (·.special)
]

/-! ## The figures behind a surplus -/

/-- §154 only subtracts, and does not say with which figures. The board may depart from the books on the terms quoted here. The law asks for a real
surplus and for no act of the board (p. 156). So figures that nobody checked are a question and not a breach. -/
def figuresChecked : Rule CapitalPosition :=
  .confirmed "case.figures-checked" (ruling "Klang v. Smith's Food (Del. 1997)" "152"
      "so long as they evaluate assets and liabilities in good faith, on the basis of acceptable data, by methods that they reasonably believe reflect present values")
    "The figures reflect what the assets and debts are really worth. The books alone do not prove a surplus." (·.checked)

def buybackRulings : List (Rule ShareBuyback) := [
  (figuresChecked.on ShareBuyback.position).when (·.cost ≠ 0),
  -- The Supreme Court affirmed on a narrower ground and did not reach this point (37 A.3d 205, 211-212).
  -- The ruling is about shares redeemed under their own terms. For a purchase that the holder agreed to, an insolvent company is a question.
  (Rule.split "case.redeem-solvent" (ruling "SV Investment v. ThoughtWorks (Del. Ch. 2010)" "985"
      "the common law has long restricted a corporation from redeeming its shares when the corporation is insolvent or would be rendered insolvent by the redemption")
    "After the payment the company can still pay its debts when they fall due. A surplus alone does not prove it."
    (·.staysSolvent = some true) (fun b => b.staysSolvent = some false ∧ b.terms?.isSome = true)
    (fun _ h h' => by simp [h.1] at h')).when (·.cost ≠ 0)
]
def dividendRulings : List (Rule DividendDeclaration) := [(figuresChecked.on DividendDeclaration.position).when (·.charge ≠ 0)]
/-- *Klang* was about a buyback. The surplus here is the same one, defined in §154. -/
def capitalIncreaseRulings : List (Rule CapitalIncrease) := [figuresChecked.on CapitalIncrease.position]

/-! ## Limits on selling shares -/

/-- §202(e) admits "any other lawful restriction" and does not say what is lawful. A purpose that is not reasonable is left open: a court decides. -/
def transferRestrictionRulings : List (Rule TransferRestriction) := [
  (Rule.split "case.reasonable-restriction" (ruling "Lawson v. Household Finance (Del. 1930)" "352"
      "reasonable restrictions upon the transfer of stock of a corporation, such as are necessary and convenient to the attainment of the objects for which the company was incorporated")
    "A restriction that §202(c) does not list has a reasonable purpose. Keeping a tax status or complying with a law always counts (§202(d))."
    (fun r => r.forTaxOrLaw = true ∨ r.purposeReasonable = some true)).when (¬ ·.kind.Listed)
]

/-- §212(e) lets a proxy be irrevocable, and does not say whether it binds whoever buys the shares. The court asked for clear words, and reported without
deciding it that the buyer must know of the proxy (p. 43). It did not speak of proxies that can be taken back. -/
def proxyRulings : List (Rule ProxyVote) := [
  .split "case.clear-proxy" (ruling "Daniel v. Hawkins (Del. 2023)" "25"
      "Delaware public policy and law require that the terms of an irrevocable proxy be clear and unambiguous.")
    "If the shares were sold before the record date, the proxy is irrevocable, clearly says that it also binds a later owner, and the buyer knew of it."
    (fun p => p.shares = .sameOwner ∨ (p.shares = .newOwner (some true) (some true) ∧ p.saysIrrevocable = true ∧ p.interest = some true))
    (·.shares matches .newOwner (some false) _)
    (by rintro p h (h' | h') <;> simp_all)
]

/-! ## Mergers -/

/-- Three judges against two, and later courts have read the ruling narrowly: never more than a question. -/
def mergerRulings : List (Rule Merger) := [
  .split "case.way-out" (ruling "Omnicare v. NCS (Del. 2003)" "939"
      "The NCS board was required to contract for an effective fiduciary out clause to exercise its continuing fiduciary responsibilities to the minority stockholders.")
    "The merger was not already certain, whatever the other stockholders or the board might think later." (·.lockedUp = false)
]

/-- §262 does not say whether a holder may give the right up in advance. The court answered for a negotiated waiver only. -/
def appraisalRulings : List (Rule AppraisalClaim) := [
  .split "case.appraisal-waiver" (ruling "Manti v. Authentix (Del. 2021)" "4"
      "from voluntarily agreeing to waive their appraisal rights in exchange for valuable consideration")
    "The holder did not give up the right in an earlier agreement." (·.waiver = .nothingSigned) (·.waiver = .negotiated)
    (fun _ h h' => by simp [h] at h')
]

/-! ## Legal costs -/

inductive CostsClause where
  /-- The bylaws or a contract promise to pay as far as the law allows, and do not exclude these costs. -/
  | asFarAsLawAllows
  /-- They promise the costs of claiming in so many words. -/
  | expressly
  /-- They exclude these costs. -/
  | excluded
  /-- Neither the bylaws nor a contract promises to pay anything. -/
  | nothing
  | anotherText
deriving DecidableEq, Repr

/-- A director or officer had to sue the company to be paid under §145, and asks for the costs of that suit too. If only a part was won, enter that part. -/
structure CostsOfClaiming where
  /-- That suit was won. -/
  won : Option Bool
  promise : CostsClause
deriving DecidableEq, Repr

/-- §145 is silent on these costs. -/
def costsOfClaimingRulings : List (Rule CostsOfClaiming) := [
  .attested "case.costs-won" (ruling "Stifel v. Cochran (Del. 2002)" "561"
      "indemnification for expenses incurred in successfully prosecuting an indemnification suit are permissible under § 145(a)")
    "The suit to be paid by the company was won." (·.won),
  .split "case.costs-promised" (ruling "Stifel v. Cochran (Del. 2002)" "562" "to exclude “fees on fees,” if that is a desirable goal")
    "The company promised to pay as far as the law allows, or promised these costs in so many words, and did not exclude them."
    (fun c => c.promise = .asFarAsLawAllows ∨ c.promise = .expressly) (·.promise = .excluded) (by rintro c h (h' | h') <;> simp [h] at h')
]

/-! ## Asking for the books -/

/-- §220 asks for a proper purpose. Courts ask for more when the purpose is to look into wrongdoing. -/
def inspectionRulings : List (Rule InspectionDemand) := [
  .split "case.credible-basis" (ruling "Seinfeld v. Verizon (Del. 2006)" "123"
      "a credible basis from which the Court of Chancery can infer there is possible mismanagement that would warrant further investigation")
    "Somebody who wants to look into wrongdoing has some evidence that it may have happened."
    (fun i => i.aim = some .another ∨ i.aim = some (.wrongdoing (some true))) (·.aim = some (.wrongdoing (some false)))
    (by rintro i h (h' | h') <;> simp [h] at h')
]

/-! ## Suing for the company -/

namespace HoldingSinceSuit
def Lost (s : HoldingSinceSuit) : Prop := s = .sold ∨ s = .takenInMerger (some false) (some false)
deriving Decidable
def Excepted : HoldingSinceSuit → Prop
  | .takenInMerger fraud reorganization => fraud = some true ∨ reorganization = some true
  | _ => False
instance (s : HoldingSinceSuit) : Decidable s.Excepted := by unfold Excepted; split <;> infer_instance
end HoldingSinceSuit

/-- "The contemporaneous ownership requirement is imposed by statute. The continuous ownership requirement is a matter of common law." The first is
`327.owner-then`. The second, with its two exceptions, comes from *Lewis v. Anderson* (Del. 1984). -/
def derivativePlaintiffRulings : List (Rule DerivativePlaintiff) := [
  .split "case.continuous-owner" (ruling "Arkansas Teacher v. Countrywide (Del. 2013)" "12" "must also maintain shareholder status throughout the litigation")
    "The plaintiff keeps the shares until the suit is over. Losing them in a merger ends the suit too, unless it is a mere reorganization or a fraud to end the suit."
    (fun p => p.since = some .stillHolds ∨ ∃ s ∈ p.since, s.Excepted) (fun p => ∃ s ∈ p.since, s.Lost)
    (by rintro p ⟨s, hs, h⟩ (h' | ⟨s', hs', h'⟩) <;> cases s <;> simp_all [HoldingSinceSuit.Lost, HoldingSinceSuit.Excepted]),
  .attested "case.ask-board-first" (ruling "UFCW v. Zuckerberg (Del. 2021)" "19"
      "(1) make a demand on the company’s board of directors or (2) show that demand would be futile")
    "The board was asked to sue and wrongly refused, or asking it would have been futile." (·.boardAskedOrFutile)
]

/-- A creditor of the company sues its directors because they broke their duties to it. A claim under a contract, for fraud, or under §174 or §325 follows other
rules. -/
structure CreditorSuit where
  /-- The creditor sues in the name of the company, for the company's loss. False if for the creditor's own. -/
  forCompany : Bool
  /-- On the day this claim was first filed the company owed more than it had, or could not pay its debts when due. That it recovers later does not
  matter. A claim about newer deals that is added later is measured on the day it is added. -/
  insolventWhenSued : Option Bool
  /-- The company still owes this creditor money. -/
  stillCreditor : Option Bool
  /-- The creditor asked the board to sue, and it wrongly refused, or most directors could not decide freely, so that asking was pointless. -/
  boardAskedOrFutile : Option Bool := none
deriving DecidableEq, Repr

/-- §327 speaks only of stockholders. The ruling on a creditor who is one no longer is a step in the reasoning: there the creditor still held its notes. -/
def creditorSuitRulings : List (Rule CreditorSuit) := [
  .dec "case.creditor-for-company" (ruling "N. Am. Catholic v. Gheewalla (Del. 2007)" "103"
      "individual creditors of an insolvent corporation have no right to assert direct claims for breach of fiduciary duty against corporate directors")
    "The creditor sues for the company, not for the creditor's own loss." (·.forCompany = true),
  .attested "case.creditor-insolvent" (ruling "Quadrant v. Vertin (Del. Ch. 2015)" "556"
      "the creditor-plaintiff must plead and later prove that the corporation was insolvent at the time suit was filed")
    "The company was insolvent on the day of the suit." (·.insolventWhenSued),
  .confirmed "case.still-creditor" (ruling "Quadrant v. Vertin (Del. Ch. 2015)" "552"
      "If the creditor no longer holds a debt claim against the corporation, regardless of whether the divestiture was voluntary or involuntary, then the creditor loses standing to sue.")
    "The plaintiff is still a creditor. The court said this in passing." (·.stillCreditor),
  -- Whether a creditor must ask the board first, as a stockholder must, was left open (*Quadrant v. Vertin*, 102 A.3d 155, 179-182, Del. Ch. 2014).
  .confirmed "case.creditor-asks-board" (ruling "UFCW v. Zuckerberg (Del. 2021)" "19"
      "(1) make a demand on the company’s board of directors or (2) show that demand would be futile")
    "The board was asked to sue and wrongly refused, or asking was pointless. The ruling is about stockholders. Whether a creditor needs this is not decided." (·.boardAskedOrFutile)
]

def rulingGroups : List (String × List Entry) := [
  ("Court rulings: board decisions", boardRulings.map Rule.entry),
  ("Court rulings: directors and their seats",
    boardSizeRulings.map Rule.entry ++ seatFilledByHoldersRulings.map Rule.entry ++ bylawRulings.map Rule.entry ++
      removalRulings.map Rule.entry ++ boardMeetingCallRulings.map Rule.entry),
  ("Court rulings: surplus, and shares bought back", buybackRulings.map Rule.entry),
  ("Court rulings: limits on selling shares, and proxies", transferRestrictionRulings.map Rule.entry ++ proxyRulings.map Rule.entry),
  ("Court rulings: mergers", mergerRulings.map Rule.entry ++ appraisalRulings.map Rule.entry),
  ("Court rulings: legal costs", costsOfClaimingRulings.map Rule.entry),
  ("Court rulings: asking for the books", inspectionRulings.map Rule.entry),
  ("Court rulings: a creditor suing directors", creditorSuitRulings.map Rule.entry),
  ("Court rulings: a stockholder suing for the company", derivativePlaintiffRulings.map Rule.entry)]

end GovLean.US.DE
