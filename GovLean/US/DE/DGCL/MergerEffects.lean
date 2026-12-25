import GovLean.US.DE.DGCL.Deals

/-!
# §§251(c) to (e), 252(d), 259(a), 265(l), 268(a), 388(m): what follows from a merger or a conversion

Which companies still exist, what the charter now says, who gets a copy of the agreement, who may be sued and how. For debts, property and lawsuits see
`claim-after-merger` and `after-form-change` in `Deals.lean`.
-/

namespace GovLean.US.DE

/-! ## §259(a): which companies still exist -/

inductive MergerRole where
  /-- The other companies merged into this one. -/
  | survivor
  /-- It merged into another one, or into a new one. -/
  | disappears
  /-- It did not merge itself: for example the parent, or a company whose shares or assets were bought. -/
  | notAParty
deriving DecidableEq, Repr

/-- Does this company still exist, so that it can sign and own something, after a merger? Other ways to end, such as a dissolution, are not looked at. -/
structure CompanyAfterMerger where
  role : MergerRole
  /-- The merger has taken effect. -/
  effective : Option Bool
deriving DecidableEq, Repr

def companyAfterMergerRules : List (Rule CompanyAfterMerger) := [
  (Rule.attested "259a.ended" (dgcl "259" "(a)"
      "the separate existence of all the constituent corporations, or of all such constituent corporations except the one into which the other or others of such constituent corporations have been merged, as the case may be, shall cease")
    "A company that merges into another one exists only until the merger takes effect. Nobody can sign in its name after that." (·.effective.map (!·))).when
    (·.role = .disappears)
]

/-! ## §251(c)(7): a copy of the agreement -/

/-- Somebody asks the surviving company for a copy of the merger agreement, free of charge. -/
structure MergerAgreementCopy where
  /-- A certificate of merger was filed in place of the agreement. It has to promise such a copy. If the agreement itself was filed, the law promises none. -/
  certificateFiled : Option Bool
  /-- The person holds stock of a company that merged, or held it when it merged. For a partnership, an LLC or an association: is or was a
  partner or a member. -/
  holderOfParty : Option Bool
deriving DecidableEq, Repr

def mergerAgreementCopyRules : List (Rule MergerAgreementCopy) := [
  .confirmed "251c7.certificate" (dgcl "251" "(c)" "In lieu of filing the agreement of merger or consolidation required by this section, the surviving or resulting corporation may file a certificate of merger or consolidation")
    "A certificate of merger was filed in place of the agreement. It promises a copy to the holders." (·.certificateFiled),
  .attested "251c7.copy" (dgcl "251" "(c)(7)"
      "That a copy of the agreement of consolidation or merger will be furnished by the surviving or resulting corporation, on request and without cost, to any stockholder of any constituent corporation.")
    "The person who asks holds, or held, stock of a company that merged. The company may not ask for money." (·.holderOfParty)
]

/-! ## §§251(e), 253(c): did the merger change the charter -/

/-- Did the merger itself change the survivor's charter, without a separate amendment? Not for a consolidation, where the new company has a new charter, nor
for a new name after a merger with a 90% subsidiary (see `short-form-merger`). -/
structure CharterAfterMerger where
  /-- The merger has taken effect. -/
  effective : Option Bool
  survivorDelawareCorp : Bool
  /-- It was a merger with a 90% subsidiary under §253, and the parent survived. -/
  parentSurvivedShortForm : Bool
  /-- The merger agreement sets out this very change. In a merger with a 90% subsidiary: the resolution of the parent's board does (§253) or, for a parent
  that is not a corporation, the certificate (§267). Enter null if every share was bought out and the change was decided apart from the agreement
  (§268(a), see `charter-after-buyout`). -/
  inAgreement : Option Bool
deriving DecidableEq, Repr

def charterAfterMergerRules : List (Rule CharterAfterMerger) := [
  .attested "251e.effective" (dgcl "251" "(e)" "In the case of a merger, the certificate of incorporation of the surviving corporation shall automatically be amended")
    "The merger has taken effect." (·.effective),
  -- The charter of a survivor from elsewhere follows its own law.
  .split "252e.delaware-survivor" (dgcl "252" "(e)" "§ 251(e) of this title shall apply to a merger under this section in which the surviving corporation is a corporation of this State")
    "The survivor is a Delaware corporation." (·.survivorDelawareCorp = true),
  .attested "251e.stated" (dgcl "251" "(e)" "to the extent, if any, that changes in the certificate of incorporation are set forth in the agreement of merger")
    "The merger agreement sets out the change." (·.inAgreement),
  .dec "253c.parent-survives" (dgcl "253" "(c)"
      "§ 251(e) of this title shall apply to a merger under this section in which the surviving corporation is the subsidiary corporation and is a corporation of this State")
    "It is not a merger with a 90% subsidiary that the parent survived: that leaves the parent's charter as it was, apart from the name."
    (·.parentSurvivedShortForm = false)
]

/-! ## §268(a): the survivor's charter when every share is bought out -/

inductive CharterDecider where
  /-- The board of the corporation whose shares are all bought out, or somebody whom it directs. -/
  | itsBoard
  /-- The agreement turns the shares of another party, such as a subsidiary that the buyer set up for the merger, into all the stock of the survivor: the
  board or governing body of that party, or somebody whom it directs. -/
  | boardOfNewOwner
  | somebodyElse
deriving DecidableEq, Repr

/-- Somebody sets or changes the charter that the survivor is to have, apart from the merger agreement and without a new vote on it. For the time before the
merger takes effect: afterwards an ordinary amendment is needed. -/
structure CharterAfterBuyout where
  /-- The agreement turns every share of this corporation into cash or something else that is not stock of the survivor. Answer no for a holding company
  reorganization: §268(a) leaves out §251(g). -/
  allSharesExchanged : Option Bool
  decidedBy : CharterDecider
deriving DecidableEq, Repr

def charterAfterBuyoutRules : List (Rule CharterAfterBuyout) := [
  .attested "268a.all-shares" (dgcl "268" "(a)" "shall be converted into or exchanged for cash, property, rights or securities (excluding stock of the surviving corporation)")
    "Every share of the corporation is bought out, for something other than stock of the survivor." (·.allSharesExchanged),
  -- The text says who "may" do it, and not that nobody else can.
  .split "268a2.who-adopts" (dgcl "268" "(a)(ii)"
      "any amendment or amendment and restatement of the certificate of incorporation of the surviving corporation may be adopted by the board of directors of such constituent corporation or any person acting at the direction thereof")
    "Its board decides on the charter, or the board of the party whose shares become all the stock of the survivor, or somebody whom one of them directs."
    (·.decidedBy ≠ .somebodyElse)
]

/-! ## §§265(l), 388(m): what a plan of conversion or domestication has already decided -/

/-- An LLC or another entity became a Delaware corporation. May the new corporation do something without a decision of its own board and stockholders,
because the plan of conversion orders it? For a company that came from another country: the plan of domestication. If the step needs a filing, see
`state-paper`. -/
structure PlannedStep where
  /-- The plan sets out this very step. -/
  inPlan : Option Bool
  /-- The plan, and this step in it, were approved as the law and the documents of the old entity ask (see `arrival`). -/
  approved : Option Bool
  /-- The step is taken in connection with the conversion or the move, such as issuing stock to the old members. -/
  partOfConversion : Option Bool
  /-- A corporation has the power to do such a thing (§§121 to 127). Leave it out for ordinary steps, such as issuing stock or adopting an option plan. -/
  withinPowers : Option Bool := some true
deriving DecidableEq, Repr

def plannedStepRules (l : ArrivalLaw) : List (Rule PlannedStep) :=
  let cite := dgcl l.sec (l.pick "(l)" "(m)")
  let step := l.pick "Any corporate action to be taken by the converted corporation of this State in connection with the conversion of the other entity"
    "Any corporate action to be taken by the domesticated corporation of this State in connection with the domestication of the non-United States entity"
  [.attested (l.pick "265l.in-plan" "388m.in-plan") (cite (step ++ l.pick " that is set forth in a plan of conversion" " that is set forth in a plan of domestication"))
    "The plan sets out this step." (·.inPlan),
  .attested (l.pick "265l.approved" "388m.approved") (cite ("approved in the manner provided for by subsection " ++ l.pick "(k)" "(l)" ++ " of this section"))
    "The old entity approved the plan and this step as its own law asks." (·.approved),
  .attested (l.pick "265l.connected" "388m.connected") (cite step) "The step belongs to the conversion or the move." (·.partOfConversion),
  .attested (l.pick "265l.powers" "388m.powers") (cite "that is within the power of a corporation under subchapter II of this chapter")
    "A corporation has the power to take the step." (·.withinPowers)]

/-! ## §§252(d), 263(d), 264(d), 266(c): suing a survivor from elsewhere through the state -/

inductive SuccessorClaim where
  /-- An obligation of the Delaware company from before the merger or the conversion. -/
  | ofDelawareCompany
  /-- It comes out of the merger or the conversion itself, such as the value that a court set for the shares. -/
  | fromTheDeal
  | another
deriving DecidableEq, Repr

/-- A Delaware corporation merged into a company from elsewhere, or became one. A plaintiff hands the papers of a lawsuit against it to Delaware's Secretary
of State. For a move abroad see §390(b)(5); for companies that never were Delaware corporations, `service-on-state`. -/
structure ServiceOnSuccessor where
  claim : SuccessorClaim
  /-- In the merger agreement or the certificate, the company named the Secretary of State as its agent for such papers. -/
  appointedState : Option Bool
  /-- The plaintiff handed in all papers twice, told the Secretary of State under which provision this is done, and paid the fee. -/
  stepsDone : Bool
deriving DecidableEq, Repr

def serviceOnSuccessorRules : List (Rule ServiceOnSuccessor) := [
  -- For other claims, §382 or a contract may allow it.
  .split "252d.claim" (dgcl "252" "(d)"
      "in any proceeding for enforcement of any obligation of any constituent corporation of this State, as well as for enforcement of any obligation of the surviving or resulting corporation arising from the merger or consolidation")
    "The lawsuit is about an old obligation of the Delaware company, or comes out of the merger or the conversion." (·.claim ≠ .another),
  .confirmed "252d.appointed" (dgcl "252" "(d)" "shall irrevocably appoint the Secretary of State as its agent to accept service of process in any such suit or other proceedings")
    "The company named the Secretary of State as its agent for such papers." (·.appointedState),
  .dec "252d.plaintiff" (dgcl "252" "(d)"
      "It shall be the duty of the plaintiff in the event of such service to serve process and any other papers in duplicate, to notify the Secretary of State that service is being effected pursuant to this subsection and to pay the Secretary of State a fee")
    "The plaintiff handed in the papers twice, said under which provision, and paid the fee." (·.stepsDone = true)
]

end GovLean.US.DE
