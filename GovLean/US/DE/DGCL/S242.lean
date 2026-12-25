import GovLean.US.DE.Rulings.Board
import GovLean.US.DE.DGCL.Meetings

/-! # §242: amending the certificate of incorporation (stock corporations) -/

namespace GovLean.US.DE

/-- How the stockholders approved: at a meeting or by written consent. -/
inductive Route where
  | meeting (m : Meeting)
  | consent (c : Consent)
deriving DecidableEq, Repr

/-- The day the stockholders' approval was complete. -/
def Route.day : Route → Day
  | .meeting m => m.held
  | .consent c => c.sufficientOn

def Route.meeting? : Route → Option Meeting
  | .meeting m => some m
  | .consent _ => none

def Route.consent? : Route → Option Consent
  | .meeting _ => none
  | .consent c => some c

/-- What an amendment does to one class (or to a series that §242(b)(2) treats as a class). -/
structure ClassEffect where
  name : String
  poll : Poll
  /-- It changes the number of authorized shares of the class. If only a series is listed here, enter false: a series votes alone only on harm to its own
  rights. How low the new number may be: see `amendment-details`. -/
  changesAuthorized : Bool
  changesPar : Bool
  /-- Alters the powers, preferences or special rights of the class itself, adversely. That other shares are added or moved ahead of it
  is not enough: a place in the order is not a right of the class, unless the charter makes it one (*Hartford v. Dickey Clay*, Del. 1942). A legal judgment: `none` until a
  lawyer attests to it. -/
  adverse : Option Bool
  /-- The charter lets all stockholders together change the number of authorized shares, so the class has no separate vote on that ((b)(2), last sentence).
  This counts only if the clause was in the first charter, came in with the class or before any of its shares were issued, or was approved by a majority of
  the class. -/
  authorizedOptOut : Bool := false
deriving DecidableEq, Repr

namespace ClassEffect

def Approved (c : ClassEffect) : Prop :=
  (Threshold.majority : Threshold .outstanding).Met c.poll.yes c.poll.out
deriving Decidable

/-- A class vote is certainly required. -/
def VoteRequired (c : ClassEffect) : Prop :=
  0 < c.poll.outstanding ∧ ((c.changesAuthorized = true ∧ c.authorizedOptOut = false) ∨
    c.changesPar = true ∨ c.adverse = some true)
deriving Decidable

/-- A class vote is certainly not required. The right belongs to "the holders of the outstanding
shares", so a class with none outstanding has no vote. -/
def VoteNotRequired (c : ClassEffect) : Prop :=
  c.poll.outstanding = 0 ∨ (¬ (c.changesAuthorized = true ∧ c.authorizedOptOut = false) ∧
    c.changesPar = false ∧ c.adverse = some false)
deriving Decidable


theorem not_both (c : ClassEffect) (h : c.VoteRequired) : ¬ c.VoteNotRequired := by
  obtain ⟨h0, h⟩ := h
  intro hn
  rcases hn with hn | ⟨h1, h2, h3⟩
  · omega
  · rcases h with h | h | h <;> simp_all

end ClassEffect

/-- A charter provision requiring a greater vote that the amendment alters (§242(b)(4)). -/
inductive Protection where
  | stock (t : Threshold .outstanding)
  | cls (t : Threshold .outstanding) (poll : Poll)
  | board (t : Threshold .wholeBoard)
deriving DecidableEq, Repr

/-- A vote the charter requires from a class or series: the fraction, and how that group voted. A
group with no shares outstanding has nobody to vote and is skipped. -/
structure RequiredVote where
  needed : Threshold .outstanding
  poll : Poll
deriving DecidableEq, Repr

def RequiredVote.Reached (r : RequiredVote) : Prop :=
  r.poll.outstanding = 0 ∨ (r.poll.WF ∧ r.needed.Met r.poll.yes r.poll.out)
deriving Decidable

/-- The votes on a charter amendment and the order of the steps. For its content, and what the board resolution says about the meeting, see
`amendment-details`. -/
structure Amendment where
  board : BoardAct
  /-- Day the board adopted the resolution. -/
  resolved : Day
  setsForthAmendment : Bool
  declaresAdvisable : Bool
  /-- The meeting notice sets out the amendment or a brief summary, or is an internet-availability
  notice under the federal proxy rules. Ignored for consents. -/
  noticeSetsForthAmendment : Bool
  route : Route
  /-- All stock entitled to vote on the amendment, as one group. -/
  electorate : Poll
  /-- Every class or series the amendment touches. -/
  classes : List ClassEffect
  /-- Someone has confirmed that `classes` leaves nobody out. -/
  classesComplete : Option Bool
  /-- A greater stockholder vote the charter requires for amendments in general (§102(b)(4)). -/
  charterVote : Option (Threshold .outstanding)
  /-- Votes the charter requires from particular classes or series for this kind of action. -/
  charterClassVotes : List RequiredVote
  /-- Greater-vote provisions this amendment alters. -/
  protections : List Protection
  /-- Day the certificate of amendment was filed. -/
  filed : Day
deriving DecidableEq, Repr

def Protection.Satisfied (a : Amendment) : Protection → Prop
  | .stock t => t.Met a.electorate.yes a.electorate.out
  | .cls t p => p.outstanding = 0 ∨ (p.WF ∧ t.Met p.yes p.out)
  | .board t => t.Met a.board.yes a.board.whole

instance (a : Amendment) (p : Protection) : Decidable (p.Satisfied a) := by
  cases p <;> unfold Protection.Satisfied <;> infer_instance

/-- At a meeting, the board resolution came no later than the notice. -/
def ResolvedBeforeNotice (resolved : Day) (r : Route) : Prop :=
  ∀ m ∈ r.meeting?, m.waivedByAll = true ∨ resolved ≤ m.noticeGiven
deriving Decidable

/-- Rules for the ordinary path of §242(b). The shortcuts in §242(d) follow below. -/
def amendmentCore : List (Rule Amendment) := [
  .dec "242b1.resolution" (dgcl "242" "(b)(1)"
      "its board of directors shall adopt a resolution setting forth the amendment proposed, declaring its advisability")
    "The board resolution sets out the amendment and declares it advisable."
    (fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true),
  .dec "242b1.order" (dgcl "242" "(b)(1)"
      "either calling a special meeting of the stockholders entitled to vote in respect thereof for the consideration of such amendment or directing that the amendment proposed be considered at the next annual meeting of the stockholders")
    "The board acted first (before notice went out), then the stockholders, then the filing."
    (fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧
      a.route.day ≤ a.filed),
  .dec "242b1.notice-content" (dgcl "242" "(b)(1)"
      "The notice shall set forth such amendment in full or a brief summary of the changes to be effected thereby")
    "The notice of the meeting set out or summarized the amendment, unless notice was waived."
    (fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ a.noticeSetsForthAmendment = true),
  .dec "242b1.count" (dgcl "242" "(b)(1)"
      "At the meeting a vote of the stockholders entitled to vote thereon shall be taken for and against any proposed amendment")
    "No group cast more votes than it has." (fun a => a.electorate.WF ∧ ∀ c ∈ a.classes, c.poll.WF),
  .dec "242b1.majority" (dgcl "242" "(b)(1)"
      "a majority of the outstanding stock entitled to vote thereon")
    "A majority of all outstanding votes, not just of those present, was in favor."
    (fun a => (Threshold.majority : Threshold .outstanding).Met a.electorate.yes a.electorate.out),
  .dec "102b4.charter-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Greater votes that the charter requires, overall or by class, and that were entered, were reached."
    (fun a => AlsoMeets a.charterVote a.electorate.yes a.electorate.out ∧
      ∀ r ∈ a.charterClassVotes, r.Reached),
  .confirmed "242b2.classes-complete" (dgcl "242" "(b)(2)"
      "The holders of the outstanding shares of a class shall be entitled to vote as a class upon a proposed amendment, whether or not entitled to vote thereon by the certificate of incorporation")
    "Someone confirmed that every affected class and series is listed." (·.classesComplete),
  .split "242b2.class-vote" (dgcl "242" "(b)(2)"
      "if the amendment would increase or decrease the aggregate number of authorized shares of such class, increase or decrease the par value of the shares of such class, or alter or change the powers, preferences, or special rights of the shares of such class so as to affect them adversely")
    "Each class entitled to a separate vote approved by a majority of its outstanding votes."
    (fun a => ∀ c ∈ a.classes, c.Approved ∨ c.VoteNotRequired)
    (fun a => ∃ c ∈ a.classes, ¬ c.Approved ∧ c.VoteRequired)
    (fun _ ⟨c, hc, hn, hr⟩ h => (h c hc).elim hn (c.not_both hr)),
  .dec "242b4.supermajority" (dgcl "242" "(b)(4)"
      "the provision of the certificate of incorporation requiring such greater vote shall not be altered, amended or repealed except by such greater vote")
    "Changing a clause that requires a greater vote was approved by that same greater vote."
    (fun a => ∀ p ∈ a.protections, p.Satisfied a)
]

def amendmentRules : List (Rule Amendment) :=
  boardRules.map (·.on Amendment.board) ++
  meetingRules.map (·.onSome (·.route.meeting?)) ++
  consentRules.map (·.onSome (·.route.consent?)) ++
  amendmentCore

/-! ## §242(d)(1): amendments the board can make alone -/

inductive BoardOnlyChange where
  /-- Only a new corporate name, or the deletions allowed by (a)(7). -/
  | nameOrCleanup
  /-- Splits each issued share into more shares of the same class. -/
  | forwardSplit (onlyClassOutstanding dividedIntoSeries : Bool)
      /- True if authorized shares do not increase, or increase at most in proportion. -/
      (increaseWithinLimit : Bool)
  | other
deriving DecidableEq, Repr

def BoardOnlyChange.Allowed : BoardOnlyChange → Prop
  | .nameOrCleanup => True
  | .forwardSplit one series prop => one = true ∧ series = false ∧ prop = true
  | .other => False
instance (c : BoardOnlyChange) : Decidable c.Allowed := by
  cases c <;> unfold BoardOnlyChange.Allowed <;> infer_instance

/-- An amendment without a stockholder vote. For its content see `amendment-details`. -/
structure BoardOnlyAmendment where
  board : BoardAct
  resolved : Day
  filed : Day
  setsForthAmendment : Bool
  declaresAdvisable : Bool
  change : BoardOnlyChange
  /-- The charter expressly asks for a stockholder vote on this. The usual clause that a majority of all the stock may change the number of authorized shares
  does not count, unless it rules out §242(d) or asks for a greater vote. -/
  charterRequiresVote : Bool
deriving DecidableEq, Repr

def boardOnlyCore : List (Rule BoardOnlyAmendment) := [
  .dec "242d1.kind" (dgcl "242" "(d)(1)"
      "No meeting or vote of stockholders shall be required to adopt an amendment that (A) affects only changes described in paragraph (a)(1) or (7) of this section; or (B) reclassifies by subdividing the issued shares of a class of stock into a greater number of issued shares of the same class of stock")
    "The change is a new name, an (a)(7) deletion, or a forward split of the only class."
    (·.change.Allowed),
  .dec "242d1.charter" (dgcl "242" "(d)"
      "unless otherwise expressly required by the certificate of incorporation")
    "The charter does not expressly require a stockholder vote." (·.charterRequiresVote = false),
  .dec "242d1.resolution" (dgcl "242" "(b)(1)"
      "its board of directors shall adopt a resolution setting forth the amendment proposed, declaring its advisability")
    "The board still resolved on the amendment, declared it advisable, and then filed."
    (fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true ∧ a.resolved ≤ a.filed)
]

def boardOnlyRules : List (Rule BoardOnlyAmendment) :=
  boardRules.map (·.on BoardOnlyAmendment.board) ++ boardOnlyCore

/-! ## §242(d)(2): the lower vote for listed classes (since 2023) -/

/-- The two changes that §242(d)(2) covers. -/
inductive ListedChange where
  | authorizedNumber
  | combineShares
  | other
deriving DecidableEq, Repr

/-- A change in the number of authorized shares, or a reverse split, of a listed class. Only the
size of the vote changes: the board resolution, the meeting and its quorum still apply. For the content of the amendment see `amendment-details`. -/
structure ListedAmendment where
  /-- The amendment itself. `classPoll` holds the vote of the listed class. `base.classes` is for
  classes affected in some other way, which this shortcut does not cover. -/
  base : Amendment
  change : ListedChange
  /-- The quorum fixed by charter or bylaws for the meeting, if any (§216). -/
  quorum : Option (Threshold .outstanding) := none
  /-- The quorum fixed by charter or bylaws for a separate class vote, if any (§216(4)). -/
  classQuorum : Option (Threshold .outstanding) := none
  /-- Listed on a national securities exchange immediately before effectiveness. -/
  listed : Bool
  /-- Meets the exchange's minimum-holder requirement immediately afterwards. -/
  meetsHolderMinimum : Bool
  /-- The charter expressly requires the ordinary vote instead. The usual clause that a majority of all the stock may change the number of authorized shares
  does not count, unless it rules out §242(d) or asks for a greater vote. -/
  charterRequiresMore : Bool
  classPoll : Poll
  /-- The charter lets all stockholders together change the number of authorized shares of this class ((b)(2), last sentence). This counts only if the clause
  was in the first charter, came in with the class or before any of its shares were issued, or was approved by a majority of the class. -/
  authorizedOptOut : Bool
deriving DecidableEq, Repr

namespace ListedAmendment
def quorumRule (a : ListedAmendment) : Threshold .outstanding := a.quorum.getD .majority
def ClassVoteNeeded (a : ListedAmendment) : Prop :=
  a.change = .authorizedNumber ∧ a.authorizedOptOut = false
deriving Decidable
def FloorOk (q : Option (Threshold .outstanding)) : Prop := ∀ t ∈ q, 0 < t.den ∧ t.den ≤ 3 * t.num
deriving Decidable
end ListedAmendment

def listedCore : List (Rule ListedAmendment) := [
  .dec "242d2.kind" (dgcl "242" "(d)(2)"
      "An amendment to increase or decrease the authorized number of shares of a class of capital stock or an amendment to reclassify by combining the issued shares of a class of capital stock into a lesser number of issued shares of the same class of stock")
    "The amendment only changes the authorized number of a class, or combines its shares."
    (fun a => a.change ≠ .other),
  .split "242d2.other-votes" (dgcl "242" "(d)(2)"
      "without obtaining the vote or votes of stockholders otherwise required by subsection (b) of this section if:")
    "No other class is affected and no greater-vote clause is altered; otherwise ask counsel."
    (fun a => a.base.classes = [] ∧ a.base.protections = []),
  .dec "242d2.charter" (dgcl "242" "(d)"
      "unless otherwise expressly required by the certificate of incorporation")
    "The charter does not expressly require more." (·.charterRequiresMore = false),
  .dec "242d2A.listed" (dgcl "242" "(d)(2)(A)"
      "the shares of such class are listed on a national securities exchange immediately before such amendment becomes effective and meet the listing requirements of such national securities exchange relating to the minimum number of holders immediately after such amendment becomes effective")
    "The class is listed and will still have enough holders."
    (fun a => a.listed = true ∧ a.meetsHolderMinimum = true),
  .dec "242d2B.meeting" (dgcl "242" "(d)(2)(B)"
      "at a meeting called in accordance with paragraph (b)(1) of this section, a vote of the stockholders entitled to vote thereon, voting as a single class, is taken for and against the proposed amendment")
    "The vote was taken at a meeting, not by written consent." (·.base.route.meeting?.isSome),
  .dec "242d2B.quorum" (dgcl "216" ""
      "in no event shall a quorum consist of less than 1/3 of the shares entitled to vote at the meeting")
    "A quorum was present, and of the class too where it votes separately."
    (fun a => ListedAmendment.FloorOk a.quorum ∧ ListedAmendment.FloorOk a.classQuorum ∧
      a.quorumRule.Met a.base.electorate.presentN a.base.electorate.out ∧
      (a.ClassVoteNeeded → a.classPoll.WF ∧ 
        (a.classQuorum.getD .majority).Met a.classPoll.presentN a.classPoll.out)),
  .dec "242d2B.cast" (dgcl "242" "(d)(2)(B)"
      "the votes cast for the amendment exceed the votes cast against the amendment")
    "More votes were cast for than against."
    (fun a => a.base.electorate.no < a.base.electorate.yes),
  .dec "242d2C.class" (dgcl "242" "(d)(2)(C)"
      "the votes cast for the amendment by the holders of such class exceed the votes cast against the amendment by the holders of such class")
    "If authorized shares change and there is no opt-out, the class vote also passed."
    (fun a => a.ClassVoteNeeded → a.classPoll.no < a.classPoll.yes)
]

/-- The parts of the ordinary path that §242(d)(2) leaves in place: the procedure, and any greater vote
the charter requires. -/
def amendmentProcedure : List (Rule Amendment) := amendmentCore.take 4 ++ (amendmentCore.drop 5).take 1

def listedAmendmentRules : List (Rule ListedAmendment) :=
  boardRules.map (·.on (·.base.board)) ++
  meetingRules.map (·.onSome (·.base.route.meeting?)) ++
  amendmentProcedure.map (·.on ListedAmendment.base) ++ listedCore

/-- `amendmentProcedure` is exactly these rules. -/
example : amendmentProcedure.map (·.id) =
    ["242b1.resolution", "242b1.order", "242b1.notice-content", "242b1.count",
     "102b4.charter-vote"] := by decide

end GovLean.US.DE
