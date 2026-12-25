import GovLean.US.DE.DGCL.Elections
import GovLean.US.DE.DGCL.Holders

/-!
# §215: members of a corporation without stock vote

§§211 to 214 and 216, on stockholders, do not apply to members, apart from §211(a), (d) and §212(c) to (e) (§215(a)). So neither do the 10 to 60 days of §213
between a record date and a meeting.
-/

namespace GovLean.US.DE

/-! ## §102(a)(4): who is a member -/

/-- Is somebody a member of a company without stock? -/
structure MemberStanding where
  /-- The charter or the bylaws say who is a member, for example whoever pays the yearly fee. -/
  criteriaStated : Option Bool
  /-- Only if they do: this person meets those conditions. -/
  meetsCriteria : Option Bool := none
  /-- Only if they do not: this person may vote for the governing body. -/
  electsGoverningBody : Option Bool := none
deriving DecidableEq, Repr

def memberStandingRules : List (Rule MemberStanding) := [
  .attested "102a4.who-is-member" (dgcl "102" "(a)(4)"
      "the members of the corporation shall be deemed to be those entitled to vote for the election of the members of the governing body")
    "The person meets the conditions in the charter or the bylaws or, if they set none, may vote for the governing body."
    (fun m => m.criteriaStated.bind fun stated => if stated then m.meetsCriteria else m.electsGoverningBody)
]

/-- What a company without stock owes on membership. Without members, its acts still stand (§102(a)(4)). -/
structure MembershipSetup where
  /-- The charter or the bylaws say who is a member. -/
  criteriaStated : Option Bool
  /-- The company has at least one member. -/
  hasMembers : Option Bool
deriving DecidableEq, Repr

def membershipDuties : List (Rule MembershipSetup) := [
  .attested "102a4.member-terms" (dgcl "102" "(a)(4)"
      "The conditions of membership, or other criteria for identifying members, of nonstock corporations shall likewise be stated in the certificate of incorporation or the bylaws.")
    "The charter or the bylaws say who is a member." (·.criteriaStated),
  .attested "102a4.has-members" (dgcl "102" "(a)(4)"
      "Nonstock corporations shall have members, but failure to have members shall not affect otherwise valid corporate acts or work a forfeiture or dissolution of the corporation.")
    "The company has at least one member." (·.hasMembers)
]

/-! ## A vote on a matter -/

/-- A vote at a meeting of the members. For electing the governing body see `member-election`; for a dissolution or a merger, `nonstock-dissolution` and
`nonstock-merger`. -/
structure MemberVote where
  /-- The members who may vote on this matter, one vote each unless the charter or the bylaws say otherwise. -/
  poll : Poll
  /-- Some members have more votes than others. The usual quorum and vote count members, not votes: without a rule in the charter or the bylaws the
  answer is then open. -/
  unequalVotes : Bool := false
  /-- Members who may not vote on this matter, and how many of them came. The usual quorum is a third of all members. -/
  notEntitled : Nat := 0
  notEntitledPresent : Nat := 0
  /-- Only if some members may not vote, or have more votes than others: the charter or the bylaws say so. -/
  votesSetInPapers : Option Bool := none
  /-- One class or group votes separately. `poll` then has the votes of that group alone. -/
  separateGroup : Bool := false
  /-- The quorum in the charter or the bylaws. Leave it out only if they set none. -/
  quorum : Option (Threshold .outstanding) := none
  /-- The vote that the charter or the bylaws ask for. Leave it out only if they set none. -/
  required : Option VoteStandard := none
  /-- The law itself asks for a larger vote on this matter: a merger, a dissolution, a conversion, a sale of all the assets (§271), a move abroad
  (§390). -/
  lawAsksMore : Option Bool
deriving DecidableEq, Repr

namespace MemberVote
/-- The usual quorum: a third of all members or, for a separate group, more than half of it. -/
def UsualQuorum (v : MemberVote) : Prop :=
  if v.separateGroup then (Threshold.majority : Threshold .outstanding).Met v.poll.presentN v.poll.out
  else (Threshold.atLeast 1 3 : Threshold .outstanding).Met (v.poll.presentN + v.notEntitledPresent) ⟨v.poll.outstanding + v.notEntitled⟩
instance (v : MemberVote) : Decidable v.UsualQuorum := by unfold UsualQuorum; split <;> infer_instance
def QuorumMet (v : MemberVote) : Prop :=
  match v.quorum with | some q => q.Met v.poll.presentN v.poll.out | none => v.UsualQuorum
instance (v : MemberVote) : Decidable v.QuorumMet := by unfold QuorumMet; split <;> infer_instance
def Passed (v : MemberVote) : Prop := (v.required.getD (.ofPresent .majority)).Met v.poll
instance (v : MemberVote) : Decidable v.Passed := by unfold Passed; infer_instance
end MemberVote

def memberVoteRules : List (Rule MemberVote) := [
  .dec "215b.count" (dgcl "215" "(b)" "each member shall be entitled at every meeting of members to 1 vote on each matter submitted to a vote of members")
    "No more votes are present than exist." (fun v => v.poll.WF ∧ v.notEntitledPresent ≤ v.notEntitled),
  (Rule.attested "102a4.member-votes" (dgcl "102" "(a)(4)"
      "nonstock corporations may also provide that any member or class or group of members shall have full, limited, or no voting rights or powers")
    "If some members have no vote, or more votes than others, the charter or the bylaws say so." (·.votesSetInPapers)).when
      (fun v => v.unequalVotes = true ∨ 0 < v.notEntitled),
  .split "215c.quorum" (dgcl "215" "(c)(1)" "One-third of the members of such corporation shall constitute a quorum at a meeting of such members")
    "The quorum of the charter or the bylaws was present or, if they set none, a third of the members. For a separate group: more than half of it."
    (fun v => v.QuorumMet ∧ (v.quorum.isSome = true ∨ v.unequalVotes = false))
    (fun v => ¬ v.QuorumMet ∧ (v.quorum.isSome = true ∨ v.unequalVotes = false)) (fun _ h h' => h.1 h'.1),
  .split "215c.vote" (dgcl "215" "(c)(2)" "the affirmative vote of a majority of such members present in person or represented by proxy at the meeting and entitled to vote on the subject matter")
    "The vote of the charter or the bylaws was reached or, if they set none, more than half of the members present voted yes."
    (fun v => v.Passed ∧ (v.required.isSome = true ∨ v.unequalVotes = false))
    (fun v => ¬ v.Passed ∧ (v.required.isSome = true ∨ v.unequalVotes = false)) (fun _ h h' => h.1 h'.1),
  .confirmed "215c.no-larger-vote" (dgcl "215" "(c)(2)" "unless the vote of a greater number is required by this chapter")
    "The law does not ask for a larger vote on this matter." (·.lawAsksMore.map (!·))
]

/-! ## Voting by proxy -/

/-- A member lets somebody else vote. -/
structure MemberProxy where
  dated : Day
  votedOn : Day
  term : ProxyTerm
  form : ProxyForm
  /-- The charter or the bylaws forbid proxies, or set another rule on them. -/
  documentsDiffer : Option Bool
  handedIn : DocumentCopy := .original
  /-- Day the member took the proxy back, also by giving a later one. -/
  revokedOn : Event := .never
  saysIrrevocable : Bool := false
  /-- The proxy is coupled with an interest that the law accepts, as in `proxy-vote`. -/
  interest : Option Bool := none
deriving DecidableEq, Repr

def MemberProxy.asProxy (p : MemberProxy) : ProxyVote where
  dated := p.dated
  votedOn := p.votedOn
  term := p.term
  form := p.form
  handedIn := p.handedIn
  fromRecordHolder := true
  revokedOn := p.revokedOn
  saysIrrevocable := p.saysIrrevocable
  interest := p.interest

def memberProxyRules : List (Rule MemberProxy) := [
  (Rule.split "215b.proxy" (dgcl "215" "(b)"
      "A member may exercise such voting rights in person or by proxy, but no proxy shall be voted on after 3 years from its date, unless the proxy provides for a longer period.")
    "The proxy was used within three years, or within the period that it states."
    (fun p => p.dated ≤ p.votedOn ∧ p.asProxy.InTerm) (fun p => p.votedOn < p.dated ∨ p.asProxy.Expired)
    (fun _ h ⟨h1, h2⟩ => h.elim (fun h => by simp only [Day.lt_def, Day.le_def] at *; omega) (fun h => h.2 h2))).whenKnown (·.documentsDiffer.map (!·)),
  .confirmed "215b.documents" (dgcl "215" "(b)" "Unless otherwise provided in the certificate of incorporation or the bylaws of a nonstock corporation")
    "The charter and the bylaws set no other rule on proxies." (·.documentsDiffer.map (!·)),
  -- §215(a) applies §212(c) to (e) to members.
  (proxyRules[2].on MemberProxy.asProxy).citing "215a.proxy-form" (dgcl "215" "(a)" "§ 212(c), (d), and (e) of this title shall apply to such corporations"),
  (proxyRules[3].on MemberProxy.asProxy).citing "215a.proxy-revoked" (dgcl "215" "(a)" "§ 212(c), (d), and (e) of this title shall apply to such corporations"),
  (proxyRules[4].on MemberProxy.asProxy).citing "215a.proxy-copy" (dgcl "215" "(a)" "§ 212(c), (d), and (e) of this title shall apply to such corporations")
]

example : (proxyRules.drop 2 |>.take 3).map (·.id) = ["212c.form", "212e.revoked", "212d.copy"] := by decide

/-! ## Which members count -/

/-- The day that decides who is a member for a meeting or another step. -/
structure MemberRecordDate where
  /-- The governing body fixed a day by resolution: the day of the resolution, and the day fixed. -/
  fixed : Option (Day × Day)
  /-- The charter or the bylaws set the day, or say how it is found. False if they leave it to the governing body. -/
  documentsSet : Option Bool
  /-- Day of the meeting or of the step. -/
  event : Day
  /-- The list of members that was used is the list of this day. -/
  listDay : Day
deriving DecidableEq, Repr

def memberRecordDateRules : List (Rule MemberRecordDate) := [
  .dec "215f.not-backdated" (dgcl "215" "(f)" "no record date may precede any action by the governing body fixing such record date")
    "The day fixed is not before the resolution that fixes it." (fun r => ∀ f ∈ r.fixed, f.1 ≤ f.2),
  -- §215(f) names the charter, the bylaws and a resolution, and does not rank them.
  .split "215f.right-list" (dgcl "215" "(f)" "the record date for any meeting or corporate action shall be deemed to be the date of such meeting or corporate action")
    "The members counted are those of the day fixed or, if nothing fixes one, of the day of the meeting."
    (fun r => r.documentsSet = some false ∧ r.listDay = (r.fixed.map (·.2)).getD r.event)
    (fun r => r.documentsSet = some false ∧ r.listDay ≠ (r.fixed.map (·.2)).getD r.event) (fun _ h h' => h.2 h'.2)
]

/-! ## Electing the governing body -/

/-- A bylaw or the charter may ask for a written ballot. -/
inductive WrittenBallot where
  | notRequired
  | usedPaper
  /-- `bodyAllowed`: the governing body allowed electronic ballots. `showsVoter`: one can tell that the member or the proxy holder sent it. -/
  | usedElectronic (bodyAllowed : Bool) (showsVoter : Option Bool)
  | notUsed
deriving DecidableEq, Repr

/-- Members elect the governing body at a meeting. -/
structure MemberElection where
  /-- Members who may vote in this election, and how many of them came or sent a proxy. -/
  members : Nat
  present : Nat
  /-- Members who may not vote in it, and how many of them came. The usual quorum is a third of all members. -/
  notEntitled : Nat := 0
  notEntitledPresent : Nat := 0
  /-- Some members have more votes than others, or the charter or the bylaws let a member give several votes to one candidate. -/
  unequalVotes : Bool := false
  /-- One class or group elects these seats on its own. `members` and `present` then count that group alone. -/
  separateGroup : Bool := false
  /-- The quorum in the charter or the bylaws. Leave it out only if they set none. -/
  quorum : Option (Threshold .outstanding) := none
  /-- Seats to be filled. -/
  seats : Nat
  candidates : List Candidate
  /-- The vote that the charter or the bylaws ask for, if they replace the most votes. -/
  required : Option VoteStandard := none
  ballot : WrittenBallot := .notRequired
deriving DecidableEq, Repr

namespace MemberElection
def asElection (e : MemberElection) : Election where
  outstanding := e.members
  present := e.present
  seats := e.seats
  candidates := e.candidates
  required := e.required
def QuorumMet (e : MemberElection) : Prop :=
  e.present ≤ e.members ∧ e.notEntitledPresent ≤ e.notEntitled ∧ match e.quorum with
    | some q => q.Met e.present ⟨e.members⟩
    | none => 0 < e.present ∧ if e.separateGroup then (Threshold.majority : Threshold .outstanding).Met e.present ⟨e.members⟩
        else e.members + e.notEntitled ≤ 3 * (e.present + e.notEntitledPresent)
instance (e : MemberElection) : Decidable e.QuorumMet := by unfold QuorumMet; cases e.quorum <;> infer_instance
/-- The usual quorum counts members. If votes are unequal, the numbers entered are votes and say nothing about it. -/
def countsKnown (e : MemberElection) : Bool := e.quorum.isSome || !e.unequalVotes
end MemberElection

def memberElectionRules : List (Rule MemberElection) := [
  .split "215c3.quorum" (dgcl "215" "(c)(1)" "One-third of the members of such corporation shall constitute a quorum at a meeting of such members")
    "The quorum of the charter or the bylaws was present or, if they set none, a third of the members. For a class that elects its own seats: more than half of it."
    (fun e => e.QuorumMet ∧ e.countsKnown = true) (fun e => ¬ e.QuorumMet ∧ e.countsKnown = true) (fun _ h h' => h.1 h'.1),
  .split "215b.ballots" (dgcl "215" "(b)" "each member shall be entitled at every meeting of members to 1 vote on each matter submitted to a vote of members")
    "No more votes were cast than the members present have." (fun e => e.asElection.BallotsFit ∧ e.unequalVotes = false)
    (fun e => ¬ e.asElection.BallotsFit ∧ e.unequalVotes = false) (fun _ h h' => h.1 h'.1),
  .dec "215c3.plurality" (dgcl "215" "(c)(3)"
      "Members of the governing body shall be elected by a plurality of the votes of the members of the corporation present in person or represented by proxy at the meeting and entitled to vote thereon")
    "Those declared elected are those who won a seat: by the vote of the charter or the bylaws or, if they set none, by the most votes."
    (fun e => ∀ c ∈ e.candidates, c.declared = true ↔ e.asElection.Wins c),
  .split "215e.ballot" (dgcl "215" "(e)" "If authorized by the governing body, any requirement of a written ballot shall be satisfied by a ballot submitted by electronic transmission")
    "Where a written ballot is required, it was used, or an electronic one that the governing body allows and that shows who sent it."
    (fun e => e.ballot = .notRequired ∨ e.ballot = .usedPaper ∨ e.ballot = .usedElectronic true (some true))
    (fun e => e.ballot = .notUsed ∨ e.ballot = .usedElectronic false (some true) ∨ e.ballot = .usedElectronic false (some false) ∨
      e.ballot = .usedElectronic false none ∨ e.ballot = .usedElectronic true (some false))
    (by rintro e (h | h | h | h | h) (h' | h' | h') <;> simp [h] at h')
]

/-! ## The election did not take place -/

/-- The bylaws name a day for electing the governing body. -/
structure MissedMemberElection where
  /-- The day in the bylaws. `null`: they name none, or nobody knows. -/
  designated : Option Day
  /-- Day of the election. -/
  held : Event
  /-- It was held, or will be, as soon after that day as is convenient. -/
  asSoonAsConvenient : Option Bool := none
  today : Day
deriving DecidableEq, Repr

namespace MissedMemberElection
def OnTime (m : MissedMemberElection) : Prop := ∃ d ∈ m.designated, m.today < d ∨ ∃ h ∈ m.held.day?, h ≤ d
instance (m : MissedMemberElection) : Decidable m.OnTime := by unfold OnTime; infer_instance
/-- The day in the bylaws is over, and there was no election by today. -/
def Missed (m : MissedMemberElection) : Prop := (∃ d ∈ m.designated, d < m.today) ∧ ∀ h ∈ m.held.day?, m.today < h
instance (m : MissedMemberElection) : Decidable m.Missed := by unfold Missed; infer_instance
end MissedMemberElection

def missedMemberElectionDuties : List (Rule MissedMemberElection) := [
  (Rule.split "215d.late" (dgcl "215" "(d)"
      "If the election of the governing body of any nonstock corporation shall not be held on the day designated by the bylaws, the governing body shall cause the election to be held as soon thereafter as convenient.")
    "The governing body was elected on the day that the bylaws name, or as soon after it as was convenient."
    (fun m => m.OnTime ∨ m.asSoonAsConvenient = some true) (fun m => m.designated.isSome = true ∧ ¬ m.OnTime ∧ m.asSoonAsConvenient = some false)
    (by rintro m ⟨_, h1, h2⟩ (h | h) <;> simp_all)).dated (·.held)
]

/-- A member asks the court to order the election of the governing body. There is no waiting time, as there is for stockholders (§211(c)). -/
structure MemberElectionSuit where
  election : MissedMemberElection
  byMember : Bool
deriving DecidableEq, Repr

def memberElectionSuitRules : List (Rule MemberElectionSuit) := [
  .dec "215d.member" (dgcl "215" "(d)" "the Court of Chancery may summarily order such an election to be held upon the application of any member of the corporation")
    "A member asks." (·.byMember = true),
  (Rule.split "215d.missed" (dgcl "215" "(d)" "The failure to hold such an election at the designated time shall not work any forfeiture or dissolution of the corporation")
    "The day in the bylaws has passed without an election." (·.election.Missed) (fun s => s.election.designated.isSome = true ∧ ¬ s.election.Missed ∧
      s.election.designated ≠ some s.election.today)
    (fun _ h h' => h.2.1 h')).dated (·.election.held)
]

/-- The court ordered that election. -/
structure OrderedMemberElection where
  /-- The court ordered it under §215(d). Otherwise see `member-election`. -/
  orderedByCourt : Bool
  /-- Members present, in person or by proxy, who may vote. -/
  present : Nat
deriving DecidableEq, Repr

def orderedMemberElectionRules : List (Rule OrderedMemberElection) := [
  .split "215d.quorum" (dgcl "215" "(d)" "shall constitute a quorum for such meeting, notwithstanding any provision of the certificate of incorporation or the bylaws of the corporation to the contrary")
    "The court ordered the election, so the members who come are a quorum, whatever the charter or the bylaws say."
    (fun m => m.orderedByCourt = true ∧ 0 < m.present) (fun m => m.orderedByCourt = true ∧ m.present = 0) (fun _ ⟨_, h⟩ h' => by simp [h] at h')
]

end GovLean.US.DE
