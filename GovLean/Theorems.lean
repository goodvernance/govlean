import GovLean.US.DE.DGCL.Issuance
import GovLean.US.DE.DGCL.Options
import GovLean.US.DE.DGCL.Removal
import GovLean.US.DE.DGCL.S251
import GovLean.US.DE.DGCL.S204
import GovLean.US.DE.DGCL.Elections

/-!
# Consequences of the statute

Facts that follow from the encoded sections, proved for every corporation and every vote
count rather than tested on examples.
-/

namespace GovLean.US.DE

/-! ## How few people can act -/

/-- Under the default rules a stockholder resolution has more than a quarter of all outstanding
votes behind it: a majority of a majority. This assumes everyone present may vote on the matter. -/
theorem ordinary_vote_needs_a_quarter {v : OrdinaryVote} (hq : v.quorum = none)
    (hr : v.required = none) (hall : v.presentNotEntitled = 0) (h : Lawful ordinaryVoteRules v) :
    v.poll.outstanding < 4 * v.poll.yes := by
  simp [Lawful, ordinaryVoteRules, Rule.dec, OrdinaryVote.quorumRule, OrdinaryVote.voteRule,
    VoteStandard.Met, hq, hr, hall, Threshold.majority_met, Poll.out, Poll.present] at h
  omega

/-- The bound is tight: 26 votes of 100 are enough. -/
example : check ordinaryVoteRules { poll := ⟨100, 26, 25, 0⟩ } = .valid := by decide

/-- With the lowest quorum the statute allows (one third), 18 votes of 100 are enough. -/
example : check ordinaryVoteRules
    { poll := ⟨100, 18, 16, 0⟩, quorum := some (.atLeast 1 3) } = .valid := by decide

/-- Whatever the charter or bylaws say about quorum, if the default vote applies then more than
one sixth of all outstanding votes must be in favor. -/
theorem ordinary_vote_needs_a_sixth {v : OrdinaryVote} (hr : v.required = none)
    (hall : v.presentNotEntitled = 0) (h : Lawful ordinaryVoteRules v) :
    v.poll.outstanding < 6 * v.poll.yes := by
  simp [Lawful, ordinaryVoteRules, Rule.dec, Rule.when, OrdinaryVote.quorumRule, OrdinaryVote.voteRule,
    VoteStandard.Met, hr, hall, Threshold.majority_met, Poll.out, Poll.present] at h
  obtain ⟨_, hfloor, hquo, hv⟩ := h
  by_cases hm : v.poll.outstanding < v.poll.presentN * 2
  · omega
  replace hfloor := hfloor (by omega)
  cases hq : v.quorum with
  | none => simp [hq, Threshold.majority, Threshold.Met] at hquo; omega
  | some t =>
    simp [hq] at hfloor hquo
    obtain ⟨hpos, hfloor⟩ := hfloor
    have hle : t.num * v.poll.outstanding ≤ v.poll.presentN * t.den := by
      unfold Threshold.Met at hquo; split at hquo <;> simp_all <;> omega
    have h1 : t.den * v.poll.outstanding ≤ 3 * t.num * v.poll.outstanding :=
      Nat.mul_le_mul_right _ hfloor
    have h2 : t.den * v.poll.outstanding ≤ t.den * (3 * v.poll.presentN) := by
      calc t.den * v.poll.outstanding ≤ 3 * (t.num * v.poll.outstanding) := by
            rw [← Nat.mul_assoc]; exact h1
        _ ≤ 3 * (v.poll.presentN * t.den) := Nat.mul_le_mul_left _ hle
        _ = t.den * (3 * v.poll.presentN) := by
            rw [Nat.mul_comm v.poll.presentN, Nat.mul_left_comm]
    have := Nat.le_of_mul_le_mul_left h2 hpos
    omega

/-- Under the default rules a board resolution passed at a meeting has more than a quarter of
the whole board behind it. -/
theorem board_vote_needs_a_quarter {a : BoardAct} {p y : Nat} (hf : a.form = .meeting p y)
    (hq : a.quorum = none) (h : Lawful boardRules a) : a.total < 4 * y := by
  simp [Lawful, boardRules, boardStatuteRules, boardRulings, Rule.dec, BoardAct.QuorumMet, BoardAct.ConsentQuorum, BoardAct.VoteMet, hf,
    BoardAct.quorumRule, hq, Threshold.majority_met, BoardAct.whole] at h
  omega

/-- Three of nine directors can bind the company. -/
example : check boardRules
    { total := 9, inOffice := 9, form := .meeting 5 3, consentRestricted := false } = .valid := by decide

/-! ## Deadlock -/

/-- An evenly split board cannot pass a motion, nor its negation. -/
theorem even_split_board_deadlocks {a : BoardAct} {k : Nat} (hf : a.form = .meeting (2 * k) k) :
    ¬ Lawful boardRules a := by
  intro h
  simp [Lawful, boardRules, boardStatuteRules, boardRulings, Rule.dec, BoardAct.VoteMet, hf, Threshold.majority_met] at h
  omega

/-- **A board too small for a quorum can approve nothing**, at a meeting or by written consent. -/
theorem no_board_action_below_quorum {a : BoardAct} (hq : a.quorum = none) (h : 2 * a.inOffice ≤ a.total) :
    ∃ b, check boardRules a = .defective b := by
  cases hc : check boardRules a with
  | defective b => exact ⟨b, rfl⟩
  | valid =>
    have hl := check_sound hc
    cases hf : a.form <;>
      simp [Lawful, boardRules, boardStatuteRules, boardRulings, Rule.dec, BoardAct.QuorumMet, BoardAct.ConsentQuorum, BoardAct.quorumRule, BoardAct.whole, BoardAct.Counts, hf, hq,
        Threshold.majority_met] at hl <;> omega
  | deferToCounsel g =>
    have hb : idsWith .gap boardRules a = [] := idsWith_eq_nil.mpr (by
      intro r hr
      simp only [boardRules, boardStatuteRules, boardRulings, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Rule.dec, Rule.when] <;> (repeat' split) <;> simp)
    unfold check at hc
    split at hc <;> simp_all

/-- **Nobody grants options to themself under a delegation**, whatever the numbers and whatever the board resolved. -/
theorem delegate_never_grants_to_self {g : OptionGrant} {d : GrantDelegation} (ha : g.authority = .delegated d)
    (hs : d.delegate = g.recipient) : ∃ b, check optionRules g = .defective b ∧ "157c.no-self-grant" ∈ b := by
  refine check_broken (r := optionCore[8]) (by simp [optionRules, optionCore]) ?_
  simp [optionCore, Rule.split, OptionGrant.NotSelf, OptionGrant.delegation, ha, hs]

/-- **Half the votes never remove a director**, at a meeting or by consent, with or without cause. -/
theorem half_never_removes {r : DirectorRemoval} (hc : r.classPoll = none) (h : 2 * r.poll.yes ≤ r.poll.outstanding) :
    ∃ b, check removalRules r = .defective b ∧ "141k.majority" ∈ b := by
  have hp : r.polls = [r.poll] := by unfold DirectorRemoval.polls; rw [hc]; split <;> simp_all
  have hm : ¬ DirectorRemoval.Majority r.poll := by
    simp [DirectorRemoval.Majority, Threshold.majority_met, Poll.out]; omega
  refine check_broken (r := removalCore[0]) (by simp [removalRules, removalCore]) ?_
  simp [removalCore, Rule.split, hp, hm]

/-- With two holders of half the votes each, neither can carry a charter amendment alone on the
ordinary path of §242(b). (Under §242(d)(2) one of them could, if the other stays away.) -/
theorem fifty_fifty_blocks_amendment {a : Amendment} {k : Nat}
    (ho : a.electorate.outstanding = 2 * k) (hy : a.electorate.yes ≤ k) :
    ¬ Lawful amendmentRules a := by
  intro h
  have h := (lawful_append.mp h).2
  simp [Lawful, amendmentCore, Rule.dec, Threshold.majority_met, Poll.out] at h
  omega

/-! ## Abstentions -/

/-- Measuring a vote against the votes cast is never harder than against the votes present: only
abstentions are left out. So a bylaw that asks for the same fraction of the votes cast lowers the bar. -/
theorem cast_is_never_harder {t : Threshold .present} {p : Poll} (h : (VoteStandard.ofPresent t).Met p) :
    (VoteStandard.ofCast ⟨t.num, t.den, t.strict⟩).Met p :=
  ⟨h.1, Threshold.Met.anti (t := (⟨t.num, t.den, t.strict⟩ : Threshold .cast))
    (c := ⟨p.presentN⟩) h.2 (by simp [Poll.cast, Poll.presentN])⟩

/-- With such a bylaw a quarter of the votes is no longer needed: one vote for and none against carries
the motion while 50 abstain. Compare `ordinary_vote_needs_a_quarter`. -/
example : check ordinaryVoteRules { poll := ⟨100, 1, 0, 50⟩, required := some (.ofCast .majority) } =
    .valid := by decide

/-- If the vote fraction was reached with some holders abstaining, it is also reached if they leave
the room instead. This is about the vote only: their leaving can cost the meeting its quorum. -/
theorem abstaining_is_never_better_than_leaving {o y n ab : Nat}
    (h : (Threshold.majority : Threshold .present).Met y (Poll.present ⟨o, y, n, ab⟩)) :
    (Threshold.majority : Threshold .present).Met y (Poll.present ⟨o, y, n, 0⟩) :=
  h.anti (by simp [Poll.present, Poll.presentN])

/-- And here it does: the motion passes with 15 abstaining, and loses its quorum if they leave. -/
example : check ordinaryVoteRules { poll := ⟨100, 30, 10, 15⟩ } = .valid ∧
    check ordinaryVoteRules { poll := ⟨100, 30, 10, 0⟩ } = .defective ["216.quorum"] := by decide

/-- More votes for than against, and the motion still fails, because abstentions count. -/
example : check ordinaryVoteRules { poll := ⟨100, 30, 10, 25⟩ } = .defective ["216.vote"] := by
  decide

/-! ## Meetings and consents -/

/-- A majority of the outstanding votes in favor also satisfies the default quorum and the
default vote at any meeting, whoever else attends. A higher quorum in the bylaws can break this. -/
theorem outstanding_majority_carries_any_meeting {p : Poll} (hwf : p.WF)
    (h : (Threshold.majority : Threshold .outstanding).Met p.yes p.out) :
    Lawful ordinaryVoteRules { poll := p } := by
  simp [Threshold.majority_met, Poll.out, Poll.WF, Poll.presentN] at h hwf
  simp [Lawful, ordinaryVoteRules, Rule.dec, Rule.when, OrdinaryVote.quorumRule, OrdinaryVote.voteRule,
    VoteStandard.Met, Threshold.majority_met, Poll.out, Poll.present, Poll.presentN]
  omega

/-- The windows of §213(a), §222(b) and §251(c) can always be met together: for every meeting
day there is a record date and a notice day that satisfy all three. -/
theorem merger_calendar_feasible (held : Day) :
    ∃ m : Meeting, m.held = held ∧ m.recordFixed.isSome ∧ Lawful meetingRules m ∧
      20 ≤ m.noticeGiven.until m.held := by
  refine ⟨{ recordFixed := some (⟨held.n - 40⟩, ⟨held.n - 30⟩), noticeGiven := ⟨held.n - 25⟩,
            held := held, special := true, purposeStated := true }, rfl, rfl, ?_, ?_⟩
  · simp [Lawful, meetingRules, Rule.dec, Day.Within, Day.until, Day.le_def]
    omega
  · simp [Day.until]; omega

/-- A board that fixes a record date must act at least 10 days before the meeting. -/
theorem record_date_needs_ten_days {m : Meeting} {r d : Day} (hf : m.recordFixed = some (r, d))
    (h : Lawful meetingRules m) : 10 ≤ r.until m.held := by
  simp [Lawful, meetingRules, Rule.dec, hf, Day.Within, Day.until, Day.le_def] at h
  simp [Day.until]; omega

/-! ## Treasury shares (§160(c)) -/

/-- Shares a corporation holds in itself, or through an entity it controls, change nothing. -/
theorem self_owned_shares_are_inert (bs : List Block) (n : Nat) (o : Owner)
    (ho : o = .corporationItself ∨ o = .controlledEntity) :
    eligibleVotes (⟨o, n⟩ :: bs) = eligibleVotes bs := by
  rcases ho with rfl | rfl <;> simp [eligibleVotes, Block.eligible]

/-- They can still decide who controls: buying back outsiders' shares turns 45 votes of 100
into a majority of what remains. -/
example :
    let before := eligibleVotes [⟨.outsider, 45⟩, ⟨.outsider, 55⟩]
    let after := eligibleVotes [⟨.outsider, 45⟩, ⟨.outsider, 40⟩, ⟨.corporationItself, 15⟩]
    ¬ (Threshold.majority : Threshold .outstanding).Met 45 ⟨before⟩ ∧
      (Threshold.majority : Threshold .outstanding).Met 45 ⟨after⟩ := by decide

/-! ## §242(b)(4): a supermajority clause protects itself -/

/-- A lawful amendment of a protected clause has the greater vote. -/
theorem protected_amendment_has_greater_vote {a : Amendment} {t : Threshold .outstanding}
    (hp : .stock t ∈ a.protections) (h : Lawful amendmentRules a) :
    t.Met a.electorate.yes a.electorate.out :=
  (lawful_append.mp h).2 amendmentCore[8] (by simp [amendmentCore]) (.stock t) hp

/-- A charter, reduced to its supermajority clause. -/
structure Charter where
  clause : Option (Threshold .outstanding)

/-- One lawful amendment. If it changes the clause, §242(b)(4) applies to it. -/
structure Step (c c' : Charter) (a : Amendment) : Prop where
  lawful : Lawful amendmentRules a
  guarded : c'.clause ≠ c.clause → ∀ t ∈ c.clause, .stock t ∈ a.protections

/-- Any sequence of lawful amendments, in each of which a blocking group of `b` votes out of
`n` refuses. -/
inductive Reach (n b : Nat) : Charter → Charter → Prop where
  | refl (c : Charter) : Reach n b c c
  | step {c c' c'' : Charter} {a : Amendment} : Reach n b c c' → Step c' c'' a →
      a.electorate.outstanding = n → a.electorate.yes + b ≤ n → Reach n b c c''

/-- **Entrenchment.** If the refusing group is large enough that everyone else together cannot
reach the clause's threshold, no sequence of amendments under §242(b), of any length, removes or
weakens the clause, as long as the number of outstanding votes stays the same.

That condition matters: issuing shares dilutes the refusing group (see the example below). Changing
the charter through a merger (§251(b)(3), (e)) is also outside this theorem. -/
theorem supermajority_clause_is_entrenched {n b : Nat} {t : Threshold .outstanding}
    (hblock : ¬ t.Met (n - b) ⟨n⟩) {c c' : Charter} (hc : c.clause = some t)
    (h : Reach n b c c') : c'.clause = some t := by
  induction h with
  | refl => exact hc
  | step _ hs hn hy ih =>
    rename_i a _
    apply Classical.byContradiction
    intro hne
    have hg := hs.guarded (by rw [ih]; exact hne) t (by simp [ih])
    have hm := protected_amendment_has_greater_vote hg hs.lawful
    have hle : a.electorate.yes ≤ n - b := by omega
    have := hm.mono hle
    exact hblock (by simpa [Poll.out, hn] using this)

/-- Dilution gets around it: 40 votes block a two-thirds clause out of 100, but not out of 200. -/
example :
    ¬ (Threshold.atLeast 2 3 : Threshold .outstanding).Met (100 - 40) ⟨100⟩ ∧
      (Threshold.atLeast 2 3 : Threshold .outstanding).Met (200 - 40) ⟨200⟩ := by decide

/-- The rule is doing real work: 60 votes of 100 pass the ordinary majority test for a charter
amendment, but not the test for removing a two-thirds clause. -/
example :
    (Threshold.majority : Threshold .outstanding).Met 60 ⟨100⟩ ∧
      ¬ (Threshold.atLeast 2 3 : Threshold .outstanding).Met 60 ⟨100⟩ := by decide

/-- If the stockholders acted before the board, the amendment is unlawful, whatever the vote. -/
theorem stockholders_first_fails {a : Amendment} (h : a.route.day < a.resolved) :
    ¬ Lawful amendmentRules a := by
  intro hl
  have hl := (lawful_append.mp hl).2
  simp [Lawful, amendmentCore, Rule.dec, Day.le_def] at hl
  simp [Day.lt_def] at h
  omega

/-- If a class whose authorized shares change was never asked to vote separately, and the
charter has no opt-out, the amendment is unlawful under §242(b), whatever the overall vote. The class
must have shares outstanding. -/
theorem missing_class_vote_fails {a : Amendment} {c : ClassEffect} (hc : c ∈ a.classes)
    (hch : c.changesAuthorized = true) (hopt : c.authorizedOptOut = false)
    (hsome : 0 < c.poll.outstanding) (hno : c.poll.yes * 2 ≤ c.poll.outstanding) : ¬ Lawful amendmentRules a := by
  intro hl
  have hl := (lawful_append.mp hl).2
  have h2 := hl (amendmentCore[7]) (by simp [amendmentCore])
  have := h2 c hc
  simp [ClassEffect.Approved, ClassEffect.VoteNotRequired, Threshold.majority_met, Poll.out,
    hch, hopt] at this
  omega

/-! ## Listed companies: §242(d)(2) -/

/-- Since the listed-company exception counts votes cast, an amendment can pass there with a
minority of the outstanding stock and fail under the ordinary rule. -/
example :
    let p : Poll := ⟨1000, 300, 250, 0⟩
    p.no < p.yes ∧ ¬ (Threshold.majority : Threshold .outstanding).Met p.yes p.out := by decide

/-! ## Delegated issuance -/

/-- A lawful delegated issuance stays within the cap, counting what the record says was already used.
The model takes `usedBefore` on trust. -/
theorem delegate_respects_cap {i : Issuance} {d : Delegation} (hd : i.delegation = some d)
    (h : Lawful issuanceRules i) : ∃ m, d.maxShares = some m ∧ d.usedBefore + i.shares ≤ m := by
  have h := (lawful_append.mp h).2
  simp [Lawful, Rule.dec, Issuance.LimitsFixed, Issuance.WithinLimits, hd] at h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h.2.2.2.1.1
  exact ⟨m, hm, h.2.2.2.2.1.1 m hm⟩

end GovLean.US.DE
