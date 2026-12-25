import GovLean.Theorems

/-!
# Replays of Delaware disputes

Each case is run against the statute **in the version of `sources/manifest.json`**, not the text in force
at the time. Facts carry a grade:

* **[read]** read in the opinion or filing itself;
* **[inferred]** deduced, as explained.

Where a missing fact could change the answer, the theorem quantifies over it. Formal fields that the
dispute did not concern (for instance that the notice stated a purpose) are entered as satisfied.
-/

namespace GovLean.Tests
open GovLean.US.DE

/-! ## In re Teleflex Inc., C.A. No. 2023-0810-SG (Del. Ch. Sept. 18, 2023)

Record date March 3, 2023; meeting May 5, 2023 [read]. The court later validated the
actions under §205. -/

/-- 63 days, three more than allowed. -/
example : (Day.ymd 2023 3 3).until (Day.ymd 2023 5 5) = 63 := by decide

/-- Whenever the board fixed that record date and whenever notice went out, the meeting breaks
§213(a). -/
theorem teleflex (resolved notice : Day) :
    ¬ Lawful meetingRules { recordFixed := some (resolved, .ymd 2023 3 3), noticeGiven := notice,
                            held := .ymd 2023 5 5, special := false, purposeStated := true } := by
  intro h
  have := h meetingRules[1] (by simp [meetingRules])
  simp [meetingRules, Rule.dec] at this
  exact absurd this (by decide)

/-! ## McKesson Corp. v. Derdiger, 793 A.2d 385 (Del. Ch. 2002)

A record date 61 days before the meeting is invalid [read, as cited in TS Falcon]. -/

example : ¬ (Day.mk 0).Within ⟨61⟩ 10 60 := by decide
example : (Day.mk 0).Within ⟨60⟩ 10 60 := by decide

/-! ## TS Falcon I, LLC v. Golden Mountain Financial Holdings Corp. (Del. Ch. Aug. 27, 2024)

On October 29, 2023 the board fixed a record date of October 25; materials went out on November 6
for a December 1 meeting [read]. Every window is respected except one: the record date precedes the
resolution. The court refused to validate the meeting. -/

example : check meetingRules
    { recordFixed := some (.ymd 2023 10 29, .ymd 2023 10 25), noticeGiven := .ymd 2023 11 6,
      held := .ymd 2023 12 1, special := false, purposeStated := true } = .defective ["213a.not-backdated"] := by decide

/-! ## AGR Halifax Fund, Inc. v. Fiscina, 743 A.2d 1188 (Del. Ch. 1999)

Three people signed a board consent proposing a charter amendment on May 20, 1999. Only one of
them was then a director, out of five lawful directors [read]. The amendment was "invalid from its
inception". -/

example : check boardRules { total := 5, inOffice := 5, form := .writtenConsent 1,
                             consentRestricted := false } = .defective ["141f.consent"] := by decide

/-- Hypothetical, not part of the ruling's facts: had a proper board adopted the resolution after the
stockholders signed on May 19-20, the ordering rule would have failed. -/
theorem agr_halifax_order (a : Amendment) (hs : a.route.day = .ymd 1999 5 20)
    (hb : Day.ymd 1999 5 20 < a.resolved) : ¬ Lawful amendmentRules a :=
  stockholders_first_fails (by rw [hs]; exact hb)

/-! ## Applied Energetics, Inc. v. Farley, 239 A.3d 409 (Del. Ch. Aug. 3, 2020)

The board had three seats and the bylaws' quorum was a majority of them. On February 15, 2016 the only director left signed
a "Written Consent of Board of Directors" [read]. He "could not bypass the quorum requirement by taking action by written
consent". -/

example : check boardRules { total := 3, inOffice := 1, form := .writtenConsent 1,
                             consentRestricted := false } = .defective ["case.consent-quorum"] := by decide

/-! ## Garfield v. Boxed, Inc., 2022 WL 17959766 (Del. Ch. Dec. 27, 2022)

As first proposed, the charter amendment raised Class A from 380 to 600 million shares with one
combined vote and no separate Class A vote [read]. A demand led the company to add the vote, and the
corrected version passed. That Class A is a class, and not a series, was the disputed point; the court
held that it is. -/

/-- The structure first proposed is unlawful whatever the overall vote and however many Class A
shares are outstanding. -/
theorem boxed_as_proposed (a : Amendment) (n : Nat) (hn : 0 < n)
    (h : { name := "Class A", poll := ⟨n, 0, 0, 0⟩, changesAuthorized := true, changesPar := false,
           adverse := none } ∈ a.classes) : ¬ Lawful amendmentRules a :=
  missing_class_vote_fails h rfl rfl hn (by simp)

/-! ## In re Lordstown Motors Corp., C.A. No. 2023-0083-LWW (Del. Ch. Feb. 21, 2023)

October 22, 2020 meeting: 18,292,011 for, 16,868 against, 32,524 abstaining, of 35,000,000 [read].
The filing gives one total for both classes. If all 7,000,000 Class B shares voted for, 11,292,011 of 28,000,000 Class A did
[inferred]. If only the 6,187,500 of the sponsor and the directors did, as they had announced, Class A reaches 43% at most and still fails. The court validated the shares under §205 without deciding whether they were defective. -/

def lordstownAll : Poll := ⟨35000000, 18292011, 16868, 32524⟩
def lordstownA : Poll := ⟨28000000, 11292011, 16868, 32524⟩

/-- The combined vote passes. -/
example : (Threshold.majority : Threshold .outstanding).Met lordstownAll.yes lordstownAll.out := by
  decide

/-- Class A on its own does not (40.3%), so §242(b) alone does not support the amendment. -/
theorem lordstown (a : Amendment)
    (h : { name := "Class A", poll := lordstownA, changesAuthorized := true, changesPar := false,
           adverse := none } ∈ a.classes) : ¬ Lawful amendmentRules a :=
  missing_class_vote_fails h rfl rfl (by decide) (by decide)

/-- Under §242(d)(2) as it now reads, only votes cast are compared, and Class A passes that test. It would
still miss the default class quorum: 40.5% of Class A took part. A one-third quorum in the charter or
bylaws would be met. -/
example : lordstownA.no < lordstownA.yes ∧
    ¬ (Threshold.majority : Threshold .outstanding).Met lordstownA.presentN lordstownA.out ∧
    (Threshold.atLeast 1 3 : Threshold .outstanding).Met lordstownA.presentN lordstownA.out := by decide

/-! ## Sjunde AP-Fonden v. Activision Blizzard, Inc., 2024 WL 863290 (Del. Ch. Feb. 29, 2024)

The board approved a draft on January 17, 2022 that lacked, among other things, the price [read,
from the complaint]. The motion to dismiss was denied; there was no finding of breach. Votes and
number of shares [read]; the proxy filing date stands in for the notice date [inferred]. The board
head-count is not in the record, so only the merger-specific rules are run. -/

def activision (final : Option Bool) (noticeOk : Bool) : Merger where
  board := { total := 1, inOffice := 1, form := .writtenConsent 1, consentRestricted := false }  -- not used by `mergerCore`
  resolved := .ymd 2022 1 17
  declaresAdvisable := true
  noticeHasAgreementOrSummary := noticeOk
  charterVote := none
  charterClassVotes := []
  agreementFinal := final
  route := .meeting { recordFixed := none, noticeGiven := .ymd 2022 3 21, held := .ymd 2022 4 28,
                      special := true, purposeStated := true }
  electorate := ⟨780922900, 539332512, 8847849, 786522⟩
  filed := .ymd 2023 10 13

/-- The vote is fine. Whether the draft was "substantially final" is a judgment, and the checker says
so instead of answering. This takes the notice as adequate, which was also disputed. -/
example : check mergerCore (activision none true) = .deferToCounsel ["147.final-form"] := by decide

/-- If it was not, and the board did not ratify the final agreement before the filing took effect. -/
example : check mergerCore { activision (some false) true with ratifiedBeforeEffective := some false } =
    .defective ["147.final-form"] := by decide

/-- On the plaintiff's account of the notice, that is a second defect. -/
example : check mergerCore (activision none false) = .defective ["251c.notice-content"] := by decide

/-! ## In re Fox Corp./Snap Inc. Section 242 Litigation (Del. Jan. 17, 2024)

A control that must **pass**. Non-voting Class A was not asked about officer exculpation. The court held
that losing the ability to sue officers is not a change to the special rights of the class [read]. -/

example (n : Nat) (a : Amendment)
    (h : a.classes = [{ name := "Class A", poll := ⟨n, 0, 0, 0⟩, changesAuthorized := false,
                        changesPar := false, adverse := some false }]) :
    (amendmentCore[7]).holds a := by
  simp [amendmentCore, Rule.split, h, ClassEffect.VoteNotRequired]

/-- Before that ruling the honest answer was "ask counsel". -/
example (a : Amendment)
    (h : a.classes = [{ name := "Class A", poll := ⟨100, 0, 0, 0⟩, changesAuthorized := false,
                        changesPar := false, adverse := none }]) :
    (amendmentCore[7]).eval a = .gap := by
  simp [amendmentCore, Rule.split, h, ClassEffect.VoteNotRequired, ClassEffect.VoteRequired,
    ClassEffect.Approved, Threshold.majority_met, Poll.out]

/-! ## Blades v. Wisehart, 2010 WL 4638603 (Del. Ch. Nov. 17, 2010)

A 5-for-1 split was assumed but no resolution was ever adopted [read]. -/

theorem blades (a : Amendment) (h : a.setsForthAmendment = false) : ¬ Lawful amendmentRules a := by
  intro hl
  have := (lawful_append.mp hl).2 amendmentCore[0] (by simp [amendmentCore])
  simp [amendmentCore, Rule.dec, h] at this

end GovLean.Tests
