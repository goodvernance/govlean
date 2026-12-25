#!/usr/bin/env python3
"""Mutation test: do the tests notice a wrong rule?

Each mutant below is one small error in one rule: a limit off by one, a condition dropped, an
exception ignored. The script applies it to a temporary copy of the project and builds. A build
that fails has "killed" the mutant: a test or a proof noticed. A build that still passes means the
wrong rule would have gone unnoticed, and the script fails.

It also fails if a mutant's text is no longer found exactly once in its file (the rule changed, so
update the mutant), or if a rule listed in SPEC.md has no mutant at all.

The project itself is never modified. Warnings do not count as a kill, only errors.

    python3 scripts/mutate.py            # all mutants, 4 builds at a time (about an hour with -j 7)
    python3 scripts/mutate.py -j 8       # more builds at a time
    python3 scripts/mutate.py -k 242b    # only mutants whose rule or description contains "242b"
    python3 scripts/mutate.py --changed  # only what changed since the last commit; --changed main: since that branch or commit
    python3 scripts/mutate.py --list     # print the mutants and exit; also with -k or --changed, to see what would run

--changed runs the mutants of each rule that the change affects (see changed_rules.py), and the mutants that are new or edited.

This measures the tests, not the law: a rule that misreads the statute, with tests that pin the
misreading, passes.
"""
import argparse, ast, concurrent.futures as cf, pathlib, queue, re, runpy, shutil, subprocess, sys, tempfile

from changed_rules import changed_rules

ROOT = pathlib.Path(__file__).resolve().parent.parent
D = "GovLean/US/DE/DGCL/"
EVERYTHING = ["GovLean", "Tests"]
NOTICE_MOST = ["Tests.Unit.Boundaries", "Tests.Unit.Delaware"]
S141, ISS, OPT, REM, MEET, ELEC, S242, S251, S204, BYL, DOC = (D + f for f in
    ("S141.lean", "Issuance.lean", "Options.lean", "Removal.lean", "Meetings.lean", "Elections.lean", "S242.lean", "S251.lean", "S204.lean", "Bylaws.lean", "Documents.lean"))
DAY, VOTE, RULE = "GovLean/Core/Day.lean", "GovLean/Core/Vote.lean", "GovLean/Core/Rule.lean"

# (rule id, what the mutant does, file, text to find exactly once, replacement).
# A mutant that needs two replacements gives a list of (text, replacement) pairs and None.
MUTANTS = [
 # ---- §141: the board
 ("141b.size", "more directors in office than seats is accepted", S141,
  "0 < a.total ∧ a.inOffice ≤ a.total ∧", "0 < a.total ∧"),
 ("141b.size", "more yes votes than directors present is accepted", S141,
  "present ≤ a.inOffice ∧ yes ≤ present", "present ≤ a.inOffice ∧ yes ≤ a.inOffice"),
 ("141b.size", "more directors present than in office is accepted", S141,
  "present ≤ a.inOffice ∧ yes ≤ present", "yes ≤ present"),
 ("141b.quorum-floor", "floor of 1/3 lowered to 1/4", S141,
  "| some t => 0 < t.den ∧ t.den ≤ 3 * t.num", "| some t => 0 < t.den ∧ t.den ≤ 4 * t.num"),
 ("141b.quorum", "half the board is a quorum", S141,
  "Threshold .wholeBoard := a.quorum.getD .majority", "Threshold .wholeBoard := a.quorum.getD (.atLeast 1 2)"),
 ("141b.quorum", "quorum counted against directors in office, not all seats", S141,
  "| .meeting present _ => a.quorumRule.Met present a.whole", "| .meeting present _ => a.quorumRule.Met present ⟨a.inOffice⟩"),
 ("141b.vote", "a greater vote of the whole board ignored for consents", S141,
  "| .writtenConsent signed => AlsoMeets a.greaterVoteWhole signed a.whole", "| .writtenConsent _ => True"),
 ("141b.vote", "a tie carries", S141,
  "(Threshold.majority : Threshold .dirPresent).Met yes ⟨present⟩ ∧", "(Threshold.atLeast 1 2 : Threshold .dirPresent).Met yes ⟨present⟩ ∧"),
 ("141b.vote", "greater vote of those present ignored", S141,
  "AlsoMeets a.greaterVote yes ⟨present⟩ ∧ AlsoMeets a.greaterVoteWhole yes a.whole", "AlsoMeets a.greaterVoteWhole yes a.whole"),
 ("141b.vote", "greater vote of the whole board ignored", S141,
  "AlsoMeets a.greaterVote yes ⟨present⟩ ∧ AlsoMeets a.greaterVoteWhole yes a.whole", "AlsoMeets a.greaterVote yes ⟨present⟩"),
 ("141f.consent", "consent need not be unanimous", S141,
  "a.consentRestricted = false ∧ 0 < signed ∧ signed = a.inOffice", "a.consentRestricted = false ∧ 0 < signed"),
 ("141f.consent", "a restriction in the charter or bylaws is ignored", S141,
  "a.consentRestricted = false ∧ 0 < signed ∧ signed = a.inOffice", "0 < signed ∧ signed = a.inOffice"),
 ("141f.consent", "an empty board can consent", S141,
  "a.consentRestricted = false ∧ 0 < signed ∧ signed = a.inOffice", "a.consentRestricted = false ∧ signed = a.inOffice"),
 ("141f.consent", "vacant seats must sign too", S141,
  "0 < signed ∧ signed = a.inOffice", "0 < signed ∧ signed = a.total"),
 ("141c2.regime", "older corporations treated as governed by (c)(2)", S141,
  "not modeled.\"\n    (·.under_c2 = true)", "not modeled.\"\n    (fun _ => True)"),
 ("141c2.scope", "authority of the committee not checked", S141,
  '"The committee acted within the authority it was given." (·.authorized = true)',
  '"The committee acted within the authority it was given." (fun _ => True)'),
 ("141c2.reserved", "a committee may change the bylaws", S141,
  "a.matter ≠ .stockholderMatter ∧ a.matter ≠ .bylaws", "a.matter ≠ .stockholderMatter"),
 ("141c2.reserved", "a committee may act on a stockholder-approval matter", S141,
  "a.matter ≠ .stockholderMatter ∧ a.matter ≠ .bylaws", "a.matter ≠ .bylaws"),

 # ---- §§152, 153, 161: issuing stock
 ("152a.board-first", "issuance may precede the resolution", ISS,
  '"The board resolution came before the issuance." (fun i => i.resolved ≤ i.issuedOn)',
  '"The board resolution came before the issuance." (fun _ => True)'),
 ("152a.board-first", "issuance on the day of the resolution rejected", ISS,
  "(fun i => i.resolved ≤ i.issuedOn)", "(fun i => i.resolved < i.issuedOn)"),
 ("152a.terms", "earlier issuances under the resolution not counted", ISS,
  "t.usedBefore + i.shares ≤ t.shares ∧", "i.shares ≤ t.shares ∧"),
 ("152a.terms", "one share more than the board resolved", ISS,
  "t.usedBefore + i.shares ≤ t.shares ∧", "t.usedBefore + i.shares ≤ t.shares + 1 ∧"),
 ("152a.terms", "issuance before the board's period opens", ISS,
  "t.period.1 ≤ i.issuedOn ∧ i.issuedOn ≤ t.period.2 ∧", "i.issuedOn ≤ t.period.2 ∧"),
 ("152a.terms", "issuance after the board's period closes", ISS,
  "t.period.1 ≤ i.issuedOn ∧ i.issuedOn ≤ t.period.2 ∧", "t.period.1 ≤ i.issuedOn ∧"),
 ("152a.terms", "price may differ from the board's", ISS,
  "i.issuedOn ≤ t.period.2 ∧\n      i.price = t.price", "i.issuedOn ≤ t.period.2"),
 ("153d.board-price", "the stockholders' right to set the price is ignored", "GovLean/US/DE/DGCL/Issuance.lean", "(·.priceLeftToBoard)", "(fun _ => some true)"),
 ("152b.limits-fixed", "no share cap needed", ISS,
  "d.maxShares.isSome ∧ d.period.isSome ∧ d.minPrice.isSome ∧", "d.period.isSome ∧ d.minPrice.isSome ∧"),
 ("152b.limits-fixed", "no period needed", ISS,
  "d.maxShares.isSome ∧ d.period.isSome ∧ d.minPrice.isSome ∧", "d.maxShares.isSome ∧ d.minPrice.isSome ∧"),
 ("152b.limits-fixed", "no minimum price needed", ISS,
  "d.maxShares.isSome ∧ d.period.isSome ∧ d.minPrice.isSome ∧", "d.maxShares.isSome ∧ d.period.isSome ∧"),
 ("152b.limits-fixed", "the delegate may set its own limits", ISS,
  "d.minPrice.isSome ∧\n      d.limitsSetByDelegate = false", "d.minPrice.isSome"),
 ("152b.within-limits", "earlier issuances by the delegate not counted", ISS,
  "(∀ m ∈ d.maxShares, d.usedBefore + i.shares ≤ m) ∧", "(∀ m ∈ d.maxShares, i.shares ≤ m) ∧"),
 ("152b.within-limits", "one share over the cap", ISS,
  "(∀ m ∈ d.maxShares, d.usedBefore + i.shares ≤ m) ∧", "(∀ m ∈ d.maxShares, d.usedBefore + i.shares ≤ m + 1) ∧"),
 ("152b.within-limits", "issuance after the delegate's period closes", ISS,
  "(∀ p ∈ d.period, p.1 ≤ i.issuedOn ∧ i.issuedOn ≤ p.2)", "(∀ p ∈ d.period, p.1 ≤ i.issuedOn)"),
 ("152b.within-limits", "issuance before the delegate's period opens", ISS,
  "(∀ p ∈ d.period, p.1 ≤ i.issuedOn ∧ i.issuedOn ≤ p.2)", "(∀ p ∈ d.period, i.issuedOn ≤ p.2)"),
 ("152b.within-limits", "one unit below the minimum price", ISS,
  "(∀ m ∈ d.minPrice, m ≤ i.price)", "(∀ m ∈ d.minPrice, m ≤ i.price + 1)"),
 ("152b.no-self-issue", "the delegate may issue to itself", ISS,
  "∀ d ∈ i.delegation, d.delegate ≠ i.recipient", "∀ d ∈ i.delegation, d.delegate ≠ i.recipient ∨ True"),
 ("153a.par", "one unit below par", ISS,
  "(fun i => ∀ p ∈ i.par, p ≤ i.price)", "(fun i => ∀ p ∈ i.par, p ≤ i.price + 1)"),
 ("152e.minimum", "delegate's minimum one unit below par", ISS,
  "∀ d ∈ i.delegation, ∀ m ∈ d.minPrice, ∀ p ∈ i.par, p ≤ m", "∀ d ∈ i.delegation, ∀ m ∈ d.minPrice, ∀ p ∈ i.par, p ≤ m + 1"),
 ("161.authorized", "using up shares committed to others is never a breach", ISS,
  "(fun i => i.authorized < i.alreadyIssued + i.shares ∨\n      (0 < i.shares ∧ i.authorized ≤ i.alreadyIssued + i.committed))",
  "(fun i => i.authorized < i.alreadyIssued + i.shares)"),
 ("161.authorized", "one share over the authorized number is only a question", ISS,
  "(fun i => i.authorized < i.alreadyIssued + i.shares ∨", "(fun i => i.authorized + 1 < i.alreadyIssued + i.shares ∨"),
 ("161.authorized", "committed shares ignored", ISS,
  "(fun i => i.alreadyIssued + i.committed + i.shares ≤ i.authorized)", "(fun i => i.alreadyIssued + i.shares ≤ i.authorized)"),

 # ---- §§213, 222: record date and notice
 ("213a.not-backdated", "record date may precede the resolution", MEET,
  "(fun m => ∀ p ∈ m.recordFixed, p.1 ≤ p.2)", "(fun m => ∀ p ∈ m.recordFixed, p.1 ≤ p.2 ∨ True)"),
 ("213a.not-backdated", "record date on the day of the resolution rejected", MEET,
  "(fun m => ∀ p ∈ m.recordFixed, p.1 ≤ p.2)", "(fun m => ∀ p ∈ m.recordFixed, p.1 < p.2)"),
 ("213a.window", "61 days allowed", MEET, "p.2.Within m.held 10 60", "p.2.Within m.held 10 61"),
 ("213a.window", "60 days rejected", MEET, "p.2.Within m.held 10 60", "p.2.Within m.held 10 59"),
 ("213a.window", "9 days allowed", MEET, "p.2.Within m.held 10 60", "p.2.Within m.held 9 60"),
 ("213a.window", "10 days rejected", MEET, "p.2.Within m.held 10 60", "p.2.Within m.held 11 60"),
 ("222b.notice", "61 days allowed", MEET, "m.noticeGiven.Within m.held 10 60", "m.noticeGiven.Within m.held 10 61"),
 ("222b.notice", "60 days rejected", MEET, "m.noticeGiven.Within m.held 10 60", "m.noticeGiven.Within m.held 10 59"),
 ("222b.notice", "9 days allowed", MEET, "m.noticeGiven.Within m.held 10 60", "m.noticeGiven.Within m.held 9 60"),
 ("222b.notice", "10 days rejected", MEET, "m.noticeGiven.Within m.held 10 60", "m.noticeGiven.Within m.held 11 60"),
 ("222b.notice", "waiver by everyone ignored", MEET,
  "m.waivedByAll = true ∨ m.noticeGiven.Within m.held 10 60", "m.noticeGiven.Within m.held 10 60"),
 ("222a.purpose", "purpose never required", MEET,
  "m.special = true → m.waivedByAll = true ∨ m.purposeStated = true", "m.special = true → True"),
 ("222a.purpose", "purpose required at annual meetings too", MEET,
  "m.special = true → m.waivedByAll = true ∨ m.purposeStated = true", "m.waivedByAll = true ∨ m.purposeStated = true"),
 ("222a.purpose", "waiver by everyone ignored", MEET,
  "m.special = true → m.waivedByAll = true ∨ m.purposeStated = true", "m.special = true → m.purposeStated = true"),

 # ---- §216: quorum and vote
 ("216.count", "holders present but not entitled are not counted", MEET,
  "(fun v => v.poll.presentN + v.presentNotEntitled ≤ v.poll.outstanding)", "(fun v => v.poll.presentN ≤ v.poll.outstanding)"),
 ("216.count", "one vote more than exists", MEET,
  "(fun v => v.poll.presentN + v.presentNotEntitled ≤ v.poll.outstanding)",
  "(fun v => v.poll.presentN + v.presentNotEntitled ≤ v.poll.outstanding + 1)"),
 ("216.quorum-floor", "floor of 1/3 lowered to 1/4", MEET,
  "(fun v => ∀ t ∈ v.quorum, 0 < t.den ∧ t.den ≤ 3 * t.num)", "(fun v => ∀ t ∈ v.quorum, 0 < t.den ∧ t.den ≤ 4 * t.num)"),
 ("216.quorum", "half the votes are a quorum", MEET,
  "Threshold .outstanding := v.quorum.getD .majority", "Threshold .outstanding := v.quorum.getD (.atLeast 1 2)"),
 ("216.quorum", "holders present but not entitled do not count for the quorum", MEET,
  "(fun v => v.quorumRule.Met (v.poll.presentN + v.presentNotEntitled) v.poll.out)", "(fun v => v.quorumRule.Met v.poll.presentN v.poll.out)"),
 ("216.vote", "a tie carries", MEET,
  "v.required.getD (.ofPresent .majority)", "v.required.getD (.ofPresent (.atLeast 1 2))"),
 ("216.vote", "more for than against is enough: abstentions ignored", MEET,
  "(fun v => v.voteRule.Met v.poll)", "(fun v => v.poll.no < v.poll.yes)"),
 ("216.vote", "the default is a majority of the votes cast", MEET,
  "v.required.getD (.ofPresent .majority)", "v.required.getD (.ofCast .majority)"),
 ("216.vote", "the vote set by the bylaws is ignored", MEET,
  "v.required.getD (.ofPresent .majority)", "(.ofPresent .majority)"),
 ("216.vote", "votes cast: abstentions are counted", VOTE,
  "| .ofCast t => t.Met p.yes p.cast", "| .ofCast t => t.Met p.yes ⟨p.presentN⟩"),
 ("216.vote", "votes outstanding: only those present are counted", VOTE,
  "| .ofOutstanding t => t.Met p.yes p.out", "| .ofOutstanding t => t.Met p.yes ⟨p.presentN⟩"),
 ("216.vote", "a motion can pass with no vote in favor", VOTE,
  "  0 < p.yes ∧ match s with", "  True ∧ match s with"),

 # ---- §§214, 216(3): electing directors
 ("214.charter", "cumulative voting without a charter provision", ELEC,
  "(fun e => e.cumulative = true → e.charterCumulative = true)", "(fun _ => True)"),
 ("216.ballots", "more votes on one candidate than are present", ELEC,
  "c.yes + c.no + c.abstain ≤ e.present)", "c.yes + c.no + c.abstain ≤ e.present + 1)"),
 ("216.ballots", "abstentions left out", ELEC,
  "c.yes + c.no + c.abstain ≤ e.present)", "c.yes + c.no ≤ e.present)"),
 ("216.ballots", "one vote too many over all candidates", ELEC,
  "(e.candidates.map (·.yes)).sum ≤ e.seats * e.present ∧", "(e.candidates.map (·.yes)).sum ≤ e.seats * e.present + 1 ∧"),
 ("216.ballots", "the limit per candidate also applies to cumulated votes", ELEC,
  "(e.cumulative = false → ∀ c", "(∀ c"),
 ("216.elected", "a nominee with no votes is elected", ELEC, "| none => 0 < c.yes", "| none => 0 ≤ c.yes"),
 ("216.elected", "the vote set by the bylaws is ignored", ELEC,
  "| some s => s.Met ⟨e.outstanding, c.yes, c.no, c.abstain⟩", "| some _ => 0 < c.yes"),
 ("216.elected", "a tie for the last seat elects", ELEC,
  "decide (e.Qualified d ∧ c.yes ≤ d.yes)\n", "decide (e.Qualified d ∧ c.yes < d.yes)\n"),
 ("216.elected", "one winner more than there are seats", ELEC,
  "e.Qualified c ∧ e.rank c ≤ e.seats", "e.Qualified c ∧ e.rank c ≤ e.seats + 1"),
 ("216.elected", "a candidate who fails the bylaw's vote still blocks others", ELEC,
  "decide (e.Qualified d ∧ c.yes ≤ d.yes)\n", "decide (c.yes ≤ d.yes)\n"),
 ("216.elected", "losers may be declared elected", ELEC,
  "(fun e => ¬ e.Unclear ∧ ∀ c ∈ e.candidates, c.declared = true → e.Wins c)\n    (fun e => ¬ e.Unclear ∧ ¬ ∀ c ∈ e.candidates, c.declared = true → e.Wins c)",
  "(fun e => ¬ e.Unclear)\n    (fun _ => False)"),
 ("216.not-elected", "winners may be declared not elected", ELEC,
  "(fun e => ¬ e.Unclear ∧ ∀ c ∈ e.candidates, e.Wins c → c.declared = true)\n    (fun e => ¬ e.Unclear ∧ ¬ ∀ c ∈ e.candidates, e.Wins c → c.declared = true)",
  "(fun e => ¬ e.Unclear)\n    (fun _ => False)"),
 ("216.not-elected", "a majority bylaw with cumulated votes is treated as settled", ELEC,
  "e.cumulative = true ∧ e.required.isSome = true", "False"),
 ("216.voters-bylaw", "the board may change the stockholders' bylaw", ELEC,
  "(·.boardChangedVotersBylaw = false)", "(fun _ => True)"),
 ("composition", "elections: quorum rules left out", ELEC,
  "  (ordinaryVoteRules.take 3).map (·.on Election.attendance) ++ electionCore", "  electionCore"),
 ("composition", "elections: holders who may not vote on the seats do not count for the quorum", ELEC,
  "  presentNotEntitled := e.presentNotEntitled\n", ""),
 ("composition", "elections: a quorum set by the bylaws is ignored", ELEC, "  quorum := e.quorum\n", ""),

 # ---- §§213(b), 228: written consent
 ("213b.window", "11 days allowed", MEET, "p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 10", "p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 11"),
 ("213b.window", "10 days rejected", MEET, "p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 10", "p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 9"),
 ("213b.window", "record date may precede the resolution", MEET, "p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 10", "p.1.until p.2 ≤ 10"),
 ("228a.permitted", "a prohibition in the charter is ignored", MEET,
  '"The charter does not prohibit action by written consent." (·.charterForbids = false)',
  '"The charter does not prohibit action by written consent." (fun _ => True)'),
 ("228c.sixty-days", "61 days allowed", MEET,
  "c.firstDelivered.until c.sufficientOn ≤ 60", "c.firstDelivered.until c.sufficientOn ≤ 61"),
 ("228c.sixty-days", "60 days rejected", MEET,
  "c.firstDelivered.until c.sufficientOn ≤ 60", "c.firstDelivered.until c.sufficientOn ≤ 59"),
 ("228c.sixty-days", "enough consents before the first one is accepted", MEET,
  "c.firstDelivered ≤ c.sufficientOn ∧ c.firstDelivered.until c.sufficientOn ≤ 60", "c.firstDelivered.until c.sufficientOn ≤ 60"),
 ("228e.notice", "notice owed even when everyone consented", MEET,
  "(·.unanimous = false)", "(fun _ => True)"),

 # ---- §211(b): electing directors by consent
 ("211b.permitted", "a prohibition in the charter is ignored", MEET,
  '"The charter does not prohibit electing directors by consent." (·.charterForbids = false)',
  '"The charter does not prohibit electing directors by consent." (fun _ => True)'),
 ("211b.enough-votes", "cumulative voting ignored", MEET,
  "e.cumulativeVoting = false ∧ AlsoMeets e.higherVote e.signed ⟨e.outstanding⟩)", "AlsoMeets e.higherVote e.signed ⟨e.outstanding⟩)"),
 ("211b.enough-votes", "higher vote in the charter or bylaws ignored", MEET,
  "e.cumulativeVoting = false ∧ AlsoMeets e.higherVote e.signed ⟨e.outstanding⟩)", "e.cumulativeVoting = false)"),
 ("211b.enough-votes", "no signatures at all is only a question", MEET,
  "(fun e => e.signed = 0 ∨ e.outstanding < e.signed)", "(fun e => e.outstanding < e.signed)"),
 ("211b.enough-votes", "more signatures than votes is only a question", MEET,
  "(fun e => e.signed = 0 ∨ e.outstanding < e.signed)", "(fun e => e.signed = 0)"),
 ("211b.in-lieu", "seats need not all be filled", MEET,
  "(e.vacant = e.directorships ∧ e.filled = e.directorships)", "(e.vacant = e.directorships)"),
 ("211b.in-lieu", "seats need not all be vacant", MEET,
  "(e.vacant = e.directorships ∧ e.filled = e.directorships)", "(e.filled = e.directorships)"),
 ("211b.in-lieu", "a unanimous consent gets no exception", MEET,
  "(fun e => e.signed = e.outstanding ∨\n      (e.vacant", "(fun e =>\n      (e.vacant"),

 # ---- §223: filling vacancies
 ("223a.power", "charter or bylaws to the contrary ignored", MEET,
  "(·.otherwiseProvided = false)", "(fun _ => True)"),
 ("223a1.vote", "half the directors in office is enough", MEET,
  "(Threshold.majority : Threshold .inOffice).Met v.yes ⟨v.electorsInOffice⟩", "(Threshold.atLeast 1 2 : Threshold .inOffice).Met v.yes ⟨v.electorsInOffice⟩"),
 ("223a1.vote", "more votes than directors accepted", MEET,
  "v.yes ≤ v.electorsInOffice ∧\n", "\n"),
 ("223a1.vote", "vote not checked for an ordinary seat", MEET,
  "(·.Carried)).when (·.classSeat = false)", "(fun _ => True)).when (·.classSeat = false)"),
 ("223a2.vote", "vote not checked for a class seat", MEET,
  "(·.Carried)).when (·.classSeat = true)", "(fun _ => True)).when (·.classSeat = true)"),

 # ---- §242(b): charter amendments
 ("242b1.resolution", "advisability need not be declared", S242,
  "(fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true),", "(fun a => a.setsForthAmendment = true),"),
 ("242b1.resolution", "the resolution need not set out the amendment", S242,
  "(fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true),", "(fun a => a.declaresAdvisable = true),"),
 ("242b1.order", "the board may resolve after notice went out", S242,
  "(fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧", "(fun a => a.resolved ≤ a.route.day ∧"),
 ("242b1.order", "the stockholders may act before the board", S242,
  "ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧\n      a.route.day ≤ a.filed",
  "ResolvedBeforeNotice a.resolved a.route ∧\n      a.route.day ≤ a.filed"),
 ("242b1.order", "the filing may precede the vote", S242,
  "a.resolved ≤ a.route.day ∧\n      a.route.day ≤ a.filed", "a.resolved ≤ a.route.day"),
 ("242b1.order", "waiver of notice ignored (also §§251(c), 204(d))", S242,
  "m.waivedByAll = true ∨ resolved ≤ m.noticeGiven", "resolved ≤ m.noticeGiven"),
 ("242b1.notice-content", "notice need not describe the amendment", S242,
  "m.waivedByAll = true ∨ a.noticeSetsForthAmendment = true", "True"),
 ("242b1.notice-content", "waiver by everyone ignored", S242,
  "m.waivedByAll = true ∨ a.noticeSetsForthAmendment = true", "a.noticeSetsForthAmendment = true"),
 ("242b1.count", "class counts not checked", S242,
  "(fun a => a.electorate.WF ∧ ∀ c ∈ a.classes, c.poll.WF)", "(fun a => a.electorate.WF)"),
 ("242b1.count", "overall count not checked", S242,
  "(fun a => a.electorate.WF ∧ ∀ c ∈ a.classes, c.poll.WF)", "(fun a => ∀ c ∈ a.classes, c.poll.WF)"),
 ("242b1.majority", "exactly half is enough", S242,
  "(fun a => (Threshold.majority : Threshold .outstanding).Met a.electorate.yes a.electorate.out),",
  "(fun a => (Threshold.atLeast 1 2 : Threshold .outstanding).Met a.electorate.yes a.electorate.out),"),
 ("102b4.charter-vote", "class votes required by the charter ignored", S242,
  "AlsoMeets a.charterVote a.electorate.yes a.electorate.out ∧\n      ∀ r ∈ a.charterClassVotes, r.Reached",
  "AlsoMeets a.charterVote a.electorate.yes a.electorate.out"),
 ("102b4.charter-vote", "greater overall vote required by the charter ignored", S242,
  "AlsoMeets a.charterVote a.electorate.yes a.electorate.out ∧\n      ∀ r ∈ a.charterClassVotes, r.Reached",
  "∀ r ∈ a.charterClassVotes, r.Reached"),
 ("102b4.charter-vote", "a class with no shares must still approve (also §251)", S242,
  "r.poll.outstanding = 0 ∨ (r.poll.WF ∧ r.needed.Met r.poll.yes r.poll.out)", "(r.poll.WF ∧ r.needed.Met r.poll.yes r.poll.out)"),
 ("102b4.charter-vote", "class vote one short of the charter's fraction (also §251)", S242,
  "r.poll.outstanding = 0 ∨ (r.poll.WF ∧ r.needed.Met r.poll.yes r.poll.out)",
  "r.poll.outstanding = 0 ∨ (r.poll.WF ∧ r.needed.Met (r.poll.yes + 1) r.poll.out)"),
 ("242b2.classes-complete", "completeness of the class list assumed", S242,
  "(·.classesComplete)", "(fun _ => some true)"),
 ("242b2.class-vote", "exactly half of the class is enough", S242,
  "(Threshold.majority : Threshold .outstanding).Met c.poll.yes c.poll.out", "(Threshold.atLeast 1 2 : Threshold .outstanding).Met c.poll.yes c.poll.out"),
 ("242b2.class-vote", "a change in par value needs no class vote", S242,
  "c.changesPar = true ∨ c.adverse = some true)", "c.adverse = some true)"),
 ("242b2.class-vote", "an adverse change needs no class vote", S242,
  "c.changesPar = true ∨ c.adverse = some true)", "c.changesPar = true)"),
 ("242b2.class-vote", "a change in par value needs no class vote, in both definitions", S242,
  [("c.changesPar = true ∨ c.adverse = some true)", "False ∨ c.adverse = some true)"),
   ("c.changesPar = false ∧ c.adverse = some false)", "True ∧ c.adverse = some false)")], None),
 ("242b4.supermajority", "greater stockholder vote one short", S242,
  "| .stock t => t.Met a.electorate.yes a.electorate.out", "| .stock t => t.Met (a.electorate.yes + 1) a.electorate.out"),
 ("242b4.supermajority", "greater class vote one short", S242,
  "| .cls t p => p.outstanding = 0 ∨ (p.WF ∧ t.Met p.yes p.out)", "| .cls t p => p.outstanding = 0 ∨ (p.WF ∧ t.Met (p.yes + 1) p.out)"),
 ("242b4.supermajority", "greater board vote one short", S242,
  "| .board t => t.Met a.board.yes a.board.whole", "| .board t => t.Met (a.board.yes + 1) a.board.whole"),

 # ---- §242(d)(1): amendments by the board alone
 ("242d1.kind", "any amendment may skip the stockholders", S242, "  | .other => False", "  | .other => True"),
 ("242d1.kind", "split allowed with other classes outstanding", S242,
  "one = true ∧ series = false ∧ prop = true", "series = false ∧ prop = true"),
 ("242d1.kind", "split allowed for a class divided into series", S242,
  "one = true ∧ series = false ∧ prop = true", "one = true ∧ prop = true"),
 ("242d1.kind", "split allowed with a more than proportionate increase", S242,
  "one = true ∧ series = false ∧ prop = true", "one = true ∧ series = false ∧ (prop = true ∨ True)"),
 ("242d1.charter", "an express requirement in the charter is ignored", S242,
  '"The charter does not expressly require a stockholder vote." (·.charterRequiresVote = false)',
  '"The charter does not expressly require a stockholder vote." (fun _ => True)'),
 ("242d1.resolution", "the resolution need not set out the amendment", S242,
  "(fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true ∧ a.resolved ≤ a.filed)",
  "(fun a => a.declaresAdvisable = true ∧ a.resolved ≤ a.filed)"),
 ("242d1.resolution", "advisability need not be declared", S242,
  "(fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true ∧ a.resolved ≤ a.filed)",
  "(fun a => a.setsForthAmendment = true ∧ a.resolved ≤ a.filed)"),
 ("242d1.resolution", "the filing may precede the resolution", S242,
  "(fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true ∧ a.resolved ≤ a.filed)",
  "(fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true)"),

 # ---- §242(d)(2): listed classes
 ("242d2.kind", "any amendment may use the lower vote", S242,
  "(fun a => a.change ≠ .other)", "(fun _ => True)"),
 ("242d2.other-votes", "altered greater-vote clauses ignored", S242,
  "(fun a => a.base.classes = [] ∧ a.base.protections = [])", "(fun a => a.base.classes = [])"),
 ("242d2.other-votes", "other affected classes ignored", S242,
  "(fun a => a.base.classes = [] ∧ a.base.protections = [])", "(fun a => a.base.protections = [])"),
 ("242d2.charter", "an express requirement in the charter is ignored", S242,
  '"The charter does not expressly require more." (·.charterRequiresMore = false)',
  '"The charter does not expressly require more." (fun _ => True)'),
 ("242d2A.listed", "minimum number of holders not checked", S242,
  "(fun a => a.listed = true ∧ a.meetsHolderMinimum = true)", "(fun a => a.listed = true)"),
 ("242d2A.listed", "listing not checked", S242,
  "(fun a => a.listed = true ∧ a.meetsHolderMinimum = true)", "(fun a => a.meetsHolderMinimum = true)"),
 ("242d2B.meeting", "written consent accepted", S242,
  '"The vote was taken at a meeting, not by written consent." (·.base.route.meeting?.isSome)',
  '"The vote was taken at a meeting, not by written consent." (fun _ => True)'),
 ("242d2B.quorum", "no quorum needed", S242,
  "      a.quorumRule.Met a.base.electorate.presentN a.base.electorate.out ∧\n", ""),
 ("242d2B.quorum", "half the votes are a quorum", S242,
  "Threshold .outstanding := a.quorum.getD .majority", "Threshold .outstanding := a.quorum.getD (.atLeast 1 2)"),
 ("242d2B.quorum", "half the class is a quorum of the class", S242,
  "(a.classQuorum.getD .majority).Met a.classPoll.presentN a.classPoll.out", "(a.classQuorum.getD (.atLeast 1 2)).Met a.classPoll.presentN a.classPoll.out"),
 ("242d2B.quorum", "floor of 1/3 lowered to 1/4", S242,
  "Prop := ∀ t ∈ q, 0 < t.den ∧ t.den ≤ 3 * t.num", "Prop := ∀ t ∈ q, 0 < t.den ∧ t.den ≤ 4 * t.num"),
 ("242d2B.quorum", "floor not applied to the meeting's quorum", S242,
  "(fun a => ListedAmendment.FloorOk a.quorum ∧ ListedAmendment.FloorOk a.classQuorum ∧", "(fun a => ListedAmendment.FloorOk a.classQuorum ∧"),
 ("242d2B.quorum", "floor not applied to the class quorum", S242,
  "(fun a => ListedAmendment.FloorOk a.quorum ∧ ListedAmendment.FloorOk a.classQuorum ∧", "(fun a => ListedAmendment.FloorOk a.quorum ∧"),
 ("242d2B.quorum", "class count not checked", S242,
  "(a.ClassVoteNeeded → a.classPoll.WF ∧ \n", "(a.ClassVoteNeeded → \n"),
 ("242d2B.cast", "a tie carries", S242,
  "(fun a => a.base.electorate.no < a.base.electorate.yes)", "(fun a => a.base.electorate.no ≤ a.base.electorate.yes)"),
 ("242d2C.class", "class vote never required", S242,
  "(fun a => a.ClassVoteNeeded → a.classPoll.no < a.classPoll.yes)", "(fun a => a.ClassVoteNeeded → True)"),
 ("242d2C.class", "a tie in the class carries", S242,
  "(fun a => a.ClassVoteNeeded → a.classPoll.no < a.classPoll.yes)", "(fun a => a.ClassVoteNeeded → a.classPoll.no ≤ a.classPoll.yes)"),
 ("242d2C.class", "opt-out ignored", S242,
  "a.change = .authorizedNumber ∧ a.authorizedOptOut = false", "a.change = .authorizedNumber"),
 ("242d2C.class", "class vote required for a reverse split too", S242,
  "a.change = .authorizedNumber ∧ a.authorizedOptOut = false", "a.authorizedOptOut = false"),

 # ---- §251: mergers
 ('251b.advisable', 'advisability need not be declared', 'GovLean/US/DE/DGCL/S251.lean', "(·.declaresAdvisable = true) (fun m => m.declaresAdvisable = false ∧ m.ratifiedBeforeEffective = some false) (fun _ h h' => by simp [h.1] at h')", '(fun _ => True)'),
 ("147.final-form", "ratification before effectiveness ignored", S251,
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)',
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)'),
 ("147.final-form", "an unanswered question counts as final", S251,
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)',
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal ≠ some false ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)'),
 ("147.final-form", "nothing said about a ratification counts as none", S251,
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)',
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective ≠ some true)'),
 ("147.final-form", "an agreement that was not final is only a question", S251,
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)\n    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)',
  'or was ratified before the filing took effect."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)'),
 ("251c.order", "the board may approve after notice went out", S251,
  "(fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧ a.route.day ≤ a.filed)\n    (fun a => ¬ a.route.day ≤ a.filed ∨ (¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))\n    (fun _ hq h => by simp [h] at hq)",
  "(fun a => a.resolved ≤ a.route.day ∧ a.route.day ≤ a.filed)\n    (fun a => ¬ a.route.day ≤ a.filed ∨ (¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))\n    (fun _ hq h => by simp [h] at hq)"),
 ("251c.order", "the stockholders may act before the board", S251,
  "(fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧ a.route.day ≤ a.filed)\n    (fun a => ¬ a.route.day ≤ a.filed ∨ (¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))\n    (fun _ hq h => by simp [h] at hq)",
  "(fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.route.day ≤ a.filed)\n    (fun a => ¬ a.route.day ≤ a.filed)\n    (fun _ hq h => by simp [h] at hq)"),
 ("251c.order", "the filing may precede the vote", S251,
  "(fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day ∧ a.route.day ≤ a.filed)\n    (fun a => ¬ a.route.day ≤ a.filed ∨ (¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))\n    (fun _ hq h => by simp [h] at hq)",
  "(fun a => ResolvedBeforeNotice a.resolved a.route ∧ a.resolved ≤ a.route.day)\n    (fun a => ¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false)\n    (fun _ hq h => hq.1 h.2)"),
 ("251c.order", "a ratification cannot cure the board's order", S251,
  "(¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))", "¬ a.resolved ≤ a.route.day)"),
 ("251c.order", "a late board is a question even without a ratification", S251,
  "(¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false))", "False)"),
 ("251c.order", "a ratification also excuses a filing before the vote", S251,
  "(fun a => ¬ a.route.day ≤ a.filed ∨", "(fun a => (¬ a.route.day ≤ a.filed ∧ a.ratifiedBeforeEffective = some false) ∨"),
 ("251c.twenty-days", "19 days allowed", S251,
  "m.waivedByAll = true ∨ 20 ≤ m.noticeGiven.until m.held", "m.waivedByAll = true ∨ 19 ≤ m.noticeGiven.until m.held"),
 ("251c.twenty-days", "20 days rejected", S251,
  "m.waivedByAll = true ∨ 20 ≤ m.noticeGiven.until m.held", "m.waivedByAll = true ∨ 21 ≤ m.noticeGiven.until m.held"),
 ("251c.twenty-days", "waiver by everyone ignored", S251,
  "m.waivedByAll = true ∨ 20 ≤ m.noticeGiven.until m.held", "20 ≤ m.noticeGiven.until m.held"),
 ("251c.purpose", "purpose never required", S251,
  "(fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ m.purposeStated = true)", "(fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ True)"),
 ("251c.purpose", "waiver by everyone ignored", S251,
  "(fun a => ∀ m ∈ a.route.meeting?, m.waivedByAll = true ∨ m.purposeStated = true)", "(fun a => ∀ m ∈ a.route.meeting?, m.purposeStated = true)"),
 ("251c.notice-content", "notice need not contain the agreement", S251,
  "m.waivedByAll = true ∨ a.noticeHasAgreementOrSummary = true", "True"),
 ("251c.notice-content", "waiver by everyone ignored", S251,
  "m.waivedByAll = true ∨ a.noticeHasAgreementOrSummary = true", "a.noticeHasAgreementOrSummary = true"),
 ("102b4.merger-vote", "class votes required by the charter ignored", S251,
  "AlsoMeets a.charterVote a.electorate.yes a.electorate.out ∧\n      ∀ r ∈ a.charterClassVotes, r.Reached",
  "AlsoMeets a.charterVote a.electorate.yes a.electorate.out"),
 ("102b4.merger-vote", "greater overall vote required by the charter ignored", S251,
  "AlsoMeets a.charterVote a.electorate.yes a.electorate.out ∧\n      ∀ r ∈ a.charterClassVotes, r.Reached",
  "∀ r ∈ a.charterClassVotes, r.Reached"),
 ("251c.majority", "exactly half is enough", S251,
  "(fun a => a.electorate.WF ∧\n      (Threshold.majority : Threshold .outstanding)", "(fun a => a.electorate.WF ∧\n      (Threshold.atLeast 1 2 : Threshold .outstanding)"),
 ("251c.majority", "count not checked", S251,
  "(fun a => a.electorate.WF ∧\n      (Threshold.majority", "(fun a =>\n      (Threshold.majority"),

 # ---- §251(f): mergers without a stockholder vote
 ('251f.advisable', 'the board need not declare the merger advisable', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => m.declaresAdvisable = true ∧ m.resolved ≤ m.filed)\n    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq)', '(fun m => m.resolved ≤ m.filed)\n    (fun m => ¬ m.resolved ≤ m.filed ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq h => hq.1 h)'),
 ('251f.advisable', 'the filing may precede the approval', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => m.declaresAdvisable = true ∧ m.resolved ≤ m.filed)\n    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq)', '(fun m => m.declaresAdvisable = true)\n    (fun m => m.declaresAdvisable = false ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq h => by simp [h] at hq)'),
 ('251f.advisable', 'the same day is too late', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => m.declaresAdvisable = true ∧ m.resolved ≤ m.filed)\n    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq)', '(fun m => m.declaresAdvisable = true ∧ m.resolved < m.filed)\n    (fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved < m.filed) ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq)'),
 ('251f.advisable', 'a ratification cannot cure a late approval', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)', '(fun m => m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed)'),
 ('251f.advisable', 'a late approval is a question even without a ratification', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)', '(fun m => m.declaresAdvisable = false ∧ m.ratifiedBeforeEffective = some false)'),
 ('251f.advisable', 'a ratification replaces the declaration of advisability', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq ⟨h1, h2⟩ => by simp [h1, h2] at hq)', '(fun m => ¬ m.resolved ≤ m.filed ∧ m.ratifiedBeforeEffective = some false)\n    (fun _ hq h => hq.1 h.2)'),
 ("251f.final-form", "ratification before effectiveness ignored", S251,
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)',
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)'),
 ("251f.final-form", "an unanswered question counts as final", S251,
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)',
  'or was ratified in time."\n    (fun a => a.agreementFinal ≠ some false ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)'),
 ("251f.final-form", "nothing said about a ratification counts as none", S251,
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)',
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective ≠ some true)'),
 ("251f.final-form", "an agreement that was not final is only a question", S251,
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)\n    (fun a => a.agreementFinal = some false ∧ a.ratifiedBeforeEffective = some false)\n    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)',
  'or was ratified in time."\n    (fun a => a.agreementFinal = some true ∨ a.ratifiedBeforeEffective = some true)'),
 ("251f.charter", "a requirement in the charter is ignored", S251,
  '"The charter does not require a vote." (·.charterRequiresVote = false)', '"The charter does not require a vote." (fun _ => True)'),
 ("251f.charter", "applied even when no shares were issued", S251,
  "(·.charterRequiresVote = false)).when\n    (·.noSharesIssued = false)", "(·.charterRequiresVote = false)).when\n    (fun _ => True)"),
 ("251f.1", "the charter may be amended", S251, "(·.amendsCharter = false)", "(fun _ => True)"),
 ("251f.1", "applied even when no shares were issued", S251,
  "(·.amendsCharter = false)).when\n    (·.noSharesIssued = false)", "(·.amendsCharter = false)).when\n    (fun _ => True)"),
 ("251f.2", "shares need not stay identical", S251, "(·.sharesUnchanged = true)", "(fun _ => True)"),
 ("251f.2", "applied even when no shares were issued", S251,
  "(·.sharesUnchanged = true)).when\n    (·.noSharesIssued = false)", "(·.sharesUnchanged = true)).when\n    (fun _ => True)"),
 ("251f.3", "25% allowed", S251, "m.commonIssued * 5 ≤ m.commonOutstandingBefore", "m.commonIssued * 4 ≤ m.commonOutstandingBefore"),
 ("251f.3", "20% rejected", S251, "m.commonIssued * 5 ≤ m.commonOutstandingBefore", "m.commonIssued * 5 < m.commonOutstandingBefore"),
 ("251f.3", "applied even when no shares were issued", S251,
  "m.commonOutstandingBefore)).when (·.noSharesIssued = false)", "m.commonOutstandingBefore)).when (fun _ => True)"),

 # ---- §203: business combinations
 ("203a.moratorium", "two years instead of three", S251,
  "c.becameInterested.addYears 3 < c.combination", "c.becameInterested.addYears 2 < c.combination"),
 ("203a.moratorium", "four years instead of three", S251,
  "c.becameInterested.addYears 3 < c.combination", "c.becameInterested.addYears 4 < c.combination"),
 ("203a.moratorium", "the third anniversary is outside the period", S251,
  "c.becameInterested.addYears 3 < c.combination", "c.becameInterested.addYears 3 ≤ c.combination"),
 ("203a.moratorium", "a combination before the holder became interested is caught", S251,
  "c.combination < c.becameInterested ∨ c.becameInterested.addYears 3 < c.combination", "c.becameInterested.addYears 3 < c.combination"),
 ("203a.moratorium", "(a)(1) prior board approval ignored", S251,
  "c.Elapsed ∨ c.priorBoardApproval = true ∨ c.Crossed85 ∨ c.OthersApproved", "c.Elapsed ∨ c.Crossed85 ∨ c.OthersApproved"),
 ("203a.moratorium", "(a)(2) 85% exception ignored", S251,
  "c.Elapsed ∨ c.priorBoardApproval = true ∨ c.Crossed85 ∨ c.OthersApproved", "c.Elapsed ∨ c.priorBoardApproval = true ∨ c.OthersApproved"),
 ("203a.moratorium", "(a)(2) 80% is enough", S251,
  "85 * c.testStock ≤ 100 * c.ownedOnCrossing", "80 * c.testStock ≤ 100 * c.ownedOnCrossing"),
 ("203a.moratorium", "(a)(2) 85% is not enough", S251,
  "85 * c.testStock ≤ 100 * c.ownedOnCrossing", "85 * c.testStock < 100 * c.ownedOnCrossing"),
 ("203a.moratorium", "(a)(3) board approval not needed", S251,
  "c.boardApproved = true ∧ c.atMeeting = true ∧", "c.atMeeting = true ∧"),
 ("203a.moratorium", "(a)(3) written consent accepted", S251,
  "c.boardApproved = true ∧ c.atMeeting = true ∧", "c.boardApproved = true ∧"),
 ("203a.moratorium", "(a)(3) a majority of the others is enough", S251,
  "(Threshold.atLeast 2 3 : Threshold .outstanding).Met c.othersYes ⟨c.othersOutstanding⟩", "(Threshold.majority : Threshold .outstanding).Met c.othersYes ⟨c.othersOutstanding⟩"),
 ("203a.moratorium", "an exemption nobody looked at counts as a breach", S251,
  "(fun c => ¬ c.Permitted ∧ c.exempt = some false ∧ ¬ c.Unclear)", "(fun c => ¬ c.Permitted ∧ c.exempt ≠ some true ∧ ¬ c.Unclear)"),
 ("203a.moratorium", "(a)(2) an employee plan's shares are never left out", S251,
  "if c.planConfidential = some false then", "if c.planConfidential = some false ∧ False then"),
 ("203a.moratorium", "(a)(2) nobody asks what the employees can decide", S251,
  "c.PlanMatters ∨ c.testStock < c.ownedOnCrossing", "c.testStock < c.ownedOnCrossing"),
 ("203a.moratorium", "(a)(2) more votes owned than there are is a breach", S251,
  "c.PlanMatters ∨ c.testStock < c.ownedOnCrossing ∨", "c.PlanMatters ∨"),
 ("203a.moratorium", "(a)(2) more votes owned than there are passes", S251,
  "0 < c.testStock ∧ c.ownedOnCrossing ≤ c.testStock ∧", "0 < c.testStock ∧"),
 ("203a.moratorium", "the third anniversary is certainly inside the period", S251,
  "c.combination = c.becameInterested ∨\n    c.combination = c.becameInterested.addYears 3", "c.combination = c.becameInterested"),
 ("203a.moratorium", "the first day is certainly inside the period", S251,
  "c.combination = c.becameInterested ∨\n    c.combination", "c.combination"),
 ("203a.moratorium", "(a)(2) a plan of unknown size counts as none", S251,
  "(c.planConfidential = some false ∧ c.planShares = none)", "(c.planConfidential = some false ∧ c.planShares = none ∧ c.planShares ≠ none)"),
 ("203a.moratorium", "(a)(2) the size of a plan is asked even if its employees can decide", S251,
  "(c.planConfidential = some false ∧ c.planShares = none)", "(c.planConfidential ≠ none ∧ c.planShares = none)"),
 ("203a.moratorium", "(a)(2) a small plan is a question too", S251,
  "0 < p ∧ 85 * (c.votingStock - p) ≤ 100 * c.ownedOnCrossing", "0 < p"),

 # ---- §204: ratification
 ("204b1.contents", "the act need not be stated", S204,
  "(fun r => r.statesAct = true ∧ r.statesDate = true ∧", "(fun r => r.statesDate = true ∧"),
 ("204b1.contents", "the date need not be stated", S204,
  "(fun r => r.statesAct = true ∧ r.statesDate = true ∧", "(fun r => r.statesAct = true ∧"),
 ("204b1.contents", "putative shares need not be stated", S204,
  "r.statesDate = true ∧ r.statesShares ≠ some false ∧\n", "r.statesDate = true ∧\n"),
 ("204b1.contents", "the failure of authorization need not be stated", S204,
  "r.statesFailure = true ∧ r.statesApproval = true)", "r.statesApproval = true)"),
 ("204b1.contents", "approval of the ratification need not be stated", S204,
  "r.statesFailure = true ∧ r.statesApproval = true)", "r.statesFailure = true)"),
 ("204c.submit", "a vote with no group recorded is accepted", S204,
  "(fun r => r.MustSubmit → r.route.isSome ∧ (r.stockholderVoteNeeded = true → r.groups ≠ []))", "(fun r => r.MustSubmit → r.route.isSome)"),
 ("204c.submit", "groups with neither meeting nor consent are accepted", S204,
  "(fun r => r.MustSubmit → r.route.isSome ∧ (r.stockholderVoteNeeded = true → r.groups ≠ []))", "(fun r => r.MustSubmit → r.stockholderVoteNeeded = true → r.groups ≠ [])"),
 ("204c.submit", "a vote is required even with no valid stock", S204,
  "(r.stockholderVoteNeeded = true ∨ r.BrokeTakeoverLaw = true) ∧ r.noValidStock = false", "r.stockholderVoteNeeded = true ∨ r.BrokeTakeoverLaw = true"),
 ("204d.order", "the board may resolve after notice went out", S204,
  "(fun r => ∀ x ∈ r.route, ResolvedBeforeNotice r.resolved x ∧ r.resolved ≤ x.day)", "(fun r => ∀ x ∈ r.route, r.resolved ≤ x.day)"),
 ("204d.order", "the stockholders may act before the board", S204,
  "(fun r => ∀ x ∈ r.route, ResolvedBeforeNotice r.resolved x ∧ r.resolved ≤ x.day)", "(fun r => ∀ x ∈ r.route, ResolvedBeforeNotice r.resolved x)"),
 ("204d1.notice", "19 days allowed", S204,
  "(m.purposeStated = true ∧ 20 ≤ m.noticeGiven.until m.held)", "(m.purposeStated = true ∧ 19 ≤ m.noticeGiven.until m.held)"),
 ("204d1.notice", "20 days rejected", S204,
  "(m.purposeStated = true ∧ 20 ≤ m.noticeGiven.until m.held)", "(m.purposeStated = true ∧ 21 ≤ m.noticeGiven.until m.held)"),
 ("204d1.notice", "purpose need not be stated", S204,
  "(m.purposeStated = true ∧ 20 ≤ m.noticeGiven.until m.held)", "(20 ≤ m.noticeGiven.until m.held)"),
 ("204d1.notice", "waiver by everyone ignored", S204,
  "(fun r => ∀ m ∈ r.meeting?, m.waivedByAll = true ∨\n      (m.purposeStated", "(fun r => ∀ m ∈ r.meeting?,\n      (m.purposeStated"),
 ("204d4.vote", "a group with no shares must still approve", S204,
  "  g.poll.outstanding = 0 ∨\n    (g.poll.presentN", "  \n    (g.poll.presentN"),
 ("204d4.vote", "group count not checked", S204,
  "(g.poll.presentN + g.presentNotEntitled ≤ g.poll.outstanding ∧\n", "(\n"),
 ("204d4.vote", "quorum floor of 1/3 dropped", S204,
  "| .atMeeting q v, false => q.den ≤ 3 * q.num ∧\n", "| .atMeeting q v, false =>\n"),
 ("204d4.vote", "no quorum needed", S204,
  "q.Met (g.poll.presentN + g.presentNotEntitled) g.poll.out ∧ v.Met g.poll)", "v.Met g.poll)"),
 ("204d4.vote", "quorum is enough without the vote", S204,
  "q.Met (g.poll.presentN + g.presentNotEntitled) g.poll.out ∧ v.Met g.poll)",
  "q.Met (g.poll.presentN + g.presentNotEntitled) g.poll.out)"),
 ("204d4.vote", "by consent, half of all votes is enough where a majority of those cast is needed", VOTE,
  "| .ofCast t => ⟨t.num, t.den, t.strict⟩", "| .ofCast t => ⟨t.num, t.den, false⟩"),
 ("204d4.vote", "exactly half of the outstanding is enough", S204,
  "| .ofOutstanding t, _ => t.Met g.poll.yes g.poll.out", "| .ofOutstanding t, _ => t.Met (g.poll.yes + 1) g.poll.out"),
 ("204d4.vote", "by consent, the vote is still measured against those who signed", S204,
  "(fun r => ∀ g ∈ r.groups, g.Carried r.consent?.isSome)", "(fun r => ∀ g ∈ r.groups, g.Carried false)"),

 # ---- how the rule lists are put together
 ("composition", "amendments: board rules left out", S242,
  "List (Rule Amendment) :=\n  boardRules.map (·.on Amendment.board) ++\n", "List (Rule Amendment) :=\n"),
 ("composition", "amendments: meeting rules left out", S242,
  "  meetingRules.map (·.onSome (·.route.meeting?)) ++\n", ""),
 ("composition", "amendments: consent rules left out", S242,
  "  consentRules.map (·.onSome (·.route.consent?)) ++\n", ""),
 ("composition", "board-only amendments: board rules left out", S242,
  "boardRules.map (·.on BoardOnlyAmendment.board) ++ boardOnlyCore", "boardOnlyCore"),
 ("composition", "listed amendments: board rules left out", S242,
  "  boardRules.map (·.on (·.base.board)) ++\n", ""),
 ("composition", "listed amendments: meeting rules left out", S242,
  "  meetingRules.map (·.onSome (·.base.route.meeting?)) ++\n", ""),
 ("composition", "mergers: board rules left out", S251,
  "  boardRules.map (·.on Merger.board) ++\n", ""),
 ("composition", "mergers: meeting rules left out", S251,
  "  meetingRules.map (·.onSome (·.route.meeting?)) ++\n", ""),
 ("composition", "mergers: consent rules left out", S251,
  "  consentRules.map (·.onSome (·.route.consent?)) ++\n", ""),
 ("composition", "small mergers: board rules left out", S251,
  "boardRules.map (·.on SmallMerger.board) ++ smallMergerCore", "smallMergerCore"),
 ("composition", "ratification: board rules left out", S204,
  "  boardRules.map (·.on Ratification.board) ++\n", ""),
 ('composition', 'ratification: meeting rules left out', 'GovLean/US/DE/DGCL/S204.lean', '((meetingRules.take 3).map (·.onSome Ratification.meeting?) ++ consentRules', '(consentRules'),
 ('composition', 'ratification: consent rules left out', 'GovLean/US/DE/DGCL/S204.lean', ' ++ consentRules.map (·.onSome Ratification.consent?)).map', ').map'),
 ("composition", "issuance: board rules left out", ISS,
  "  boardRules.map (·.on Issuance.board) ++ [\n", "  [\n"),

 # ---- §157: granting options
 ("157a.charter", "nobody needs to read the charter", OPT, "(·.charterAllows)", "(fun _ => some true)"),
 ("157b.board-first", "the grant may precede the resolution", OPT, "(fun g => g.resolved ≤ g.grantedOn)", "(fun _ => True)"),
 ("157b.board-first", "a grant on the day of the resolution rejected", OPT, "(fun g => g.resolved ≤ g.grantedOn)", "(fun g => g.resolved < g.grantedOn)"),
 ("157b.numbers", "earlier grants under the resolution not counted", OPT, "t.usedBefore + g.shares ≤ t.shares ∧", "g.shares ≤ t.shares ∧"),
 ("157b.numbers", "one share more than the board resolved", OPT, "t.usedBefore + g.shares ≤ t.shares ∧", "t.usedBefore + g.shares ≤ t.shares + 1 ∧"),
 ("157b.numbers", "a grant before the board's period opens", OPT, "t.period.1 ≤ g.grantedOn ∧ g.grantedOn ≤ t.period.2", "g.grantedOn ≤ t.period.2"),
 ("157b.numbers", "a grant after the board's period closes", OPT, "t.period.1 ≤ g.grantedOn ∧ g.grantedOn ≤ t.period.2", "t.period.1 ≤ g.grantedOn"),
 ("157b.exercise-terms", "terms need not be stated", OPT, "(fun g => g.termsStated = true ∧ g.TermsKept) (fun g => g.termsStated = false ∨ g.TermsChanged)\n    (fun g h ⟨h1, h2⟩ => h.elim (fun h => by simp [h1] at h) (g.kept_not_changed · h2))", "(·.TermsKept) (·.TermsChanged) (·.kept_not_changed)"),
("157b.exercise-terms", "asked for although a delegate may set the terms", OPT, "h2))).when (·.delegation = none)", "h2))).when (fun _ => True)"),
("157b.exercise-terms", "price not compared with the resolution", OPT, [("(∀ s ∈ t.strike, g.strike = s) ∧", "(∀ s ∈ t.strike, s = s) ∧"), ("(∃ s ∈ t.strike, g.strike ≠ s) ∨", "(∃ s ∈ t.strike, s ≠ s) ∨"), ("exact h (h1 s hs)", "exact h rfl")], None),
("157b.exercise-terms", "a higher price than resolved accepted", OPT, [("(∀ s ∈ t.strike, g.strike = s) ∧", "(∀ s ∈ t.strike, s ≤ g.strike) ∧"), ("(∃ s ∈ t.strike, g.strike ≠ s) ∨", "(∃ s ∈ t.strike, ¬ s ≤ g.strike) ∨")], None),
("157b.exercise-terms", "a longer exercise period is only a question", OPT, "∨ ∃ e ∈ t.exercise, ¬ Inside g.exercise e", "∨ ∃ e ∈ t.exercise, ¬ Inside g.exercise g.exercise"),
("157b.exercise-terms", "a shorter exercise period accepted without a question", OPT, [("∀ e ∈ t.exercise, g.exercise = e", "∀ e ∈ t.exercise, Inside g.exercise e"), ("    · rw [h2 e he] at h\n      exact h ⟨Int.le_refl _, fun d hd => ⟨d, hd, Int.le_refl _⟩⟩", "    · exact h (h2 e he)")], None),
("157b.exercise-terms", "a shorter exercise period is a breach", OPT, [("∃ e ∈ t.exercise, ¬ Inside g.exercise e", "∃ e ∈ t.exercise, g.exercise ≠ e"), ("    · rw [h2 e he] at h\n      exact h ⟨Int.le_refl _, fun d hd => ⟨d, hd, Int.le_refl _⟩⟩", "    · exact h (h2 e he)")], None),
 ("157b.option-price", "a price the board did not mention is fine", OPT,
  [("g.optionPrice = t.optionPrice.getD 0)", "∀ p ∈ t.optionPrice, g.optionPrice = p)"), ("have := h' t ht; simp_all)", "exact h (h' t ht p hp))")], None),
 ("157b.option-price", "another price is only a question", "GovLean/US/DE/DGCL/Options.lean",
  "(fun g => ∃ t ∈ g.boardTerms, ∃ p ∈ t.optionPrice, g.optionPrice ≠ p)\n    (fun _ ⟨t, ht, p, hp, h⟩ h' => by have := h' t ht; simp_all)", "(fun _ => False)\n    (fun _ h _ => h)"),
 ("157c.limits-fixed", "no share cap needed", OPT, "d.maxShares.isSome ∧ d.grantPeriod.isSome", "d.grantPeriod.isSome"),
 ("157c.limits-fixed", "no grant period needed", OPT, "d.maxShares.isSome ∧ d.grantPeriod.isSome ∧", "d.maxShares.isSome ∧"),
 ("157c.limits-fixed", "no exercise period needed", OPT, "d.exercisePeriod.isSome ∧ d.minStrike.isSome", "d.minStrike.isSome"),
 ("157c.limits-fixed", "no minimum price needed", OPT, "d.exercisePeriod.isSome ∧ d.minStrike.isSome", "d.exercisePeriod.isSome"),
 ("157c.limits-fixed", "the delegate may set its own limits", OPT, "d.minStrike.isSome ∧\n    d.limitsSetByDelegate = false", "d.minStrike.isSome"),
 ("157c.within-limits", "earlier grants by the delegate not counted", OPT, "d.usedBefore + g.shares ≤ m", "g.shares ≤ m"),
 ("157c.within-limits", "a grant before the delegate's period opens", OPT, "p.1 ≤ g.grantedOn ∧ g.grantedOn ≤ p.2", "g.grantedOn ≤ p.2"),
 ("157c.within-limits", "a grant after the delegate's period closes", OPT, "p.1 ≤ g.grantedOn ∧ g.grantedOn ≤ p.2", "p.1 ≤ g.grantedOn"),
 ("157c.within-limits", "exercise before the period opens", OPT, [("b.1 ≤ a.1 ∧ ∀ last", "True ∧ ∀ last"), ("exact h ⟨Int.le_refl _, fun", "exact h ⟨trivial, fun")], None),
 ("157c.within-limits", "exercise after the period closes", OPT, "Inside g.exercise (p.1, some p.2)", "Inside g.exercise (p.1, none)"),
("157c.within-limits", "a right without a last day fits any period", OPT, [("∃ d ∈ a.2, d ≤ last", "∀ d ∈ a.2, d ≤ last"), ("fun d hd => ⟨d, hd, Int.le_refl _⟩⟩", "fun d hd e he => by cases Option.mem_unique hd he; exact Int.le_refl _⟩")], None),
 ("157c.within-limits", "one unit below the minimum price", OPT, "∀ m ∈ d.minStrike, m ≤ g.strike", "∀ m ∈ d.minStrike, m ≤ g.strike + 1"),
 ("157c.option-price", "one unit below the lowest price for the options", "GovLean/US/DE/DGCL/Options.lean",
  "∀ m ∈ d.minOptionPrice, m ≤ g.optionPrice", "∀ m ∈ d.minOptionPrice, m ≤ g.optionPrice + 1"),
 ("157c.option-price", "the lowest price itself is refused", "GovLean/US/DE/DGCL/Options.lean",
  "∀ m ∈ d.minOptionPrice, m ≤ g.optionPrice", "∀ m ∈ d.minOptionPrice, m < g.optionPrice"),
 ("157c.no-self-grant", "the delegate may grant to itself", OPT, "d.delegate ≠ g.recipient", "d.delegate ≠ g.recipient ∨ True"),
("157c.no-self-grant", "a grant to a member of the committee goes unnoticed", OPT, "(g.delegation.isSome → g.recipientInBody = some false)", "True"),
("157c.no-self-grant", "not knowing whether the recipient sits on the committee is a yes", OPT, "g.recipientInBody = some false)", "g.recipientInBody ≠ some true)"),
("157c.no-self-grant", "asked for although nobody was delegated", OPT, "(g.delegation.isSome → g.recipientInBody = some false)", "g.recipientInBody = some false"),
 ("157e.par", "one unit below par", OPT, "p ≤ g.strike ∧ ∀ d", "p ≤ g.strike + 1 ∧ ∀ d"),
 ("157e.par", "the delegate's minimum may be below par", OPT, "p ≤ g.strike ∧ ∀ d ∈ g.delegation, ∀ m ∈ d.minStrike, p ≤ m", "p ≤ g.strike"),
("157e.par", "treasury shares may not go below par", OPT, "whenKnown (·.treasury.map (!·))", "whenKnown (fun _ => some true)"),
("157e.par", "where the shares come from does not matter", OPT, "whenKnown (·.treasury.map (!·))", "whenKnown (fun _ => some false)"),
("157e.par", "not knowing where the shares come from is a breach", OPT, "whenKnown (·.treasury.map (!·))", "whenKnown (fun g => some (g.treasury != some true))"),
 ("157.enough-shares", "shares promised to others not counted", OPT, "g.alreadyIssued + g.committed + g.shares ≤ g.authorized", "g.alreadyIssued + g.shares ≤ g.authorized"),
 ("157.enough-shares", "a shortfall is a breach", OPT, "(·.EnoughShares)", "(·.EnoughShares) (fun g => ¬ g.EnoughShares) (fun _ h h' => h h')"),
("157.enough-shares", "unissued shares needed although the company delivers its own", OPT, "if g.treasury = some true then ∃", "if g.treasury = some true ∧ g.alreadyIssued + g.committed + g.shares ≤ g.authorized then ∃"),
("157.enough-shares", "one of its own shares too few", OPT, "∃ n ∈ g.treasuryHeld, g.shares ≤ n", "∃ n ∈ g.treasuryHeld, g.shares ≤ n + 1"),
("157.enough-shares", "nobody asks how many shares it holds", OPT, "∃ n ∈ g.treasuryHeld, g.shares ≤ n", "∀ n ∈ g.treasuryHeld, g.shares ≤ n"),
 ("composition", "options: board rules left out", OPT, "boardRules.map (·.on OptionGrant.board) ++ optionCore", "optionCore"),

 # ---- §141(k): removing a director
 ("141k.majority", "half the votes are enough", REM, "(Threshold.majority : Threshold .outstanding).Met p.yes p.out", "(Threshold.atLeast 1 2 : Threshold .outstanding).Met p.yes p.out"),
 ("141k.majority", "a majority of those present is enough", REM, "(Threshold.majority : Threshold .outstanding).Met p.yes p.out", "(Threshold.majority : Threshold .present).Met p.yes p.present"),
 ("141k.majority", "more votes than exist are accepted", REM, "p.WF ∧ (Threshold.majority", "(Threshold.majority"),
 ("141k.majority", "everyone votes on a director elected by one class", REM, "| some false, some c => [c]", "| some false, some _ => [r.poll]"),
 ("141k.majority", "with cause unsettled only the whole vote counts", REM, "| none, some c => [r.poll, c]", "| none, some _ => [r.poll]"),
 ("141k.cause", "staggered terms make no difference", REM, "(fun r => r.cause = some true ∨ r.classified = false ∨ r.charterAllowsWithoutCause = true)\n    (fun r => r.cause = some false ∧ r.classified = true ∧ r.charterAllowsWithoutCause = false)\n    (fun _ ⟨h1, h2, h3⟩ h => by simp [h1, h2, h3] at h)", "(fun _ => True)"),
 ("141k.cause", "claiming cause is enough", REM, "(fun r => r.cause = some true ∨ r.classified = false", "(fun r => r.cause ≠ some false ∨ r.classified = false"),
 ("141k.cause", "a charter that allows removal without cause is ignored", REM, "r.classified = false ∨ r.charterAllowsWithoutCause = true)\n    (fun r => r.cause = some false ∧ r.classified = true ∧ r.charterAllowsWithoutCause = false)\n    (fun _ ⟨h1, h2, h3⟩ h => by simp [h1, h2, h3] at h)", "r.classified = false)\n    (fun r => r.cause = some false ∧ r.classified = true)\n    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)"),
 ("141k.cumulative", "one seat fewer than there are", REM, "| .meeting _ => p.no * (n + 1) ≤ p.yes + p.no", "| .meeting _ => p.no * n ≤ p.yes + p.no"),
 ("141k.cumulative", "a full turnout is assumed", REM, "p.no * (n + 1) ≤ p.yes + p.no", "p.no * (n + 1) ≤ p.outstanding"),
 ("141k.cumulative", "never a breach", REM, "| .meeting _ => p.outstanding < p.no * (n + 1) ∧ p.yes + p.no < p.no * (n + 1)", "| .meeting _ => False"),
 ("141k.cumulative", "holders who did not sign a consent are ignored", REM, "| .consent _ => (p.outstanding - p.yes) * (n + 1) ≤ p.outstanding", "| .consent _ => True"),
 ("141k.cumulative", "protects a director removed for cause", REM, "(fun r => r.cause = some true ∨ ∀ n ∈", "(fun r => r.cause ≠ r.cause ∨ ∀ n ∈"),
 ("102b4.removal-vote", "the charter's greater vote is ignored", REM, "(fun r => ∀ p ∈ r.polls, AlsoMeets r.charterVote p.yes p.out)\n    (fun r => ∀ p ∈ r.polls, ¬ AlsoMeets r.charterVote p.yes p.out)\n", "(fun _ => True) (fun _ => False)\n"),
 ("composition", "removal: meeting rules left out", REM, "  meetingRules.map (·.onSome (·.route.meeting?)) ++ consentRules", "  consentRules"),
 ("composition", "removal: consent rules left out", REM, " ++ consentRules.map (·.onSome (·.route.consent?)) ++ removalCore", " ++ removalCore"),

 # ---- core
 ("core", "calendar: century years treated as leap years", DAY,
  "let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy\n  ⟨era", "let doe := yoe * 365 + yoe / 4 + doy\n  ⟨era"),
 ("core", "calendar: day counts reversed", DAY, "Int := b.n - a.n", "Int := a.n - b.n"),
 ("core", "calendar: window has no upper limit", DAY,
  "Prop := lo ≤ d.until target ∧ d.until target ≤ hi", "Prop := lo ≤ d.until target ∧ (d.until target ≤ hi ∨ True)"),
 ("core", "votes: abstentions are not present", VOTE,
  "def presentN (p : Poll) : Nat := p.yes + p.no + p.abstain", "def presentN (p : Poll) : Nat := p.yes + p.no + 0 * p.abstain"),
 ("core", "votes: a fraction with denominator 0 is met", VOTE,
  "  0 < t.den ∧ if t.strict", "  if t.strict"),
 ("core", "checker: only the first open question is reported", RULE,
  "  | [], g => .deferToCounsel g", "  | [], g => .deferToCounsel (g.take 1)"),
 ("core", "checker: a breach found by a decidable rule is only a question", RULE,
  "  eval a := if p a then .ok else .broken", "  eval a := if p a then .ok else .gap"),
 ("core", "checker: an attested 'no' is only a question", RULE,
  "    | some false => .broken\n    | none => .gap", "    | some false => .gap\n    | none => .gap"),
 ("core", "checker: a three-way rule never reports a breach", RULE,
  "  eval a := if p a then .ok else if q a then .broken else .gap", "  eval a := if p a then .ok else .gap"),
 # ---- §109(b): the text of the bylaws
 ('109b.removal-vote', 'a charter clause excuses a vote below a majority', BYL,
  '(b.RemovalRaised ∧ b.removalVoteInCharter = some true)', '(b.removalVoteInCharter = some true)'),
 ('109b.removal-vote', 'a two-thirds vote passes whatever the charter says', BYL,
  '(b.RemovalRaised ∧ b.removalVoteInCharter = some true)', 'b.RemovalRaised'),
 ('109b.removal-vote', 'half the shares counts as a raised vote', BYL,
  't.den < 2 * t.num ∧ t.num ≤ t.den', 't.den ≤ 2 * t.num ∧ t.num ≤ t.den'),
 ('109b.removal-vote', 'more than all the shares accepted', BYL,
  't.den < 2 * t.num ∧ t.num ≤ t.den', 't.den < 2 * t.num'),
 ('109b.removal-vote', 'all the shares rejected', BYL,
  't.den < 2 * t.num ∧ t.num ≤ t.den', 't.den < 2 * t.num ∧ t.num < t.den'),
 ('109b.removal-vote', 'an unknown charter is a breach', BYL,
  '(¬ b.RemovalRaised ∨ b.removalVoteInCharter = some false)', '(¬ b.RemovalRaised ∨ b.removalVoteInCharter ≠ some true)'),
 ('109b.consent-barred', 'the bylaws alone may bar consents', BYL,
  'b.consentBarred = false ∨ b.consentBarredInCharter = some true', 'b.consentBarred = false ∨ b.consentBarredInCharter ≠ none'),
 ('109b.consent-barred', 'an unknown charter is a breach', BYL,
  'b.consentBarred = true ∧ b.consentBarredInCharter = some false', 'b.consentBarred = true ∧ b.consentBarredInCharter ≠ some true'),
 ('109b.fees', 'fee shifting accepted', BYL,
  '(·.shiftsFees = false)', '(fun _ => True)'),
 ('109b.board-quorum', 'no floor for a quorum of those in office', BYL,
  '| .ofInOffice _ floor => floor = true', '| .ofInOffice _ _ => True'),
 ('109b.board-quorum', 'floor of all seats lowered', BYL,
  '| .ofSeats t => 0 < t.den ∧ t.den ≤ 3 * t.num', '| .ofSeats t => 0 < t.den ∧ t.den ≤ 4 * t.num'),
 ('109b.board-quorum', 'zero denominator accepted', BYL,
  '| .ofSeats t => 0 < t.den ∧ t.den ≤ 3 * t.num', '| .ofSeats t => t.den ≤ 3 * t.num'),
 ('109b.board-quorum-kept', 'acting without a quorum accepted', BYL,
  '(·.boardActsWithoutQuorum = false)', '(fun _ => True)'),
 ('109b.board-quorum-kept', 'acting without a quorum surely wrong', BYL,
  '(·.boardActsWithoutQuorum = false)', '(·.boardActsWithoutQuorum = false) (·.boardActsWithoutQuorum = true) (fun _ h h\' => by simp [h] at h\')'),
 ('109b.board-consent', 'consent of fewer directors accepted', BYL,
  '(·.boardConsentByFewer = false)', '(fun _ => True)'),
 ('109b.quorum', 'quorum of the shares present accepted', BYL,
  'b.quorumOfThosePresent = false ∧ ∀ t ∈ b.stockholderQuorum', '∀ t ∈ b.stockholderQuorum'),
 ('109b.quorum', 'floor lowered', BYL,
  '∀ t ∈ b.stockholderQuorum, 0 < t.den ∧ t.den ≤ 3 * t.num', '∀ t ∈ b.stockholderQuorum, 0 < t.den ∧ t.den ≤ 4 * t.num'),
 ('109b.quorum', 'zero denominator accepted', BYL,
  '∀ t ∈ b.stockholderQuorum, 0 < t.den ∧ t.den ≤ 3 * t.num', '∀ t ∈ b.stockholderQuorum, t.den ≤ 3 * t.num'),
 ('109b.notice', 'nine days accepted', BYL,
  '10 ≤ n.1 ∧ n.2 ≤ 60', '9 ≤ n.1 ∧ n.2 ≤ 60'),
 ('109b.notice', '61 days accepted', BYL,
  '10 ≤ n.1 ∧ n.2 ≤ 60', '10 ≤ n.1 ∧ n.2 ≤ 61'),
 ('109b.adjournment', '31 days accepted', BYL,
  'd ≤ 30', 'd ≤ 31'),
 ('109b.adjournment', '30 days rejected', BYL,
  'd ≤ 30', 'd ≤ 29'),
 ('109b.record-date', 'nine days accepted', BYL,
  '10 ≤ r.1 ∧ r.2 ≤ 60', '9 ≤ r.1 ∧ r.2 ≤ 60'),
 ('109b.record-date', '61 days accepted', BYL,
  '10 ≤ r.1 ∧ r.2 ≤ 60', '10 ≤ r.1 ∧ r.2 ≤ 61'),
 ('109b.amend', 'only the board may amend', BYL,
  '(·.onlyBoardAmends = false)', '(fun _ => True)'),
 ('109b.board-amends', 'the board may amend although the charter does not say so', BYL,
  'b.boardAmended = false ∨ b.boardAmendsInCharter = some true', 'b.boardAmended = false ∨ b.boardAmendsInCharter ≠ none'),
 ('109b.board-amends', 'an unknown charter is a breach', BYL,
  'b.boardAmended = true ∧ b.boardAmendsInCharter = some false', 'b.boardAmended = true ∧ b.boardAmendsInCharter ≠ some true'),
 ("109b.consents-wait", "a bylaw can make consents wait", BYL, "(fun b => b.consentsWait = true ∧ b.consentsWaitInCharter = some false)\n    (by rintro b ⟨h, h'⟩ (h1 | h1) <;> simp_all)", ""),
 ("109b.consents-wait", "an unread charter is read as silent", BYL, "(fun b => b.consentsWait = false ∨ b.consentsWaitInCharter = some true)", "(fun b => b.consentsWait = false ∨ b.consentsWaitInCharter ≠ some false)"),
 ('109b.exculpation', 'a bylaw alone frees directors', BYL,
  'b.exculpates = false ∨ b.exculpatesInCharter = some true', 'b.exculpates = false ∨ b.exculpatesInCharter ≠ none'),
 ('109b.exculpation', 'an unknown charter is a breach', BYL,
  'b.exculpates = true ∧ b.exculpatesInCharter = some false', 'b.exculpates = true ∧ b.exculpatesInCharter ≠ some true'),
 # ---- charter, bylaws and statute compared
 ("core", "a lower text prevails", "GovLean/Core/Source.lean",
  "match s.says q with\n    | some x => some x\n    | none => governs rest q", "match governs rest q with\n    | some x => some x\n    | none => s.says q"),
 ("102b1.lawful", "a charter may let a minority remove a director", DOC,
  "if ¬ MajorityOfAll p then some false", "if ¬ MajorityOfAll p then none"),
 ("102b1.lawful", "any majority overrides a charter that asks for more", DOC,
  "else if p.yes = p.outstanding ∧ (c = true ∨ yearly = some true) then", "else if (c = true ∨ yearly = some true) then"),
 ("102b1.lawful", "a for-cause clause is accepted with yearly elections", DOC,
  "p.yes = p.outstanding ∧ (c = true ∨ yearly = some true) then", "p.yes = p.outstanding ∧ c = true then"),
 ("102b1.lawful", "a for-cause clause is refused whatever the board", DOC,
  "p.yes = p.outstanding ∧ (c = true ∨ yearly = some true) then", "p.yes = p.outstanding then"),
 ('102b1.lawful', 'a charter may stop the board from calling a meeting', 'GovLean/US/DE/DGCL/Documents.lean', '| some ch => if ch.special.board = some false ∨ .special ∈ ch.unclear then none else some true', '| some _ => some true'),
 ("102b1.lawful", "a charter may take the bylaws away from the stockholders", DOC,
  "if 0 < p.yes ∧ p.yes = p.outstanding then some true else none", "none"),
 ("102b1.lawful", "unknown board structure ignored", DOC,
  "c.unclear = [] ∧ ¬ d.needsYearly c", "c.unclear = []"),
 ("102b1.lawful", "words that yield to the law ignored in a charter", DOC,
  "(d.charterText (·.yieldsToLaw))", "(d.charterText (fun _ => []))"),
 ("109b.lawful", "bylaws may ask for a larger vote to remove", DOC,
  "if ch.removal.vote.all (fun v => decide (v.Met p)) then some true else none", "none"),
 ("109b.lawful", "a larger vote in the charter does not cover the bylaws", DOC,
  "if ch.removal.vote.all (fun v => decide (v.Met p)) then some true else none", "some true"),
 ("109b.lawful", "cumulative voting ignored", DOC,
  "(yearly = some true ∧ ch.cumulative ≠ some true)", "yearly = some true"),
 ("109b.lawful", "bylaws alone may allow removal without cause from a classified board", DOC,
  "yearly = some false ∧ ch.removal.withoutCause ≠ some true then", "yearly = some false ∧ ch.removal.withoutCause = some false then"),
 ("109b.lawful", "a charter that allows removal without cause is ignored", DOC,
  "yearly = some false ∧ ch.removal.withoutCause ≠ some true then", "yearly = some false then"),
 ("109b.lawful", "bylaws alone may bar consents", DOC,
  "if ch.consent = some false ∨ .consent ∈ ch.unclear then none else some true", "none"),
 ("109b.lawful", "a consent ban in the charter does not cover the bylaws", DOC,
  "if ch.consent = some false ∨ .consent ∈ ch.unclear then none else some true", "some true"),
 ("109b.lawful", "the board may change bylaws without the charter", DOC,
  "if ch.boardAmends = some true ∨ .boardAmends ∈ ch.unclear then none else some false", "none"),
 ("109b.lawful", "the board may never change bylaws", DOC,
  "if ch.boardAmends = some true ∨ .boardAmends ∈ ch.unclear then none else some false", "some false"),
 ("109b.lawful", "words that yield to the law ignored", DOC,
  "((d.bylaws.without d.bylaws.yieldsToLaw)", "((d.bylaws)"),
 ("109b.lawful", "words that yield to the charter save a clause from the statute", DOC,
  "((d.bylaws.without d.bylaws.yieldsToLaw)", "((d.bylaws.without (d.bylaws.yieldsToLaw ++ d.bylaws.yieldsToCharter))"),
 ("109b.lawful", "an unread charter passes", DOC,
  "d.statuteVsBylaws = [] ∧ d.charter ≠ none ∧", "d.statuteVsBylaws = [] ∧"),
 ("109b.lawful", "the bylaws decide how the board is elected", DOC,
  "governs ((d.charter.toList.map (Document.source \"charter\")) ++ [d.bylaws.source \"bylaws\"]) .yearly",
  "governs ([d.bylaws.source \"bylaws\"] ++ (d.charter.toList.map (Document.source \"charter\"))) .yearly"),
 ("109b.charter", "words that yield to the charter ignored", DOC,
  [("(d.bylaws.without d.bylaws.yieldsToCharter).source", "d.bylaws.source"),
   ("then .ok else .gap\n  sound d h", "then .ok else .ok\n  sound d h")], None),
 ('109b.charter', 'no attendance below 100 %', 'GovLean/US/DE/DGCL/Documents.lean', '[(total * 6 / 10, 0), (total * 6 / 10, total / 10), (total, 0)]', '[(total, 0)]'),
 ('109b.charter', 'nobody abstains', 'GovLean/US/DE/DGCL/Documents.lean', '[(total * 6 / 10, 0), (total * 6 / 10, total / 10), (total, 0)]', '[(total * 6 / 10, 0), (total, 0)]'),
 ("109b.charter", "holdings not tried", DOC, "holdings.eraseDups.map", "([] : List Nat).map"),
 ("109b.charter", "yearly elections not tried", DOC, "[.withoutCause, .yearly, .consent,", "[.withoutCause, .consent,"),
 ("109b.charter", "consents not tried", DOC, "[.withoutCause, .yearly, .consent,", "[.withoutCause, .yearly,"),
 ("109b.charter", "the chair not tried", DOC, " .special .chair,", ""),
 ("109b.charter", "the CEO not tried", DOC, " .special .ceo,", ""),
 ("109b.charter", "the president not tried", DOC, ", .special .president]", "]"),
 ('109b.charter', 'vacancies not tried', 'GovLean/US/DE/DGCL/Documents.lean', '++ [.stockholdersFill, .cumulative]', '++ [.cumulative]'),
 ("109b.charter", "the board's power over the bylaws not tried", DOC, "    ++ [.boardAmends] ++", "    ++"),
 ("109b.charter", "the vote on the bylaws not tried", DOC, " ++ amend.map .amended", ""),
 ("102b1.lawful", "an unclear charter clause passes", DOC, "c.unclear = [] ∧ ¬ d.needsYearly c", "¬ d.needsYearly c"),
 ("109b.lawful", "an unclear charter is read as silent on consents", DOC, "some false ∨ .consent ∈ ch.unclear then", "some false then"),
 ("109b.lawful", "an unclear charter is read as silent on the board's power", DOC, "some true ∨ .boardAmends ∈ ch.unclear then", "some true then"),
 ("109b.lawful", "an unclear charter is read as silent on removal", DOC, "if .removal ∈ ch.unclear then none\n        else if", "if"),
 ("109b.lawful", "the bylaws answer for an unclear charter on yearly elections", DOC, "if d.charter.any (.yearly ∈ ·.unclear) then none\n  else match", "match"),
 ("109b.lawful", "an unclear clause passes", DOC, "d.charter ≠ none ∧ d.Clear ∧ ¬", "d.charter ≠ none ∧ ¬"),
 ("109b.charter", "an unclear clause passes", DOC, [("if (d.charter ≠ none ∧ d.Clear) ∧ Agree", "if (d.charter ≠ none ∧ True) ∧ Agree"),
   ("by_cases h2 : (d.charter ≠ none ∧ d.Clear) ∧ Agree", "by_cases h2 : (d.charter ≠ none ∧ True) ∧ Agree")], None),
 ("109b.charter", "only the charter's unclear clauses count", DOC, "d.bylaws.unclear = [] ∧ ∀ c", "True ∧ ∀ c"),
 ("109b.charter", "only the bylaws' unclear clauses count", DOC, "∧ ∀ c ∈ d.charter, c.unclear = []\nderiving", "∧ ∀ c ∈ d.charter, True\nderiving"),
 ("109b.charter", "removal without cause not tried by itself", DOC, "[.withoutCause, .yearly, .consent,", "[.yearly, .consent,"),
 ("109b.lawful", "bylaws alone may open a classified board, if they state no vote", DOC,
  "else if yearly = some false ∧ ch.removal.withoutCause ≠ some true ∧ .removal ∉ ch.unclear then some false else none", "else none"),
 ("109b.lawful", "a charter that opens a classified board is ignored, if no vote is stated", DOC,
  "∧ ch.removal.withoutCause ≠ some true ∧ .removal ∉ ch.unclear", "∧ .removal ∉ ch.unclear"),
 ("109b.lawful", "an unclear charter is read as silent on removal without cause", DOC,
  "∧ ch.removal.withoutCause ≠ some true ∧ .removal ∉ ch.unclear", "∧ ch.removal.withoutCause ≠ some true"),
 ("109b.lawful", "the plain question on removal goes unanswered when the board is elected yearly", DOC,
  "      | some ch => if yearly = some true then some true\n        else if", "      | some ch => if"),
 ("109b.lawful", "the plain question on removal goes unanswered without a charter", DOC,
  "    | .withoutCause => if yearly = some true then some true else none\n", ""),
 ("102b1.lawful", "a board that no document divides into classes counts as unknown", DOC,
  "if d.charter ≠ none ∧ .yearly ∉ d.bylaws.unclear then some true else none", "none"),
 ("109b.lawful", "no classes assumed though nobody read the charter", DOC,
  "if d.charter ≠ none ∧ .yearly ∉ d.bylaws.unclear then some true", "if .yearly ∉ d.bylaws.unclear then some true"),
 ("102b1.lawful", "no classes assumed though the bylaws are unclear", DOC,
  "if d.charter ≠ none ∧ .yearly ∉ d.bylaws.unclear then some true", "if d.charter ≠ none then some true"),
 ("204b1.older-rules", "old rules for the board are ignored", "GovLean/US/DE/DGCL/S204.lean", "(·.metOlderBoardRules)", "(fun _ => some true)"),
 ("204d2.past-holders", "former holders need not be told", "GovLean/US/DE/DGCL/S204.lean", "(·.pastHoldersTold)", "(fun _ => some true)"),
 ('204d2.past-holders', 'asked of a consent too', 'GovLean/US/DE/DGCL/S204.lean', 'r.MustSubmit ∧ ∃ m ∈ r.meeting?, m.waivedByAll = false', 'r.MustSubmit ∧ ∀ m ∈ r.meeting?, m.waivedByAll = false'),
 ("204d2.past-holders", "asked although nobody votes", "GovLean/US/DE/DGCL/S204.lean", "(·.pastHoldersTold)).when (·.NoticeOwed)", "(·.pastHoldersTold))"),
 ("204d2.past-holders", "asked of a consent too", "GovLean/US/DE/DGCL/S204.lean", "r.MustSubmit ∧ ∃ m ∈ r.meeting?, m.waivedByAll = false", "r.MustSubmit"),
 ("204d2.past-holders", "asked even if everybody waived the notice", "GovLean/US/DE/DGCL/S204.lean",
  "∃ m ∈ r.meeting?, m.waivedByAll = false", "∃ _m ∈ r.meeting?, True"),
 ("204d1.recipients", "nobody asks whether present holders were told", "GovLean/US/DE/DGCL/S204.lean", "(·.presentHoldersTold)", "(fun _ => some true)"),
 ("204d3.contents", "nobody asks what the notice says", "GovLean/US/DE/DGCL/S204.lean", "(·.noticeComplete)", "(fun _ => some true)"),
 ("204d4c.takeover-vote", "a written consent will do", "GovLean/US/DE/DGCL/S204.lean",
  [("r.brokeTakeoverLaw = .no ∨ (r.brokeTakeoverLaw.Cured ∧ r.consent? = none)", "r.brokeTakeoverLaw = .no ∨ r.brokeTakeoverLaw.Cured"), ("(¬ r.brokeTakeoverLaw.Cured ∨ r.consent? ≠ none)", "¬ r.brokeTakeoverLaw.Cured"), ("rintro r ⟨_, h2, h3⟩ (h | ⟨h, h'⟩) <;> simp_all)).when (·.noValidStock = false)\n]", "rintro r ⟨_, h2, h3⟩ (h | h) <;> simp_all)).when (·.noValidStock = false)\n]")], None),
 ("204d4c.takeover-vote", "an unknown takeover is a certain breach", "GovLean/US/DE/DGCL/S204.lean",
  "r.brokeTakeoverLaw ≠ .unknown ∧ r.brokeTakeoverLaw ≠ .no ∧", "r.brokeTakeoverLaw ≠ .no ∧ r.brokeTakeoverLaw ≠ .no ∧"),
 ("204d4b.election", "a plurality is enough", "GovLean/US/DE/DGCL/S204.lean", "(Threshold.majority : Threshold .present).Met p.yes p.present", "0 < p.yes"),
 ("204d4b.election", "half is enough", "GovLean/US/DE/DGCL/S204.lean", "(Threshold.majority : Threshold .present)", "(Threshold.atLeast 1 2 : Threshold .present)"),
 ("204d4b.election", "by consent, those who signed are the whole", "GovLean/US/DE/DGCL/S204.lean", "if r.consent?.isSome then (Threshold.majority : Threshold .outstanding).Met p.yes p.out\n    else ", ""),
 ("204d4b.election", "a class without shares must vote", "GovLean/US/DE/DGCL/S204.lean", "p.outstanding = 0 ∨ ", ""),
 ("204d4b.election", "asked of every act", "GovLean/US/DE/DGCL/S204.lean", "r.ofDirectorElection = true ∧ r.MustSubmit", "r.MustSubmit"),
 ("109b.removal-cause", "classes not needed", "GovLean/US/DE/DGCL/Bylaws.lean", "b.classified = some true ∧ b.charterAllows", "b.charterAllows"),
 ("109b.removal-cause", "the charter is not asked", "GovLean/US/DE/DGCL/Bylaws.lean", " ∧ b.charterAllowsWithoutCause = some false", ""),
 ("109b.removal-cause", "an unknown board structure is a breach", "GovLean/US/DE/DGCL/Bylaws.lean", "b.classified = some false ∨", "b.classified ≠ some true ∨"),
 ("109b.removal-cause", "a charter that allows it is only a question", "GovLean/US/DE/DGCL/Bylaws.lean", " ∨ b.charterAllowsWithoutCause = some true", ""),
 ("109b.subject", "a bylaw may be about anything", "GovLean/US/DE/DGCL/Bylaws.lean", "(·.aboutCompany)", "(fun _ => some true)"),
 ("109b.consent-days", "61 days is only a question", "GovLean/US/DE/DGCL/Bylaws.lean", "60 < d ∨", "61 < d ∨"),
 ("109b.consent-days", "59 days is enough", "GovLean/US/DE/DGCL/Bylaws.lean", "d = 60 ∨", "59 ≤ d ∧ d ≤ 60 ∨"),
 ("109b.consent-days", "the charter may not shorten it", "GovLean/US/DE/DGCL/Bylaws.lean", " ∨ (d < 60 ∧ b.consentDaysInCharter = some true)", ""),
 ("109b.consent-days", "an unknown charter is a breach", "GovLean/US/DE/DGCL/Bylaws.lean", "b.consentDaysInCharter = some false", "b.consentDaysInCharter ≠ some true"),
 ("109b.low-quorum", "the charter is not asked", "GovLean/US/DE/DGCL/Bylaws.lean", ") ∨ b.charterForbidsLowQuorum = some false", ") ∨ True"),
 ("109b.low-quorum", "an unknown charter is a breach", "GovLean/US/DE/DGCL/Bylaws.lean", "b.charterForbidsLowQuorum = some true", "b.charterForbidsLowQuorum ≠ some false"),
 ("109b.low-quorum", "half is a majority", "GovLean/US/DE/DGCL/Bylaws.lean", "else t.den < 2 * t.num", "else t.den ≤ 2 * t.num"),
 ("109b.low-quorum", "more than half is low", "GovLean/US/DE/DGCL/Bylaws.lean", "t.den ≤ 2 * t.num else", "t.den < 2 * t.num else"),
 ("109b.low-quorum", "a part of those in office is a majority", "GovLean/US/DE/DGCL/Bylaws.lean", "| .ofInOffice .. => False", "| .ofInOffice .. => True"),
 ("152b.no-self-issue", "a member of the body is no question", "GovLean/US/DE/DGCL/Issuance.lean", "i.NotSelf ∧ (i.delegation.isSome → i.recipientInBody = some false)", "i.NotSelf"),
 ("152b.no-self-issue", "asked without a delegation", "GovLean/US/DE/DGCL/Issuance.lean", "(i.delegation.isSome → i.recipientInBody = some false)", "(i.recipientInBody = some false)"),
 ("251c.order", "an unknown ratification counts as none", "GovLean/US/DE/DGCL/S251.lean", "(¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective = some false)", "(¬ a.resolved ≤ a.route.day ∧ a.ratifiedBeforeEffective ≠ some true)"),
 ('251f.advisable', 'an unknown ratification counts as none', 'GovLean/US/DE/DGCL/S251.lean', '(fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective = some false)', '(fun m => (m.declaresAdvisable = false ∨ ¬ m.resolved ≤ m.filed) ∧ m.ratifiedBeforeEffective ≠ some true)'),
 ("211b.in-order", "any meeting will do", "GovLean/US/DE/DGCL/Elections.lean", "(·.meetingInOrder)", "(fun _ => some true)"),
]

NOT_RULES = {"core", "composition"}  # mutants of what all rules share


def mutants():
    """Each mutant as (rule, what, file, [(old, new), ...]). Those of the newer files are in scripts/mutants/*.py, as plain lists."""
    more = [m for p in sorted((ROOT / "scripts/mutants").glob("*.py")) for m in ast.literal_eval(p.read_text())]
    return [(rule, what, f, old if isinstance(old, list) else [(old, new)]) for rule, what, f, old, new in MUTANTS + more]


def lean_files(root):
    return {str(p.relative_to(root)): p.read_text() for d in EVERYTHING for p in (root / d).rglob("*.lean")}


def changed_mutants(since):
    now = mutants()
    with tempfile.TemporaryDirectory(prefix="govlean-before-") as before:
        archive = subprocess.run(["git", "archive", since], cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout
        subprocess.run(["tar", "-x", "-C", before], input=archive, check=True)
        before = pathlib.Path(before)
        old, new = lean_files(before), lean_files(ROOT)
        old_mutants = runpy.run_path(str(before / "scripts/mutate.py"))["mutants"]()
    affected = changed_rules(old, new, {m[0] for m in now} | set(spec_rules()))
    files = {f for f in new if new[f] != old.get(f)}
    return [m for m in now if m[0] in affected or m not in old_mutants or (m[0] in NOT_RULES and m[2] in files)]


def target(f):
    """What to build to test a file, one step after the other until one fails: its own tests if it has some (faster, and
    stricter), otherwise the tests that notice most errors, then everything."""
    name = pathlib.Path(f).stem
    own_tests = f.startswith(D) and (ROOT / f"Tests/Unit/{name}.lean").exists() and name != "Documents"
    return [[f"Tests.Unit.{name}"]] if own_tests else [NOTICE_MOST, EVERYTHING]


def spec_rules():
    return re.findall(r"^\| `([^`]+)` \|", (ROOT / "SPEC.md").read_text(), re.M)


def build(copy, what=EVERYTHING):
    r = subprocess.run(["lake", "build", *what], cwd=copy, capture_output=True, text=True, timeout=1800)
    out = r.stdout + r.stderr
    files = sorted({m.split("/")[-1] for m in re.findall(r"error: (\S+?\.lean):\d+", out)})
    return r.returncode == 0, files


def run(m, copies):
    rule, what, f, edits = m
    copy = copies.get()
    try:
        p = copy / f
        src = p.read_text()
        new = src
        for old, rep in edits:
            if new.count(old) != 1:
                return m, "stale", f"text found {new.count(old)} times in {f}"
            new = new.replace(old, rep)
        p.write_text(new)
        try:
            for step in target(f):
                ok, files = build(copy, step)
                if not ok:
                    break
        finally:
            p.write_text(src)
        return (m, "survived", "") if ok else (m, "killed", ", ".join(files) or "build error")
    finally:
        copies.put(copy)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("-j", type=int, default=4, help="builds to run at a time (default 4)")
    ap.add_argument("-k", default="", help="only mutants whose rule, description or file contains this text")
    ap.add_argument("--list", action="store_true", help="print the mutants and exit")
    ap.add_argument("--changed", nargs="?", const="HEAD", metavar="COMMIT", help="only mutants that a change since this commit affects (default: the last one)")
    a = ap.parse_args()

    todo = [m for m in (changed_mutants(a.changed) if a.changed else mutants()) if any(a.k in x for x in m[:3])]
    if a.list:
        for rule, what, f, _ in todo:
            print(f"{rule:24} {what}  [{f.split('/')[-1]}]")
        return 0

    print(f"{len(todo)} mutants to run", flush=True)
    covered = {m[0] for m in mutants()}
    unmutated = [r for r in spec_rules() if r not in covered]
    unknown = sorted(covered - set(spec_rules()) - NOT_RULES)

    tmp = pathlib.Path(tempfile.mkdtemp(prefix="govlean-mutate-"))
    try:
        copies = queue.Queue()
        for i in range(min(a.j, len(todo))):
            c = tmp / str(i)
            shutil.copytree(ROOT, c, symlinks=True, ignore=shutil.ignore_patterns("sources", ".git", "__pycache__", ".cache"))
            ok, files = build(c)
            if not ok:
                print("the unmodified project does not build:", ", ".join(files), file=sys.stderr)
                return 2
            copies.put(c)
        results = []
        with cf.ThreadPoolExecutor(a.j) as ex:
            for m, status, detail in ex.map(lambda m: run(m, copies), todo):
                results.append((m, status, detail))
                print(f"{status:9} {m[0]:24} {m[1]}" + (f"  [{detail}]" if detail else ""), flush=True)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    n = {s: sum(1 for _, t, _ in results if t == s) for s in ("killed", "survived", "stale")}
    print(f"\n{len(results)} mutants: {n['killed']} killed, {n['survived']} survived, {n['stale']} stale")
    bad = n["survived"] + n["stale"]
    if n["survived"]:
        print("\nWrong rules that no test or proof noticed:")
        for m, t, _ in results:
            if t == "survived":
                print(f"  {m[0]}: {m[1]}  ({m[2]})")
    if n["stale"]:
        print("\nMutants to update, because the rule's text changed:")
        for m, t, d in results:
            if t == "stale":
                print(f"  {m[0]}: {m[1]}  ({d})")
    if not a.k:
        if unmutated:
            print("\nRules in SPEC.md with no mutant:", ", ".join(unmutated)); bad += 1
        if unknown:
            print("\nMutants for rules that are not in SPEC.md:", ", ".join(unknown)); bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
