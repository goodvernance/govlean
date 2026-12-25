import GovLean.US.DE.DGCL.Meetings

/-!
# §§113, 115, 202, 204, 205, 211 to 213, 217 to 220, 222 to 233: the holders of shares

Selling shares, voting by proxy, voting together, asking for the books, and how stockholders are called, listed and
notified. `Meetings.lean` has the notice period, the record date, the quorum and the time limit for consents.

Outside this file: securities law, contracts beyond what these sections say about them, nonstock corporations, and what a
court does once it has the case. A rule about going to court says who may apply and when, not who wins.
-/

namespace GovLean.US.DE

/-! ## §202: restricting the sale of shares

"Can we stop an employee selling their shares?" -/

/-- Where the restriction is written down. -/
inductive RestrictionSource where
  /-- The certificate of incorporation, certificates of designations included. -/
  | charter
  | bylaws
  /-- An agreement among holders, or between holders and the corporation, such as a stock purchase agreement. -/
  | agreement
  /-- Anything else: a board resolution, a policy, an email. -/
  | somethingElse
deriving DecidableEq, Repr

inductive RestrictionKind where
  /-- (c)(1): the shares must first be offered to the corporation or to somebody else. `timeReasonable`: the time they
  have to decide is reasonable. If not, but a lawyer has judged the clause under (e), enter `another`. -/
  | firstOffer (timeReasonable : Option Bool)
  /-- (c)(2): somebody must buy the shares, under a buy-sell agreement. -/
  | buySell
  /-- (c)(3): the corporation or a class of holders must consent to the sale, approve the buyer, or approve how much one person or group may own. -/
  | consentNeeded
  /-- (c)(4): the holder must sell, or the shares move automatically. -/
  | forcedSale
  /-- (c)(5): no sale to designated persons, such as competitors, or no shares in their hands. `sensible`: the choice of persons is not manifestly
  unreasonable. If it is, but a lawyer has judged the clause under (e), enter `another`. -/
  | barredBuyers (sensible : Option Bool)
  /-- (e): any other kind, such as a ban on every sale, or a fixed limit on how much anybody may own. `lawful` is for a lawyer: the section does not say what is. -/
  | another (lawful : Option Bool)
deriving DecidableEq, Repr

/-- One restriction on selling shares, or on how many one person or group may own, held against one person who has shares or received them. -/
structure TransferRestriction where
  written : Bool
  source : RestrictionSource
  kind : RestrictionKind
  /-- Day the restriction was adopted or the agreement was signed. -/
  adoptedOn : Day
  /-- Day the corporation issued the shares. -/
  issuedOn : Day
  /-- The holder is party to an agreement with this restriction, or voted for it. Also true if the person they got the
  shares from had agreed. -/
  holderAgreed : Bool
  /-- It is noted conspicuously on the stock certificate or, for shares without one, in the notice of §151(f). `none`:
  there is a note, and nobody has decided whether it is conspicuous. -/
  noted : Option Bool
  /-- The person actually knew of the restriction when they acquired the shares. Someone who hears of it later is bound only by
  agreeing to it or voting for it, see `holderAgreed` (*Henry v. Phixios*, Del. Ch. 2017). -/
  known : Option Bool
  /-- It protects a tax advantage, or serves to comply with a law or keep an advantage under one (§202(d)). -/
  forTaxOrLaw : Bool := false
  /-- The purpose is reasonable. Only asked for what is not on the list of §202(c). -/
  purposeReasonable : Option Bool := none
deriving DecidableEq, Repr

namespace RestrictionKind
/-- The condition that (c) attaches to a kind that it lists, if any. -/
def condition : RestrictionKind → Option Bool
  | firstOffer t => t
  | barredBuyers s => s
  | _ => some true
/-- On the list of (c). A listed kind that fails its condition is off the list, but not forbidden: (e) may still allow it. -/
def Listed (k : RestrictionKind) : Prop := match k with | another _ => False | _ => k.condition ≠ some false
/-- Whether (e) allows a kind that is off the list. -/
def lawful : RestrictionKind → Option Bool
  | another l => l
  | _ => none
instance (k : RestrictionKind) : Decidable k.Listed := by unfold Listed; split <;> infer_instance
end RestrictionKind

def transferRestrictionRules : List (Rule TransferRestriction) := [
  .dec "202a.written" (dgcl "202" "(a)" "A written restriction or restrictions on the transfer or registration of transfer of a security of a corporation")
    "The restriction is in writing." (·.written = true),
  .split "202a.noted" (dgcl "202" "(a)"
      "a restriction, even though permitted by this section, is ineffective except against a person with actual knowledge of the restriction")
    "The restriction is noted conspicuously on the certificate or in the notice sent for shares without one, or the person knew of it."
    (fun r => r.noted = some true ∨ r.known = some true)
    (fun r => r.noted = some false ∧ r.known = some false)
    (by rintro r ⟨h1, h2⟩ (h | h) <;> simp_all),
  .dec "202b.source" (dgcl "202" "(b)"
      "may be imposed by the certificate of incorporation or by the bylaws or by an agreement among any number of security holders or among such holders and the corporation")
    "The restriction is in the charter, the bylaws or an agreement with the holders. A board resolution is not enough."
    (·.source ≠ .somethingElse),
  -- Shares issued after an agreement that their holder never joined: the section does not say whether it binds them.
  .split "202b.earlier-shares" (dgcl "202" "(b)"
      "No restrictions so imposed shall be binding with respect to securities issued prior to the adoption of the restriction unless the holders of the securities are parties to an agreement or voted in favor of the restriction.")
    "The restriction is older than the shares, or their holder agreed to it or voted for it."
    (fun r => r.holderAgreed = true ∨ (r.source ≠ .agreement ∧ r.adoptedOn ≤ r.issuedOn))
    (fun r => r.holderAgreed = false ∧ r.issuedOn < r.adoptedOn)
    (by
      rintro r ⟨h1, h2⟩ (h | ⟨_, h⟩)
      · simp [h1] at h
      · simp only [Day.lt_def, Day.le_def] at h2 h; omega),
  (Rule.attested "202c.kind" (dgcl "202" "(c)" "is permitted by this section if it:")
    "It is a kind the statute lists: first offer, buy-sell, consent, forced sale, or a sensible list of barred buyers."
    (·.kind.condition)).when (·.kind.Listed),
  (Rule.attested "202e.other-kind" (dgcl "202" "(e)" "Any other lawful restriction on transfer or registration of transfer of securities")
    "A restriction of another kind, such as a ban on every sale, is lawful." (·.kind.lawful)).when (¬ ·.kind.Listed)
]

/-- **A later rule never binds a holder who did not agree**, whatever it says and wherever it is written. -/
theorem later_restriction_never_binds {r : TransferRestriction} (h : r.holderAgreed = false) (hd : r.issuedOn < r.adoptedOn) :
    ∃ b, check transferRestrictionRules r = .defective b ∧ "202b.earlier-shares" ∈ b := by
  refine check_broken (r := transferRestrictionRules[3]) (List.getElem_mem _) ?_
  have hn : ¬ r.adoptedOn ≤ r.issuedOn := by simp only [Day.lt_def, Day.le_def] at *; omega
  simp [transferRestrictionRules, Rule.split, h, hd, hn]

/-! ## §212(b)-(e): proxies

"Can I vote with a proxy?" -/

/-- How long the proxy says it lasts. -/
inductive ProxyTerm where
  | silent
  | until (last : Day)
  /-- It lasts until something happens, or "indefinitely". -/
  | openEnded
deriving DecidableEq, Repr

inductive ProxyForm where
  /-- Signed on paper or electronically by the stockholder, or by an officer, director, employee or agent allowed to. The
  corporation can tell which stockholder gave it. -/
  | signed
  /-- Sent electronically. `showsHolder`: one can tell that the stockholder authorized it. -/
  | electronic (showsHolder : Bool)
  /-- Anything else, such as a proxy given by word of mouth. -/
  | another
deriving DecidableEq, Repr

/-- What was handed in: the document itself, or a copy of it. -/
inductive DocumentCopy where
  | original
  /-- A scan, a photo, a fax or another copy. `complete`: it shows the whole original, not only the page with the signature. -/
  | copy (complete : Option Bool)
deriving DecidableEq, Repr

def DocumentCopy.whole : DocumentCopy → Option Bool
  | original => some true
  | copy complete => complete

/-- Who owns the shares by the time the proxy is used. -/
inductive ProxyShares where
  | sameOwner
  /-- They were sold before the record date. `clearlyBound`: the proxy says, clearly, that it also binds a later owner.
  `buyerKnew`: the buyer knew of the proxy. -/
  | newOwner (clearlyBound buyerKnew : Option Bool)
deriving DecidableEq, Repr

/-- A proxy, on the day its holder votes with it or signs a consent under it. -/
structure ProxyVote where
  dated : Day
  votedOn : Day
  term : ProxyTerm
  form : ProxyForm
  /-- Whoever gave the proxy is a stockholder in the stock ledger on the record date, or was authorized by one. If the shares were sold since (see `shares`):
  was one on the day of the proxy. -/
  fromRecordHolder : Bool
  /-- Day the stockholder took the proxy back, also by giving a later one. -/
  revokedOn : Event := .never
  saysIrrevocable : Bool := false
  /-- The proxy is coupled with an interest that the law accepts: in the shares, or in the corporation generally (§212(e)). An
  office in the corporation can be such an interest, though whether it is enough in one case is for a lawyer. `none` also if the
  interest changed between the day the proxy was taken back and the day of the vote. -/
  interest : Option Bool := none
  shares : ProxyShares := .sameOwner
  /-- Leave it out only if the proxy itself was handed in, and not a copy of it. -/
  handedIn : DocumentCopy := .original
deriving DecidableEq, Repr

namespace ProxyVote
def InTerm (p : ProxyVote) : Prop :=
  match p.term with
  | .until last => p.votedOn ≤ last
  | _ => p.votedOn ≤ p.dated.addYears 3
def Expired (p : ProxyVote) : Prop := p.term ≠ .openEnded ∧ ¬ p.InTerm
instance (p : ProxyVote) : Decidable p.InTerm := by unfold InTerm; split <;> infer_instance
instance (p : ProxyVote) : Decidable p.Expired := by unfold Expired; infer_instance
end ProxyVote

def proxyRules : List (Rule ProxyVote) := [
  .dec "212b.given-first" (dgcl "212" "(b)" "may authorize another person or persons to act for such stockholder by proxy")
    "The proxy was given before the vote." (fun p => p.dated ≤ p.votedOn),
  -- After three years, whether open-ended words "provide for a longer period" is a question of interpretation.
  .split "212b.three-years" (dgcl "212" "(b)"
      "no such proxy shall be voted or acted upon after 3 years from its date, unless the proxy provides for a longer period")
    "The proxy was used within three years, or within the period that it states." (·.InTerm) (·.Expired)
    (fun _ h h' => h.2 h'),
  -- (c) lists ways that are always good enough, "without limiting" others.
  .split "212c.form" (dgcl "212" "(c)(2)"
      "any such transmission must either set forth or be submitted with information from which it can be determined that the transmission was authorized by the stockholder")
    "The proxy is signed, or was sent electronically in a way that shows the stockholder authorized it."
    (fun p => p.form = .signed ∨ p.form = .electronic true) (fun p => p.form = .electronic false)
    (by rintro p h (h' | h') <;> simp [h] at h'),
  -- Taken back on the day of the vote: what counts is which came first, and a day does not say.
  (Rule.split "212e.revoked" (dgcl "212" "(e)"
      "A duly executed proxy shall be irrevocable if it states that it is irrevocable and if, and only as long as, it is coupled with an interest sufficient in law to support an irrevocable power.")
    "The stockholder had not taken the proxy back, or could not: it says it is irrevocable and is backed by an interest."
    (fun p => (∀ d ∈ p.revokedOn.day?, p.votedOn < d) ∨ (p.saysIrrevocable = true ∧ p.interest = some true))
    (fun p => (∃ d ∈ p.revokedOn.day?, d < p.votedOn) ∧ (p.saysIrrevocable = false ∨ p.interest = some false))
    (by
      rintro p ⟨⟨d, hd, hlt⟩, h⟩ (h' | ⟨h1, h2⟩)
      · have := h' d hd
        simp only [Day.lt_def] at *; omega
      · rcases h with h | h <;> simp_all)).dated (fun p => if p.saysIrrevocable = true ∧ p.interest = some true then .never else p.revokedOn),
  .attested "212d.copy" (dgcl "212" "(d)" "shall be a complete reproduction of the entire original document")
    "A copy of a proxy counts only if it shows the whole original." (·.handedIn.whole),
  .dec "219c.ledger" (dgcl "219" "(c)"
      "The stock ledger shall be the only evidence as to who are the stockholders entitled by this section to examine the list required by this section or to vote in person or by proxy at any meeting of stockholders.")
    "The proxy comes from a stockholder in the stock ledger, not only from someone who owns the shares behind them."
    (·.fromRecordHolder = true)
]

/-! ## §§212(a), 217: counting the votes of one block of shares -/

/-- Votes counted for a block that must be cast together. -/
structure BlockCount where
  total : Nat
  yes : Nat
  no : Nat
deriving DecidableEq, Repr

namespace BlockCount
/-- `a` against `b` among those who decide: the winner takes the block, and a tie splits it in halves. -/
def Follows (c : BlockCount) (a b : Nat) : Prop :=
  if b < a then c.yes = c.total ∧ c.no = 0
  else if a < b then c.no = c.total ∧ c.yes = 0
  else if a = 0 then c.yes = 0 ∧ c.no = 0
  else c.yes = c.no ∧ c.yes + c.no = c.total
/-- In a tie, an odd vote or votes left out are open questions; more than half for one side is not. -/
def Departs (c : BlockCount) (a b : Nat) : Prop :=
  if a = b ∧ a ≠ 0 then c.total + 1 < 2 * c.yes ∨ c.total + 1 < 2 * c.no else ¬ c.Follows a b
instance (c : BlockCount) (a b : Nat) : Decidable (c.Follows a b) := by
  unfold Follows; repeat (first | infer_instance | split)
instance (c : BlockCount) (a b : Nat) : Decidable (c.Departs a b) := by
  unfold Departs; split <;> infer_instance
theorem Departs.not_follows {c : BlockCount} {a b : Nat} (h : c.Departs a b) : ¬ c.Follows a b := by
  unfold Departs at h
  split at h
  · next hab =>
    obtain ⟨rfl, h0⟩ := hab
    simp only [Follows, Nat.lt_irrefl, h0, ite_false]; omega
  · exact h
end BlockCount

/-- Pledged shares, for a loan say. -/
structure PledgedShares where
  /-- When the pledge was entered in the books of the corporation, the owner expressly gave the lender the vote. -/
  lenderEmpowered : Bool
  /-- The lender, or the lender's proxy, cast the votes that were counted. -/
  lenderVoted : Bool
  /-- The lender did so with a proxy from the owner. -/
  asOwnersProxy : Option Bool := none
deriving DecidableEq, Repr

/-- Shares in the names of several people. -/
structure CoOwnedShares where
  /-- Co-owners who voted for: heads, or interests if the instrument filed with the secretary shows unequal ones. -/
  yes : Nat
  /-- Co-owners who voted against, counted the same way. -/
  no : Nat
  /-- The secretary has written notice, with a copy of the instrument, that the co-owners agreed on another way. -/
  otherwiseAgreed : Bool := false
deriving DecidableEq, Repr

/-- The votes counted on one matter for the shares of one holder, before any court appoints somebody to break a tie. -/
structure HolderVote where
  shares : Nat
  /-- Votes per share under the charter, if it sets them. Fractions of a vote are not modeled. -/
  charterVotes : Option Nat := none
  /-- With cumulative voting (§214): how many directors this holder helps elect. Enter the votes for all candidates together. -/
  seats : Nat := 1
  yes : Nat
  no : Nat
  pledge : Option PledgedShares := none
  /-- Shares in the names of several people. With cumulative voting, leave this out if only one of them voted: that binds all, unless
  the secretary has written notice, with a copy of the instrument, that they agreed on another way. -/
  coOwners : Option CoOwnedShares := none
deriving DecidableEq, Repr

def HolderVote.count (h : HolderVote) : BlockCount := ⟨h.shares * h.charterVotes.getD 1 * h.seats, h.yes, h.no⟩

def holderVoteRules : List (Rule HolderVote) := [
  .dec "212a.votes" (dgcl "212" "(a)"
      "Unless otherwise provided in the certificate of incorporation and subject to § 213 of this title, each stockholder shall be entitled to 1 vote for each share of capital stock held by such stockholder.")
    "No more votes were counted than the shares carry: one each, unless the charter sets another number or cumulative voting."
    (fun h => h.count.yes + h.count.no ≤ h.count.total),
  (Rule.split "217a.pledge" (dgcl "217" "(a)"
      "Persons whose stock is pledged shall be entitled to vote, unless in the transfer by the pledgor on the books of the corporation such person has expressly empowered the pledgee to vote thereon")
    "The owner, or a proxy of the owner, voted the pledged shares, unless the books of the corporation give the vote to the lender."
    (fun h => ∀ p ∈ h.pledge, p.lenderVoted = p.lenderEmpowered ∨ (p.lenderVoted = true ∧ p.asOwnersProxy = some true))
    (fun h => ∃ p ∈ h.pledge, p.lenderVoted ≠ p.lenderEmpowered ∧ (p.lenderVoted = false ∨ p.asOwnersProxy = some false))
    (by
      rintro h ⟨p, hp, hne, hq⟩ h'
      rcases h' p hp with h' | ⟨h1, h2⟩
      · exact hne h'
      · rcases hq with hq | hq <;> simp_all)).when (fun h => 0 < h.yes + h.no),
  -- With cumulative voting, the total does not show for whom the votes were cast.
  .split "217b.co-owners" (dgcl "217" "(b)(2)" "If more than 1 vote, the act of the majority so voting binds all")
    "Shares with several owners were counted as most of those voting chose, and split in halves on a tie."
    (fun h => ∀ o ∈ h.coOwners, o.otherwiseAgreed = false ∧ h.seats = 1 ∧ h.count.Follows o.yes o.no)
    (fun h => ∃ o ∈ h.coOwners, o.otherwiseAgreed = false ∧ h.seats = 1 ∧ h.count.Departs o.yes o.no)
    (fun _ ⟨o, ho, _, _, hd⟩ h => hd.not_follows (h o ho).2.2)
]

/-! ## §§212(a), 242(b)(2), 251(c): who may vote, and clauses on votes -/

inductive VoteOccasion where
  | meetingOrConsent
  /-- Undoing a dissolution or restoring an expired charter (§311). -/
  | undoingDissolution
  /-- Ratifying a defective act (§204). -/
  | ratification
deriving DecidableEq, Repr

/-- May this person vote these shares in their own name? -/
structure VoterStanding where
  occasion : VoteOccasion
  /-- The person is the holder of record, in the stock ledger, on the day that counts: the record date or, for undoing a dissolution, the
  day the dissolution took effect or the charter expired. If the board fixed no record date for a meeting: the close of business on the day
  before the notice was given. -/
  holderOfRecord : Option Bool
  /-- The validity of these very shares is in doubt because of a defective act ("putative stock"). -/
  putative : Bool := false
  /-- These shares carry a vote on the matter. False for shares that belong to the company itself or to a company it controls (§160(c)), and for shares
  under appraisal once the deal has taken effect (§262(k), see `shares-under-appraisal`). -/
  carriesVote : Option Bool
  /-- The shares are pledged: they stand in a lender's name, or their owner gave them as security. Who votes is then left open (§217(a)). -/
  pledged : Bool := false
deriving DecidableEq, Repr

def voterStandingRules : List (Rule VoterStanding) := [
  (Rule.attested "219c.voter" (dgcl "219" "(c)" "The stock ledger shall be the only evidence as to who are the stockholders entitled by this section")
    "The person is in the stock ledger as holder on the record date. Someone who bought shares but is not recorded needs a proxy."
    (·.holderOfRecord)).when (fun v => v.occasion ≠ .undoingDissolution ∧ v.pledged = false),
  (Rule.attested "311a1.voter" (dgcl "311" "(a)(1)" "the term “stockholders” shall mean the stockholders of record on the date the dissolution became effective")
    "To undo a dissolution, those vote who held the shares on the day it took effect." (·.holderOfRecord)).when
    (fun v => v.occasion = .undoingDissolution ∧ v.pledged = false),
  .split "217a.pledged" (dgcl "217" "(a)" "Persons whose stock is pledged shall be entitled to vote, unless in the transfer by the pledgor on the books of the corporation such person has expressly empowered the pledgee to vote thereon")
    "The shares are not pledged. If they are, the owner or the lender votes, depending on how they were transferred."
    (·.pledged = false),
  .split "204d5.putative" (dgcl "204" "(d)(5)" "shall neither be entitled to vote nor counted for quorum purposes in any vote to ratify any defective corporate act")
    "Shares whose validity is in doubt do not vote on a ratification. For other votes this is left open."
    (·.putative = false) (fun v => v.putative = true ∧ v.occasion = .ratification) (fun _ ⟨h, _⟩ h' => by simp [h] at h'),
  .attested "212a.carries-vote" (dgcl "212" "(a)" "each stockholder shall be entitled to 1 vote for each share of capital stock held by such stockholder")
    "These shares carry a vote on the matter." (·.carriesVote)
]

inductive ClausePlace where
  /-- The certificate of incorporation, or a board resolution that creates a series and is filed with the state. -/
  | charter
  | bylaws
  /-- A board policy, for example. Not for an agreement among stockholders on how they vote, which is allowed (§218(c)). -/
  | elsewhere
deriving DecidableEq, Repr

/-- A clause that departs from one vote per share: several votes, none, a limit for big holders, fewer votes for new holders. -/
structure VotesClause where
  place : ClausePlace
  /-- The clause expressly takes away even the vote that a class has on an amendment of the charter that changes its number of shares or its par value, or harms
  its rights (§242(b)(2)). A clause that just gives no vote does not. Nor does the usual one that lets all stockholders together change the number of shares.
  Leave it out only if the clause says nothing of the kind. -/
  takesClassVote : Option Bool := some false
deriving DecidableEq, Repr

def votesClauseRules : List (Rule VotesClause) := [
  .dec "212a.clause" (dgcl "212" "(a)" "Unless otherwise provided in the certificate of incorporation")
    "Only the certificate of incorporation can give more or less than one vote per share." (·.place = .charter),
  .attested "221.class-vote-kept" (dgcl "221" ""
      "may divest the holders of capital stock, in whole or in part, of their right to vote on any corporate matter whatsoever, except as set forth in § 242(b)(2) of this title")
    "The clause leaves a class its vote on an amendment that changes its shares or harms its rights." (·.takesClassVote.map (!·))
]

inductive NonvotingMatter where
  /-- A merger, a sale of all the assets, a dissolution, a conversion or a move abroad. If it makes stockholders personally liable as
  partners, enter `another`: each of them must agree (§§263(c), 266, 390(b)). -/
  | wholeCompany
  /-- An amendment of the charter. `touchesClass`: it changes the number of authorized shares or the par value of this class, or changes its
  special rights for the worse. If it touches one series of the class only, answer for the holder's series: true if it is that one. If the charter leaves the number of shares to the other voters (§242(b)(2)), such a change does not count.
  Not for the changes listed under `closeCorporation`. -/
  | amendment (touchesClass : Option Bool)
  /-- Becoming or ceasing to be a close corporation (§§344, 346), adding or dropping the clause that lets the stockholders run it (§351), or
  giving a stockholder the right to dissolve it (§355). -/
  | closeCorporation
  | another
deriving DecidableEq, Repr

/-- Do shares that have no vote under the charter still get one on this matter? For `closeCorporation`, always. -/
structure NonvotingHolder where
  matter : NonvotingMatter
  /-- The charter gives these shares a vote on this very matter. A clause "no vote, except where the law requires one" does not. -/
  charterGives : Option Bool
deriving DecidableEq, Repr

namespace NonvotingHolder
def Touched (n : NonvotingHolder) : Option Bool := match n.matter with | .amendment t => t | _ => some false
def IsAmendment (n : NonvotingHolder) : Bool := match n.matter with | .amendment _ => true | _ => false
end NonvotingHolder

def nonvotingHolderRules : List (Rule NonvotingHolder) := [
  (Rule.attested "251c.entitled" (dgcl "251" "(c)" "a majority of the outstanding stock of the corporation entitled to vote thereon")
    "On a merger, sale, dissolution, conversion or move abroad, shares without a vote get one only from the charter (also §§266(b), 271(a), 275(b), 390(b))." (·.charterGives)).when
    (·.matter = .wholeCompany),
  (Rule.split "242b2.class" (dgcl "242" "(b)(2)"
      "shall be entitled to vote as a class upon a proposed amendment, whether or not entitled to vote thereon by the certificate of incorporation")
    "An amendment that touches the class itself needs the vote of the class, even if its shares have none. Other amendments do not."
    (fun n => n.Touched = some true ∨ n.charterGives = some true) (fun n => n.Touched = some false ∧ n.charterGives = some false)
    (by rintro n ⟨h1, h2⟩ (h | h) <;> simp_all)).when (·.IsAmendment = true),
  .split "212a.other-matter" (dgcl "212" "(a)" "Unless otherwise provided in the certificate of incorporation")
    "The matter is one of those listed, or the charter gives a vote on it." (fun n => n.matter ≠ .another ∨ n.charterGives = some true)
]

/-! ## §218: voting together

"Can my co-founder and I agree to vote the same way?" -/

/-- An agreement among stockholders on how they will vote. -/
structure VotingAgreement where
  /-- How many parties are stockholders. -/
  stockholders : Nat
  written : Bool
  signedByAll : Bool
deriving DecidableEq, Repr

/-- Never a breach: under (d), an agreement that falls outside (c) may still be good. -/
def votingAgreementRules : List (Rule VotingAgreement) := [
  .split "218c.signed" (dgcl "218" "(c)" "An agreement between 2 or more stockholders, if in writing and signed by the parties thereto")
    "The agreement is among two or more stockholders, in writing, and signed by all of them."
    (fun a => 2 ≤ a.stockholders ∧ a.written = true ∧ a.signedByAll = true)
]

/-- Shares transferred to trustees who vote them, on one day they vote. -/
structure VotingTrust where
  written : Bool
  /-- The period in which the agreement lets the trustees vote. -/
  period : Day × Day
  votedOn : Day
  /-- How many trustees there are. -/
  trustees : Nat
  /-- How many of them were for. -/
  yes : Nat
  /-- How many of them were against. -/
  no : Nat
  /-- The agreement itself says how the trustees decide. -/
  methodAgreed : Bool := false
  /-- The votes counted for the shares in the trust. -/
  count : BlockCount
  /-- The agreement was amended: was that in writing? -/
  amendedInWriting : Option Bool := none
  /-- Day a copy of the agreement reached the registered office or the principal place of business. -/
  copyDelivered : Event
  /-- Day the shares were put in the trustees' name. -/
  sharesIssued : Day
  /-- The stock ledger says that the shares are held under the agreement. -/
  ledgerSaysSo : Bool
  /-- So does the certificate; `none` for shares without one. -/
  certificateSaysSo : Option Bool := none
  /-- A copy of the amendment was delivered as well; `none` if there was none. -/
  amendmentDelivered : Option Bool := none
  /-- Any stockholder of the company, and anybody for whom the trust holds shares, can look at that copy every day in business hours. -/
  copyOpen : Option Bool := none
  /-- The old certificates or entries of the shares that went into the trust were given up and cancelled. True if all these shares were new. -/
  oldSharesCancelled : Option Bool := none
deriving DecidableEq, Repr

namespace VotingTrust
/-- Trustees decide by a majority of them all, not only of those who voted. -/
def Follows (t : VotingTrust) : Prop :=
  (t.trustees < 2 * t.yes ∧ t.count.Follows 1 0) ∨ (t.trustees < 2 * t.no ∧ t.count.Follows 0 1) ∨
    (0 < t.yes ∧ t.trustees = 2 * t.yes ∧ t.trustees = 2 * t.no ∧ t.count.Follows 1 1)
deriving Decidable
def Departs (t : VotingTrust) : Prop :=
  t.yes + t.no ≤ t.trustees ∧
  ((t.trustees < 2 * t.yes ∧ t.count.Departs 1 0) ∨ (t.trustees < 2 * t.no ∧ t.count.Departs 0 1) ∨
    (0 < t.yes ∧ t.trustees = 2 * t.yes ∧ t.trustees = 2 * t.no ∧ t.count.Departs 1 1))
deriving Decidable
theorem Departs.not_follows {t : VotingTrust} (h : t.Departs) : ¬ t.Follows := by
  obtain ⟨hn, h⟩ := h
  rintro (⟨a, f⟩ | ⟨a, f⟩ | ⟨a, b, c, f⟩) <;> rcases h with ⟨a', d⟩ | ⟨a', d⟩ | ⟨a', b', c', d⟩ <;>
    first | exact d.not_follows f | omega
end VotingTrust

def votingTrustRules : List (Rule VotingTrust) := [
  -- Without writing it is not this kind of trust; (d) leaves open what else it may be.
  .split "218a.written" (dgcl "218" "(a)"
      "One stockholder or 2 or more stockholders may by agreement in writing deposit capital stock of an original issue with or transfer capital stock to any person or persons")
    "The trust agreement is in writing." (·.written = true),
  .dec "218a.period" (dgcl "218" "(a)"
      "The voting trustee or trustees may vote the stock so issued or transferred during the period specified in the agreement.")
    "The trustees voted within the period that the agreement states."
    (fun t => t.period.1 ≤ t.votedOn ∧ t.votedOn ≤ t.period.2),
  -- With no majority of all the trustees and no even division either, the section has no answer.
  (Rule.split "218a.trustees" (dgcl "218" "(a)"
      "the right to vote the stock and the manner of voting it at the meeting shall be determined by a majority of the trustees, or if they be equally divided as to the right and manner of voting the stock in any particular case, the vote of the stock in such case shall be divided equally among the trustees")
    "The shares were voted as a majority of the trustees decided, or split in halves if the trustees were evenly divided."
    (·.Follows) (·.Departs) (fun _ h => h.not_follows)).when (·.methodAgreed = false),
  .dec "218b.amendment" (dgcl "218" "(b)" "Any amendment to a voting trust agreement shall be made by a written agreement")
    "The trust agreement was amended only in writing." (·.amendedInWriting ≠ some false)
]

/-- Formalities of a voting trust. The section does not say what follows if they are missed. -/
def votingTrustDuties : List (Rule VotingTrust) := [
  (Rule.dec "218a.copy-first" (dgcl "218" "(a)"
      "After delivery of a copy of the agreement to the registered office of the corporation in this State or the principal place of business of the corporation")
    "A copy of the agreement reached the corporation before the shares were put in the trustees' name."
    (fun t => ∃ d ∈ t.copyDelivered.day?, d ≤ t.sharesIssued)).dated (·.copyDelivered),
  .dec "218a.recorded" (dgcl "218" "(a)"
      "In the certificate so issued, if any, it shall be stated that it is issued pursuant to such agreement, and that fact shall also be stated in the stock ledger of the corporation.")
    "The stock ledger, and any certificate, say that the shares are held under the agreement."
    (fun t => t.ledgerSaysSo = true ∧ t.certificateSaysSo ≠ some false),
  .dec "218b.copy" (dgcl "218" "(b)"
      "a copy of which shall be delivered to the registered office of the corporation in this State or principal place of business of the corporation")
    "A copy of any amendment reached the corporation." (·.amendmentDelivered ≠ some false),
  .attested "218a.open-copy" (dgcl "218" "(a)"
      "which copy shall be open to the inspection of any stockholder of the corporation or any beneficiary of the trust under the agreement daily during business hours")
    "Stockholders and those for whom the trust holds shares can see the copy of the agreement in business hours." (·.copyOpen),
  .attested "218a.reissued" (dgcl "218" "(a)" "shall be surrendered and cancelled and new certificates or uncertificated stock shall be issued therefore to the voting trustee or trustees")
    "Shares moved into the trust were cancelled in the old holder's name and issued again to the trustees." (·.oldSharesCancelled)
]

/-- Somebody holds a voting trustee responsible for how the trust's shares were voted. Is this trustee protected? -/
structure TrusteeProtection where
  /-- The complaint is about how the shares were voted, not about something else the trustee did, such as keeping dividends. -/
  aboutTheVote : Bool
  /-- This trustee personally did wrong in voting the shares, for example took a bribe. What another trustee did does not count. -/
  ownWrong : Option Bool
deriving DecidableEq, Repr

def trusteeProtectionRules : List (Rule TrusteeProtection) := [
  .dec "218a.voting-only" (dgcl "218" "(a)" "in voting the stock, the voting trustee or trustees shall incur no responsibility as stockholder, trustee or otherwise")
    "The complaint is about how the trustee voted the shares." (·.aboutTheVote = true),
  .attested "218a.trustee-liability" (dgcl "218" "(a)" "except for their own individual malfeasance")
    "This trustee did nothing wrong personally. For a vote that turned out badly, or for another trustee, nobody answers." (·.ownWrong.map (!·))
]

/-! ## §220: asking for the books

"Can an ex-employee with shares ask to see our books?" -/

/-- Who asks. A former employee who still has shares is a record holder like any other. -/
inductive InspectionSeeker where
  /-- Holds shares in their own name. -/
  | recordHolder
  /-- Owns shares held for them by a nominee or a voting trust. The demand states this, attaches documents that prove it,
  and states that they are true and correct copies. -/
  | beneficialOwner (statesIt attachesProof statesTrueCopy : Bool)
  /-- No shares: someone with options, a SAFE or a note, or a former stockholder. -/
  | notStockholder
deriving DecidableEq, Repr

/-- Someone whose shares are held by a nominee has to prove it. -/
def InspectionSeeker.Proven (s : InspectionSeeker) : Prop :=
  match s with
  | beneficialOwner statesIt proof trueCopy => statesIt = true ∧ proof = true ∧ trueCopy = true
  | _ => True
instance (s : InspectionSeeker) : Decidable s.Proven := by unfold InspectionSeeker.Proven; split <;> infer_instance

/-- What a stockholder may ask for. All but the last are what §220(a)(1) and (b)(1) list. -/
inductive CompanyRecord where
  | stockLedger
  | stockholderList
  /-- The certificate of incorporation, with any agreement or other paper that it incorporates by reference. -/
  | charter
  /-- The bylaws now in effect, with any agreement or other paper that they incorporate by reference. -/
  | bylaws
  /-- Minutes of a stockholder meeting held that day, or the consents signed in place of one. -/
  | stockholderMinutes (on : Day)
  /-- Something sent that day to stockholders generally. -/
  | sentToStockholders (on : Day)
  /-- Minutes of the board or a committee, and records of anything they decided, with or without a meeting. -/
  | boardMinutes
  /-- What the board or a committee was given for an action it took. -/
  | boardMaterials
  /-- Annual financial statements for the year that ended that day. -/
  | annualAccounts (yearEnded : Day)
  /-- An agreement under §122(18), which gives stockholders a say in governance. -/
  | governanceAgreement
  /-- Questionnaires on the independence of directors and officers. -/
  | independenceForms
  /-- Everything else: emails, other contracts, payroll, monthly accounts, customer data. -/
  | another
deriving DecidableEq, Repr

namespace CompanyRecord
/-- `d` falls in the three years before `demand`. -/
def InThreeYears (d demand : Day) : Prop := d ≤ demand ∧ demand ≤ d.addYears 3
deriving Decidable

/-- On the list, for a demand made that day. For annual accounts, a year that ended in the last three years counts. -/
def Listed (k : CompanyRecord) (demand : Day) : Prop :=
  match k with
  | stockholderMinutes d | sentToStockholders d | annualAccounts d => InThreeYears d demand
  | another => False
  | _ => True
instance (k : CompanyRecord) (d : Day) : Decidable (k.Listed d) := by unfold Listed; split <;> infer_instance

/-- §220(f): a court may order an equivalent of these records if the corporation has none. -/
def Replaceable (k : CompanyRecord) (listedCompany : Bool) : Prop :=
  match k with
  | stockholderMinutes _ | boardMinutes | annualAccounts _ => True
  | independenceForms => listedCompany = true
  | _ => False
instance (k : CompanyRecord) (l : Bool) : Decidable (k.Replaceable l) := by unfold Replaceable; split <;> infer_instance

/-- The stock ledger and the list of stockholders, which §220 treats apart from the other books. -/
def OfStockholders (k : CompanyRecord) : Prop := k = .stockLedger ∨ k = .stockholderList
deriving Decidable
end CompanyRecord

structure AskedRecord where
  what : CompanyRecord
  /-- It is specifically related to the purpose stated in the demand. -/
  related : Option Bool
  /-- The corporation has none of these records, and what is asked does the same job. -/
  inPlaceOf : Option CompanyRecord := none
  /-- The stockholder has shown a compelling need for this very record, and clear and convincing evidence that it is
  necessary and essential to the purpose (§220(g)). -/
  compellingNeed : Option Bool := none
deriving DecidableEq, Repr

/-- What the stockholder is after. -/
inductive InspectionAim where
  /-- Wrongdoing or bad management. `credibleBasis`: some evidence, not only a suspicion, lets a court infer that it may have happened. -/
  | wrongdoing (credibleBasis : Option Bool)
  /-- Anything else, such as the value of the shares or the names of the other stockholders. -/
  | another
deriving DecidableEq, Repr

/-- The records asked for are those of a subsidiary. -/
structure SubsidiaryRecords where
  /-- The parent has them in its possession and control. -/
  held : Bool
  /-- The parent could obtain them by using its control over the subsidiary. -/
  obtainable : Option Bool := none
  /-- Showing them would breach an agreement with an outsider. -/
  breachesAgreement : Option Bool := none
  /-- The law that governs the subsidiary lets it refuse them to the parent. -/
  mayRefuseParent : Option Bool := none
deriving DecidableEq, Repr

/-- A stockholder's demand to see records. To get an answer for each record, check one demand for each. -/
structure InspectionDemand where
  by_ : InspectionSeeker
  demandedOn : Day
  written : Bool
  /-- Sworn, or affirmed under penalty of perjury. -/
  underOath : Bool
  /-- Addressed to the registered office in Delaware or to the principal place of business. -/
  rightAddress : Bool
  /-- An attorney or agent asks for the stockholder: is the power of attorney attached? `none`: nobody does. -/
  agentPapers : Option Bool := none
  /-- The purpose is reasonably related to the person's interest as a stockholder. -/
  properPurpose : Option Bool
  /-- What the stockholder wants to find out. -/
  aim : Option InspectionAim := none
  goodFaith : Option Bool
  /-- The demand describes the purpose and the records with reasonable particularity. -/
  particular : Option Bool
  records : List AskedRecord
  subsidiary : Option SubsidiaryRecords := none
  /-- The corporation has stock listed on a national securities exchange. -/
  listedCompany : Bool := false
deriving DecidableEq, Repr

namespace InspectionDemand
/-- Some record asked for is one of the "books and records" of (a)(1). Nothing but the stock ledger or the list of
stockholders: `none`, because it is unclear whether the conditions of (b)(2) apply to those two. -/
def asksForBooks (i : InspectionDemand) : Option Bool :=
  if ∃ r ∈ i.records, ¬ r.what.OfStockholders then some true else none

/-- A court could not order this record: it is not on the list, replaces nothing on it, and no compelling need is shown. -/
def OutOfReach (i : InspectionDemand) (r : AskedRecord) : Prop :=
  ¬ r.what.Listed i.demandedOn ∧ r.compellingNeed = some false ∧
    ¬ ∃ k ∈ r.inPlaceOf, k.Replaceable i.listedCompany ∧ k.Listed i.demandedOn
deriving Decidable
end InspectionDemand

def inspectionRules : List (Rule InspectionDemand) := [
  .dec "220a3.stockholder" (dgcl "220" "(a)(3)"
      "means a person who is a holder of record of stock in a stock corporation, or a person who is the beneficial owner of shares of such stock held either in a voting trust or by a nominee on behalf of such person")
    "The person who asks owns shares today. Options, a SAFE or shares already sold do not count."
    (·.by_ ≠ .notStockholder),
  .dec "220b1.oath" (dgcl "220" "(b)(1)" "shall, upon written demand under oath, have the right during the usual hours for business to inspect")
    "The demand is in writing and under oath." (fun i => i.written = true ∧ i.underOath = true),
  .dec "220b7.address" (dgcl "220" "(b)(7)"
      "The demand under oath shall be directed to the corporation at its registered office in this State or at its principal place of business.")
    "The demand went to the registered office in Delaware or to the principal place of business." (·.rightAddress = true),
  .dec "220b5.proof" (dgcl "220" "(b)(5)"
      "the demand under oath shall state the person’s status as a stockholder, be accompanied by documentary evidence of beneficial ownership of the stock, and state that such documentary evidence is a true and correct copy of what it purports to be")
    "Someone whose shares are held by a nominee says so, attaches proof, and states that the proof is a true copy."
    (·.by_.Proven),
  .dec "220b6.agent" (dgcl "220" "(b)(6)"
      "the demand under oath shall be accompanied by a power of attorney or such other writing which authorizes the attorney or other agent to so act on behalf of the stockholder")
    "An attorney or agent who asks for the stockholder attached a power of attorney." (·.agentPapers ≠ some false),
  .attested "220b1.purpose" (dgcl "220" "(a)(2)" "means a purpose reasonably related to a stockholder’s interest as a stockholder")
    "The purpose has to do with the person's interest as a stockholder, such as valuing the shares or looking into wrongdoing."
    (·.properPurpose),
  (Rule.attested "220b2a.good-faith" (dgcl "220" "(b)(2)a." "The stockholder’s demand is made in good faith and for a proper purpose.")
    "The demand is made in good faith." (·.goodFaith)).whenKnown (·.asksForBooks),
  (Rule.attested "220b2b.particular" (dgcl "220" "(b)(2)b."
      "The stockholder’s demand describes with reasonable particularity the stockholder’s purpose and the books and records the stockholder seeks to inspect.")
    "The demand says precisely enough what it is for and which records it wants." (·.particular)).whenKnown (·.asksForBooks),
  .split "220b2c.related" (dgcl "220" "(b)(2)c." "The books and records sought are specifically related to the stockholder’s purpose.")
    "Each record asked for is specifically related to the purpose."
    (fun i => ∀ r ∈ i.records, r.related = some true)
    (fun i => ∃ r ∈ i.records, r.related = some false ∧ ¬ r.what.OfStockholders)
    (fun _ ⟨r, hr, h, _⟩ h' => by simp [h' r hr] at h),
  .split "220e.listed-records" (dgcl "220" "(e)"
      "the Court of Chancery may not order the corporation to produce any records of the corporation other than the books and records set forth in paragraph (a)(1) of this section")
    "Each record is on the statute's list. Emails and other records need a compelling need, or must replace missing minutes or accounts."
    (fun i => ∀ r ∈ i.records, r.what.Listed i.demandedOn) (fun i => ∃ r ∈ i.records, i.OutOfReach r)
    (fun _ ⟨r, hr, h, _⟩ h' => h (h' r hr)),
  .split "220b1b.subsidiary" (dgcl "220" "(b)(1)b.2."
      "The corporation could obtain such records through the exercise of control over such subsidiary")
    "Records of a subsidiary are in the parent's hands, or the parent can get them without breaching an agreement or being refused."
    (fun i => ∀ s ∈ i.subsidiary, s.held = true ∨
      (s.obtainable = some true ∧ s.breachesAgreement = some false ∧ s.mayRefuseParent = some false))
    (fun i => ∃ s ∈ i.subsidiary, s.held = false ∧
      (s.obtainable = some false ∨ s.breachesAgreement = some true ∨ s.mayRefuseParent = some true))
    (by
      rintro i ⟨s, hs, hf, h⟩ h'
      rcases h' s hs with h' | ⟨h1, h2, h3⟩
      · simp [hf] at h'
      · rcases h with h | h | h <;> simp_all)
]

/-- **Being a stockholder is what counts.** Somebody without shares has no right to the books, whatever the demand says. -/
theorem no_shares_no_books {i : InspectionDemand} (h : i.by_ = .notStockholder) :
    ∃ b, check inspectionRules i = .defective b ∧ "220a3.stockholder" ∈ b := by
  refine check_broken (r := inspectionRules[0]) (List.getElem_mem _) ?_
  simp [inspectionRules, Rule.dec, h]

/-- How the corporation hands the records over. -/
structure InspectionTerms where
  /-- The limits on confidentiality, use or passing on are reasonable; `some none`: nobody has judged them. Leave out the
  condition that the records count as part of any complaint the stockholder files: that one is always allowed. -/
  limitsReasonable : Option (Option Bool) := none
  /-- What was blacked out is not specifically related to the purpose; `some none`: nobody has judged it. -/
  redactedUnrelated : Option (Option Bool) := none
deriving DecidableEq, Repr

def inspectionTermsRules : List (Rule InspectionTerms) := [
  .attested "220b3.limits" (dgcl "220" "(b)(3)"
      "The corporation may impose reasonable restrictions on the confidentiality, use, or distribution of books and records")
    "Any confidentiality terms the corporation asks for are reasonable." (·.limitsReasonable.getD (some true)),
  .attested "220b3.redactions" (dgcl "220" "(b)(3)"
      "The corporation may redact portions of any books and records produced to such stockholder under this subsection to the extent the portions so redacted are not specifically related to the stockholder’s purpose.")
    "Only parts unrelated to the purpose are blacked out." (·.redactedUnrelated.getD (some true))
]

/-- What the corporation did with the demand. -/
inductive DemandReply where
  /-- No reply so far. -/
  | nothing
  /-- It refused, at any time, even after saying yes at first. -/
  | refused
  /-- It said yes and let the stockholder see the records. -/
  | allowed
  /-- Anything else: it neither allowed nor refused, allowed a part, or said yes but has not shown the records. -/
  | unclear
deriving DecidableEq, Repr

/-- A stockholder goes to court over a demand. -/
structure InspectionSuit where
  reply : DemandReply
  /-- Business days from the demand to the day of the application. -/
  businessDays : Nat
  /-- The first reply came within five business days after the demand. Leave out if there was none, or if it refused. -/
  repliedInTime : Option Bool := none
  /-- The person holds shares, of record or behind a broker, on the day the lawsuit is filed. Having held them at the time of the demand is not
  enough. -/
  holderWhenSuing : Bool := true
  /-- The demand itself met the rules (see `inspection-demand`), with the proof of ownership that belongs to it. Papers added later, in the
  lawsuit, do not count. -/
  demandComplete : Bool := true
deriving DecidableEq, Repr

namespace InspectionSuit
/-- A late reply does not take away the right to apply. But if the records were shown, there may be nothing left to order. -/
def MayApply (s : InspectionSuit) : Prop :=
  s.reply = .refused ∨ (5 < s.businessDays ∧ (s.reply = .nothing ∨ (s.reply = .unclear ∧ s.repliedInTime = some false)))
deriving Decidable
def TooEarly (s : InspectionSuit) : Prop :=
  (s.reply = .nothing ∧ s.businessDays ≤ 5) ∨ (s.reply = .allowed ∧ (s.repliedInTime = some true ∨ s.businessDays ≤ 5))
deriving Decidable
end InspectionSuit

def inspectionSuitRules : List (Rule InspectionSuit) := [
  .dec "220c1.holder" (dgcl "220" "(c)(1)" "Such stockholder is a stockholder")
    "The person still holds shares on the day of the lawsuit." (·.holderWhenSuing = true),
  -- *Central Laborers v. News Corp.* (Del. 2012) holds the stockholder to this strictly: papers added in court do not mend the demand.
  .dec "220c2.demand" (dgcl "220" "(c)(2)"
      "Such stockholder has complied with this section respecting the form and manner of making demand for inspection of such documents")
    "The demand was complete when it was made. What is missing cannot be added in court." (·.demandComplete = true),
  .split "220c.five-days" (dgcl "220" "(c)" "does not reply to the demand within 5 business days after the demand has been made")
    "The corporation refused, or let five business days pass without a reply."
    (·.MayApply) (·.TooEarly)
    (by
      rintro s (⟨h, hn⟩ | ⟨h, _⟩) (h' | ⟨hn', h' | ⟨h', _⟩⟩)
      · simp [h] at h'
      · omega
      · omega
      all_goals simp [h] at h')
]

/-- A director asks for records. No oath and no list of records: the director may see them all. -/
structure DirectorInspection where
  inOffice : Bool
  /-- The purpose is reasonably related to the person's position as a director. -/
  purposeRelated : Option Bool
deriving DecidableEq, Repr

def directorInspectionRules : List (Rule DirectorInspection) := [
  .dec "220d.director" (dgcl "220" "(d)" "Any director shall have the right to examine the corporation’s stock ledger, a list of its stockholders, its books and records, and other corporate records")
    "The person is a director now." (·.inOffice = true),
  .attested "220d.purpose" (dgcl "220" "(d)" "for a purpose reasonably related to the director’s position as a director")
    "The purpose has to do with the work of a director." (·.purposeRelated)
]

/-! ## §§204(e)-(g), 205(f): after a ratification -/

/-- Why several acts are in one certificate of validation. -/
inductive ValidationBundle where
  | oneAct
  /-- One certificate would have been filed for all of them. -/
  | oneFilingAnyway
  /-- They are all overissues. `fromFirst`: the added shares are authorized as of the first one. -/
  | overissues (fromFirst : Bool)
  | unrelated
deriving DecidableEq, Repr

/-- The certificate of validation for a ratified act that had to be filed with the Secretary of State. If the company had lost its charter at the time of the act, see also
`validation-taxes-duties`. -/
structure ValidationFiling where
  /-- A certificate was filed at the time: must it change for the act to take effect? `none`: nothing was filed. -/
  earlierNeedsChange : Option Bool
  filed : Bool
  bundle : ValidationBundle := .oneAct
  statesRatified : Bool
  /-- It states that each act was ratified in accordance with §204. -/
  statesCompliance : Bool
  /-- It states that a complete certificate is attached. -/
  attachesCertificate : Bool
  statesEffectiveTime : Bool
  /-- It gives the name, title and filing date of the certificate filed at the time and of any certificate of correction to it. -/
  identifiesEarlier : Bool
deriving DecidableEq, Repr

def validationFilingRules : List (Rule ValidationFiling) := [
  .dec "204e1.filed" (dgcl "204" "(e)(1)"
      "in lieu of filing the certificate otherwise required by this title, the corporation shall file a certificate of validation with respect to such defective corporate act")
    "A certificate of validation was filed, unless the certificate filed at the time needs no change."
    (fun f => f.earlierNeedsChange = some false ∨ f.filed = true),
  (Rule.dec "204e2.one-act" (dgcl "204" "(e)(2)" "A separate certificate of validation shall be required for each defective corporate act")
    "Each act has its own certificate, unless one filing would have covered them or they are all overissues."
    (fun f => f.bundle ≠ .unrelated ∧ f.bundle ≠ .overissues false)).when (·.filed = true),
  (Rule.dec "204e3.contents" (dgcl "204" "(e)(3)" "The certificate of validation shall set forth:")
    "It says that the acts were ratified under §204, attaches a complete certificate, and gives its effective time and any earlier filing."
    (fun f => f.statesRatified = true ∧ f.statesCompliance = true ∧ f.attachesCertificate = true ∧ f.statesEffectiveTime = true ∧
      (f.earlierNeedsChange.isSome → f.identifiesEarlier = true))).when (·.filed = true)
]

/-- The notice of a ratification that the board approved. Not needed if notice of the ratification was given for a
stockholder meeting under §204(d). -/
structure RatificationNotice where
  /-- Day the board adopted the resolutions. -/
  resolved : Day
  /-- The notice goes to whoever held shares on this day. -/
  holdersAsOf : Day
  /-- All of them got it: valid and putative stock, voting or not. If it went out with the notice of §228(e), leave aside those who
  approved the act by consent, and holders of putative stock who agreed to it in writing. -/
  sentToHolders : Bool
  /-- So did those who held shares at the time of the defective act, except where the records do not say who or where. If it went out
  with the notice of §228(e), leave aside those who approved the act by consent or, for putative stock, agreed to it in writing. -/
  sentToPastHolders : Bool
  /-- Listed corporations only: it is in a public filing with the SEC, which counts as notice. -/
  inSecFiling : Bool := false
  /-- It contains the board's resolutions, or the information in them. -/
  hasResolutions : Bool
  /-- It says that a challenge must be brought within 120 days. -/
  statesDeadline : Bool
  prompt : Option Bool
deriving DecidableEq, Repr

/-- Kept apart from validity: the section does not say that a missing notice undoes the ratification. It does keep the
right to challenge open for whoever was not told, see `205f.deadline`. -/
def ratificationNoticeDuties : List (Rule RatificationNotice) := [
  .dec "204g.holder-date" (dgcl "204" "(g)"
      "as of the date the board of directors adopts the resolutions approving such defective corporate act, or as of a date within 60 days after such date of adoption, as established by the board of directors")
    "The notice goes to those who held shares when the board resolved, or on a day it chose in the 60 days after."
    (fun n => n.resolved ≤ n.holdersAsOf ∧ n.resolved.until n.holdersAsOf ≤ 60),
  .dec "204g.recipients" (dgcl "204" "(g)" "prompt notice of the ratification shall be given to all holders of valid stock and putative stock, whether voting or nonvoting")
    "Every holder of valid or doubtful shares got the notice, voting or not, or a listed company put it in an SEC filing."
    (fun n => n.inSecFiling = true ∨ n.sentToHolders = true),
  .dec "204g.past-holders" (dgcl "204" "(g)"
      "The notice shall also be given to the holders of record of valid stock and putative stock, whether voting or nonvoting, as of the time of the defective corporate act")
    "So did those who held shares at the time of the original mistake, if the records show who and where they are."
    (fun n => n.inSecFiling = true ∨ n.sentToPastHolders = true),
  .dec "204g.contents" (dgcl "204" "(g)" "The notice shall contain a copy of the resolutions adopted pursuant to subsection (b) of this section")
    "The notice contains the board's resolutions, or what they say, and the 120-day limit for a challenge."
    (fun n => n.hasResolutions = true ∧ n.statesDeadline = true),
  .attested "204g.prompt" (dgcl "204" "(g)" "prompt notice of the ratification shall be given") "The notice was prompt." (·.prompt)
]

/-- What somebody who attacks a ratified act says. -/
inductive ChallengeGround where
  /-- That the act or the shares are void all the same, for the defect that was ratified. -/
  | stillVoid
  /-- That the court should set the ratification aside or put conditions on it. -/
  | setAside
  /-- That the ratification did not follow §204. -/
  | notDoneRight
deriving DecidableEq, Repr

structure RatificationChallenge where
  ground : ChallengeGround
  /-- When the ratification took effect (§204(h)(6)): see `ratification-in-effect`. -/
  effective : Day
  /-- Day of the notice under §204(g), if one was given. -/
  noticeGiven : Event
  /-- §204(g) asked for this notice, or for one if none was given. It does not if notice went out for a stockholder meeting under
  §204(d). -/
  noticeRequired : Option Bool := none
  /-- This person was owed notice of the ratification and did not get it. -/
  notNotified : Bool
  filedOn : Day
deriving DecidableEq, Repr

namespace RatificationChallenge
/-- No limit applies, or the 120 days are not over: they run from the later of the effect and the notice that was required. -/
def Open (c : RatificationChallenge) : Prop :=
  c.ground = .notDoneRight ∨ c.notNotified = true ∨ c.effective.until c.filedOn ≤ 120 ∨
    (c.noticeRequired = some true ∧ ∃ n ∈ c.noticeGiven.day?, n.until c.filedOn ≤ 120)
deriving Decidable
/-- Too late, whether or not the notice was required, or it is known that none was. -/
def Over (c : RatificationChallenge) : Prop :=
  ¬ c.Open ∧ (c.noticeRequired = some false ∨ ∃ n ∈ c.noticeGiven.day?, 120 < n.until c.filedOn)
deriving Decidable
end RatificationChallenge

def ratificationChallengeRules : List (Rule RatificationChallenge) := [
  -- If a notice was required but never given, the section does not say whether the 120 days have started.
  .split "205f.deadline" (dgcl "205" "(f)"
      "may be brought after the expiration of 120 days from the later of the validation effective time and the time notice, if any, that is required to be given pursuant to § 204(g) of this title is given")
    "The challenge came within 120 days, or no limit applies: the person was not told, or says §204 was not followed."
    (·.Open) (·.Over) (fun _ h => h.1)
]

/-! ## §§204, 205: ratifying the first board, and asking the court about validity -/

/-- The people who act as the board ratify the election of the first directors. No stockholder vote is needed. All
stockholders must still be told promptly (§204(g)); that is not checked here. Whether there is anything that can be repaired: see `ratifiable-act`. -/
structure FirstBoardRatified where
  /-- People who now act as directors and claim to have been elected or appointed. -/
  acting : Nat
  inFavor : Nat
  /-- The resolution names the first directors, gives the day they first acted or were said to be elected, whichever is earlier, and says that
  their election is ratified. -/
  resolutionComplete : Option Bool
deriving DecidableEq, Repr

def firstBoardRatifiedRules : List (Rule FirstBoardRatified) := [
  .dec "204b2.majority" (dgcl "204" "(b)(2)" "a majority of the persons who, at the time the resolutions required by this paragraph (b)(2) of this section are adopted, are exercising the powers of directors")
    "More than half of those who act as directors agreed."
    (fun f => f.inFavor ≤ f.acting ∧ (Threshold.majority : Threshold .inOffice).Met f.inFavor ⟨f.acting⟩),
  .attested "204b2.resolution" (dgcl "204" "(b)(2)(A)"
      "The name of the person or persons who first took action in the name of the corporation as the initial board of directors of the corporation")
    "The resolution names the first directors and the day they began, and says that their election is ratified." (·.resolutionComplete)
]

inductive ValidityApplicant where
  /-- The corporation, or its successor, for example after a merger. -/
  | company
  /-- In office now. -/
  | director
  /-- A holder, of record or behind a broker, of shares that are valid or whose validity is in doubt. -/
  | stockholder
  /-- Held such shares at the time of the defective act, but no longer. -/
  | formerStockholder
  /-- `harmed`: says that the ratification harms them seriously. -/
  | outsider (harmed : Option Bool)
deriving DecidableEq, Repr

/-- May this person ask the Court of Chancery to decide on, or to validate, a defective act or doubtful shares? The court is not bound to
say yes. For the time limit see `ratification-challenge`. -/
structure ValidityRequest where
  applicant : ValidityApplicant
  /-- The act was ratified under §204. -/
  ratified : Bool
  /-- The company, in some form, really did take the act or issue the shares, however badly. An idea, a promise or a remark is no act.
  False also if nothing but somebody's word speaks for it (*In re Numoda Corp. Shareholders Litigation*, Del. Ch. 2015). True if only the validity of shares or of a clean act is in question. -/
  actTaken : Option Bool
deriving DecidableEq, Repr

namespace ValidityRequest
def Standing (r : ValidityRequest) : Option Bool :=
  match r.applicant with
  | .company | .director | .stockholder => some true
  | .formerStockholder => some r.ratified
  | .outsider h => if r.ratified = true then h else some false
end ValidityRequest

def validityRequestRules : List (Rule ValidityRequest) := [
  .attested "205a.applicant" (dgcl "205" "(a)"
      "any other person claiming to be substantially and adversely affected by a ratification pursuant to § 204 of this title")
    "The company, a director or a holder of the shares asks. Others may only if the act was ratified and concerns them." (·.Standing),
  .attested "204h.real-act" (dgcl "204" "(h)(1)" "any act or transaction purportedly taken by or on behalf of the corporation")
    "There is an act to repair: the company did take it, though badly." (·.actTaken)
]

/-! ## §§211, 223(a): holding and calling meetings -/

/-- Whether the annual meeting is overdue. Acts of the corporation stay valid either way (§211(c)). -/
structure AnnualMeetingClock where
  /-- Day the corporation was organized. -/
  organized : Day
  /-- Day of the last annual meeting. A special meeting does not count, with two exceptions: one that also elected directors when a dissolution was undone (§311(c)),
  and one that elected directors to revive a lost charter (§312(h) and (i)). The time in between counts like any other. -/
  lastMeeting : Event := .never
  /-- Last time stockholders elected directors by written consent in place of the annual meeting. -/
  lastConsent : Event := .never
  /-- Day set for the annual meeting that has not been held yet. Leave it out if the meeting was held after all, even late. -/
  designated : Option Day := none
  /-- That day was set before the 13 months without a meeting were over. Asked only if it lies after their end. -/
  designatedInTime : Option Bool := none
  /-- The last consent took the place of that very meeting. Only asked if it came before the day set and no annual
  meeting has been held since. -/
  consentReplaces : Option Bool := none
  /-- The day set is over without a meeting: the directors are having it held as soon as is convenient. Only asked in that case. -/
  beingHeldSoon : Option Bool := none
  /-- This is a close corporation, and its charter puts the stockholders in place of the board. No meeting to elect directors is then needed (§351(1)). Rare: left
  out, the answer assumes that there is a board. -/
  runByStockholders : Option Bool := some false
  today : Day
deriving DecidableEq, Repr

namespace AnnualMeetingClock
/-- The same date thirteen months later, or the last day of that month if it is shorter. `Day.ymd` reads months 13 and 14
as January and February of the next year. -/
def thirteenMonthsAfter (x : Day) : Day :=
  let (y, m, d) := x.toYMD
  let same : Day := .ymd (y.toNat + 1) (m.toNat + 1) d.toNat
  let next : Day := .ymd (y.toNat + 1) (m.toNat + 2) 1
  if same < next then same else ⟨next.n - 1⟩

/-- The latest of the organization, the last annual meeting and the last consent. -/
def latest (c : AnnualMeetingClock) : Day :=
  [c.lastMeeting.day?, c.lastConsent.day?].foldl
    (fun d o => match o with | some x => if d ≤ x then x else d | none => d) c.organized

/-- Do the thirteen months count? Yes if no day is set, or if a consent took the place of the meeting that was. Unclear if the
dates contradict each other (a meeting on or after the day set), if the consent came after the thirty days, on which the section is
silent, or if it came before that day and may have been for an earlier year. It was, if an annual meeting has been held since. -/
def byMonths (c : AnnualMeetingClock) : Option Bool :=
  match c.designated with
  | none => some true
  | some d =>
    if ∃ x ∈ c.lastConsent.day?, (d ≤ x ∧ x.n ≤ d.n + 30) ∨ (x < d ∧ c.consentReplaces = some true) then some true
    else if (∃ m ∈ c.lastMeeting.day?, d ≤ m) ∨ (∃ x ∈ c.lastConsent.day?, d.n + 30 < x.n ∨
      (c.consentReplaces = none ∧ ¬ ∃ m ∈ c.lastMeeting.day?, x ≤ m)) then none
    else some false

/-- The thirty days after the day set are not over. -/
def BeforeDay (c : AnnualMeetingClock) : Prop := ∃ d ∈ c.designated, c.today.n ≤ d.n + 30
instance (c : AnnualMeetingClock) : Decidable c.BeforeDay := by unfold BeforeDay; infer_instance
/-- Nobody could go to court before the day was set. If somebody could, the section does not say that a late day takes this away. -/
def DaySetInTime (c : AnnualMeetingClock) : Prop :=
  c.today ≤ thirteenMonthsAfter c.latest ∨ c.designatedInTime = some true ∨ ∀ d ∈ c.designated, d ≤ thirteenMonthsAfter c.latest
instance (c : AnnualMeetingClock) : Decidable c.DaySetInTime := by unfold DaySetInTime; infer_instance
/-- No stockholder or director may ask the court to order the meeting yet. -/
def InTime (c : AnnualMeetingClock) : Prop :=
  (c.BeforeDay ∧ c.DaySetInTime) ∨ (c.byMonths = some true ∧ c.today ≤ thirteenMonthsAfter c.latest)
deriving Decidable
/-- Too late either way, or it is known which limit counts. -/
def Late (c : AnnualMeetingClock) : Prop :=
  ¬ c.InTime ∧ ¬ c.BeforeDay ∧ (c.byMonths ≠ none ∨ thirteenMonthsAfter c.latest < c.today)
deriving Decidable
/-- The day set for the meeting is over. -/
def DayPassed (c : AnnualMeetingClock) : Prop := ∃ d ∈ c.designated, d < c.today
instance (c : AnnualMeetingClock) : Decidable c.DayPassed := by unfold DayPassed; infer_instance
end AnnualMeetingClock

def annualMeetingDuties : List (Rule AnnualMeetingClock) := [
  (Rule.split "211c.overdue" (dgcl "211" "(c)"
      "for a period of 30 days after the date designated for the annual meeting, or if no date has been designated, for a period of 13 months after the latest to occur of the organization of the corporation, its last annual meeting or the last action by written consent to elect directors")
    "The annual meeting is not so late that a stockholder can have a court order it: 30 days past its date or, without one, 13 months."
    (·.InTime) (·.Late) (fun _ h => h.1)).dated (·.lastMeeting) |>.dated (·.lastConsent) |>.whenKnown (·.runByStockholders.map (!·)),
  -- If the days entered contradict each other, a consent or a meeting may already have taken its place.
  ((Rule.split "211c.as-soon" (dgcl "211" "(c)" "the directors shall cause the meeting to be held as soon as is convenient")
    "If the day set has passed without a meeting or a consent in its place, the directors are having it held as soon as is convenient."
    (fun c => c.byMonths = some true ∨ c.beingHeldSoon = some true) (fun c => c.byMonths = some false ∧ c.beingHeldSoon = some false)
    (by rintro c ⟨h1, h2⟩ (h | h) <;> simp_all)).dated (·.lastMeeting) |>.dated (·.lastConsent)).when (·.DayPassed) |>.whenKnown (·.runByStockholders.map (!·))
]

/-- Who calls a special meeting. -/
inductive SpecialMeetingCaller where
  | theBoard
  /-- Somebody whom the charter or the bylaws allow to. -/
  | allowedByDocuments
  /-- An officer or a stockholder (or the executor, guardian or trustee of one) whom they do not. -/
  | officerOrStockholder
  | someoneElse
deriving DecidableEq, Repr

structure SpecialMeetingCall where
  caller : SpecialMeetingCaller
  directorsInOffice : Nat
deriving DecidableEq, Repr

def specialMeetingCallRules : List (Rule SpecialMeetingCall) := [
  .dec "211d.caller" (dgcl "211" "(d)"
      "Special meetings of the stockholders may be called by the board of directors or by such person or persons as may be authorized by the certificate of incorporation or by the bylaws.")
    "The board called the meeting, or someone the charter or bylaws allow. With no directors left, any officer or stockholder can (§223(a))."
    (fun c => c.caller = .theBoard ∨ c.caller = .allowedByDocuments ∨
      (c.caller = .officerOrStockholder ∧ c.directorsInOffice = 0))
]

/-- A meeting that people attend and vote at from a distance. -/
structure RemoteMeeting where
  /-- There is no physical place at all. -/
  onlyRemote : Bool
  /-- The charter or the bylaws give the board no say in the place: they fix one, or leave it to somebody else alone. -/
  placeFixed : Bool
  boardAuthorized : Bool
  /-- Reasonable measures check that everyone voting is a stockholder or a proxy. -/
  checksIdentity : Option Bool
  /-- Reasonable measures let them follow the meeting as it happens, and vote. -/
  canTakePart : Option Bool
  /-- A record is kept of every vote or other act from a distance. True if there was none. -/
  votesRecorded : Bool
deriving DecidableEq, Repr

def remoteMeetingRules : List (Rule RemoteMeeting) := [
  .dec "211a1.place" (dgcl "211" "(a)(1)"
      "the board of directors may, in its sole discretion, determine that the meeting shall not be held at any place, but may instead be held solely by means of remote communication")
    "The meeting is online only if the charter and bylaws leave the place to the board."
    (fun m => m.onlyRemote = true → m.placeFixed = false),
  .dec "211a2.board" (dgcl "211" "(a)(2)" "If authorized by the board of directors in its sole discretion")
    "The board allowed people to take part from a distance." (·.boardAuthorized = true),
  .attested "211a2.identity" (dgcl "211" "(a)(2)b."
      "the corporation shall implement reasonable measures to verify that each person deemed present and permitted to vote at the meeting by means of remote communication is a stockholder or proxyholder")
    "The corporation checks that whoever votes remotely is a stockholder or a proxy." (·.checksIdentity),
  .attested "211a2.take-part" (dgcl "211" "(a)(2)b."
      "including an opportunity to read or hear the proceedings of the meeting substantially concurrently with such proceedings")
    "They can follow the meeting as it happens, and vote." (·.canTakePart),
  .dec "211a2.record" (dgcl "211" "(a)(2)b." "a record of such vote or other action shall be maintained by the corporation")
    "Votes cast remotely are recorded." (·.votesRecorded = true)
]

/-- How votes for directors are cast at a meeting. -/
inductive BallotForm where
  | written
  /-- `boardAllowed`: the board authorized electronic ballots. `showsVoter`: one can tell that the stockholder or proxy
  authorized this one. -/
  | electronic (boardAllowed showsVoter : Bool)
  /-- By voice or a show of hands. -/
  | spoken
deriving DecidableEq, Repr

structure DirectorBallot where
  form : BallotForm
  /-- The charter says that elections need not be by written ballot. A bylaw is not enough. -/
  charterWaives : Bool
deriving DecidableEq, Repr

def directorBallotRules : List (Rule DirectorBallot) := [
  .dec "211e.ballot" (dgcl "211" "(e)" "All elections of directors shall be by written ballot unless otherwise provided in the certificate of incorporation")
    "Directors were elected by written ballot, or by an electronic one that the board allows and that shows who voted, unless the charter lifts this."
    (fun b => b.charterWaives = true ∨ b.form = .written ∨ b.form = .electronic true true)
]

/-! ## §§211(c), 213(c): a meeting ordered by the court, and record dates for payments -/

/-- Is there a quorum at a meeting that the Court of Chancery ordered because the annual meeting was missed? -/
structure CourtOrderedMeeting where
  /-- The court ordered this meeting under §211(c). If the company called it itself, the usual quorum counts (see the
  checks on meetings), and this one gives no answer. -/
  orderedByCourt : Bool
  /-- Votes present, in person or by proxy, of shares that may vote there. -/
  present : Nat
deriving DecidableEq, Repr

def courtOrderedMeetingRules : List (Rule CourtOrderedMeeting) := [
  .split "211c.quorum" (dgcl "211" "(c)"
      "shall constitute a quorum for the purpose of such meeting, notwithstanding any provision of the certificate of incorporation or bylaws to the contrary")
    "The court ordered the meeting, so the shares that come are a quorum, whatever the charter or bylaws say."
    (fun m => m.orderedByCourt = true ∧ 0 < m.present) (fun m => m.orderedByCourt = true ∧ m.present = 0)
    (fun _ ⟨_, h⟩ h' => by simp [h] at h')
]

/-- The day that decides which stockholders get a dividend or another right. Not for the right to vote. -/
structure PaymentRecordDate where
  /-- Day the board adopted the resolution that fixes the record date. -/
  resolved : Day
  /-- `null`: the board fixed none. The day of the resolution then counts, and the limit of 60 days is left open. -/
  recordDate : Option Day
  /-- Day of the payment or other action. `null`: not known yet. -/
  paid : Option Day
deriving DecidableEq, Repr

def paymentRecordDateRules : List (Rule PaymentRecordDate) := [
  .dec "213c.not-before" (dgcl "213" "(c)" "which record date shall not precede the date upon which the resolution fixing the record date is adopted")
    "The record date is not earlier than the board resolution that fixes it." (fun r => ∀ d ∈ r.recordDate, r.resolved ≤ d),
  .split "213c.sixty-days" (dgcl "213" "(c)" "which record date shall be not more than 60 days prior to such action")
    "The payment comes at most 60 days after the record date, and not before it."
    (fun r => ∃ d ∈ r.recordDate, ∃ p ∈ r.paid, d ≤ p ∧ d.until p ≤ 60)
    (fun r => ∃ d ∈ r.recordDate, ∃ p ∈ r.paid, ¬ (d ≤ p ∧ d.until p ≤ 60))
    (by rintro _ ⟨d, hd, p, hp, h⟩ ⟨d', hd', p', hp', h'⟩; cases hd.symm.trans hd'; cases hp.symm.trans hp'; exact h h')
]

/-! ## §219: the list of stockholders -/

/-- How stockholders can look at the list. -/
inductive ListAccess where
  /-- On a network. `inNotice`: the notice of the meeting says how to get in. -/
  | online (inNotice : Bool)
  /-- At the principal place of business, during business hours. -/
  | atOffice
  | none
deriving DecidableEq, Repr

/-- The list of who may vote at a meeting. -/
structure VoterList where
  held : Day
  prepared : Day
  /-- The record date for voting at the meeting. -/
  votingRecordDate : Day
  /-- The day whose stockholders are on the list. -/
  asOf : Day
  /-- It has every one of them, in alphabetical order, with address and number of shares. -/
  complete : Bool
  access : ListAccess
  openFrom : Day
  /-- Last day on which it could be seen. -/
  openTo : Day
  /-- A stockholder was refused a look at it during the ten days that end the day before the meeting. -/
  refused : Bool := false
  /-- That stockholder's purpose has to do with the meeting. The burden of proof is on the corporation. -/
  germane : Option Bool := none
  /-- There was an emergency (an attack, an epidemic or another catastrophe, see `emergency-bylaws`), and it was not practicable to let stockholders
  look at the list, not even online. If this is left out, the answer assumes that there was none. -/
  emergency : Option Bool := some false
deriving DecidableEq, Repr

/-- The list should show who can vote or, if that day comes later, who holds shares on the tenth day before. -/
def VoterList.rightDay (l : VoterList) : Day :=
  if l.votingRecordDate.until l.held < 10 then ⟨l.held.n - 10⟩ else l.votingRecordDate

/-- Kept apart from validity: a court may postpone the meeting or void its results over the list, but need not (§219(b)). -/
def voterListDuties : List (Rule VoterList) := [
  .dec "219a.ready" (dgcl "219" "(a)" "The corporation shall prepare, no later than the tenth day before each meeting of stockholders, a complete list of the stockholders entitled to vote at the meeting")
    "The list was ready ten days before the meeting." (fun l => 10 ≤ l.prepared.until l.held),
  .dec "219a.as-of" (dgcl "219" "(a)"
      "if the record date for determining the stockholders entitled to vote is less than 10 days before the meeting date, the list shall reflect the stockholders entitled to vote as of the tenth day before the meeting date")
    "It shows the stockholders on the record date or, if that is less than ten days before the meeting, on the tenth day before."
    (fun l => l.asOf = l.rightDay),
  .dec "219a.contents" (dgcl "219" "(a)"
      "arranged in alphabetical order, and showing the address of each stockholder and the number of shares registered in the name of each stockholder")
    "It has every stockholder in alphabetical order, with address and number of shares." (·.complete = true),
  -- The next two do not apply if an emergency made it impracticable to show the list. Then "no person shall be liable, and no meeting of stockholders
  -- shall be postponed or voided, for the failure to make a stocklist available" (§110(i), last sentence).
  (Rule.dec "219a.open" (dgcl "219" "(a)"
      "Such list shall be open to the examination of any stockholder for any purpose germane to the meeting for a period of 10 days ending on the day before the meeting date")
    "Stockholders could see it for the ten days before the meeting, at the office or online with access details in the notice."
    (fun l => l.access ≠ .none ∧ l.access ≠ .online false ∧ 10 ≤ l.openFrom.until l.held ∧ l.openTo.until l.held ≤ 1)).whenKnown (·.emergency.map (!·)),
  ((Rule.split "219a.refusal" (dgcl "219" "(b)"
      "The burden of proof shall be on the corporation to establish that the examination such stockholder seeks is for a purpose not germane to the meeting.")
    "Nobody was refused the list, except for a purpose that has nothing to do with the meeting."
    (·.germane = some false) (·.germane = some true) (fun _ h h' => by simp [h] at h')).when (·.refused = true)).whenKnown (·.emergency.map (!·))
]

/-! ## §219(b): the list was refused -/

inductive ListWish where
  /-- An order to show the list. -/
  | seeTheList
  /-- To postpone the meeting or cancel its result. -/
  | undoTheMeeting
deriving DecidableEq, Repr

/-- The company did not let a stockholder see the voter list before a meeting. May the stockholder ask the court for this? The court may still
refuse, or set conditions. -/
structure ListRefused where
  refused : Bool
  /-- The refusal came during the 10 days that end the day before the meeting. Only then is the list open to stockholders. -/
  inTheTenDays : Option Bool
  /-- The person is a stockholder in the stock ledger. -/
  stockholder : Bool
  /-- The company can show that the person wanted the list for something that has nothing to do with the meeting. -/
  purposeForeign : Option Bool
  wish : ListWish
deriving DecidableEq, Repr

def listRefusedRules : List (Rule ListRefused) := [
  .dec "219b.applicant" (dgcl "219" "(b)" "refuses to permit examination of the list by a stockholder, such stockholder may apply to the Court of Chancery for an order to compel")
    "A stockholder was refused." (fun l => l.refused = true ∧ l.stockholder = true),
  .confirmed "219a.ten-days" (dgcl "219" "(a)" "for a period of 10 days ending on the day before the meeting date")
    "The list was open to stockholders at the time: in the last 10 days before the meeting." (·.inTheTenDays),
  .attested "219b.purpose" (dgcl "219" "(b)"
      "The burden of proof shall be on the corporation to establish that the examination such stockholder seeks is for a purpose not germane to the meeting")
    "The company cannot show that the purpose has nothing to do with the meeting." (·.purposeForeign.map (!·)),
  .split "219b.result" (dgcl "219" "(b)"
      "may make such additional orders as may be appropriate, including, without limitation, postponing the meeting or voiding the results of the meeting")
    "Only the list itself is asked for. Whether to postpone the meeting or cancel its result is for the court." (·.wish = .seeTheList)
]

/-! ## §§222(c), 222(a), 229, 230, 232, 233: notices -/

/-- A meeting interrupted and continued on another day. -/
structure AdjournedMeeting where
  adjournedOn : Day
  resumesOn : Day
  /-- Time, place and means of remote access were announced at the meeting, were in the first notice, or were shown during the time
  of the meeting on the network used to attend it from a distance. A post on the company's website is not enough. -/
  announced : Bool
  /-- The bylaws ask for a new notice after an adjournment. Leave it out only if somebody has read them and they do not. -/
  bylawsAskNotice : Bool := false
  /-- A new record date for voting was fixed after the adjournment. Leave it out only if the old one still counts. -/
  newVotingDate : Bool := false
  /-- The board then fixed a new record date for notice as well. Leave it out only if it did not, or if no new date for voting was
  fixed. -/
  newNoticeDate : Bool := false
  /-- If both were fixed: [new record date for notice, new record date for voting]. -/
  newDates : Option (Day × Day) := none
  /-- Something is decided that the first session could not have decided, for example because a special meeting was called for another purpose. Leave it out
  only if there is nothing of the kind. -/
  newBusiness : Option Bool := some false
  /-- Day a new notice went to every stockholder entitled to vote. `"never"` also if some got none. -/
  noticeGiven : Event := .never
  /-- Everyone entitled to a new notice got it 10 to 60 days ahead or waived it (§229): by a signed paper, electronically, or by
  coming to the adjourned session without objecting at its start. Coming to the first session is not enough. Leave it out only if
  somebody got no such notice and waived nothing. -/
  waivedByAll : Bool := false
deriving DecidableEq, Repr

/-- The meeting can go on without a new notice. -/
def AdjournedMeeting.NoticeFree (a : AdjournedMeeting) : Prop :=
  a.announced = true ∧ a.adjournedOn.until a.resumesOn ≤ 30 ∧ a.newVotingDate = false ∧ a.bylawsAskNotice = false
deriving Decidable

def adjournmentRules : List (Rule AdjournedMeeting) := [
  -- The section does not repeat the 10 to 60 days for the second notice, so a shorter one is a question.
  .split "222c.new-notice" (dgcl "222" "(c)"
      "If the adjournment is for more than 30 days, a notice of the adjourned meeting shall be given to each stockholder of record entitled to vote at the meeting.")
    "A new notice went out 10 to 60 days ahead or was waived, or none was needed: 30 days or less, announced, and the same record date."
    (fun a => a.NoticeFree ∨ a.waivedByAll = true ∨ ∃ d ∈ a.noticeGiven.day?, d.Within a.resumesOn 10 60)
    (fun a => ¬ a.NoticeFree ∧ a.waivedByAll = false ∧ a.noticeGiven = .never)
    (by
      rintro a ⟨h, hw, hn⟩ (h' | h' | ⟨d, hd, _⟩)
      · exact h h'
      · simp [hw] at h'
      · simp [hn, Event.day?] at hd),
  .dec "222c.new-date" (dgcl "222" "(c)"
      "If after the adjournment a new record date for stockholders entitled to vote is fixed for the adjourned meeting, the board of directors shall fix a new record date for notice of such adjourned meeting")
    "With a new record date for voting, the board fixed a new one for notice too."
    (fun a => a.newVotingDate = true → a.newNoticeDate = true),
  -- Whether the 10 to 60 days run to the adjourned session, the section does not say in so many words.
  (Rule.split "213a.adjourned-dates" (dgcl "213" "(a)"
      "shall also fix as the record date for stockholders entitled to notice of such adjourned meeting the same or an earlier date as that fixed for determination of stockholders entitled to vote")
    "The new record date for notice is not after the new one for voting, and is 10 to 60 days before the session."
    (fun a => ∃ d ∈ a.newDates, d.1 ≤ d.2 ∧ d.2 ≤ a.resumesOn ∧ d.1.Within a.resumesOn 10 60) (fun a => ∃ d ∈ a.newDates, d.2 < d.1)
    (by
      rintro a ⟨d, hd, h⟩ ⟨d', hd', h', _⟩
      cases hd.symm.trans hd'
      simp only [Day.lt_def, Day.le_def] at *; omega)).when (fun a => a.newVotingDate = true ∧ a.newNoticeDate = true),
  -- With a new notice, or a waiver by everybody, the session may stand as a meeting of its own.
  .split "222c.same-business" (dgcl "222" "(c)" "At the adjourned meeting the corporation may transact any business which might have been transacted at the original meeting.")
    "The adjourned session decides only what the first one could have decided."
    (·.newBusiness = some false) (fun a => a.newBusiness = some true ∧ a.noticeGiven = .never ∧ a.waivedByAll = false) (fun _ h h' => by simp [h.1] at h')
]

/-- How a notice was sent to one stockholder. -/
inductive NoticeChannel where
  | mail (postagePaid : Bool)
  | courier
  /-- `legend`: it says prominently that it is an important notice regarding the corporation. `objected`: the stockholder
  has told the corporation not to send notices by email. -/
  | email (legend objected : Bool)
  /-- A fax, a posting on a website with a separate notice, and so on. -/
  | otherElectronic (stockholderConsents : Bool)
  | another
deriving DecidableEq, Repr

/-- Something that the notice must say is not in the email itself. -/
inductive NoticeLinks where
  | noLinks
  /-- It is in an attached file or behind a link. `helpNamed`: the email gives the contact of an officer or agent of the company who helps to open it. -/
  | linked (helpNamed : Option Bool)
deriving DecidableEq, Repr

/-- A notice of a stockholder meeting, as sent to one stockholder. For the timing see `222b.notice`, for the purpose of a
special meeting `222a.purpose`. -/
structure HolderNotice where
  statesDateAndHour : Bool
  /-- `none`: the meeting has no physical place. -/
  statesPlace : Option Bool
  /-- `none`: nobody can take part from a distance. -/
  statesRemoteAccess : Option Bool
  /-- `none`: the record date for voting is the same as the one for notice. -/
  statesVotingDate : Option Bool := none
  channel : NoticeChannel
  /-- Sent to the address, or email address, in the records of the corporation. -/
  toAddressOnRecord : Bool
  /-- Notices in a row, just before this one, that could not be delivered by this same electronic means. -/
  bounced : Nat := 0
  /-- The secretary, the transfer agent or whoever sends the notices knows. -/
  bounceKnown : Bool := false
  /-- For an email. Leave it out only if everything that the notice must say is in the email itself. -/
  links : NoticeLinks := .noLinks
  /-- The meeting is about undoing a dissolution (§311) or reviving the company (§312). For it, only the rule on letters applies, as in `notice-time`. -/
  lettersOnly : Bool := false
deriving DecidableEq, Repr

def NoticeChannel.Electronic (c : NoticeChannel) : Prop :=
  match c with | email .. | otherElectronic _ => True | _ => False
instance (c : NoticeChannel) : Decidable c.Electronic := by unfold NoticeChannel.Electronic; split <;> infer_instance

/-- One of the ways that §232 always accepts. -/
def HolderNotice.SafeChannel (n : HolderNotice) : Prop :=
  match n.channel with
  | .mail paid => paid = true ∧ n.toAddressOnRecord = true
  | .courier => n.toAddressOnRecord = true
  | .email _ objected => objected = false ∧ n.toAddressOnRecord = true
  | .otherElectronic consents => consents = true
  | .another => False
instance (n : HolderNotice) : Decidable n.SafeChannel := by unfold HolderNotice.SafeChannel; split <;> infer_instance

/-- For §311 and §312 only the rule on letters is left (§232(h)). It does not forbid other ways: they are a question. -/
def HolderNotice.LetterIfNeeded (n : HolderNotice) : Prop := n.lettersOnly = false ∨ n.channel = .mail true ∨ n.channel = .mail false
deriving Decidable
def NoticeChannel.isEmail (c : NoticeChannel) : Bool := c matches .email ..

def holderNoticeRules : List (Rule HolderNotice) := [
  .dec "222a.contents" (dgcl "222" "(a)"
      "such notice shall state the place, if any, date and hour of the meeting, the means of remote communications, if any, by which stockholders and proxy holders may be deemed to be present in person and vote at such meeting, the record date for determining the stockholders entitled to vote at the meeting, if such date is different")
    "The notice gives the date, the hour, any place, any way to join remotely, and the record date for voting if it is a separate one."
    (fun n => n.statesDateAndHour = true ∧ n.statesPlace ≠ some false ∧ n.statesRemoteAccess ≠ some false ∧
      n.statesVotingDate ≠ some false),
  -- "Without limiting the manner by which notice otherwise may be given effectively": other ways are never surely wrong.
  .split "232a.channel" (dgcl "232" "(a)"
      "may be given in writing directed to the stockholder’s mailing address (or by electronic transmission directed to the stockholder’s electronic mail address, as applicable) as it appears on the records of the corporation")
    "The notice went by mail, courier or email to the address on record, with no objection to email, or by a means the stockholder accepted."
    (·.SafeChannel),
  .split "232h.excluded-notices" (dgcl "232" "(h)"
      "No provision of this section, except for paragraphs (a)(1), (d)(2) and (d)(3) of this section, shall apply to § 164, § 296, § 311, § 312, or § 324 of this title.")
    "For a meeting to undo a dissolution or to revive the company, the notice went by letter." (·.LetterIfNeeded),
  -- Without a contact, what is attached or linked is not surely part of the email.
  (Rule.split "232d2.linked-files" (dgcl "232" "(d)(2)"
      "if such electronic mail includes the contact information of an officer or agent of the corporation who is available to assist with accessing such files and information")
    "If part of the notice is in a file or behind a link, the email names an officer or agent who helps to open it."
    (fun n => n.links = .noLinks ∨ n.links = .linked (some true))).when (·.channel.isEmail = true),
  (Rule.dec "232a.legend" (dgcl "232" "(a)" "A notice by electronic mail must include a prominent legend that the communication is an important notice regarding the corporation.")
    "A notice by email says prominently that it is an important notice regarding the corporation."
    (fun n => n.channel ≠ .email false true ∧ n.channel ≠ .email false false)).when (·.lettersOnly = false),
  (Rule.dec "232e.bounced" (dgcl "232" "(e)"
      "a notice may not be given by an electronic transmission from and after the time that:")
    "Once two notices in a row have bounced, and this is known, notice is no longer given electronically."
    (fun n => n.bounced < 2 ∨ n.bounceKnown = false)).when (fun n => n.channel.Electronic ∧ n.lettersOnly = false)
]

/-- Two stockholders at one address got a single notice. -/
inductive SharedNotice where
  | consented
  /-- The corporation wrote on that day that it would send a single notice, and nobody has objected. -/
  | didNotObject (toldOn : Day)
  /-- Neither, or the consent was withdrawn. -/
  | noConsent
deriving DecidableEq, Repr

/-- Why a stockholder entitled to notice of a meeting did not get one. -/
inductive NoNoticeReason where
  /-- Waived it before or after, by a signed paper or electronically. -/
  | waived
  /-- Came to the meeting. `toObject`: only to object at its start that it was not lawfully called. -/
  | attended (toObject : Bool)
  /-- The law forbids communicating with this person. -/
  | contactUnlawful
  /-- Notices came back undeliverable: how many annual meetings in a row, counting only notices by mail, and whether
  every notice in between came back too. -/
  | mailReturned (annualMeetings : Nat) (allBetween : Bool)
  /-- Dividend or interest payments sent by first-class mail came back: how many in twelve months, and whether all did. -/
  | paymentsReturned (count : Nat) (all : Bool)
  | sharedAddress (s : SharedNotice)
  /-- Forgotten, unknown, or thought unnecessary. -/
  | noReason
deriving DecidableEq, Repr

structure MissingNotice where
  reason : NoNoticeReason
  /-- Day the notice went to the others. -/
  noticeDay : Day
  /-- The person has since given the corporation a current address in writing. -/
  newAddressGiven : Bool := false
  /-- The records have an email address that the corporation may use. -/
  emailUsable : Bool := false
  /-- For a waiver: the charter and the bylaws do not ask that it name the business or purpose of the meeting, or it does. Few ask. Leave it out only if
  nobody doubts it. -/
  waiverAsDocumentsAsk : Option Bool := some true
  /-- The meeting is about undoing a dissolution (§311) or reviving the company (§312). The rules on one notice for a shared address then do not apply. -/
  lettersOnly : Bool := false
deriving DecidableEq, Repr

namespace MissingNotice
/-- If returned mail is the reason, there was enough of it, and no other way to reach the person. -/
def Unreachable (m : MissingNotice) : Prop :=
  match m.reason with
  | .mailReturned n between => 2 ≤ n ∧ between = true ∧ m.newAddressGiven = false ∧ m.emailUsable = false
  | .paymentsReturned n all => 2 ≤ n ∧ all = true ∧ m.newAddressGiven = false
  | _ => True
/-- If a shared address is the reason, the person agreed to a single notice or counts as having agreed. -/
def SharingAccepted (m : MissingNotice) : Prop :=
  match m.reason with
  | .sharedAddress (.didNotObject told) => 60 < told.until m.noticeDay
  | .sharedAddress .noConsent => False
  | _ => True
instance (m : MissingNotice) : Decidable m.Unreachable := by unfold Unreachable; split <;> infer_instance
instance (m : MissingNotice) : Decidable m.SharingAccepted := by unfold SharingAccepted; split <;> infer_instance
end MissingNotice

def missingNoticeRules : List (Rule MissingNotice) := [
  .dec "222b.everyone" (dgcl "222" "(b)" "to each stockholder entitled to vote at such meeting")
    "Every stockholder entitled to vote got the notice, or there is a reason that the statute accepts." (·.reason ≠ .noReason),
  .dec "229.attendance" (dgcl "229" ""
      "Attendance of a person at a meeting shall constitute a waiver of notice of such meeting, except when the person attends a meeting for the express purpose of objecting at the beginning of the meeting")
    "Coming to the meeting makes up for a missing notice, but not if the person came only to object to it."
    (·.reason ≠ .attended true),
  (Rule.attested "229.waiver-purpose" (dgcl "229" ""
      "need be specified in any written waiver of notice or any waiver by electronic transmission unless so required by the certificate of incorporation or the bylaws")
    "A waiver names the business of the meeting if the charter or the bylaws ask for that." (·.waiverAsDocumentsAsk)).when (·.reason = .waived),
  .dec "230b.returned" (dgcl "230" "(b)"
      "notice of 2 consecutive annual meetings, and all notices of meetings or of the taking of action by written consent without a meeting to such person during the period between such 2 consecutive annual meetings, or (2) all, and at least 2, payments (if sent by first-class mail) of dividends or interest on securities during a 12-month period")
    "A stockholder was left out for returned mail only after two annual meetings or two payments, and with no new address or usable email."
    (·.Unreachable),
  -- A single notice addressed to both, without their consent, may still have reached both.
  .split "233.shared-address" (dgcl "233" "(b)"
      "Any stockholder who fails to object in writing to the corporation, within 60 days of having been given written notice by the corporation of its intention to send the single notice permitted under subsection (a) of this section, shall be deemed to have consented")
    "One notice for several stockholders at an address: they agreed, or did not object in the 60 days after being told."
    (·.SharingAccepted),
  .split "233d.excluded-notices" (dgcl "233" "(d)" "This section shall not apply to § 164, § 296, § 311, § 312 or § 324 of this title.")
    "One notice for a shared address is not relied on for a meeting to undo a dissolution or to revive the company."
    (fun m => m.lettersOnly = false ∨ ¬ m.reason matches .sharedAddress _)
]

/-- Somebody says that a notice was never sent, and the company has a sworn statement that it was. Does the statement prove it, unless somebody shows the
opposite? -/
structure NoticeAffidavit where
  /-- The secretary, an assistant secretary, the transfer agent or another agent of the company made it. `null` if it is doubtful that this person acts for
  the company. -/
  byAgent : Option Bool
  /-- It was made under oath. An email or an unsworn note is not enough. -/
  sworn : Bool
  fraud : Option Bool
deriving DecidableEq, Repr

def noticeAffidavitRules : List (Rule NoticeAffidavit) := [
  .attested "232f.affidavit" (dgcl "232" "(f)" "An affidavit of the secretary or an assistant secretary or of the transfer agent or other agent of the corporation that notice has been given")
    "The secretary, the transfer agent or another agent of the company says under oath that notice was given." (fun a => if a.sworn = true then a.byAgent else some false),
  .attested "232f.no-fraud" (dgcl "232" "(f)" "shall, in the absence of fraud, be prima facie evidence of the facts stated therein") "There was no fraud." (·.fraud.map (!·))
]

/-! ## §223(c)-(d): vacancies -/

/-- Directors who resign as of a later date take part in choosing who follows them. -/
structure SuccessorChoice where
  /-- Directors in office at the vote, those who are leaving included. -/
  inOffice : Nat
  yes : Nat
  /-- The charter or the bylaws provide otherwise. -/
  otherwiseProvided : Bool
  resignationEffective : Day
  /-- Day the new director takes the seat. -/
  seatTaken : Day
deriving DecidableEq, Repr

def successorChoiceRules : List (Rule SuccessorChoice) := [
  .dec "223d.vote" (dgcl "223" "(d)"
      "a majority of the directors then in office, including those who have so resigned, shall have power to fill such vacancy or vacancies")
    "A majority of the directors in office chose the successor. Those who are leaving count, and may vote."
    (fun s => s.yes ≤ s.inOffice ∧ (Threshold.majority : Threshold .inOffice).Met s.yes ⟨s.inOffice⟩),
  .dec "223d.power" (dgcl "223" "(d)" "Unless otherwise provided in the certificate of incorporation or bylaws, when 1 or more directors shall resign from the board, effective at a future date")
    "The charter and bylaws leave this to the directors." (·.otherwiseProvided = false),
  .dec "223d.timing" (dgcl "223" "(d)" "the vote thereon to take effect when such resignation or resignations shall become effective")
    "The successor takes the seat once the resignation takes effect." (fun s => s.resignationEffective ≤ s.seatTaken)
]

/-- Stockholders ask the court for an election because the remaining directors would fill, or have filled, the seats. -/
structure ShortBoardElection where
  /-- Directors in office when the seats were filled, or now if they are still empty. Leave out those chosen to fill them. -/
  directorsInOffice : Nat
  /-- Seats on the board, vacant ones included, before any increase now being filled. -/
  wholeBoard : Nat
  /-- Votes that those who apply have for these seats. -/
  applicants : Nat
  /-- All votes outstanding for these seats. -/
  outstanding : Nat
deriving DecidableEq, Repr

def shortBoardElectionRules : List (Rule ShortBoardElection) := [
  .dec "223c.short-board" (dgcl "223" "(c)" "the directors then in office shall constitute less than a majority of the whole board")
    "Fewer than a majority of the seats are filled."
    (fun e => ¬ (Threshold.majority : Threshold .wholeBoard).Met e.directorsInOffice ⟨e.wholeBoard⟩),
  .dec "223c.ten-percent" (dgcl "223" "(c)"
      "any stockholder or stockholders holding at least 10 percent of the voting stock at the time outstanding having the right to vote for such directors")
    "Those who apply hold at least 10% of the votes for these seats."
    (fun e => (Threshold.atLeast 1 10 : Threshold .outstanding).Met e.applicants ⟨e.outstanding⟩)
]

/-! ## §223(a), (b): new seats, a board with nobody left, and how long a replacement serves -/

/-- Stockholders, not directors, fill an empty or new seat. For the vote see the checks on elections. -/
structure SeatFilledByHolders where
  /-- The charter or bylaws leave this to the directors alone. If only the bylaws do, the stockholders may be able to change them first. -/
  onlyDirectors : Option Bool
  /-- One class or series elects this seat, and other stockholders fill it. The text points to the class alone, or the directors it elected
  (§§141(d), 223(a)(2)), unless the charter says otherwise. No ruling was found, so this stays open. -/
  classSeat : Bool := false
deriving DecidableEq, Repr

def seatFilledByHoldersRules : List (Rule SeatFilledByHolders) := [
  .split "223a2.class-seat" (dgcl "223" "(a)(2)" "vacancies and newly created directorships of such class or classes or series may be filled by a majority of the directors elected by such class or classes or series thereof then in office")
    "The seat is not one that a single class or series elects. If it is, who may fill it needs a closer look."
    (·.classSeat = false)
]

inductive EmptyBoardApplicant where
  | stockholder
  | officer
  /-- An executor, trustee, guardian or similar person acting for a stockholder. -/
  | actingForStockholder
  | somebodyElse
deriving DecidableEq, Repr

/-- No director is left. Who may call a stockholder meeting, or ask the Court of Chancery to order an election? No minimum holding is needed. -/
structure EmptyBoard where
  directorsLeft : Nat
  applicant : EmptyBoardApplicant
deriving DecidableEq, Repr

def emptyBoardRules : List (Rule EmptyBoard) := [
  .dec "223a.nobody-left" (dgcl "223" "(a)" "by reason of death or resignation or other cause, a corporation should have no directors in office")
    "No director is left in office." (·.directorsLeft = 0),
  .dec "223a.who-asks" (dgcl "223" "(a)"
      "then any officer or any stockholder or an executor, administrator, trustee or guardian of a stockholder, or other fiduciary entrusted with like responsibility for the person or estate of a stockholder, may call a special meeting of stockholders")
    "An officer, a stockholder or someone acting for a stockholder asks." (·.applicant ≠ .somebodyElse)
]

/-- Must a director whom the board chose for an empty or new seat stand for election at this annual meeting? Without classes, always: every
seat is up each year (§211(b)). Not for a seat that one class of stock elects for a term set in the charter (§141(d)). -/
structure ReplacementTerm where
  /-- The board is divided into classes with terms of two or three years. -/
  dividedIntoClasses : Bool
  /-- If so: the class of this seat is up for election at this meeting. -/
  classUp : Option Bool := none
deriving DecidableEq, Repr

def replacementTermRules : List (Rule ReplacementTerm) := [
  (Rule.attested "223b.class" (dgcl "223" "(b)"
      "shall hold office until the next election of the class for which such directors shall have been chosen, and until their successors shall be elected and qualified")
    "On a board with classes, a replacement serves until the next election of the class of that seat." (·.classUp)).when
    (·.dividedIntoClasses = true)
]

/-! ## §§225(c), 226: when a court steps in -/

/-- Who asks the Court of Chancery. -/
inductive ChanceryApplicant where
  | stockholder
  | corporation
  | director
  | someoneElse
deriving DecidableEq, Repr

inductive DeadlockGround where
  /-- (a)(1): a meeting was held to elect directors, and nobody was elected to follow those whose terms are up. -/
  | stockholdersDivided (meetingHeld successorsMissing : Bool)
  /-- (a)(2): the directors are divided. `noVote`: the board cannot reach the vote it needs. `harm`: the business suffers
  irreparable injury or is threatened with it. `stockholdersStuck`: the stockholders cannot end the division. -/
  | directorsDivided (noVote : Bool) (harm stockholdersStuck : Option Bool)
  /-- (a)(3): the business is abandoned. `tooLong`: a reasonable time has passed without steps to wind it up. -/
  | abandoned (tooLong : Option Bool)
deriving DecidableEq, Repr

namespace DeadlockGround
def ElectionFailed (g : DeadlockGround) : Prop :=
  match g with | stockholdersDivided held missing => held = true ∧ missing = true | _ => True
def BoardStuck (g : DeadlockGround) : Prop :=
  match g with | directorsDivided v h s => v = true ∧ h = some true ∧ s = some true | _ => True
def BoardNotStuck (g : DeadlockGround) : Prop :=
  match g with | directorsDivided v h s => v = false ∨ h = some false ∨ s = some false | _ => False
instance (g : DeadlockGround) : Decidable g.ElectionFailed := by unfold ElectionFailed; split <;> infer_instance
instance (g : DeadlockGround) : Decidable g.BoardStuck := by unfold BoardStuck; split <;> infer_instance
instance (g : DeadlockGround) : Decidable g.BoardNotStuck := by unfold BoardNotStuck; split <;> infer_instance
theorem not_both (g : DeadlockGround) (h : g.BoardNotStuck) : ¬ g.BoardStuck := by
  cases g with
  | directorsDivided v h' s =>
    rintro ⟨h1, h2, h3⟩
    rcases h with h | h | h <;> simp_all
  | _ => exact h.elim
end DeadlockGround

inductive CourtHelper where
  | custodian
  /-- `insolvent`: the company cannot pay its debts as they fall due, or owes more than it has. -/
  | receiver (insolvent : Option Bool)
deriving DecidableEq, Repr

/-- Somebody asks the court to appoint a custodian, or a receiver if the corporation is insolvent. The court may; it need not. -/
structure CustodianRequest where
  by_ : ChanceryApplicant
  ground : DeadlockGround
  /-- Leave it out for a custodian. -/
  wants : CourtHelper := .custodian
deriving DecidableEq, Repr

def custodianRules : List (Rule CustodianRequest) := [
  .dec "226a.stockholder" (dgcl "226" "(a)" "The Court of Chancery, upon application of any stockholder, may appoint 1 or more persons to be custodians")
    "A stockholder asks. A director without shares cannot." (·.by_ = .stockholder),
  .attested "226a.receiver" (dgcl "226" "(a)" "to be custodians, and, if the corporation is insolvent, to be receivers")
    "A receiver is named only if the company is insolvent. Otherwise it is a custodian." (fun c => match c.wants with | .receiver i => i | .custodian => some true),
  .dec "226a1.no-election" (dgcl "226" "(a)(1)"
      "At any meeting held for the election of directors the stockholders are so divided that they have failed to elect successors to directors whose terms have expired")
    "If the stockholders are divided, a meeting was held to elect directors and failed to replace those whose terms are up."
    (·.ground.ElectionFailed),
  .split "226a2.board-deadlock" (dgcl "226" "(a)(2)"
      "The business of the corporation is suffering or is threatened with irreparable injury because the directors are so divided respecting the management of the affairs of the corporation that the required vote for action by the board of directors cannot be obtained and the stockholders are unable to terminate this division")
    "If the directors are divided, no board vote can pass, the stockholders cannot end it, and the business is being badly hurt."
    (·.ground.BoardStuck) (·.ground.BoardNotStuck) (fun c h => c.ground.not_both h),
  .attested "226a3.abandoned" (dgcl "226" "(a)(3)"
      "The corporation has abandoned its business and has failed within a reasonable time to take steps to dissolve, liquidate or distribute its assets.")
    "If the business is abandoned, a reasonable time has passed without steps to wind it up."
    (fun c => match c.ground with | .abandoned t => t | _ => some true)
]

/-- What a custodian named under §226 wants to do. -/
inductive CustodianAct where
  /-- Carry on the business, including what is sold or paid in its usual course. -/
  | carryOn
  /-- Sell off the company's assets and pay them out, or otherwise wind it up. `courtAllows`: the court ordered or allowed it. `forThatReason`: the custodian was
  named because the business was abandoned, or because a stockholder of a close corporation has a right to have it dissolved (§352(a)(2)). -/
  | windUp (courtAllows forThatReason : Option Bool)
deriving DecidableEq, Repr

def CustodianAct.InPower (a : CustodianAct) : Prop :=
  match a with | .carryOn => True | .windUp court reason => court = some true ∨ reason = some true
instance (a : CustodianAct) : Decidable a.InPower := by unfold CustodianAct.InPower; split <;> infer_instance

/-- May a custodian named by the Court of Chancery do this? -/
structure CustodianPower where
  act : CustodianAct
deriving DecidableEq, Repr

def custodianPowerRules : List (Rule CustodianPower) := [
  .split "226b.no-liquidation" (dgcl "226" "(b)" "the authority of the custodian is to continue the business of the corporation and not to liquidate its affairs and distribute its assets")
    "A custodian runs the company. To wind it up takes an order of the court, or a business that was abandoned or that a stockholder may have dissolved."
    (·.act.InPower) (·.act = .windUp (some false) (some false)) (fun _ h h' => by simp [h, CustodianAct.InPower] at h')
]

/-- Somebody asked the Court of Chancery for a custodian or receiver (see `custodian-request`). Did the state's lawyer have to be told, and was that done? -/
structure CharityCopy where
  /-- A company without stock that is exempt from tax as a charity (§501(c)(3) of the tax code). -/
  charity : Bool
  /-- Day the application was filed with the court. -/
  filed : Day
  /-- Day a copy went to the Attorney General of Delaware. -/
  copySent : Event
  today : Day
deriving DecidableEq, Repr

def charityCopyDuties : List (Rule CharityCopy) := [
  ((Rule.split "226c.charity-copy" (dgcl "226" "(c)" "to the Attorney General of the State of Delaware within 1 week of its filing with the Court of Chancery")
    "For a charity, a copy of the application went to the Attorney General within a week."
    (fun c => ∃ d ∈ c.copySent.day?, c.filed.until d ≤ 7) (fun c => 7 < c.filed.until c.today ∧ ∀ d ∈ c.copySent.day?, 7 < c.filed.until d)
    (fun _ ⟨_, h⟩ ⟨d, hd, h'⟩ => by have := h d hd; omega)).dated (·.copySent)).when (·.charity = true)
]

/-- Removing a director through the court, when the stockholders do not. -/
structure CourtRemoval where
  /-- The corporation, or a stockholder who sues on its behalf. -/
  by_ : ChanceryApplicant
  /-- Convicted of a felony in connection with the duties of a director of this corporation. -/
  felony : Bool
  /-- An earlier judgment on the merits found a breach of the duty of loyalty to this corporation. -/
  disloyal : Bool
  /-- The acts behind it were not done in good faith. -/
  badFaith : Option Bool
  /-- Removal by the court is needed to avoid irreparable harm to the corporation. -/
  needed : Option Bool
deriving DecidableEq, Repr

def courtRemovalRules : List (Rule CourtRemoval) := [
  .dec "225c.applicant" (dgcl "225" "(c)" "upon application by the corporation, or derivatively in the right of the corporation by any stockholder")
    "The corporation asks, or a stockholder on its behalf." (fun r => r.by_ = .corporation ∨ r.by_ = .stockholder),
  .dec "225c.earlier-case" (dgcl "225" "(c)"
      "If 1 or more directors has been convicted of a felony in connection with the duties of such director or directors to the corporation, or if there has been a prior judgment on the merits by a court of competent jurisdiction that 1 or more directors has committed a breach of the duty of loyalty")
    "Another case already ended in a felony conviction or a judgment of disloyalty over the director's duties here."
    (fun r => r.felony = true ∨ r.disloyal = true),
  .attested "225c.bad-faith" (dgcl "225" "(c)"
      "if the Court determines that the director or directors did not act in good faith in performing the acts resulting in the prior conviction or judgment")
    "The director did not act in good faith." (·.badFaith),
  .attested "225c.needed" (dgcl "225" "(c)" "judicial removal is necessary to avoid irreparable harm to the corporation")
    "Without removal, the corporation would suffer harm that cannot be repaired." (·.needed)
]

/-! ## §225: disputes about an office or a vote -/

inductive OfficeDisputeApplicant where
  /-- In the stock ledger. -/
  | stockholder
  /-- Owns shares through a broker or another holder. -/
  | behindABroker
  /-- In office now, or says so. -/
  | director
  /-- An officer (president, secretary, ...) whose own right to the office is in dispute. -/
  | officerInDispute
  | corporation
  | somebodyElse
deriving DecidableEq, Repr

inductive OfficeDisputeMatter where
  /-- The election, appointment, removal or resignation of a director or officer. -/
  | directorOrOfficer
  /-- The result of a stockholder vote to remove a director: both parts of §225 fit. -/
  | removalVote
  /-- The result of a stockholder vote on anything else, such as a plan, an amendment or a merger. -/
  | otherVote
deriving DecidableEq, Repr

/-- May this person use the special procedure of §225 to have the Court of Chancery decide who holds an office, or how a stockholder vote came
out? Other kinds of lawsuits are not looked at. For removing a director after a conviction see `court-removal`. -/
structure OfficeDispute where
  matter : OfficeDisputeMatter
  applicant : OfficeDisputeApplicant
deriving DecidableEq, Repr

def officeDisputeRules : List (Rule OfficeDispute) := [
  .split "225.broker" (dgcl "225" "(b)" "Upon application of any stockholder")
    "The applicant is in the stock ledger. Whether an owner behind a broker counts as a stockholder here is left open."
    (·.applicant ≠ .behindABroker),
  (Rule.dec "225a.applicant" (dgcl "225" "(a)" "Upon application of any stockholder or director, or any officer whose title to office is contested")
    "About a director or officer: a stockholder, a director, or the officer whose office is in dispute asks. About a vote to remove one, the corporation may too."
    (fun d => d.applicant ∈ [.stockholder, .behindABroker, .director, .officerInDispute] ∨
      (d.matter = .removalVote ∧ d.applicant = .corporation))).when (·.matter ≠ .otherVote),
  (Rule.dec "225b.applicant" (dgcl "225" "(b)"
      "Upon application of any stockholder or upon application of the corporation itself, the Court of Chancery may hear and determine the result of any vote of stockholders upon matters other than the election of directors or officers")
    "About any other vote: a stockholder or the corporation itself asks. Being a director is not enough."
    (·.applicant ∈ [.stockholder, .behindABroker, .corporation])).when (·.matter = .otherVote)
]

/-- Somebody went to court over who holds an office, or to remove a director, and served the papers on the registered agent. Did the agent pass them on? For a
dispute about any other vote (§225(b)) there is no such duty. -/
structure OfficePapers where
  /-- A copy went to the company, to the person whose office is in dispute or who is to be removed, and to anybody else who claims the office. -/
  sentToAll : Option Bool
  /-- It went at once, by registered letter with postage paid, to the last address that the agent knows or that the applicant gave. An email is not enough. -/
  registeredAtOnce : Option Bool
deriving DecidableEq, Repr

def officePapersDuties : List (Rule OfficePapers) := [
  .attested "225a.forwarding" (dgcl "225" "(a)"
      "the registered agent shall forward immediately a copy of the application to the corporation and to the person whose title to office is contested and to the person, if any, claiming such office")
    "The registered agent sent a copy to the company and to each person concerned." (·.sentToAll),
  .attested "225a.registered-letter" (dgcl "225" "(a)" "in a postpaid, sealed, registered letter addressed to such corporation and such person at their post-office addresses last known to the registered agent")
    "The copies went at once, by registered letter." (·.registeredAtOnce)
]

/-! ## §228(a), (c), (d): one signed consent -/

/-- Where the consent was delivered. -/
inductive ConsentAddress where
  | principalOffice
  /-- The officer or agent who keeps the minute book. -/
  | minuteKeeper
  /-- The registered office in Delaware. `byHandOrCertified`: by hand, or by certified or registered mail with return
  receipt. -/
  | registeredOffice (byHandOrCertified : Bool)
  /-- An email address or website that the corporation designated for consents. `showsWhoAndWhen`: one can tell who
  consented and on what day it arrived. -/
  | designatedSystem (showsWhoAndWhen : Bool)
  | elsewhere
deriving DecidableEq, Repr

/-- One stockholder's consent, counted toward an action. `Consent` in `Meetings.lean` is the action as a whole. -/
structure SignedConsent where
  signed : Bool
  /-- It sets out the action that is taken. -/
  statesAction : Bool
  deliveredTo : ConsentAddress
  /-- It arrived on paper. -/
  onPaper : Bool
  /-- It was signed electronically. -/
  electronicSignature : Bool
  /-- For a consent emailed to an officer, an office or any other address: the company takes consents at that address, by its
  bylaws or by habit (§116(a)(3)). If it does, the address is a system designated for consents: enter `designatedSystem`. -/
  addressTakesConsents : Option Bool := none
  /-- `(day this was said, day it takes effect)`, if the signer postponed the effect. -/
  postponed : Option (Day × Day) := none
  /-- If so: the corporation was given evidence of what the signer said about it. -/
  evidenceGiven : Option Bool := none
  holderWhenSigned : Bool := true
  /-- Without a date fixed by the board, the record date is the day the first signed consent was delivered or, if the law wants the
  board to act first, the day it did (§213(b)). -/
  holderOnRecordDate : Bool
  /-- Day the action took effect: enough consents had been delivered, and any postponed ones among them had taken effect. -/
  effectiveOn : Day
  revokedOn : Event := .never
  /-- It says that it cannot be taken back, or an agreement does. -/
  irrevocable : Bool := false
  /-- Leave it out only if no copy of a consent signed on paper was delivered in its place. -/
  handedIn : DocumentCopy := .original
deriving DecidableEq, Repr

namespace SignedConsent
def AddressOk (c : SignedConsent) : Prop :=
  match c.deliveredTo with
  | .principalOffice | .minuteKeeper => True
  | .registeredOffice ok => ok = true
  | .designatedSystem ok => ok = true
  | .elsewhere => False
instance (c : SignedConsent) : Decidable c.AddressOk := by unfold AddressOk; split <;> infer_instance
/-- Delivered to one of the offices or persons of (d)(1)(i) to (iii), not to a system. -/
def ToOffice (c : SignedConsent) : Prop := match c.deliveredTo with | .designatedSystem _ | .elsewhere => False | _ => True
/-- Emailed to an address that may be one where the company takes consents: a system "designated" by conduct (§116(a)(3)). -/
def MaybeSystem (c : SignedConsent) : Prop :=
  match c.deliveredTo with | .designatedSystem _ => False | _ => c.onPaper = false ∧ c.addressTakesConsents ≠ some false
instance (c : SignedConsent) : Decidable c.ToOffice := by unfold ToOffice; split <;> infer_instance
instance (c : SignedConsent) : Decidable c.MaybeSystem := by unfold MaybeSystem; split <;> infer_instance
/-- Day this consent takes effect: with the action or, if the signer chose a later day, then. -/
def ownEffect (c : SignedConsent) : Day :=
  match c.postponed with
  | some (_, d) => if c.effectiveOn ≤ d then d else c.effectiveOn
  | none => c.effectiveOn
theorem le_ownEffect (c : SignedConsent) : c.effectiveOn ≤ c.ownEffect := by
  unfold ownEffect; split
  · split
    · assumption
    · exact Int.le_refl _
  · exact Int.le_refl _
end SignedConsent

def signedConsentRules : List (Rule SignedConsent) := [
  .dec "228a.signed" (dgcl "228" "(a)" "if a consent or consents, setting forth the action so taken, shall be signed by the holders of outstanding stock")
    "The consent sets out the action and is signed." (fun c => c.signed = true ∧ c.statesAction = true),
  .split "228d.delivery" (dgcl "228" "(d)(1)" "A consent permitted by this section shall be delivered:")
    "It went to the principal office, the keeper of the minute book, the registered office (by hand or certified mail) or the system set up for consents."
    (·.AddressOk) (fun c => ¬ c.AddressOk ∧ ¬ c.MaybeSystem) (fun _ h => h.1),
  -- Emailed to an officer, a consent may have reached a system "designated" by the company's conduct (§116(a)(3)): a question
  -- until someone rules that out. A scan of a paper consent may stand for the original, but the section does not say that it
  -- may arrive by email.
  (Rule.split "228d.paper" (dgcl "228" "(d)(2)"
      "if such consent is delivered pursuant to clause (i), (ii) or (iii) of paragraph (d)(1) of this section, such consent must be reproduced and delivered in paper form")
    "A consent signed electronically was printed and delivered on paper, unless it went to the system set up for consents."
    (·.onPaper = true) (fun c => c.onPaper = false ∧ c.electronicSignature = true ∧ c.addressTakesConsents = some false)
    (fun _ h h' => by simp [h.1] at h')).when (·.ToOffice),
  .attested "228d2.copy" (dgcl "228" "(d)(2)" "shall be a complete reproduction of the entire original writing")
    "A copy of a paper consent counts only if it shows the whole original." (·.handedIn.whole),
  .dec "228c.postponed" (dgcl "228" "(c)" "occurring not later than 60 days after such instruction is given or such provision is made")
    "A consent meant to take effect later does so within 60 days." (fun c => ∀ p ∈ c.postponed, p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 60),
  -- Without evidence the postponement fails. Whether the consent then counts at once, the section does not say.
  (Rule.confirmed "228c.evidence" (dgcl "228" "(c)" "if evidence of the instruction or provision is provided to the corporation")
    "The corporation was given evidence that the consent takes effect later." (·.evidenceGiven)).when (·.postponed.isSome),
  .split "228c.in-effect" (dgcl "228" "(c)" "that such consent will be effective at a future time")
    "A consent meant to take effect later is not counted for an action that took effect before."
    (fun c => ∀ p ∈ c.postponed, p.2 ≤ c.effectiveOn)
    (fun c => c.evidenceGiven = some true ∧ ∃ p ∈ c.postponed, c.effectiveOn < p.2)
    (fun _ ⟨_, p, hp, h⟩ h' => by have := h' p hp; simp only [Day.lt_def, Day.le_def] at *; omega),
  (Rule.dec "228c.holder" (dgcl "228" "(c)"
      "If the person is not a stockholder or member of record when the consent is executed, the consent shall not be valid unless the person is a stockholder or member of record as of the record date")
    "Whoever signed before owning shares is a stockholder of record on the record date." (·.holderOnRecordDate = true)).when
    (·.holderWhenSigned = false),
  (Rule.dec "213b.holder" (dgcl "213" "(b)" "the record date for determining stockholders entitled to consent to corporate action without a meeting")
    "Whoever signed was a stockholder of record on the record date. Shares bought later do not count." (·.holderOnRecordDate = true)).when
    (·.holderWhenSigned = true),
  (Rule.split "228c.revoked" (dgcl "228" "(c)" "Unless otherwise provided, any such consent shall be revocable prior to its becoming effective.")
    "The signer did not take the consent back before it took effect."
    (fun c => ∀ d ∈ c.revokedOn.day?, c.ownEffect < d)
    (fun c => c.irrevocable = false ∧
      ∃ d ∈ c.revokedOn.day?, d < c.effectiveOn ∨ (c.evidenceGiven = some true ∧ d < c.ownEffect))
    (fun c ⟨_, d, hd, h⟩ h' => by
      have := h' d hd
      have := c.le_ownEffect
      simp only [Day.lt_def, Day.le_def] at *; omega)).dated (·.revokedOn)
]

/-! ## §231: inspectors and the closing of the polls -/

/-- The conduct of a vote at a meeting. -/
structure PollRecord where
  /-- Some voting stock is listed on a national exchange, or quoted on the system of a securities association. -/
  listedOrQuoted : Bool
  /-- Stockholders of record of the voting class that has the most. -/
  recordHolders : Nat
  /-- The charter or the bylaws make §231 apply to a corporation that it would not reach. -/
  documentsAdopt : Bool := false
  /-- Inspectors were appointed before the meeting or, if none could act, by whoever presided. -/
  inspectorsAppointed : Bool
  inspectorsSworn : Bool
  /-- They certified in writing the shares represented and the count of the votes. -/
  certifiedInWriting : Bool
  /-- Opening and closing of the polls were announced at the meeting, for each matter. -/
  pollTimesAnnounced : Bool
  /-- Votes, proxies or changes of vote were accepted after the polls closed. -/
  lateVotesTaken : Bool
  courtAllowedLate : Bool := false
  /-- The inspectors found out how many shares are outstanding and what votes they carry, which shares were represented, and which proxies and
  ballots were valid, and they counted every vote. -/
  countedAll : Option Bool := none
  /-- They kept a record of how they settled every challenge. True if there was none. -/
  challengesRecorded : Option Bool := none
  /-- They looked only at the proxies with their envelopes and electronic data, the ballots and the company's usual books. Anything else served
  only to settle votes of banks and brokers that were too many, and their certificate describes it. -/
  onlyAllowedSources : Option Bool := none
  /-- Whoever accepted proxies that were sent electronically, inspector or not, said on what information this rests, such as matching control numbers. Leave it out
  only if no proxy came in that way. -/
  electronicProxyBasis : Option Bool := some true
deriving DecidableEq, Repr

/-- §231 is for large or listed corporations, and for others whose charter or bylaws adopt it. -/
def PollRecord.Applies (p : PollRecord) : Prop :=
  p.listedOrQuoted = true ∨ 2000 < p.recordHolders ∨ p.documentsAdopt = true
deriving Decidable

def lateVoteRules : List (Rule PollRecord) := [
  (Rule.dec "231c.late-votes" (dgcl "231" "(c)"
      "No ballot, proxies or votes, nor any revocations thereof or changes thereto, shall be accepted by the inspectors after the closing of the polls unless the Court of Chancery upon application by a stockholder shall determine otherwise.")
    "No vote was taken after the polls closed, unless a court allowed it."
    (fun p => p.lateVotesTaken = false ∨ p.courtAllowedLate = true)).when (·.Applies)
]

/-- Kept apart from validity: the section does not say that a missing inspector undoes the vote. -/
def inspectorDuties : List (Rule PollRecord) := [
  (Rule.dec "231a.appointed" (dgcl "231" "(a)"
      "The corporation shall, in advance of any meeting of stockholders, appoint 1 or more inspectors to act at the meeting and make a written report thereof.")
    "A listed corporation, or one with more than 2,000 holders, appointed inspectors for the vote." (·.inspectorsAppointed = true)).when (·.Applies),
  (Rule.dec "231a.sworn" (dgcl "231" "(a)"
      "shall take and sign an oath faithfully to execute the duties of inspector with strict impartiality and according to the best of such inspector’s ability")
    "The inspectors signed an oath to be impartial." (·.inspectorsSworn = true)).when (·.Applies),
  (Rule.dec "231b.certified" (dgcl "231" "(b)(5)"
      "Certify their determination of the number of shares represented at the meeting, and their count of all votes and ballots.")
    "The inspectors certified the shares represented and the count." (·.certifiedInWriting = true)).when (·.Applies),
  (Rule.attested "231b.counted" (dgcl "231" "(b)(2)" "Determine the shares represented at a meeting and the validity of proxies and ballots")
    "The inspectors checked the shares, the proxies and the ballots, and counted every vote." (·.countedAll)).when (·.Applies),
  (Rule.attested "231b.challenges" (dgcl "231" "(b)(4)"
      "Determine and retain for a reasonable period a record of the disposition of any challenges made to any determination by the inspectors")
    "They kept a record of how each challenge was settled." (·.challengesRecorded)).when (·.Applies),
  (Rule.attested "231d.sources" (dgcl "231" "(d)" "In determining the validity and counting of proxies and ballots, the inspectors shall be limited to an examination of the proxies")
    "They looked only at what the law lets them look at." (·.onlyAllowedSources)).when (·.Applies),
  (Rule.dec "231c.announced" (dgcl "231" "(c)"
      "The date and time of the opening and the closing of the polls for each matter upon which the stockholders will vote at a meeting shall be announced at the meeting.")
    "The opening and closing of the polls were announced at the meeting." (·.pollTimesAnnounced = true)).when (·.Applies),
  -- Not from §231: it binds whoever accepts the proxies in any corporation.
  .attested "212c2.inspectors" (dgcl "212" "(c)(2)"
      "the inspectors or, if there are no inspectors, such other persons making that determination shall specify the information upon which they relied")
    "Whoever accepted electronic proxies said on what information this rests." (·.electronicProxyBasis)
]

/-! ## §§113(b), 115: clauses on proxy expenses and on courts -/

/-- A stockholder asks to be paid back for soliciting proxies, under a bylaw. -/
structure ProxyExpenseClaim where
  bylawAdopted : Day
  /-- The earliest record date of the election. -/
  firstRecordDate : Day
  /-- The claim meets the conditions that the bylaw sets, if any, and stays within its limits. -/
  conditionsMet : Option Bool := none
deriving DecidableEq, Repr

def proxyExpenseRules : List (Rule ProxyExpenseClaim) := [
  .attested "113a.conditions" (dgcl "113" "(a)" "subject to such procedures or conditions as the bylaws may prescribe")
    "The claim follows the procedure, the conditions and the limits in the bylaw." (·.conditionsMet),
  .dec "113b.record-date" (dgcl "113" "(b)" "No bylaw so adopted shall apply to elections for which any record date precedes its adoption.")
    "The bylaw is no later than any record date of the election." (fun c => c.bylawAdopted ≤ c.firstRecordDate)
]

/-- A clause of the charter or bylaws on other claims by stockholders, as stockholders or for the corporation. -/
structure OtherClaims where
  /-- They relate to the business or the affairs of the corporation, or to rights and powers in it. -/
  related : Option Bool
  /-- At least one court in Delaware with jurisdiction stays open for them. -/
  delawareCourtOpen : Bool
deriving DecidableEq, Repr

/-- A clause of the charter or bylaws on where stockholders must sue. -/
structure ForumClause where
  /-- For internal corporate claims, such as a breach of duty by a director: a court in Delaware stays open. False if only
  the courts of another state are allowed, or only arbitration. `none`: the clause does not cover them. -/
  internalDelawareOpen : Option Bool
  other : Option OtherClaims := none
  /-- The courts it names can hear these claims: some federal claims go to federal courts only, for instance. -/
  jurisdictionOk : Option Bool
deriving DecidableEq, Repr

def forumClauseRules : List (Rule ForumClause) := [
  .dec "115a.delaware-open" (dgcl "115" "(a)"
      "no provision of the certificate of incorporation or the bylaws may prohibit bringing such claims in the courts of this State")
    "Stockholders can still bring internal claims, such as a breach of duty by a director, in Delaware."
    (·.internalDelawareOpen ≠ some false),
  .dec "115c.delaware-court" (dgcl "115" "(c)" "allows a stockholder to bring such claims in at least 1 court in this State that has jurisdiction over such claims")
    "Other claims that the clause covers can be brought in at least one court in Delaware."
    (fun f => ∀ o ∈ f.other, o.delawareCourtOpen = true),
  .attested "115c.related" (dgcl "115" "(c)"
      "if such claims relate to the business of the corporation, the conduct of its affairs, or the rights or powers of the corporation or its stockholders, directors or officers")
    "Any other claims that the clause covers have to do with the corporation."
    (fun f => match f.other with | some o => o.related | none => some true),
  .attested "115.jurisdiction" (dgcl "115" "(a)" "consistent with applicable jurisdictional requirements")
    "The courts that the clause names can hear these claims." (·.jurisdictionOk)
]

/-! ## §232: the moment a notice counts as given -/

inductive NoticeSending where
  /-- Day it was put in the U.S. mail. -/
  | mail (deposited : Day) (postagePaid : Bool)
  /-- `none`: not yet. -/
  | courier (received leftAtAddress : Option Day)
  | email (sent : Day)
  /-- To a number that the stockholder accepted for notices. -/
  | fax (sent : Day)
  /-- Posted on a website or network. `toldOn`: day a separate notice of the posting was given; for a letter, the day it was mailed. -/
  | posting (posted : Day) (toldOn : Event)
  /-- Another electronic means that the stockholder accepted. -/
  | otherElectronic (sent : Day)
deriving DecidableEq, Repr

/-- Was a notice to a stockholder given by a certain day? It can count as given before anybody reads it. Whether this way of sending is allowed is for
`holder-notice`. -/
structure NoticeTime where
  sending : NoticeSending
  /-- The last day on which the notice could be given. -/
  neededBy : Day
  /-- The notice is one of those in §164 (sale of shares not paid for), §296 (claims against an insolvent company), §311 (undoing a dissolution),
  §312 (revival) or §324 (seized shares). For these, only the rule on letters applies. -/
  lettersOnly : Bool := false
deriving DecidableEq, Repr

namespace NoticeTime
/-- The day on which §232 treats the notice as given. -/
def givenOn (n : NoticeTime) : Option Day :=
  match n.sending with
  | .mail d paid => if paid then some d else none
  | .courier (some a) (some b) => some (if a ≤ b then a else b)
  | .courier a b => a <|> b
  | .email d | .fax d | .otherElectronic d => some d
  | .posting p told => told.day?.map fun t => if p ≤ t then t else p
def InTime (n : NoticeTime) : Prop := ∃ d ∈ n.givenOn, d ≤ n.neededBy
deriving Decidable
/-- For a posting: the separate notice about it. -/
def toldOn (n : NoticeTime) : Event := match n.sending with | .posting _ told => told | _ => .never
def isMail (n : NoticeTime) : Bool := n.sending matches .mail ..
def isCourier (n : NoticeTime) : Bool := n.sending matches .courier ..
def isEmail (n : NoticeTime) : Bool := n.sending matches .email _
def isFax (n : NoticeTime) : Bool := n.sending matches .fax _
def isPosting (n : NoticeTime) : Bool := n.sending matches .posting ..
def isOther (n : NoticeTime) : Bool := n.sending matches .otherElectronic _
end NoticeTime

def noticeTimeRules : List (Rule NoticeTime) := [
  .split "232h.letters-only" (dgcl "232" "(h)" "shall apply to § 164, § 296, § 311, § 312, or § 324 of this title")
    "The notice is a letter, or not one of those for which this law fixes only the day of a letter."
    (fun n => n.lettersOnly = false ∨ n.isMail = true),
  -- §232 does not say what becomes of a letter without enough postage that arrives all the same.
  (Rule.split "232a1.mailed" (dgcl "232" "(a)(1)" "If mailed, when the notice is deposited in the U.S. mail, postage prepaid")
    "A letter is given on the day it is mailed, with postage paid." (·.InTime) (fun n => ∃ g ∈ n.givenOn, n.neededBy < g)
    (fun _ ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => by simp only [Day.lt_def, Day.le_def, Option.mem_def] at *; simp_all; omega)).when (·.isMail = true),
  (Rule.dec "232a2.courier" (dgcl "232" "(a)(2)" "If delivered by courier service, the earlier of when the notice is received or left at such stockholder’s address")
    "By courier, it is given when it is received or left at the address, whichever comes first." (·.InTime)).when (fun n => n.isCourier = true ∧ n.lettersOnly = false),
  (Rule.dec "232a3.emailed" (dgcl "232" "(a)(3)" "If given by electronic mail, when directed to such stockholder’s electronic mail address")
    "An email is given on the day it is sent." (·.InTime)).when (fun n => n.isEmail = true ∧ n.lettersOnly = false),
  (Rule.dec "232c1.faxed" (dgcl "232" "(c)(1)" "If by facsimile telecommunication, when directed to a number at which the stockholder has consented to receive notice")
    "A fax is given on the day it is sent." (·.InTime)).when (fun n => n.isFax = true ∧ n.lettersOnly = false),
  (Rule.dec "232c2.posted" (dgcl "232" "(c)(2)" "If by a posting on an electronic network together with separate notice to the stockholder of such specific posting, upon the later of:")
    "A posting is given on the day of the posting or of the separate notice about it, whichever comes last." (·.InTime)).dated (·.toldOn) |>.when (fun n => n.isPosting = true ∧ n.lettersOnly = false),
  (Rule.dec "232c3.other" (dgcl "232" "(c)(3)" "If by any other form of electronic transmission, when directed to the stockholder")
    "By another electronic means, it is given on the day it is sent." (·.InTime)).when (fun n => n.isOther = true ∧ n.lettersOnly = false)
]

/-! ## §112: a stockholder's nominee in the company's own proxy papers -/

/-- Must the company name a stockholder's candidate for the board in its own proxy papers? The rules of the SEC, such as the one on a common proxy
card, are not looked at. -/
structure ProxyAccess where
  /-- A bylaw gives stockholders this right. -/
  bylawGives : Option Bool
  /-- The company itself asks stockholders for proxies for an election of directors. -/
  companySolicits : Bool
  /-- The stockholder and the candidate meet the conditions in the bylaw. -/
  conditionsMet : Option Bool
deriving DecidableEq, Repr

def proxyAccessRules : List (Rule ProxyAccess) := [
  .confirmed "112.bylaw" (dgcl "112" "" "The bylaws may provide that if the corporation solicits proxies with respect to an election of directors, it may be required")
    "A bylaw gives stockholders this right. Without one, §112 gives none." (·.bylawGives),
  .confirmed "112.solicits" (dgcl "112" "" "if the corporation solicits proxies with respect to an election of directors")
    "The company asks for proxies for an election of directors." (some ·.companySolicits),
  .attested "112.conditions" (dgcl "112" "" "to the extent and subject to such procedures or conditions as may be provided in the bylaws")
    "The stockholder and the candidate meet the conditions in the bylaw." (·.conditionsMet)
]

/-! ## §224: electronic records -/

/-- May the company keep a record only in electronic form? -/
structure ElectronicRecord where
  /-- It can be turned into a clearly legible paper copy within a reasonable time. -/
  printable : Option Bool
  isStockLedger : Bool
  /-- Only for the stock ledger: it can produce the list of stockholders for meetings, records partly paid, pledged, fiduciary and pooled shares
  (§§156, 159, 217(a), 218), and records transfers as Article 8 of the commercial code asks. -/
  ledgerComplete : Option Bool := none
deriving DecidableEq, Repr

def electronicRecordRules : List (Rule ElectronicRecord) := [
  .attested "224.printable" (dgcl "224" "" "provided that the records so kept can be converted into clearly legible paper form within a reasonable time")
    "The record can be turned into a clearly legible paper copy within a reasonable time." (·.printable),
  (Rule.attested "224.ledger" (dgcl "224" "" "can be used to prepare the list of stockholders specified in §§ 219 and 220 of this title")
    "A stock ledger can produce the list of stockholders, and records what the law asks." (·.ledgerComplete)).when (·.isStockLedger = true)
]

/-- The company keeps a record electronically, and somebody asks for it on paper. -/
structure PaperCopy where
  /-- The person who asks has a right to see the record, see `inspection-demand` and `director-inspection`. -/
  entitled : Option Bool
  /-- The company gave a clearly legible copy on paper. -/
  given : Option Bool
  /-- The copy shows the record as it is and leaves nothing out. Only then does it count like an original, in court too. -/
  accurate : Option Bool
deriving DecidableEq, Repr

def paperCopyDuties : List (Rule PaperCopy) := [
  (Rule.attested "224.on-request" (dgcl "224" "" "Any corporation shall convert any records so kept into clearly legible paper form upon the request of any person entitled to inspect such records")
    "Whoever has a right to see an electronic record and asks for it on paper gets a clearly legible copy." (·.given)).whenKnown (·.entitled),
  ((Rule.attested "224.accurate-copy" (dgcl "224" "" "to the same extent as an original paper record of the same information would have been, provided the paper form accurately portrays the record")
    "The copy shows the record as it is." (·.accurate)).whenKnown (·.entitled)).when (·.given = some true)
]

end GovLean.US.DE
