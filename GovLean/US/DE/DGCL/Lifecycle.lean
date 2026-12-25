import GovLean.US.DE.DGCL.Deals

/-!
# The life of a corporation: early changes, filings, shutting down, coming back, and special kinds

§§103, 109, 116, 131-136, 241, 242(b)(3) and (c), 245: filings and early changes. §§273-282: dissolution.
§§279, 291, 301: receivers. §300: wages at an insolvent company. §§311, 312: undoing a dissolution, reviving a void charter. §§325 to 330: who may sue.
§§341-355: close corporations. §§361-367: public benefit corporations. §§371-383: companies of other states. §395: "trust" in a name.

Outside this file: fees, taxes owed under other chapters, and what the Court of Chancery may order. Where a court "may" do something, a yes means that one may ask.
Amounts are in whole dollars unless a comment says otherwise.
-/

namespace GovLean.US.DE

/-! ## Shared pieces -/

namespace Lifecycle

/-- Everything needed is stated. -/
def StatesAll {α : Type} (needed stated : List α) : Prop := ∀ x ∈ needed, x ∈ stated
instance {α : Type} [DecidableEq α] (n s : List α) : Decidable (StatesAll n s) := by unfold StatesAll; infer_instance

/-- The same day `k` months later, or the last day of that month if it is shorter. -/
def monthsAfter (x : Day) (k : Nat) : Day :=
  let (y, m, d) := x.toYMD
  let i := m.toNat - 1 + k
  let first := Day.ymd (y.toNat + i / 12) (i % 12 + 1) 1
  let next := Day.ymd (y.toNat + (i + 1) / 12) ((i + 1) % 12 + 1) 1
  ⟨min (first.n + d - 1) (next.n - 1)⟩

/-- The last day of the period of §278: 3 years, or the later day that the Court of Chancery set. -/
def windUpEnd (dissolved : Day) (court : Option Day) : Day := court.getD (dissolved.addYears 3)

/-- Is the company dissolved by then? On the day itself it depends on the hour. -/
def dissolvedBy (dissolved on : Day) : Option Bool :=
  if dissolved < on then some true else if on < dissolved then some false else none

/-- For `whenKnown`: with a receiver or trustee in charge, the rules of the court may set other times and notices (§280(f)), so a breach becomes
an open question. -/
def statuteTimes (receiver : Option Bool) : Option Bool := if receiver = some false then some true else none

/-- §280(f): the times and notices of §280 are surely the right ones only if no receiver or trustee is in charge. -/
def noReceiver {α : Type} (id : String) (receiver : α → Option Bool) : Rule α :=
  .confirmed id (dgcl "280" "(f)" "be subject to variation by, or in the manner provided in, the Rules of the Court of Chancery")
    "No receiver or trustee named by the Court of Chancery is in charge. With one, the court's rules may set other times and notices." (receiver · |>.map (!·))

end Lifecycle

open Lifecycle

/-! ## §103: signing a filing, when it takes effect, correcting it -/

inductive FilingSigner where
  | incorporators
  | authorizedOfficer
  /-- A majority of the directors, or those the board designated. -/
  | directors
  /-- Record holders of a majority of the outstanding shares, or those they designated. -/
  | majorityHolders
  | allHolders
  /-- The person for whom an incorporator who is no longer available had acted, as employee or agent. -/
  | principalOfIncorporator
  /-- The successor or assignee of an incorporator, such as an heir. Never for the original charter. -/
  | successorOfIncorporator
  /-- Somebody else, such as a receiver or a trustee in bankruptcy. -/
  | other
deriving DecidableEq, Repr

/-- An instrument filed with the Secretary of State. If another section names other signers, that section prevails (§103(e)). -/
structure StateFiling where
  /-- The original charter, or a filing made before the first directors are elected when the charter names none. -/
  beforeFirstBoard : Bool
  /-- The original charter itself. Nobody can sign it in place of an incorporator. -/
  original : Bool := false
  signer : FilingSigner
  /-- If somebody signs for an incorporator who is not available: the document says so and gives the reason, says that the incorporator
  had acted for the person who signs, and that this signature is authorized and not wrongful. -/
  explainsAbsence : Option Bool := none
  /-- The instrument shows that there are no officers. -/
  showsNoOfficers : Bool := false
  /-- The instrument shows that there are no directors. -/
  showsNoDirectors : Bool := false
  /-- Another section names who signs this kind of document. Examples: giving up a company that never started (§§274, 276(b)),
  what the registered agent files (§§134-136), and a certificate of merger if a partnership survives, where a general partner signs, or an LLC,
  where a person signs whom it authorized (§§263(c), 264(c)). If this is left out, the answer assumes that no other section
  applies. -/
  signerSetElsewhere : Option Bool := none
  filed : Day
  /-- The day it takes effect: the filing date, unless the instrument names a later one. -/
  effective : Day
  /-- Every fact stated in the document is true, and will still be true on the day it takes effect. The signer vouches for this under penalties of
  perjury. -/
  factsTrue : Option Bool
deriving DecidableEq, Repr

def StateFiling.SignerOk (f : StateFiling) : Prop :=
  if f.beforeFirstBoard = true ∨ f.original = true then f.signer = .incorporators ∨
    (f.original = false ∧ f.signer = .principalOfIncorporator ∧ f.explainsAbsence = some true) ∨
    (f.original = false ∧ f.signer = .successorOfIncorporator)
  else f.signer = .authorizedOfficer ∨ f.signer = .allHolders ∨
    (f.signer = .directors ∧ f.showsNoOfficers = true) ∨
    (f.signer = .majorityHolders ∧ f.showsNoOfficers = true ∧ f.showsNoDirectors = true)
deriving Decidable

/-- Somebody signs for an incorporator, and nobody has checked what the document says about it. -/
def StateFiling.AbsenceUnclear (f : StateFiling) : Prop :=
  f.beforeFirstBoard = true ∧ f.signer = .principalOfIncorporator ∧ f.explainsAbsence = none
deriving Decidable

def stateFilingRules : List (Rule StateFiling) := [
  .split "103a.signer" (dgcl "103" "(a)(2)" "By any authorized officer of the corporation")
    "The right person signed: the incorporators at first, later an authorized officer. Directors or a majority of the holders may sign only if the document shows that nobody ranks before them. For some documents another section names the signer."
    (fun f => f.SignerOk ∧ f.signerSetElsewhere ≠ some true)
    (fun f => ¬ f.SignerOk ∧ (f.original = true ∨ f.signer ≠ .other ∧ f.signerSetElsewhere = some false ∧ ¬ f.AbsenceUnclear)) (fun _ h h' => h.1 h'.1),
  .dec "103d.ninety-days" (dgcl "103" "(d)"
      "such time shall not be later than a time on the ninetieth day after the date of its filing")
    "The filing takes effect on the day it is filed or at most 90 days later."
    (fun f => f.filed ≤ f.effective ∧ f.filed.until f.effective ≤ 90),
  -- The section does not say that a false document is void.
  .attested "103b.true" (dgcl "103" "(b)(2)"
      "the facts stated therein shall be true at the time such instrument becomes effective in accordance with this chapter")
    "What the document states is true on the day it takes effect. If not, the signer may be punished for perjury." (·.factsTrue)
]

inductive FiledPaperChange where
  /-- The deal or the step is called off. -/
  | calledOff
  /-- It will take effect on another day. -/
  | movedTo (day : Day)
deriving DecidableEq, Repr

def FiledPaperChange.newDay? : FiledPaperChange → Option Day
  | .calledOff => none
  | .movedTo day => some day

/-- A document was filed with the state and names a later day on which it takes effect. Then the deal is called off, or that day is moved. Who may
decide this is for `board-abandonment` and `merger-revision`. -/
structure FiledPaperUpdate where
  /-- Day the document itself was filed. -/
  filed : Day
  /-- The day on which it was to take effect. -/
  effective : Day
  change : FiledPaperChange
  /-- Day a certificate of termination or of amendment of that document was filed with the state. -/
  changeFiled : Event
  today : Day
deriving DecidableEq, Repr

def filedPaperUpdateRules : List (Rule FiledPaperUpdate) := [
  -- On the day itself it depends on the hour.
  (Rule.split "103d.change-in-time" (dgcl "103" "(d)"
      "if the transaction is terminated or its terms are amended to change the future effective date or time prior to the future effective date or time")
    "The certificate that ends or changes the document was filed before the document took effect."
    (fun u => ∃ c ∈ u.changeFiled.day?, c < u.effective) (fun u => u.effective < u.today ∧ ∀ c ∈ u.changeFiled.day?, u.effective < c)
    (fun _ ⟨_, h⟩ ⟨c, hc, h'⟩ => by have := h c hc; simp only [Day.lt_def] at *; omega)).dated (·.changeFiled),
  -- Whether the 90 days run from the first filing or from the certificate that moves the day is not said.
  ((Rule.split "103d.moved-ninety-days" (dgcl "103" "(d)" "but such time shall not be later than a time on the ninetieth day after the date of its filing")
    "The new day is at most 90 days after the day on which the document itself was filed, and not before the change was filed."
    (fun u => ∀ day ∈ u.change.newDay?, u.filed ≤ day ∧ u.filed.until day ≤ 90 ∧ ∀ c ∈ u.changeFiled.day?, c ≤ day)
    (fun u => ∃ day ∈ u.change.newDay?, day < u.filed ∨ ∃ c ∈ u.changeFiled.day?, u.filed ≤ c ∧ 90 < c.until day)
    (fun _ ⟨day, hd, h⟩ h' => by
      obtain ⟨h1, h2, _⟩ := h' day hd
      rcases h with h | ⟨c, _, h3, h4⟩ <;> simp only [Day.lt_def, Day.le_def, Day.until] at * <;> omega)).dated (·.changeFiled)).when (·.change ≠ .calledOff)
]

inductive CorrectionReason where
  /-- The document does not say what was in fact decided. -/
  | misrecordsDecision
  /-- It was wrongly signed, sealed or acknowledged. -/
  | badExecution
  /-- The document says what was decided, but the text that was approved had the mistake in it. -/
  | mistakeInApprovedText
  /-- The company now wants something else. -/
  | newDecision
deriving DecidableEq, Repr

/-- A certificate of correction, or a corrected document filed in its place. -/
structure FilingCorrection where
  reason : CorrectionReason
  saysWhatIsWrong : Bool
  /-- A certificate of correction sets out the corrected part or, to cancel the document, says that it is nullified. A corrected
  document says so in its heading and sets out the whole text. -/
  givesCorrectedText : Bool
deriving DecidableEq, Repr

def filingCorrectionRules : List (Rule FilingCorrection) := [
  -- A mistake that was itself approved is left open: the document is then an accurate record of the action.
  .split "103f.reason" (dgcl "103" "(f)"
      "has been so filed and is an inaccurate record of the corporate action therein referred to, or was defectively or erroneously executed, sealed or acknowledged")
    "The filed document misstates what was decided, or was wrongly signed. A new decision needs an amendment, not a correction."
    (fun c => c.reason = .misrecordsDecision ∨ c.reason = .badExecution) (fun c => c.reason = .newDecision)
    (fun _ h h' => by simp [h] at h'),
  .dec "103f.content" (dgcl "103" "(f)"
      "the certificate of correction shall specify the inaccuracy or defect to be corrected and shall set forth the portion of the instrument in corrected form")
    "The correction says what was wrong and gives the corrected text."
    (fun c => c.saysWhatIsWrong = true ∧ c.givesCorrectedText = true)
]

/-- The state refused a filing because of a mistake, and the company sent a new one. Does the new one keep the date of the first? -/
structure ReplacedFiling where
  /-- The Secretary of State kept the first document "in suspension" and told the company so. The office may do this but need not. -/
  heldInSuspension : Option Bool
  /-- Business days from that message to the new document. -/
  businessDays : Nat
  /-- The new document was in proper form, and taxes and fees were paid with it. -/
  inOrder : Bool
deriving DecidableEq, Repr

def replacedFilingRules : List (Rule ReplacedFiling) := [
  .attested "103c4.held" (dgcl "103" "(c)(4)" "the Secretary of State may hold such instrument in suspension")
    "The state held the refused document in suspension and said so." (·.heldInSuspension),
  .dec "103c4.five-days" (dgcl "103" "(c)(4)" "within 5 business days after notice of such suspension is given to the filer")
    "A new document in proper form came within 5 business days, with taxes and fees." (fun r => r.businessDays ≤ 5 ∧ r.inOrder = true)
]

/-- A disaster, a power failure or the like stopped a filing. May the document keep the day of the first try? -/
structure EmergencyFilingDate where
  /-- The Secretary of State accepted this and set the earlier day as the filing date. `null`: not decided yet. That decision is final, unless
  somebody deceived the state: if so, enter `false`. -/
  stateAccepted : Option Bool
  /-- An "affidavit of extraordinary condition" came with the document. In it somebody who knows swears that there was an earlier try in good
  faith, says how, on which day and at what hour, and asks for that day. Also true if the state gave up the affidavit in writing. -/
  affidavit : Option Bool
  /-- The first try failed because of a war, a riot, a disaster, a failure of electricity or telephone at the state's office, or weather that closed
  it (§103(i)(2)). -/
  causedByEmergency : Option Bool
  /-- Business days from the end of the trouble to the delivery. -/
  businessDays : Option Nat
deriving DecidableEq, Repr

/-- The state's finding on the cause and the delay is "conclusive in the absence of actual fraud" (§103(i)(2)). -/
def emergencyFilingDateRules : List (Rule EmergencyFilingDate) := [
  .attested "103i.accepted" (dgcl "103" "(i)(1)" "then the Secretary of State may establish such date and time as the filing date of such instrument")
    "The state set the earlier day as the filing date. It may, but need not." (·.stateAccepted),
  .attested "103i.paper" (dgcl "103" "(i)(1)a" "that an earlier effort to deliver such instrument and tender such taxes and fees was made in good faith")
    "A sworn statement on the earlier try came with the document, or the state gave it up in writing." (·.affidavit),
  (Rule.attested "103i.cause" (dgcl "103" "(i)(1)c" "that such earlier effort was unsuccessful as a result of the existence of such extraordinary condition")
    "The first try failed because of the emergency." (·.causedByEmergency)).when (·.stateAccepted ≠ some true),
  (Rule.attested "103i.two-days" (dgcl "103" "(i)(1)c"
      "were made within a reasonable period (not to exceed 2 business days) after the cessation of such extraordinary condition")
    "The document came at most 2 business days after the trouble ended." (·.businessDays.map (· ≤ 2))).when (·.stateAccepted ≠ some true)
]

inductive EarlierDate where
  /-- A certificate of correction, or a corrected document. It counts from the day of the original (§103(f)). -/
  | correction
  /-- A filing that keeps the day of a first try, which an emergency had stopped (§103(i)). See `emergency-filing-date`. -/
  | emergencyFiling
deriving DecidableEq, Repr

/-- A filed document was corrected, or got an earlier filing date after an emergency. Does it bind this person from the earlier day? -/
structure CorrectionReach where
  /-- If this is left out, the answer is about a correction. -/
  earlierDate : EarlierDate := .correction
  /-- The correction, the cancellation of the document or the earlier filing date affects this person substantially and to their disadvantage. -/
  harmed : Option Bool
deriving DecidableEq, Repr

def correctionReachRules : List (Rule CorrectionReach) := [
  (Rule.attested "103f.reach" (dgcl "103" "(f)" "except as to those persons who are substantially and adversely affected by the correction or nullification")
    "The correction does not harm this person. If it does, it counts for them only from the day it was filed." (·.harmed.map (!·))).when (·.earlierDate = .correction),
  (Rule.attested "103i.reach" (dgcl "103" "(i)(3)"
      "except as to those persons who are substantially and adversely affected by such establishment and, as to those persons, the instrument shall be effective from the date and time endorsed on the affidavit")
    "The earlier filing date does not harm this person. If it does, the document counts for them only from the day noted on the affidavit or the waiver."
    (·.harmed.map (!·))).when (·.earlierDate = .emergencyFiling)
]

/-! ## §116: when an electronic message counts as delivered -/

/-- What was sent. §116(b) leaves the kinds after the first two to other rules. -/
inductive SentDocument where
  /-- Not for a demand for appraisal, which has a rule of its own (`appraisal-claim`). -/
  | ordinary
  /-- Proxies and consents of stockholders have more requirements (§§212(c), 228(d)(1)). -/
  | stockholderProxyOrConsent
  | stateOrCourtFiling
  | stockLedger
  | stockCertificate
  | noticeOrWaiver
  | meetingBallot
  /-- Under §280, or subchapters III, XIII or XVI (registered agent, lawsuits against companies and their people, foreign companies). -/
  | claimsNoticeOrSimilar
deriving DecidableEq, Repr

structure ElectronicDelivery where
  document : SentDocument
  /-- It went to a system that the recipient chose for messages of this kind. The charter, the bylaws or conduct can show it. -/
  systemDesignated : Option Bool
  /-- That system can process it, and the recipient can retrieve it. -/
  retrievable : Bool
  /-- The charter or the bylaws expressly forbid electronic delivery. If they only limit it, enter `null`. -/
  forbidden : Option Bool
  /-- Sender and recipient agreed on another rule for when a message counts as delivered. If this is left out, the answer assumes that they did
  not. -/
  otherAgreement : Option Bool := some false
deriving DecidableEq, Repr

/-- §116(a) covers this kind of document. -/
def ElectronicDelivery.Covered (d : ElectronicDelivery) : Prop := d.document = .ordinary ∨ d.document = .stockholderProxyOrConsent
deriving Decidable

/-- §116(a) is a safe harbor ("without limiting the manner in which ... a document may be signed or delivered"), so a message outside it is a question,
not a breach. Only a clause in the charter or the bylaws can rule electronic delivery out. -/
def electronicDeliveryRules : List (Rule ElectronicDelivery) := [
  .split "116b.kind" (dgcl "116" "(b)" "Subsection (a) of this section shall not apply to")
    "The document is not of a kind with delivery rules of its own, such as a notice, a ballot or a state filing."
    (·.Covered),
  .split "116a3.proxies" (dgcl "116" "(a)(3)"
      "in the case of proxies or consents given by or on behalf of a stockholder, subject to the additional requirements set forth in")
    "The document is not a stockholder's proxy or consent, which must meet more requirements."
    (·.document ≠ .stockholderProxyOrConsent),
  .confirmed "116a3.designated" (dgcl "116" "(a)(3)"
      "when it enters an information processing system that the person has designated for the purpose of receiving electronic transmissions of the type delivered")
    "The message reached a system that the recipient chose for messages of this kind." (·.systemDesignated),
  .split "116a3.retrievable" (dgcl "116" "(a)(3)"
      "so long as the electronic transmission is in a form capable of being processed by that system and such person is able to retrieve the electronic transmission")
    "The recipient could open the message. Nobody has to prove that it was read."
    (·.retrievable = true),
  (Rule.attested "116b.delivery-forbidden" (dgcl "116" "(b)"
      "expressly restricts or prohibits the delivery of an electronic transmission to an information processing system")
    "The charter and the bylaws do not expressly forbid electronic delivery." (·.forbidden.map (!·))).when (·.Covered),
  .confirmed "116a3.agreed" (dgcl "116" "(a)(3)" "Unless otherwise agreed between the sender and recipient")
    "Sender and recipient did not agree on another rule for delivery. If they did, that rule decides." (·.otherAgreement.map (!·))
]

/-! ## §116(a)(2): signing electronically -/

/-- Can a document of the company be signed electronically? A stockholder's consent or proxy also has to be delivered as the law says. -/
structure ElectronicSignature where
  /-- A paper that the corporate law, the charter or the bylaws call for or deal with: a consent, a resolution, minutes, a proxy, a
  stockholder agreement. Not a lease, a deed or a contract with a customer: other laws govern those. -/
  underCorporateLaw : Option Bool
  /-- One of the kinds that this rule leaves out: filings with the state or a court, the stock ledger, certificates for shares or other
  securities, notices and waivers of notice, ballots at a stockholder meeting, notices to creditors of a dissolved company (§280), papers on
  the registered office and agent, on lawsuits (§§321-330), or on companies of other states (§§371-385). Other rules may allow it. -/
  excludedKind : Bool
  /-- A certificate or other paper to be filed with the Delaware Secretary of State. It has a rule of its own (§103(h)): the signature may be
  electronic, and none of the other entries counts. Who signs it is in `state-filing`. -/
  forSecretaryOfState : Bool := false
  /-- The signature is attached to the document or clearly belongs to it. -/
  attached : Bool
  /-- The person meant to sign. -/
  meantToSign : Option Bool
  /-- The charter or bylaws expressly forbid electronic signatures. -/
  forbidden : Bool
deriving DecidableEq, Repr

/-- Does §116(a) speak about this document? -/
def ElectronicSignature.covered (e : ElectronicSignature) : Option Bool :=
  if e.forSecretaryOfState || e.excludedKind then some false else e.underCorporateLaw

def electronicSignatureRules : List (Rule ElectronicSignature) := [
  (Rule.confirmed "116a.scope" (dgcl "116" "(a)(1)" "Any act or transaction contemplated or governed by this chapter or the certificate of incorporation or bylaws may be provided for in a document")
    "The document is one that the corporate law, the charter or the bylaws deal with." (·.underCorporateLaw)).when (·.forSecretaryOfState = false),
  .split "116b.signature" (dgcl "116" "(b)" "Subsection (a) of this section shall not apply to")
    "The document is not of a kind with rules of its own." (fun e => e.excludedKind = false ∨ e.forSecretaryOfState = true),
  (Rule.dec "116a2.attached" (dgcl "116" "(a)(2)" "an electronic symbol or process that is attached to, or logically associated with, a document")
    "The electronic signature is attached to the document or belongs to it." (·.attached = true)).whenKnown (·.covered),
  (Rule.attested "116a2.intent" (dgcl "116" "(a)(2)" "executed or adopted by a person with an intent to execute, authenticate or adopt the document")
    "The person meant to sign." (·.meantToSign)).whenKnown (·.covered),
  (Rule.dec "116b.forbidden" (dgcl "116" "(b)" "a provision that expressly restricts or prohibits the use of an electronic transmission or electronic signature")
    "The charter and bylaws do not expressly forbid electronic signatures." (·.forbidden = false)).whenKnown (·.covered)
]

/-! ## §§131-136: the registered agent -/

inductive RegisteredAgentKind where
  | theCompanyItself
  | individual (livesInDelaware : Bool)
  /-- A Delaware corporation, partnership, LLC or statutory trust. -/
  | delawareEntity
  /-- A corporation, limited partnership, limited liability partnership, LLC or statutory trust from elsewhere. -/
  | foreignEntity (authorizedInDelaware : Bool)
  /-- A general partnership from elsewhere without limited liability. §132 does not name it. For a foreign company §371(b)(2) does, if the partnership may do
  business in Delaware. -/
  | foreignGeneralPartnership
deriving DecidableEq, Repr

/-- The registered agent of a Delaware corporation, or of a foreign one that is registered in Delaware (§§371(b)(2), 377(a)). -/
structure RegisteredAgent where
  kind : RegisteredAgentKind
  /-- The registered office is the street address of the registered agent, in Delaware. It need not be a place where the company does business. -/
  officeInDelaware : Bool
  /-- The agent works only online, only through a mail forwarding service, or both. -/
  onlyVirtualOrForwarding : Bool
  /-- How many entities the agent serves, or the most that it ever served at one time. Add those of other agents that have an officer, director or
  managing agent in common with it. -/
  entitiesServed : Nat
  hasDelawareBusinessLicense : Bool
  /-- The company gave the agent the name, address and telephone number of a person to contact, and they are current. -/
  contactCurrent : Bool
  /-- The agent's office is generally open or, if the agent is one person, that person is generally there, often enough to accept
  legal papers. An agent for more than 50 entities is there during normal business hours; if it is a company or partnership, one of
  its officers, directors or managing agents is. -/
  presentAtOffice : Option Bool := none
  /-- The agent accepts legal papers and sends them on to the company, passes on the state's form for the annual report, keeps the details of the
  contact person of each company, and follows the state's rules on checking who its contacts are. -/
  passesPapersOn : Option Bool := none
deriving DecidableEq, Repr

def RegisteredAgent.KindOk (a : RegisteredAgent) : Prop :=
  match a.kind with
  | .theCompanyItself | .delawareEntity => True
  | .individual lives => lives = true
  | .foreignEntity authorized => authorized = true
  | .foreignGeneralPartnership => False
instance (a : RegisteredAgent) : Decidable a.KindOk := by unfold RegisteredAgent.KindOk; split <;> infer_instance

/-- Lasting duties. Breaking one does not undo what the company does. -/
def registeredAgentDuties : List (Rule RegisteredAgent) := [
  .dec "131a.office" (dgcl "131" "(a)" "Every corporation shall have and maintain in this State a registered office")
    "The company has a registered office at an address in Delaware." (·.officeInDelaware = true),
  -- §132(c)(2) speaks of foreign general partnerships as agents, so one of those is a question.
  .split "132a.who" (dgcl "132" "(a)" "Every corporation shall have and maintain in this State a registered agent, which agent may be any of")
    "The registered agent is the company itself, a person who lives in Delaware, a Delaware entity, or a foreign entity authorized there (§132(b)(1))."
    (·.KindOk) (fun a => ¬ a.KindOk ∧ a.kind ≠ .foreignGeneralPartnership) (fun _ h => h.1),
  .attested "132b1.presence" (dgcl "132" "(b)(1)"
      "at sufficiently frequent times to accept service of process and otherwise perform the functions of a registered agent")
    "Somebody is at the agent's office often enough to accept legal papers." (·.presentAtOffice),
  .attested "132b1.forwards" (dgcl "132" "(b)(1)c"
      "Accept service of process and other communications directed to the corporations for which it serves as registered agent and forward same")
    "The agent sends legal papers and the annual report form on to the company, and checks its contacts as the state asks." (·.passesPapersOn),
  .dec "132b2.not-only-virtual" (dgcl "132" "(b)(2)"
      "A registered agent may not perform its duties or functions solely through the use of a virtual office, the retention by the agent of a mail forwarding service, or both.")
    "The agent does not work only online or only through mail forwarding." (·.onlyVirtualOrForwarding = false),
  .dec "132c.license" (dgcl "132" "(c)" "Maintain a Delaware business license")
    "An agent for more than 50 entities has a Delaware business license."
    (fun a => a.entitiesServed ≤ 50 ∨ a.hasDelawareBusinessLicense = true),
  .dec "132d.contact" (dgcl "132" "(d)"
      "shall provide to its registered agent and update from time to time as necessary the name, business address and business telephone number of a natural person")
    "The company gave its agent a person to contact and keeps the details current. If not, the agent may resign."
    (·.contactCurrent = true)
]

/-- §133: moving the registered office or changing the agent. -/
structure AgentChange where
  board : BoardAct
  resolved : Day
  certificateFiled : Day
  /-- The resolution gives the new address in full (street, number, city, county, postal code) and the agent's name there. -/
  givesAddressAndName : Bool
deriving DecidableEq, Repr

def agentChangeCore : List (Rule AgentChange) := [
  .dec "133.order" (dgcl "133" "" "Upon the adoption of such a resolution, a certificate certifying the change shall be executed, acknowledged, and filed")
    "The board resolved on the change before the certificate was filed." (fun a => a.resolved ≤ a.certificateFiled),
  .dec "133.detail" (dgcl "133" "" "the resolution shall be as detailed in its statement as is required by § 102(a)(2) of this title")
    "The resolution gives the full address of the new office and the name of the agent." (·.givesAddressAndName = true)
]
def agentChangeRules : List (Rule AgentChange) := boardRules.map (·.on AgentChange.board) ++ agentChangeCore

/-- §136: the agent resigned and named no successor. The same holds for the agent of a foreign company that is registered in Delaware (§377(b)). -/
structure AgentResignation where
  /-- Day of the agent's written notice to the company. -/
  warned : Day
  /-- The notice was mailed or delivered to the last address of the company that the agent knew. It counts even if it came back. -/
  toLastAddress : Option Bool
  resignationFiled : Day
  /-- The company filed the name of a new agent. -/
  newAgentFiled : Event
  today : Day
deriving DecidableEq, Repr

def agentResignationRules : List (Rule AgentResignation) := [
  .dec "136a.warning" (dgcl "136" "(a)"
      "written notice of resignation was given to the corporation at least 30 days prior to the filing of the certificate")
    "The agent warned the company at least 30 days before filing its resignation."
    (fun r => 30 ≤ r.warned.until r.resignationFiled),
  .attested "136a.address" (dgcl "136" "(a)" "by mailing or delivering such notice to the corporation at its address last known to the registered agent")
    "The written notice went to the last address of the company that the agent knew." (·.toLastAddress),
  .split "136b.new-agent" (dgcl "136" "(b)"
      "prior to the expiration of the period of 30 days after the filing by the registered agent of the certificate of resignation, the Secretary of State shall declare the charter of such corporation forfeited")
    "The company named a new agent within 30 days of the resignation. Otherwise it loses its charter or, if it is a foreign company, its admission."
    (fun r => InTime r.newAgentFiled ⟨r.resignationFiled.n + 30⟩)
    (fun r => Missed r.newAgentFiled ⟨r.resignationFiled.n + 30⟩ r.today) (fun _ h => h.1)
]

/-- The registered agent resigned and named no successor. Is it still the agent on a certain day, for example when legal papers are handed to it? -/
structure AgentInPlace where
  resignationFiled : Day
  /-- Day the company filed the name of a new agent. -/
  newAgentFiled : Event
  /-- The day the question is about. -/
  on : Day
deriving DecidableEq, Repr

def agentInPlaceRules : List (Rule AgentInPlace) := [
  -- Whether the 30th day itself still counts is unclear.
  .split "136a.effective" (dgcl "136" "(a)" "such resignation shall not become effective until 30 days after the certificate is filed")
    "Fewer than 30 days have passed since the resignation was filed. Until then the agent stays."
    (fun a => a.resignationFiled.until a.on < 30) (fun a => 30 < a.resignationFiled.until a.on) (fun _ h h' => by omega),
  -- On the day of the filing, the hour decides.
  (Rule.split "136b.no-new-agent" (dgcl "136" "(b)"
      "shall obtain and designate a new registered agent to take the place of the registered agent so resigning in the same manner as provided in § 133 of this title for change of registered agent")
    "The company had not named a new agent yet."
    (fun a => ∀ n ∈ a.newAgentFiled.day?, a.on < n) (fun a => ∃ n ∈ a.newAgentFiled.day?, n < a.on)
    (fun _ ⟨n, hn, h⟩ h' => by have := h' n hn; simp only [Day.lt_def] at *; omega)).dated (·.newAgentFiled)
]

/-- A court barred the registered agent from acting as one. -/
structure AgentBarred where
  /-- Day the state mailed or delivered the notice of the court order. -/
  told : Day
  /-- The company filed the name of a new agent. -/
  newAgentFiled : Event
  today : Day
deriving DecidableEq, Repr

def agentBarredDuties : List (Rule AgentBarred) := [
  .split "132f4.thirty-days" (dgcl "132" "(f)(4)"
      "fails to obtain and designate a new registered agent within 30 days after such notice is given, the Secretary shall declare the charter of such corporation forfeited")
    "The company named a new agent within 30 days of the notice from the state. Otherwise it loses its charter or, if it is a foreign company, its admission. Legal papers then go to the Secretary of State."
    (fun a => InTime a.newAgentFiled ⟨a.told.n + 30⟩) (fun a => Missed a.newAgentFiled ⟨a.told.n + 30⟩ a.today) (fun _ h => h.1)
]

/-- The registered agent resigned and named its successor. Is the successor now the agent of this company? If the company did not agree, see
`agent-resignation`. -/
structure AgentSuccession where
  /-- The certificate with the name and address of the successor was filed. -/
  filed : Bool
  /-- A signed statement of this company, attached to the certificate, approves the change. -/
  companyApproved : Option Bool
deriving DecidableEq, Repr

def agentSuccessionRules : List (Rule AgentSuccession) := [
  .dec "135.filed" (dgcl "135" "" "may resign and appoint a successor registered agent by filing a certificate with the Secretary of State, stating the name and address of the successor agent")
    "The certificate that names the successor was filed." (·.filed = true),
  .attested "135.approved" (dgcl "135" "" "the successor registered agent shall become the registered agent of such corporations as have ratified and approved such substitution")
    "This company approved the change, in a statement attached to the certificate." (·.companyApproved)
]

/-! ## Before anyone has paid for stock: §§109(a), 241, 274 -/

inductive BylawAuthor where
  | incorporators
  | board
  | stockholders
  /-- The members of a company without stock. -/
  | members
  /-- The governing body of a company without stock. `namedInCharter`: this is the first one, and the charter names it. -/
  | governingBody (namedInCharter : Bool)
deriving DecidableEq, Repr

/-- Who adopted, amended or repealed the bylaws. Whether enough of them voted is checked elsewhere. -/
structure BylawAdoption where
  author : BylawAuthor
  /-- The company has received some payment for some of its stock, in cash or in kind. False for a company without stock. -/
  stockPaidFor : Bool
  /-- The company has directors, or a governing body if it has no stock, named in the charter or elected. -/
  hasDirectors : Bool
  /-- The charter gives the board, or the governing body, the power to change the bylaws. -/
  charterEmpowersBoard : Option Bool
  /-- A company without stock already has members entitled to vote. Asked only if its first governing body, named in the charter, acted without a power
  from the charter: the text does not say whether that body may still do so then. -/
  votingMembers : Option Bool := none
deriving DecidableEq, Repr

namespace BylawAdoption
def Allowed (b : BylawAdoption) : Prop :=
  match b.author with
  | .incorporators => b.stockPaidFor = false ∧ b.hasDirectors = false
  | .board => b.stockPaidFor = false ∨ b.charterEmpowersBoard = some true
  | .stockholders => b.stockPaidFor = true
  | .members => True
  | .governingBody named => (named = true ∧ b.votingMembers = some false) ∨ b.charterEmpowersBoard = some true
def Barred (b : BylawAdoption) : Prop :=
  match b.author with
  | .incorporators => b.stockPaidFor = true
  | .board => b.stockPaidFor = true ∧ b.charterEmpowersBoard = some false
  | .stockholders | .members => False
  | .governingBody named => named = false ∧ b.charterEmpowersBoard = some false
/-- Members and a governing body belong to a company without stock. For incorporators both kinds have the same rule. -/
def withStock (b : BylawAdoption) : Prop := match b.author with | .members | .governingBody _ => False | _ => True
instance (b : BylawAdoption) : Decidable b.withStock := by unfold withStock; split <;> infer_instance
instance (b : BylawAdoption) : Decidable b.Allowed := by unfold Allowed; split <;> infer_instance
instance (b : BylawAdoption) : Decidable b.Barred := by unfold Barred; split <;> infer_instance
theorem barred_not_allowed (b : BylawAdoption) (h : b.Barred) : ¬ b.Allowed := by
  unfold Barred at h; unfold Allowed; split <;> simp_all
end BylawAdoption

def bylawAdoptionRules : List (Rule BylawAdoption) := [
  -- Left open: incorporators acting beside a board, and stockholders acting before anyone has paid.
  (Rule.split "109a.who" (dgcl "109" "(a)"
      "After a corporation other than a nonstock corporation has received any payment for any of its stock, the power to adopt, amend or repeal bylaws shall be in the stockholders entitled to vote.")
    "The right people changed the bylaws. Once stock has been paid for, that is the stockholders, or the board if the charter says so."
    (·.Allowed) (·.Barred) (fun b h => b.barred_not_allowed h)).when (·.withStock),
  (Rule.split "109a.nonstock" (dgcl "109" "(a)" "In the case of a nonstock corporation, the power to adopt, amend or repeal bylaws shall be in its members entitled to vote.")
    "In a company without stock, the members changed the bylaws, or the first governing body that the charter names, or another one that the charter lets do it."
    (·.Allowed) (·.Barred) (fun b h => b.barred_not_allowed h)).when (¬ ·.withStock)
]

inductive EarlyDecider where
  | incorporators
  | directors
deriving DecidableEq, Repr

/-- A decision taken at the very start: by the directors if there are any, otherwise by the incorporators. -/
structure EarlyDecision where
  /-- Directors were named in the charter, or have been elected. To change the charter (§241) they must also have qualified, that is,
  taken the office. -/
  hasDirectors : Bool
  decider : EarlyDecider
  /-- How many directors, or incorporators, there are. -/
  number : Nat
  inFavor : Nat
deriving DecidableEq, Repr

namespace EarlyDecision
def RightPeople (d : EarlyDecision) : Prop := d.decider = if d.hasDirectors = true then .directors else .incorporators
deriving Decidable
def Carried (d : EarlyDecision) : Prop :=
  d.inFavor ≤ d.number ∧ (Threshold.majority : Threshold .inOffice).Met d.inFavor ⟨d.number⟩
deriving Decidable
end EarlyDecision

/-- §241: changing the charter before any stock is paid for or, in a company without stock, before it has members. The governing body then acts as the
directors. No stockholder votes. For the content of the change see `amendment-details`, for the day from which it counts `early-amendment-reach`. -/
structure EarlyAmendment where
  /-- The company has received some payment for some of its stock, in cash or in kind. For a company without stock: it already has members. -/
  stockPaidFor : Bool
  decision : EarlyDecision
  /-- Decided at a meeting, not by signing. -/
  atMeeting : Bool
  /-- Decided by signing, though the charter or bylaws restrict that. -/
  consentRestricted : Bool := false
  /-- The certificate says that no payment for stock has been received or, for a company without stock, that it has no members. -/
  certificateSaysUnpaid : Bool
  /-- The certificate sets out the amendment and says that it was duly adopted. -/
  certificateSetsOutAmendment : Bool
deriving DecidableEq, Repr

def earlyAmendmentRules : List (Rule EarlyAmendment) := [
  .dec "241a.unpaid" (dgcl "241" "(a)" "Before a corporation has received any payment for any of its stock, it may amend its certificate of incorporation")
    "The company had not yet received any payment for its stock. After that, stockholders must vote (§242)." (·.stockPaidFor = false),
  .dec "241b.who" (dgcl "241" "(b)"
      "if directors were named in the original certificate of incorporation or have been elected and have qualified, by a majority of the directors")
    "The directors decided or, if there are none yet, the incorporators." (·.decision.RightPeople),
  .dec "241b.majority" (dgcl "241" "(b)" "shall be adopted by a majority of the incorporators")
    "More than half of all the directors, or of all the incorporators, were in favor." (·.decision.Carried),
  -- §241 is silent on acting without a meeting. §141(f) asks for every director; less than all is a question. For incorporators the nearest text is
  -- §108(c), on what may be done at the organization meeting.
  .split "241b.without-meeting" (dgcl "141" "(f)"
      "may be taken without a meeting if all members of the board or committee, as the case may be, consent thereto in writing, or by electronic transmission")
    "The decision was taken at a meeting, or everybody signed and the charter and bylaws do not restrict that."
    (fun a => a.atMeeting = true ∨ (a.decision.inFavor = a.decision.number ∧ a.consentRestricted = false)),
  .dec "241b.certificate" (dgcl "241" "(b)"
      "A certificate setting forth the amendment and certifying that the corporation has not received any payment for any of its stock")
    "The certificate sets out the amendment and says that no stock has been paid for."
    (fun a => a.certificateSaysUnpaid = true ∧ a.certificateSetsOutAmendment = true)
]

/-- §274: giving up a company that never issued shares, or never started its business. Not checked here: franchise tax and annual
reports, which must be settled before any dissolution (§277). The check `dissolution-filing-duties` has them, but its line on
the contents of the certificate does not apply here. -/
structure EarlyDissolution where
  sharesIssued : Bool
  businessBegun : Bool
  decision : EarlyDecision
  /-- Paid in for shares. -/
  paidIn : Nat
  /-- Of that, spent on necessary expenses. -/
  spent : Nat
  /-- Given back to those who paid. -/
  returned : Nat
  debtsUnpaid : Nat
  /-- Stock certificates not yet surrendered and cancelled. -/
  certificatesOut : Nat
deriving DecidableEq, Repr

def earlyDissolutionRules : List (Rule EarlyDissolution) := [
  .dec "274.early" (dgcl "274" "" "If a corporation has not issued shares or has not commenced the business for which the corporation was organized")
    "The company never issued shares, or never started its business. One of the two is enough."
    (fun d => d.sharesIssued = false ∨ d.businessBegun = false),
  .dec "274.who" (dgcl "274" "" "if directors were named in the certificate of incorporation or have been elected, a majority of the directors")
    "The directors signed or, if there are none, the incorporators." (·.decision.RightPeople),
  .dec "274.majority" (dgcl "274" "" "executed and acknowledged by a majority of the incorporators or directors")
    "More than half of them signed." (·.decision.Carried),
  .dec "274.capital" (dgcl "274" ""
      "that the amount actually paid in for the corporation’s shares, less any part thereof disbursed for necessary expenses, has been returned to those entitled thereto")
    "Money paid in for shares was given back, except what went on necessary expenses."
    (fun d => d.paidIn ≤ d.returned + d.spent),
  .dec "274.debts" (dgcl "274" ""
      "if the corporation has begun business but it has not issued shares, all debts of the corporation have been paid")
    "If the company had started its business, it has paid all its debts."
    (fun d => d.businessBegun = true ∧ d.sharesIssued = false → d.debtsUnpaid = 0),
  .dec "274.certificates" (dgcl "274" ""
      "if the corporation has not begun business but has issued stock certificates, all issued stock certificates, if any, have been surrendered and cancelled")
    "If stock certificates were issued, all came back and were cancelled."
    (fun d => d.businessBegun = false → d.certificatesOut = 0)
]

/-! ## §242(b)(3), (c) and §245: other changes to the charter -/

/-- How an amendment went to the members. -/
structure MemberSubmission where
  /-- Day the governing body adopted the resolution. -/
  resolved : Day
  route : Route
  /-- The notice of the meeting set out the amendment, or a brief summary of the changes, or is an internet-availability notice under the federal proxy rules.
  Not asked for a consent. -/
  noticeSetsForthAmendment : Option Bool
  /-- Day the certificate was filed. -/
  filed : Day
deriving DecidableEq, Repr

/-- §242(b)(3): changing the charter of a corporation without stock. For the content of the amendment see `amendment-details`. -/
structure NonstockAmendment where
  /-- All the members of the governing body. -/
  governingBody : Nat
  inFavor : Nat
  /-- The resolution sets out the amendment and says that it is advisable. -/
  setsForthAmendment : Bool
  declaresAdvisable : Bool
  /-- Approvals by members, or by a class of them, that the charter requires, with how they voted. -/
  memberVotes : List RequiredVote
  /-- How they were asked. Only if the charter requires their approval. -/
  submission : Option MemberSubmission := none
  /-- The charter asks for a greater vote of the governing body than a majority, or the amendment changes a clause that asks for a
  greater vote, of the governing body or of the members. -/
  greaterVoteClause : Option Bool := none
deriving DecidableEq, Repr

namespace MemberSubmission
def InOrder (s : MemberSubmission) : Prop := ResolvedBeforeNotice s.resolved s.route ∧ s.resolved ≤ s.route.day ∧ s.route.day ≤ s.filed
deriving Decidable
/-- Notice was waived, or not needed for a consent. -/
def NoticeFree (s : MemberSubmission) : Prop := ∀ m ∈ s.route.meeting?, m.waivedByAll = true
deriving Decidable
def InTime (s : MemberSubmission) : Prop := ∀ m ∈ s.route.meeting?, m.noticeGiven.Within m.held 10 60
deriving Decidable
end MemberSubmission

def nonstockAmendmentCore : List (Rule NonstockAmendment) := [
  .dec "242b3.resolution" (dgcl "242" "(b)(3)"
      "the governing body thereof shall adopt a resolution setting forth the amendment proposed and declaring its advisability")
    "The resolution of the governing body sets out the amendment and declares it advisable."
    (fun a => a.setsForthAmendment = true ∧ a.declaresAdvisable = true),
  .dec "242b3.majority" (dgcl "242" "(b)(3)" "If a majority of all the members of the governing body shall vote in favor of such amendment")
    "More than half of all the members of the governing body voted yes, not just of those present."
    (fun a => a.inFavor ≤ a.governingBody ∧ (Threshold.majority : Threshold .wholeBoard).Met a.inFavor ⟨a.governingBody⟩),
  .dec "242b3.members" (dgcl "242" "(b)(3)"
      "may contain a provision requiring any amendment thereto to be approved by a specified number or percentage of the members")
    "The members approved, if the charter asks for their vote." (fun a => ∀ r ∈ a.memberVotes, r.Reached),
  (Rule.split "242b3.submitted" (dgcl "242" "(b)(3)"
      "such proposed amendment shall be submitted to the members or to any specified class of members of such corporation in the same manner, so far as applicable, as is provided in this section")
    "If members vote, the governing body acted first, then the notice went out, then the members decided, then the certificate was filed."
    (fun a => ∃ s ∈ a.submission, s.InOrder) (fun a => ∃ s ∈ a.submission, ¬ s.InOrder)
    (fun _ ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => by cases hs.symm.trans hs'; exact h h')).when (·.memberVotes ≠ []),
  -- "So far as applicable": whether the 10 to 60 days of §222 bind here is not certain, because §114(b) keeps that section away from members.
  (Rule.split "242b3.member-notice" (dgcl "242" "(b)(1)" "The notice shall set forth such amendment in full or a brief summary of the changes to be effected thereby")
    "The notice to the members went out 10 to 60 days before the meeting and set out or summarized the amendment, unless it was waived."
    (fun a => ∃ s ∈ a.submission, s.NoticeFree ∨ (s.InTime ∧ s.noticeSetsForthAmendment = some true))
    (fun a => ∃ s ∈ a.submission, ¬ s.NoticeFree ∧ s.noticeSetsForthAmendment = some false)
    (by
      rintro a ⟨s, hs, h1, h2⟩ ⟨s', hs', h⟩
      cases hs.symm.trans hs'
      rcases h with h | h
      · exact h1 h
      · simp [h2] at h)).when (·.memberVotes ≠ []),
  .split "242b4.nonstock" (dgcl "242" "(b)(4)"
      "the provision of the certificate of incorporation requiring such greater vote shall not be altered, amended or repealed except by such greater vote")
    "No clause in the charter asks for a greater vote of the governing body, and the amendment changes no clause that asks for a greater vote."
    (·.greaterVoteClause = some false)
]

def nonstockAmendmentRules : List (Rule NonstockAmendment) :=
  nonstockAmendmentCore ++ memberConsentRules.map (fun r => ((r.onSome (·.route.consent?)).onSome (·.submission)).when (·.memberVotes ≠ []))

inductive AbandonedStep where
  | charterAmendment
  | dissolution
  /-- The repair of a faulty act (§204). `dropped`: day the board dropped it. `validFrom`: day it takes effect, see `ratification-in-effect`. -/
  | ratification (dropped : Day) (validFrom : Option Day)
deriving DecidableEq, Repr

/-- The board drops an amendment, a dissolution or a ratification that the stockholders already approved, without asking them again. -/
structure BoardAbandonment where
  step : AbandonedStep
  /-- The resolution that proposed it says that the board may still drop it. -/
  resolutionAllowsIt : Bool
  /-- The day a certificate already filed takes effect. `"never"`: nothing was filed. -/
  takesEffect : Event
  /-- The day a certificate of termination was filed. -/
  terminationFiled : Event
  today : Day
deriving DecidableEq, Repr

/-- For a ratification: day it was dropped, and day it takes effect. -/
def BoardAbandonment.ratification? (a : BoardAbandonment) : Option (Day × Option Day) :=
  match a.step with | .ratification d v => some (d, v) | _ => none

/-- The statute gives the power by way of the resolution, and does not say what follows without it: a gap. -/
def boardAbandonmentRules : List (Rule BoardAbandonment) := [
  (Rule.split "242c.reserved" (dgcl "242" "(c)"
      "the board of directors or governing body may abandon such proposed amendment without further action by the stockholders or members")
    "The resolution on the amendment let the board drop it after the stockholders approved."
    (·.resolutionAllowsIt = true)).when (·.step = .charterAmendment),
  (Rule.split "275e.reserved" (dgcl "275" "(e)"
      "the board of directors or governing body may abandon such proposed dissolution without further action by the stockholders or members")
    "The resolution on the dissolution let the board drop it after the stockholders approved."
    (·.resolutionAllowsIt = true)).when (·.step = .dissolution),
  (Rule.split "204b1.abandon" (dgcl "204" "(b)(1)" "the board of directors may abandon the ratification of such defective corporate act without further action of the stockholders")
    "The resolutions on the ratification let the board drop it after the stockholders approved."
    (·.resolutionAllowsIt = true)).when (·.ratification?.isSome),
  -- On the day itself it depends on the hour.
  .split "204b1.abandon-in-time" (dgcl "204" "(b)(1)" "at any time before the validation effective time in respect of any defective corporate act set forth therein")
    "A ratification was dropped before it took effect."
    (fun a => ∀ r ∈ a.ratification?, ∃ v ∈ r.2, r.1 < v) (fun a => ∃ r ∈ a.ratification?, ∃ v ∈ r.2, v < r.1)
    (by
      rintro a ⟨r, hr, v, hv, h⟩ h'
      obtain ⟨w, hw, h2⟩ := h' r hr
      cases hv.symm.trans hw
      simp only [Day.lt_def] at *; omega),
  -- On the day itself it depends on the hour.
  (Rule.split "103d.termination" (dgcl "103" "(d)"
      "the instrument shall be terminated or amended by the filing, prior to the future effective date or time set forth in such instrument, of a certificate of termination or amendment")
    "If a certificate was already filed, its termination was filed before it took effect."
    (fun a => ∀ e ∈ a.takesEffect.day?, ∃ t ∈ a.terminationFiled.day?, t < e)
    (fun a => ∃ e ∈ a.takesEffect.day?, (∀ t ∈ a.terminationFiled.day?, e < t) ∧ (a.terminationFiled = .never → e < a.today))
    (fun _ ⟨e, he, h, _⟩ h' => by
      obtain ⟨t, ht, hlt⟩ := h' e he
      have := h t ht
      simp only [Day.lt_def] at *; omega)).dated (fun a => if a.takesEffect.day?.isSome then a.terminationFiled else a.takesEffect)
]

inductive RestatementChange where
  /-- One clean copy of what already applies. -/
  | nothing
  /-- Only a new name, or the deletions of §242(a)(7), and the charter does not ask for a vote on them (§242(d)). -/
  | nameOrCleanup
  /-- A forward split, or a change of a listed class, for which §242(d) may ask less than the usual vote. -/
  | possibleShortcut
  | other
deriving DecidableEq, Repr

inductive RestatementItem where
  | headingSaysRestated
  | presentName
  | originalName
  | originalFilingDate
  | dulyAdopted
  /-- It only restates and does not amend, and nothing in it departs from the charter as it stands. If it also brings a new name or
  the deletions of §242(a)(7), it may name them as the exception. -/
  | onlyRestates
deriving DecidableEq, Repr

/-- §245: a restated charter. When it changes something after stock was paid for, the amendment is also judged by `amendmentRules`.
Before that, §241 applies: a majority of all the directors decides or, if there are none yet, the incorporators, whose vote is not
checked here. Nor is the statement that no stock has been paid for (see "Charter changes before stock is paid for"). -/
structure Restatement where
  board : BoardAct
  change : RestatementChange
  stockPaidFor : Bool
  /-- The vote of all the stock entitled to vote, if there was one. -/
  stockholderVote : Option Poll
  nameEverChanged : Bool
  states : List RestatementItem
deriving DecidableEq, Repr

namespace Restatement
def StockholdersApproved (r : Restatement) : Prop :=
  ∃ p ∈ r.stockholderVote, p.WF ∧ (Threshold.majority : Threshold .outstanding).Met p.yes p.out
deriving Decidable
def needed (r : Restatement) : List RestatementItem :=
  [.headingSaysRestated, .presentName, .originalFilingDate, .dulyAdopted] ++
    (if r.nameEverChanged = true then [.originalName] else []) ++
    (if r.stockholderVote = none ∧ r.stockPaidFor = true ∧ r.change ≠ .possibleShortcut then [.onlyRestates] else [])
/-- Must it say that it only restates? For certain only as in `needed`. Otherwise it is open: before payment ("adopted pursuant to § 241"
covers changes only), after a vote that failed, and for a split by the board alone. -/
def MaySayOnlyRestates (r : Restatement) : Prop :=
  ((r.change = .nothing ∨ r.change = .nameOrCleanup) ∧ ¬ r.StockholdersApproved) ∨
    (r.change = .possibleShortcut ∧ r.stockPaidFor = true ∧ r.stockholderVote = none)
deriving Decidable
/-- More than half of all the directors in office, not just of those present. -/
def MostDirectors (r : Restatement) : Prop := (Threshold.majority : Threshold .inOffice).Met r.board.yes ⟨r.board.inOffice⟩
deriving Decidable
/-- Nobody has paid for stock and there is no board, so it is up to the incorporators. -/
def NoBoardYet (r : Restatement) : Prop := r.stockPaidFor = false ∧ r.board.inOffice = 0
deriving Decidable
end Restatement

def restatementCore : List (Rule Restatement) := [
  -- A plain restatement that the stockholders turned down is left open, before payment too: the board could have adopted it alone.
  .split "245b.vote" (dgcl "245" "(b)"
      "If the restated certificate of incorporation restates and integrates and also further amends in any respect the certificate of incorporation, as theretofore amended or supplemented, it shall be proposed by the directors and adopted by the stockholders")
    "If the restated charter also changes something, the stockholders approved it. The board alone may only restate."
    (fun r => (r.stockholderVote = none ∧ (r.change = .nothing ∨ r.change = .nameOrCleanup)) ∨
      (r.stockPaidFor = false ∧ (r.change = .other ∨ r.change = .possibleShortcut)) ∨ r.StockholdersApproved)
    (fun r => r.change = .other ∧ r.stockPaidFor = true ∧ ¬ r.StockholdersApproved)
    (fun _ ⟨h1, h2, h3⟩ h => by simp [h1, h2, h3] at h),
  -- The deletions of §242(a)(7) are no amendment, so `nameOrCleanup` without that majority is left open.
  (Rule.split "245b.before-payment" (dgcl "245" "(b)"
      "if the corporation has not received any payment for any of its stock, in the manner and by the vote prescribed by § 241 of this title")
    "Before stock is paid for, a change needs more than half of all the directors, not just of those present. If there are none yet, the incorporators decide."
    (fun r => ¬ r.NoBoardYet ∧ (r.change = .nothing ∨ r.MostDirectors))
    (fun r => ¬ r.NoBoardYet ∧ (r.change = .other ∨ r.change = .possibleShortcut) ∧ ¬ r.MostDirectors)
    (fun _ ⟨_, h1, h2⟩ ⟨_, h⟩ => by rcases h1 with h1 | h1 <;> simp [h1, h2] at h)).when (·.stockPaidFor = false),
  .split "245c.content" (dgcl "245" "(c)" "It shall state, either in its heading or in an introductory paragraph, the corporation’s present name, and, if it has been changed, the name under which it was originally incorporated, and the date of filing of its original certificate of incorporation with the Secretary of State.")
    "The document is headed as restated, and gives the name, any earlier name, the first filing date and how it was adopted."
    (fun r => StatesAll r.needed r.states ∧ (r.MaySayOnlyRestates → .onlyRestates ∈ r.states))
    (fun r => ¬ StatesAll r.needed r.states) (fun _ h h' => h h'.1)
]
def restatementRules : List (Rule Restatement) :=
  boardRules.map (fun b => (b.on Restatement.board).when (¬ ·.NoBoardYet)) ++ restatementCore

/-! ## §§275-277: closing the company -/

/-- The ordinary way: the board first, then the stockholders. -/
structure Dissolution where
  board : BoardAct
  resolved : Day
  /-- The board meeting was called to decide on this. Ignored if the directors signed a consent instead. -/
  boardMeetingCalledForIt : Bool
  /-- The board judged that dissolving is advisable, and its resolution says so. False if it only passed on the wish of a stockholder. -/
  advisable : Option Bool
  /-- The notice to stockholders says that the board adopted the resolution. Ignored for consents. -/
  noticeSaysBoardResolved : Bool
  route : Route
  /-- All stock entitled to vote on the dissolution, as one group. -/
  electorate : Poll
  /-- A greater vote that the charter requires, overall and from particular classes. -/
  charterVote : Option (Threshold .outstanding)
  charterClassVotes : List RequiredVote
  /-- Someone read the charter and listed every vote it asks for. Preferred stock often has a veto. -/
  charterVotesListed : Option Bool
  filed : Day
deriving DecidableEq, Repr

def Dissolution.CalledForIt (d : Dissolution) : Prop :=
  match d.board.form with
  | .meeting _ _ => d.boardMeetingCalledForIt = true
  | .writtenConsent _ => True
instance (d : Dissolution) : Decidable d.CalledForIt := by unfold Dissolution.CalledForIt; split <;> infer_instance

def dissolutionCore : List (Rule Dissolution) := [
  -- "The whole board" counts vacant seats: §276 says "then in office" where it means less.
  .dec "275a.whole-board" (dgcl "275" "(a)"
      "after the adoption of a resolution to that effect by a majority of the whole board at any meeting called for that purpose")
    "More than half of the whole board voted to dissolve, not just of the directors present."
    (fun d => (Threshold.majority : Threshold .wholeBoard).Met d.board.yes d.board.whole),
  .attested "275a.advisable" (dgcl "275" "(a)" "If it should be deemed advisable in the judgment of the board of directors of any corporation that it should be dissolved")
    "The board judged that it is advisable to dissolve the company, and its resolution says so." (·.advisable),
  -- The statute does not say what follows if a regular meeting took the vote.
  .split "275a.called-for" (dgcl "275" "(a)" "at any meeting called for that purpose")
    "The board meeting was called to decide on the dissolution, or every director signed."
    (·.CalledForIt),
  .dec "275a.order" (dgcl "275" "(a)"
      "shall cause notice of the adoption of the resolution and of a meeting of stockholders to take action upon the resolution to be given to each stockholder entitled to vote thereon")
    "The board acted first (before notice went out), then the stockholders, then the filing."
    (fun d => ResolvedBeforeNotice d.resolved d.route ∧ d.resolved ≤ d.route.day ∧ d.route.day ≤ d.filed),
  .dec "275a.notice" (dgcl "275" "(a)" "shall cause notice of the adoption of the resolution and of a meeting of stockholders")
    "The notice of the meeting said that the board had resolved to dissolve, unless everyone waived notice."
    (fun d => ∀ m ∈ d.route.meeting?, m.waivedByAll = true ∨ d.noticeSaysBoardResolved = true),
  .dec "275b.majority" (dgcl "275" "(b)"
      "If a majority of the outstanding stock of the corporation entitled to vote thereon shall vote for the proposed dissolution")
    "More than half of all the votes, not just of those present, were for dissolving. Exactly half is not enough."
    (fun d => d.electorate.WF ∧ (Threshold.majority : Threshold .outstanding).Met d.electorate.yes d.electorate.out),
  .dec "102b4.dissolution-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Any greater vote, or class vote, that the charter requires was reached."
    (fun d => AlsoMeets d.charterVote d.electorate.yes d.electorate.out ∧ ∀ r ∈ d.charterClassVotes, r.Reached),
  .confirmed "102b4.dissolution-listed" (dgcl "102" "(b)(4)" "Provisions requiring for any corporate action")
    "Someone read the charter and listed every vote it asks for, such as a veto of the preferred stock." (·.charterVotesListed)
]

def dissolutionRules : List (Rule Dissolution) :=
  boardRules.map (·.on Dissolution.board) ++ meetingRules.map (·.onSome (·.route.meeting?)) ++
  consentRules.map (·.onSome (·.route.consent?)) ++ dissolutionCore

/-- §275(c): every stockholder signs, and the board has no part in it. -/
structure ConsentDissolution where
  /-- All votes entitled to be cast on a dissolution, including those of a class that votes on it only under the charter. -/
  votes : Nat
  signed : Nat
  /-- The charter forbids action by written consent. -/
  charterForbidsConsent : Bool
  lastSigned : Day
  filed : Day
deriving DecidableEq, Repr

def consentDissolutionRules : List (Rule ConsentDissolution) := [
  .dec "275c.everyone" (dgcl "275" "(c)"
      "may also be authorized without action of the directors if all the stockholders entitled to vote thereon shall consent in writing")
    "Every stockholder entitled to vote signed. The board is then not needed." (fun d => 0 < d.votes ∧ d.signed = d.votes),
  -- A charter that opts out of §228 does not mention §275(c), which stands on its own: a question.
  .split "228a.dissolution-consent" (dgcl "228" "(a)" "Unless otherwise provided in the certificate of incorporation")
    "The charter does not forbid action by written consent."
    (·.charterForbidsConsent = false),
  .dec "275c.order" (dgcl "275" "(c)" "and a certificate of dissolution shall be filed with the Secretary of State")
    "The last signature came before the filing." (fun d => d.lastSigned ≤ d.filed)
]

inductive DissolutionItem where
  | companyName
  | dateAuthorized
  /-- Authorized by the board and stockholders, or by all stockholders. -/
  | whoAuthorized
  /-- Names and addresses of the directors and officers. -/
  | directorsAndOfficers
  | originalFilingDate
  /-- All three parts of §275(i): the company agrees that it can still be sued in Delaware, irrevocably names the Secretary of State to receive legal
  papers for it, and gives the address to send them to. -/
  | serviceOfProcess
deriving DecidableEq, Repr

/-- What the Secretary of State asks for. For taxes before a merger, a conversion or a move abroad see `taxes-before-deal-duties`. If the certificate is accepted all the same, the company is dissolved (last sentence of
§277), so none of this undoes a dissolution that was certified as filed. -/
structure DissolutionFiling where
  states : List DissolutionItem
  /-- Franchise tax still owed, up to the end of the month in which the dissolution takes effect. -/
  franchiseTaxOwed : Nat
  /-- Annual reports not yet filed, the final one for the year of the dissolution included. -/
  reportsMissing : Nat
deriving DecidableEq, Repr

def dissolutionFilingDuties : List (Rule DissolutionFiling) := [
  .dec "275d.states" (dgcl "275" "(d)" "Such certificate of dissolution shall set forth")
    "The certificate gives the name, the date and manner of approval, the directors and officers, the first filing date and an address for lawsuits."
    (fun f => StatesAll [.companyName, .dateAuthorized, .whoAuthorized, .directorsAndOfficers, .originalFilingDate,
      .serviceOfProcess] f.states),
  .dec "277.taxes" (dgcl "277" "(1)"
      "All franchise taxes due to or assessable by the State including all franchise taxes due or which would be due or assessable for the entire calendar month during which such dissolution, merger, transfer or conversion becomes effective have been paid")
    "All franchise tax is paid, up to the end of the month of the dissolution." (·.franchiseTaxOwed = 0),
  .dec "277.reports" (dgcl "277" "(2)"
      "All annual franchise tax reports including a final annual franchise tax report for the year in which such dissolution, merger, transfer or conversion becomes effective have been filed")
    "All annual reports are filed, including a final one for the year of the dissolution." (·.reportsMissing = 0)
]

/-- §§275(f), 276(c): the charter gives the company, with or without stock, an end date. It ends on that day even if this filing is late. -/
structure ExpiryFiling where
  endDate : Day
  filed : Day
  effective : Day
deriving DecidableEq, Repr

def expiryFilingDuties : List (Rule ExpiryFiling) := [
  -- "Before such specified date" leaves a filing on the day itself open.
  .split "275f.ninety-days" (dgcl "275" "(f)" "within 90 days before such specified date and shall become effective on such specified date")
    "The certificate was filed in the 90 days before the end date in the charter, and takes effect on that date."
    (fun e => e.filed.Within e.endDate 1 90 ∧ e.effective = e.endDate)
    (fun e => ¬ e.filed.Within e.endDate 0 90 ∨ e.effective ≠ e.endDate)
    (fun _ h ⟨h1, h2⟩ => by
      rcases h with h | h
      · exact h ⟨by have := h1.1; omega, h1.2⟩
      · exact h h2)
]

/-- §276(b): a corporation without stock closes before it has begun its business. -/
structure NonstockEarlyClosing where
  /-- It has not begun the business for which it was formed. -/
  notBegun : Option Bool
  /-- Members of the governing body or, if there is none, incorporators. -/
  deciders : Nat
  /-- How many of them signed the certificate. -/
  signed : Nat
  /-- The certificate was filed and says what §274 asks for, as far as it fits a corporation without stock: that the business was not begun, when
  the charter was filed, that no capital was paid in or that what is left of it was returned, and that all rights are given up. -/
  certificateFiled : Option Bool
deriving DecidableEq, Repr

def nonstockEarlyClosingRules : List (Rule NonstockEarlyClosing) := [
  .attested "276b.not-begun" (dgcl "276" "(b)" "If a nonstock corporation has not commenced the business for which the corporation was organized")
    "The corporation has not begun its business." (·.notBegun),
  .dec "276b.majority" (dgcl "276" "(b)" "a majority of the governing body or, if none, a majority of the incorporators may surrender all of the corporation rights and franchises")
    "More than half of the governing body signed or, if there is none, more than half of the incorporators."
    (fun c => c.signed ≤ c.deciders ∧ (Threshold.majority : Threshold .inOffice).Met c.signed ⟨c.deciders⟩),
  .attested "276b.certificate" (dgcl "276" "(b)" "conforming as nearly as may be to the certificate prescribed by § 274 of this title")
    "A certificate with the statements of §274 was filed." (·.certificateFiled)
]

/-- §276: closing a corporation without stock. The order of the steps, the notice to members and the votes that the charter asks for
are one question here, not checked one by one. -/
structure NonstockDissolution where
  /-- Some members may vote for the governing body, or on a dissolution. -/
  membersVote : Bool
  /-- The votes of those members. -/
  members : Poll
  /-- All seats of the governing body, vacant ones included. -/
  seats : Nat
  /-- Members of the governing body in office, and how many voted to dissolve. -/
  inOffice : Nat
  inFavor : Nat
  /-- The governing body decided at a meeting. -/
  atMeeting : Bool
  /-- Every member with a vote consented in writing. A vote at a meeting is not enough, even if all are in favor. -/
  allMembersSigned : Option Bool := none
  /-- The rest went as for a company with stock (§275): the governing body found it advisable to dissolve and acted before the members got notice, the notice said so,
  the filing came last, and every vote that the charter asks for was reached. If all the members signed, only the filing
  and the votes under the charter count. If no member has a vote, also that the meeting of the governing body was called for
  this. -/
  otherStepsRight : Option Bool := none
deriving DecidableEq, Repr

/-- Must the governing body act as well? If all the members voted yes, that depends on whether they did so in writing. -/
def NonstockDissolution.bodyNeeded (d : NonstockDissolution) : Option Bool :=
  if d.membersVote = false then some false
  else if d.members.yes ≠ d.members.outstanding then some true
  else d.allMembersSigned.map (!·)

def nonstockDissolutionRules : List (Rule NonstockDissolution) := [
  (Rule.dec "276a.members" (dgcl "276" "(a)"
      "such members shall perform all the acts necessary for dissolution which are contemplated by § 275 of this title to be performed by the stockholders")
    "If members have a vote, more than half of all their votes were for dissolving."
    (fun d => d.members.WF ∧ (Threshold.majority : Threshold .outstanding).Met d.members.yes d.members.out)).when
    (·.membersVote = true),
  (Rule.dec "276a.whole-body" (dgcl "276" "(a)"
      "the governing body shall perform all the acts necessary for dissolution which are required by § 275 of this title to be performed by the board of directors")
    "If members have a vote and did not all consent in writing, more than half of all the seats of the governing body voted to dissolve."
    (fun d => d.inFavor ≤ d.inOffice ∧ (Threshold.majority : Threshold .wholeBoard).Met d.inFavor ⟨d.seats⟩)).whenKnown
    (·.bodyNeeded),
  (Rule.dec "276a.no-members" (dgcl "276" "(a)" "by the vote of a majority of members of its governing body then in office")
    "If no member has a vote, more than half of the governing body in office voted to dissolve."
    (fun d => d.inFavor ≤ d.inOffice ∧ (Threshold.majority : Threshold .inOffice).Met d.inFavor ⟨d.inOffice⟩)).when
    (·.membersVote = false),
  (Rule.split "276a.meeting" (dgcl "276" "(a)" "shall be authorized at a meeting of the governing body")
    "If no member has a vote, the governing body decided at a meeting."
    (·.atMeeting = true)).when (·.membersVote = false),
  .confirmed "276a.other-steps" (dgcl "276" "(a)"
      "In all other respects, the method and proceedings for the dissolution of a nonstock corporation shall conform as nearly as may be to the proceedings prescribed by § 275 of this title")
    "The order of the steps, the notice and the votes under the charter were right, as for a company with stock." (·.otherStepsRight)
]

/-! ## §273: two stockholders with half each -/

/-- One of the two asks the Court of Chancery to end the joint venture. -/
structure JointVenturePetition where
  /-- Shares of every stockholder. -/
  holdings : List Nat
  /-- The two are engaged in a joint venture. A legal judgment. -/
  jointVenture : Option Bool
  /-- They cannot agree whether to stop. -/
  cannotAgree : Option Bool
  /-- Neither the charter nor a written agreement between the two rules this petition out. -/
  notRuledOut : Option Bool
  /-- A plan to stop and to share out the assets is attached. -/
  planAttached : Bool
  /-- Copies went to the other stockholder. -/
  sentToOther : Bool
  /-- Copies went to the directors and officers. -/
  sentToManagement : Bool
  /-- The petition says that the holder wants to stop the venture and to share out its assets under a plan that both accept or, without such a plan, to have the
  company dissolved. -/
  petitionStates : Option Bool
  /-- The petition and the certificate about the copies are signed and acknowledged, as a paper for the state is (§103, see `state-filing`). -/
  acknowledged : Option Bool
deriving DecidableEq, Repr

def JointVenturePetition.TwoEqualHolders (p : JointVenturePetition) : Prop :=
  match p.holdings with
  | [a, b] => 0 < a ∧ a = b
  | _ => False
instance (p : JointVenturePetition) : Decidable p.TwoEqualHolders := by
  unfold JointVenturePetition.TwoEqualHolders; split <;> infer_instance

def jointVenturePetitionRules : List (Rule JointVenturePetition) := [
  .dec "273a.two-halves" (dgcl "273" "(a)" "having only 2 stockholders each of which own 50% of the stock therein")
    "The company has exactly two stockholders, and each owns half. One share held by a third person is enough to close this door."
    (·.TwoEqualHolders),
  .attested "273a.joint-venture" (dgcl "273" "(a)" "shall be engaged in the prosecution of a joint venture")
    "The two run the business together as a joint venture." (·.jointVenture),
  .attested "273a.deadlock" (dgcl "273" "(a)"
      "if such stockholders shall be unable to agree upon the desirability of discontinuing such joint venture and disposing of the assets used in such venture")
    "The two cannot agree whether to stop." (·.cannotAgree),
  .attested "273a.not-ruled-out" (dgcl "273" "(a)"
      "unless otherwise provided in the certificate of incorporation of the corporation or in a written agreement between the stockholders")
    "Someone read the charter and the agreements between the two, and nothing rules this petition out." (·.notRuledOut),
  .dec "273a.papers" (dgcl "273" "(a)"
      "Such petition shall have attached thereto a copy of the proposed plan of discontinuance and distribution and a certificate stating that copies of such petition and plan have been transmitted in writing to the other stockholder and to the directors and officers of such corporation.")
    "The petition comes with a plan, and copies went to the other stockholder, the directors and the officers."
    (fun p => p.planAttached = true ∧ p.sentToOther = true ∧ p.sentToManagement = true),
  .attested "273a.petition" (dgcl "273" "(a)"
      "a petition stating that it desires to discontinue such joint venture and to dispose of the assets used in such venture in accordance with a plan to be agreed upon by both stockholders or that, if no such plan shall be agreed upon by both stockholders, the corporation be dissolved")
    "The petition asks to stop and share out the assets under a plan that both accept or, without one, to dissolve the company." (·.petitionStates),
  .attested "273a.signed" (dgcl "273" "(a)" "The petition and certificate shall be executed and acknowledged in accordance with § 103 of this title.")
    "The petition and its certificate are signed and acknowledged." (·.acknowledged)
]

/-- After the petition: the two can still settle, if they keep to two dates. Otherwise the court may dissolve the company. Every certificate is signed and
acknowledged like the petition. For a charity see also `charity-petition-duties`. -/
structure JointVentureSettlement where
  petitionFiled : Day
  /-- Both filed a certificate that they agreed on a plan. -/
  agreedFiled : Event
  /-- Both filed a certificate that the plan is carried out. -/
  completedFiled : Event
  /-- Later last days that both agreed, certified to the court before the old ones passed. -/
  agreedBy : Option Day := none
  completedBy : Option Day := none
  today : Day
deriving DecidableEq, Repr

namespace JointVentureSettlement
def lastToAgree (s : JointVentureSettlement) : Day := s.agreedBy.getD (monthsAfter s.petitionFiled 3)
def lastToComplete (s : JointVentureSettlement) : Day := s.completedBy.getD (s.petitionFiled.addYears 1)
end JointVentureSettlement

def jointVentureSettlementRules : List (Rule JointVentureSettlement) := [
  .split "273b1.three-months" (dgcl "273" "(b)(1)"
      "Within 3 months of the date of the filing of such petition, a certificate similarly executed and acknowledged stating that they have agreed on such plan, or a modification thereof")
    "Within 3 months of the petition, both told the court that they agreed on a plan."
    (fun s => InTime s.agreedFiled s.lastToAgree) (fun s => Missed s.agreedFiled s.lastToAgree s.today) (fun _ h => h.1),
  .split "273b2.one-year" (dgcl "273" "(b)(2)"
      "Within 1 year from the date of the filing of such petition, a certificate similarly executed and acknowledged stating that the distribution provided by such plan had been completed")
    "Within 1 year of the petition, both told the court that the plan was carried out."
    (fun s => InTime s.completedFiled s.lastToComplete) (fun s => Missed s.completedFiled s.lastToComplete s.today) (fun _ h => h.1)
]

/-! ## §§278-282: after dissolution -/

inductive WindingUpKind where
  /-- Suing or being sued, in a case begun on this day. -/
  | lawsuit (begun : Day)
  | closeBusiness
  | sellProperty
  | payDebts
  | payStockholders
  /-- New business of the old kind, such as taking on customers. -/
  | carryOnBusiness
  | other
deriving DecidableEq, Repr

/-- Something the dissolved company itself does. A receiver or trustee named under §279 is not bound by these dates. -/
structure WindingUpAct where
  dissolved : Day
  /-- A later end that the Court of Chancery set for the 3 years. -/
  courtExtendedTo : Option Day := none
  /-- Nobody knows whether the court set a later end. -/
  extensionUnknown : Bool := false
  kind : WindingUpKind
  on : Day
deriving DecidableEq, Repr

namespace WindingUpAct
def last (a : WindingUpAct) : Day := windUpEnd a.dissolved a.courtExtendedTo
def begun? (a : WindingUpAct) : Option Day := match a.kind with | .lawsuit b => some b | _ => none
end WindingUpAct

def windingUpRules : List (Rule WindingUpAct) := [
  -- §278 limits nothing before the dissolution.
  .split "278.after" (dgcl "278" "" "for the term of 3 years from such expiration or dissolution")
    "The act came after the dissolution, so these rules are the ones that apply."
    (fun a => a.dissolved ≤ a.on),
  (Rule.split "278.purpose" (dgcl "278" "" "but not for the purpose of continuing the business for which the corporation was organized")
    "The company only winds up: lawsuits, closing down, selling property, paying debts, paying out what is left."
    (fun a => a.kind ≠ .carryOnBusiness ∧ a.kind ≠ .other) (·.kind = .carryOnBusiness)
    (fun _ h h' => h'.1 h)).whenKnown (fun a => dissolvedBy a.dissolved a.on),
  -- A lawsuit begun after the 3 years, but within time added by the court, is left open once that time is over.
  .split "278.three-years" (dgcl "278" ""
      "for the term of 3 years from such expiration or dissolution or for such longer period as the Court of Chancery shall in its discretion direct")
    "The act falls within 3 years of the dissolution, or a longer time set by the court. A lawsuit begun in time goes on to its end."
    (fun a => a.on ≤ a.last ∨ ∃ b ∈ a.begun?, b ≤ a.dissolved.addYears 3)
    (fun a => ¬ (a.on ≤ a.last ∨ ∃ b ∈ a.begun?, b ≤ a.dissolved.addYears 3) ∧ (¬ ∃ b ∈ a.begun?, b ≤ a.last) ∧ a.extensionUnknown = false)
    (fun _ h => h.1)
]

inductive ClaimsNoticeItem where
  /-- Claims must be in writing and say who claims what. -/
  | whatToSend
  | whereToSend
  | deadline
  /-- A late claim is barred. -/
  | lateIsBarred
  /-- Others may be paid without further notice. -/
  | othersMayBePaid
  /-- What stockholders received in each of the 3 years before the dissolution. -/
  | pastDistributions
deriving DecidableEq, Repr

/-- §280(a): the notice that makes unknown creditors come forward or lose their claims. It is a choice, not a duty; the other way
is the plan of §281(b). -/
structure ClaimsNotice where
  states : List ClaimsNoticeItem
  dated : Day
  deadline : Day
  /-- Weeks in a row with a publication in the county of the last registered agent. -/
  weeksInAgentCounty : Nat
  /-- The same at the principal place of business. -/
  weeksAtHome : Nat
  /-- Total assets at the time of the dissolution. -/
  totalAssets : Nat
  /-- Published once in all editions of a daily newspaper with national circulation. -/
  nationalDaily : Bool
  firstPublished : Day
  /-- Known claimants, including those already suing, and how many were sent the notice by certified or registered mail, with a return receipt. -/
  knownClaimants : Nat
  mailed : Nat
  lastMailed : Day
  /-- Holders of contracts that may still lead to a claim were asked too (§280(b)). True if there are none. -/
  contingentClaimantsAsked : Bool
  /-- Day the company was dissolved. -/
  dissolved : Event
  /-- The Court of Chancery named a receiver or trustee for the company. Rare: left out, the answer assumes that it did not. -/
  receiver : Option Bool := some false
deriving DecidableEq, Repr

def claimsNoticeCore : List (Rule ClaimsNotice) := [
  .dec "280a1.states" (dgcl "280" "(a)(1)" "Such notice shall state:")
    "The notice says what to send, where, by when, that late claims are lost, that others may be paid, and what stockholders received in each of the 3 years before the dissolution."
    (fun n => StatesAll [.whatToSend, .whereToSend, .deadline, .lateIsBarred, .othersMayBePaid, .pastDistributions] n.states),
  .dec "280a1.sixty-days" (dgcl "280" "(a)(1)c." "which date shall be no earlier than 60 days from the date thereof")
    "Creditors have at least 60 days from the date of the notice." (fun n => 60 ≤ n.dated.until n.deadline),
  .dec "280a1.published" (dgcl "280" "(a)(1)"
      "Such notice shall also be published at least once a week for 2 consecutive weeks in a newspaper of general circulation in the county in which the office of the corporation’s last registered agent in this State is located and in the corporation’s principal place of business")
    "The notice ran in a newspaper in both places for 2 weeks in a row." (fun n => 2 ≤ n.weeksInAgentCounty ∧ 2 ≤ n.weeksAtHome),
  .dec "280a1.national" (dgcl "280" "(a)(1)"
      "in the case of a corporation having $10,000,000 or more in total assets at the time of its dissolution, at least once in all editions of a daily newspaper with a national circulation")
    "With $10 million or more in assets when it was dissolved, the notice also ran in a national daily."
    (fun n => n.totalAssets < 10000000 ∨ n.nationalDaily = true),
  .dec "280a1.mailed" (dgcl "280" "(a)(1)"
      "On or before the date of the first publication of such notice, the corporation or successor entity shall mail a copy of such notice by certified or registered mail, return receipt requested, to each known claimant")
    "Every known creditor was sent the notice by certified or registered mail with a return receipt, no later than the first publication."
    (fun n => n.knownClaimants ≤ n.mailed ∧ (n.knownClaimants = 0 ∨ n.lastMailed ≤ n.firstPublished)),
  .dec "280b1.contingent" (dgcl "280" "(b)(1)"
      "shall also give notice of the dissolution of the corporation to persons with contractual claims contingent upon the occurrence or nonoccurrence of future events or otherwise conditional or unmatured")
    "Holders of contracts that may still lead to a claim received the notice too." (·.contingentClaimantsAsked = true)
]
def claimsNoticeRules : List (Rule ClaimsNotice) := claimsNoticeCore.map (·.whenKnown (statuteTimes ·.receiver)) ++ [
  noReceiver "280f.notice" (·.receiver),
  -- On the same day it depends on the hour.
  (Rule.split "280a1.after" (dgcl "280" "(a)(1)"
      "After a corporation has been dissolved in accordance with the procedures set forth in this chapter, the corporation or any successor entity may give notice of the dissolution")
    "The company was dissolved before it gave the notice."
    (fun n => ∃ d ∈ n.dissolved.day?, d < n.dated) (fun n => ∀ d ∈ n.dissolved.day?, n.dated < d)
    (fun _ h ⟨d, hd, h'⟩ => by have := h d hd; simp only [Day.lt_def] at *; omega)).dated (·.dissolved)
]

/-- §280(a)(3): the company turns a claim down. -/
structure ClaimRejection where
  dissolved : Day
  /-- A later end that the Court of Chancery set for the 3 years. If this is left out, the answer assumes that there is none. -/
  courtExtendedTo : Option Day := none
  claimReceived : Day
  rejectionMailed : Day
  /-- Sent by certified or registered mail, with a return receipt. -/
  certifiedMail : Bool
  /-- It says that the claim is lost unless the creditor sues within 120 days. -/
  says120Days : Bool
  /-- A copy of §§278 to 283 is enclosed and, for a corporation without stock, of §114. -/
  enclosesStatute : Bool
  /-- The Court of Chancery named a receiver or trustee. The court's rules may then set other times and notices. If the claim was filed with the court's Register (§295), the
  times are those of §296, and the creditor has 30 days to appeal, see `insolvency-claim`. Rare: left out, the answer assumes that there is none. -/
  receiver : Option Bool := some false
  /-- For a receiver or trustee: copies of §§295 and 296 are enclosed too. True if the claim was not filed with the Register. -/
  enclosesReceiverSections : Option Bool := none
deriving DecidableEq, Repr

def claimRejectionRules : List (Rule ClaimRejection) := [
  (Rule.dec "280a3.ninety-days" (dgcl "280" "(a)(3)" "to the claimant within 90 days after receipt of such claim")
    "The company turned the claim down within 90 days of receiving it, by certified or registered mail with a return receipt."
    (fun c => c.claimReceived ≤ c.rejectionMailed ∧ c.claimReceived.until c.rejectionMailed ≤ 90 ∧ c.certifiedMail = true)).whenKnown (statuteTimes ·.receiver),
  (Rule.dec "280a3.before-the-end" (dgcl "280" "(a)(3)" "at least 150 days before the expiration of the period described in § 278 of this title")
    "At least 150 days were left of the 3 years after dissolution."
    (fun c => 150 ≤ c.rejectionMailed.until (windUpEnd c.dissolved c.courtExtendedTo))).whenKnown (statuteTimes ·.receiver),
  (Rule.dec "280a3.states" (dgcl "280" "(a)(3)"
      "shall state that any claim rejected therein will be barred if an action, suit or proceeding with respect to the claim is not commenced within 120 days of the date thereof, and shall be accompanied by a copy of §§ 278-283 of this title")
    "The letter warns that the creditor has 120 days to sue, and encloses the law."
    (fun c => c.says120Days = true ∧ c.enclosesStatute = true)).whenKnown (statuteTimes ·.receiver),
  noReceiver "280f.rejection" (·.receiver),
  (Rule.confirmed "280a3.receiver" (dgcl "280" "(a)(3)"
      "in the case of a notice sent by a court-appointed receiver or trustee and as to which a claim has been filed pursuant to § 295 of this title, copies of §§ 295 and 296 of this title")
    "If a receiver or trustee turned the claim down, copies of §§295 and 296 are enclosed too." (·.enclosesReceiverSections)).whenKnown (·.receiver)
]

/-- Is a creditor's claim still alive after a notice under §280? If the company turned down only a part, the answer is about that part: the rest stays due
(§281(a)(1)). Not for a contract claim that depends on a future event or is not due yet (§280(b)): see `security-offer`. A last day that falls on a weekend or a
holiday is not looked at. -/
structure CreditorClaim where
  /-- The claim was already barred when the notice went out, for example because it was too old to sue on. The notice does not bring it back. -/
  barredBefore : Option Bool
  /-- The claim was already in a lawsuit against the company when the notice went out. It then need not be sent in. -/
  inLawsuit : Bool := false
  /-- The creditor received the notice itself. If not, the date in it does not bar the claim. -/
  actualNotice : Bool
  /-- The notice met §280(a), with its publication and mailing (see "Notice to creditors"). -/
  noticeProper : Option Bool := none
  deadline : Day
  /-- Day the claim reached the company, not the day it was sent. -/
  received : Event
  /-- The claim came in writing and made clear who claims what. A phone call is not enough. Ignored if the claim need not be sent in. -/
  claimClear : Option Bool := none
  /-- The day a rejection was mailed, if one was. -/
  rejected : Event
  /-- The rejection met §280(a)(3): sent by certified or registered mail, with a return receipt, at least 150 days before the winding up ends, with the
  120-day warning and a copy of the law (see "Turning down a claim"). -/
  rejectionProper : Option Bool := none
  suedOn : Event
  /-- The Court of Chancery named a receiver or trustee for the company. Claims then go to the court's Register, see `insolvency-claim`. Rare: left out, the
  answer assumes that there is none. -/
  receiver : Option Bool := some false
  today : Day
deriving DecidableEq, Repr

/-- The rejection certainly counts: it met §280(a)(3) and was mailed within 90 days after the claim came in, on a proper notice. -/
def CreditorClaim.RejectedInTime (c : CreditorClaim) (r : Day) : Prop :=
  c.noticeProper = some true ∧ c.rejectionProper = some true ∧ ∃ d ∈ c.received.day?, d ≤ r ∧ d.until r ≤ 90
deriving Decidable

/-- Only a creditor who got the notice, and does not sue already, has to send the claim in. -/
def CreditorClaim.MustBeSent (c : CreditorClaim) : Prop := c.actualNotice = true ∧ c.inLawsuit = false
deriving Decidable

def creditorClaimRules : List (Rule CreditorClaim) := [
  .attested "280d.no-revival" (dgcl "280" "(d)" "The giving of any notice or making of any offer pursuant to this section shall not revive any claim then barred")
    "The claim was not already barred when the notice went out." (·.barredBefore.map (!·)),
  -- Whether a fault in the notice, or in its publication, saves a late claim is a question.
  (Rule.split "280a2.presented" (dgcl "280" "(a)(2)"
      "is barred if a claimant who was given actual notice under this subsection does not present the claim to the dissolved corporation or successor entity by the date referred to")
    "The claim reached the company by the date in the notice."
    (fun c => InTime c.received c.deadline) (fun c => c.noticeProper = some true ∧ Missed c.received c.deadline c.today)
    (fun _ h => h.2.1)).when (·.MustBeSent) |>.whenKnown (statuteTimes ·.receiver),
  -- Paragraph (2) bars a claim that was not presented. It does not say what becomes of one that was presented badly.
  (Rule.confirmed "280a1.claim-form" (dgcl "280" "(a)(1)a."
      "That all such claims must be presented in writing and must contain sufficient information reasonably to inform the corporation or successor entity of the identity of the claimant and the substance of the claim")
    "The claim came in writing and made clear who claims what." (·.claimClear)).when (·.MustBeSent),
  -- Only a rejection under (a)(3) starts the 120 days. After any other, silence is left open.
  (Rule.split "280a4.sued" (dgcl "280" "(a)(4)" "no later than 120 days after the mailing of the rejection notice")
    "If the claim was turned down, the creditor sued within 120 days."
    (fun c => ∀ r ∈ c.rejected.day?, InTime c.suedOn ⟨r.n + 120⟩)
    (fun c => ∃ r ∈ c.rejected.day?, c.RejectedInTime r ∧ Missed c.suedOn ⟨r.n + 120⟩ c.today)
    (fun _ ⟨r, hr, _, h⟩ h' => h.1 (h' r hr))).dated (·.rejected) |>.whenKnown (statuteTimes ·.receiver),
  noReceiver "280f.claim" (·.receiver)
]

inductive ClaimsPath where
  /-- Notice under §280, the last rejection if any, and whether the Court of Chancery was asked to fix the security: for every group that exists, that is
  pending lawsuits, refused offers of security, and claims still to come. -/
  | noticeAndCourt (lastRejection : Option Day) (courtAsked : Bool)
  /-- A plan of distribution adopted on this day, without a court. -/
  | plan (adopted : Day)
deriving DecidableEq, Repr

/-- What kind of company pays out what is left. -/
inductive DistributingCompany where
  | ordinary
  /-- A nonprofit corporation without stock. `membersMayReceive`: neither its charter, nor its bylaws, nor another law stands
  in the way of paying its members what is left. True if they are silent. -/
  | nonprofitNonstock (membersMayReceive : Option Bool)
deriving DecidableEq, Repr

/-- §281: money goes to the stockholders of a dissolved company. If they get nothing because the assets fall short, how the creditors
shared them by priority is not checked here. -/
structure LiquidatingDistribution where
  dissolved : Day
  /-- A later end that the Court of Chancery set for the 3 years. If this is left out, the answer assumes that there is none. -/
  courtExtendedTo : Option Day := none
  /-- Nobody knows whether the court set a later end. -/
  extensionUnknown : Bool := false
  path : ClaimsPath
  /-- Claims known and not turned down, contracts that may still lead to a claim included. -/
  knownClaims : Nat
  /-- Of these, paid or set aside for. -/
  paidOrSetAside : Nat
  /-- Enough is set aside for pending lawsuits and for claims still to come. With a plan, those are the claims likely to appear within
  10 years after the dissolution. After notice and court, it is what the court ordered. A judgment. -/
  enoughForUnknown : Option Bool
  paidOn : Day
  /-- In a company without stock: to the members. -/
  toStockholders : Nat
  /-- Some of what was left after the creditors went to people other than the stockholders, such as the directors. How stockholders share it follows the
  charter. Rare: left out, the answer assumes that nothing did. -/
  restToOthers : Option Bool := some false
  /-- Left out, the answer assumes a company that is not a nonprofit without stock. -/
  company : DistributingCompany := .ordinary
deriving DecidableEq, Repr

namespace LiquidatingDistribution
def lastRejection (d : LiquidatingDistribution) : Option Day :=
  match d.path with
  | .noticeAndCourt last _ => last
  | .plan _ => none
def Waited (d : LiquidatingDistribution) (days : Int) : Prop := ∀ r ∈ d.lastRejection, days ≤ r.until d.paidOn
deriving Decidable
def CourtAsked (d : LiquidatingDistribution) : Prop :=
  match d.path with
  | .noticeAndCourt _ asked => asked = true
  | .plan _ => True
def PlanFirst (d : LiquidatingDistribution) : Prop :=
  match d.path with
  | .noticeAndCourt _ _ => True
  | .plan adopted => (0 < d.toStockholders → adopted ≤ d.paidOn) ∧ adopted ≤ windUpEnd d.dissolved d.courtExtendedTo
def PaidBeforePlan (d : LiquidatingDistribution) : Prop :=
  match d.path with
  | .noticeAndCourt _ _ => False
  | .plan adopted => 0 < d.toStockholders ∧ d.paidOn < adopted
def nonprofit (d : LiquidatingDistribution) : Bool := d.company matches .nonprofitNonstock _
def membersMayReceive (d : LiquidatingDistribution) : Option Bool := match d.company with | .nonprofitNonstock m => m | .ordinary => none
instance (d : LiquidatingDistribution) : Decidable d.CourtAsked := by unfold CourtAsked; split <;> infer_instance
instance (d : LiquidatingDistribution) : Decidable d.PlanFirst := by unfold PlanFirst; split <;> infer_instance
instance (d : LiquidatingDistribution) : Decidable d.PaidBeforePlan := by unfold PaidBeforePlan; split <;> infer_instance
end LiquidatingDistribution

/-- §§280, 281: they bind a dissolved company. -/
def liquidatingDistributionCore : List (Rule LiquidatingDistribution) := [
  -- If stockholders receive nothing, the assets may simply fall short: open, here and in the next rule.
  .split "281.creditors-first" (dgcl "281" "(b)"
      "The plan of distribution shall provide that such claims shall be paid in full and any such provision for payment made shall be made in full if there are sufficient assets.")
    "Known creditors are paid in full, or money is set aside for them, before stockholders receive anything."
    (fun d => d.knownClaims ≤ d.paidOrSetAside) (fun d => d.paidOrSetAside < d.knownClaims ∧ 0 < d.toStockholders)
    (fun _ h h' => by omega),
  .split "281.unknown-claims" (dgcl "281" "(b)"
      "shall make such provision as will be reasonably likely to be sufficient to provide compensation for claims that have not been made known to the corporation or that have not arisen")
    "Enough was set aside for pending lawsuits and for claims likely to appear later. After notice and court, that is what the court ordered (§281(a)(3))."
    (·.enoughForUnknown = some true) (fun d => d.enoughForUnknown = some false ∧ 0 < d.toStockholders)
    (fun _ h h' => by simp [h.1] at h'),
  -- "Before the expiration of 150 days" leaves a payment on the 150th day itself open.
  (Rule.split "281a.wait" (dgcl "281" "(a)"
      "such distribution shall not be made before the expiration of 150 days from the date of the last notice of rejections")
    "After turning down a claim, the company waited 150 days before paying stockholders."
    (·.Waited 151) (¬ ·.Waited 150) (fun _ h h' => h fun r hr => by have := h' r hr; omega)).when (0 < ·.toStockholders),
  -- No day is set for asking the court, so a company that has only paid creditors may still do it.
  .split "280c.court" (dgcl "280" "(c)(3)"
      "shall petition the Court of Chancery to determine the amount and form of security which will be reasonably likely to be sufficient to provide compensation for claims that have not been made known to the corporation")
    "A company that used the notice procedure asked the court to fix what must be set aside, before it paid stockholders."
    (·.CourtAsked) (fun d => ¬ d.CourtAsked ∧ 0 < d.toStockholders) (fun _ h => h.1),
  .split "281b.plan" (dgcl "281" "(b)" "prior to the expiration of the period described in § 278 of this title, adopt a plan of distribution")
    "A company that skipped the notice procedure adopted a plan within 3 years of the dissolution, and before it paid stockholders."
    (·.PlanFirst) (fun d => ¬ d.PlanFirst ∧ (d.extensionUnknown = false ∨ d.PaidBeforePlan)) (fun _ h => h.1),
  -- A nonprofit without stock follows its charter and other law first: open, unless its members may not receive anything.
  .split "281a.remainder" (dgcl "281" "(a)" "Any remaining assets shall be distributed to the stockholders of the dissolved corporation")
    "What was left after the creditors went to the stockholders and to nobody else."
    (fun d => d.restToOthers = some false ∨ d.membersMayReceive = some false) (fun d => d.restToOthers = some true ∧ d.nonprofit = false)
    (fun d ⟨h, hn⟩ h' => by cases hc : d.company <;> simp_all [LiquidatingDistribution.nonprofit, LiquidatingDistribution.membersMayReceive]),
  (Rule.attested "281f.nonprofit" (dgcl "281" "(f)"
      "provisions of this section regarding distributions to members shall not apply to the extent that those provisions conflict with any other applicable law or with that corporation’s certificate of incorporation or bylaws")
    "Members of a nonprofit without stock receive what is left, unless its charter, its bylaws or other law forbid it." (·.membersMayReceive)).when
    (fun d => d.nonprofit = true ∧ 0 < d.toStockholders)
]
def liquidatingDistributionRules : List (Rule LiquidatingDistribution) :=
  liquidatingDistributionCore.map (·.whenKnown (fun d => dissolvedBy d.dissolved d.paidOn)) ++ [
  -- Never a breach: before the dissolution other sections govern, and afterwards a receiver or a successor entity may still pay.
  .split "278.paid-in-time" (dgcl "278" "" "to discharge their liabilities and to distribute to their stockholders any remaining assets")
    "The money was paid after the dissolution and within 3 years of it, or a longer time set by the court."
    (fun d => d.dissolved ≤ d.paidOn ∧ d.paidOn ≤ windUpEnd d.dissolved d.courtExtendedTo)
]

/-- What a dissolved company owes its creditors after the notices of §280, one kind of claim at a time. If the money falls short, see
`shortfall`. -/
structure CreditorPayments where
  /-- There is enough money for all of this. If not, the creditors are paid by rank, and in proportion within a rank: see `shortfall`. -/
  enoughMoney : Option Bool
  /-- Every claim that was made and not turned down (§280(a)) was paid. True if there is none, null as long as payment is under way. -/
  acceptedPaid : Option Bool
  /-- For claims that depend on an event or are not yet due: the security that was offered and not refused (§280(b)) was given. True if there
  is none. -/
  offeredSecurityGiven : Option Bool
  /-- Everybody who came forward with such a claim under a contract was offered security (§280(b)(2)). True if there is none, null as long as the 90 days for an
  offer run. -/
  securityOfferedToAll : Option Bool
  /-- The security that the court ordered (§280(c)) was given. True if it ordered none. -/
  orderedSecurityGiven : Option Bool
  /-- Every other debt that is due, known and not disputed, or finally decided, was paid or provided for. True if there is none. -/
  otherDebtsCovered : Option Bool
deriving DecidableEq, Repr

/-- No day is set for the payment, and with too little money nobody is paid in full: a debt that is still unpaid is certainly wrong only if there is enough. -/
def creditorPayment (id : String) (cite : Cite) (summary : String) (done : CreditorPayments → Option Bool) : Rule CreditorPayments :=
  .split id cite summary (done · = some true) (fun c => done c = some false ∧ c.enoughMoney = some true) (fun _ h h' => by simp [h.1] at h')

def creditorPaymentDuties : List (Rule CreditorPayments) := [
  creditorPayment "281a1.accepted" (dgcl "281" "(a)(1)" "Shall pay the claims made and not rejected in accordance with § 280(a) of this title")
    "Claims that were not turned down are paid." (·.acceptedPaid),
  creditorPayment "281a2.offered" (dgcl "281" "(a)(2)" "Shall post the security offered and not rejected pursuant to § 280(b)(2) of this title")
    "Security that was offered and not refused is given." (·.offeredSecurityGiven),
  .attested "280b2.offered" (dgcl "280" "(b)(2)"
      "The corporation or successor entity shall offer any claimant on a contract whose claim is contingent, conditional or unmatured such security as the corporation or successor entity determines is sufficient")
    "Everybody with a contract claim that depends on an event or is not yet due was offered security." (·.securityOfferedToAll),
  creditorPayment "281a3.ordered" (dgcl "281" "(a)(3)" "Shall post any security ordered by the Court of Chancery in any proceeding under § 280(c) of this title")
    "Security that the court ordered is given." (·.orderedSecurityGiven),
  creditorPayment "281a4.others" (dgcl "281" "(a)(4)" "Shall pay or make provision for all other claims that are mature, known and uncontested")
    "Other debts that are due and not disputed are paid or provided for." (·.otherDebtsCovered)
]

/-- Are the directors of a dissolved company safe from its creditors? Without this protection, the law says elsewhere whether they owe anything. -/
structure WindUpProtection where
  /-- The company paid and provided for its creditors as §281(a) or (b) asks. See `liquidating-distribution`. -/
  followedTheLaw : Option Bool
  /-- The claim is made by somebody with a claim against the dissolved company. -/
  byClaimant : Bool
deriving DecidableEq, Repr

def windUpProtectionRules : List (Rule WindUpProtection) := [
  .attested "281c.followed" (dgcl "281" "(c)" "which has complied with subsection (a) or (b) of this section shall not be personally liable")
    "The company paid and provided for its creditors as §281 asks." (·.followedTheLaw),
  .dec "281c.claimants" (dgcl "281" "(c)" "to the claimants of the dissolved corporation")
    "The claim comes from somebody with a claim against the dissolved company." (·.byClaimant = true)
]

/-- After the notice procedure of §280, the directors decided how much to set aside for a debt. Is their judgment final? -/
structure ReserveJudgment where
  /-- The company followed the procedure of §280, with notices and the court. A plan under §281(b) is not enough. -/
  followedNoticeProcedure : Option Bool
  /-- The debt is mature, known and not disputed, or was finally decided to be owed. -/
  settledDebt : Option Bool
  /-- There was actual fraud. -/
  fraud : Option Bool
deriving DecidableEq, Repr

def reserveJudgmentRules : List (Rule ReserveJudgment) := [
  .attested "281a.procedure" (dgcl "281" "(a)" "A dissolved corporation or successor entity which has followed the procedures described in § 280 of this title")
    "The company followed the notice procedure of §280." (·.followedNoticeProcedure),
  .attested "281a4.settled" (dgcl "281" "(a)(4)" "all other claims that are mature, known and uncontested or that have been finally determined to be owing")
    "The debt is due, known and not disputed, or was finally decided." (·.settledDebt),
  .attested "281a.no-fraud" (dgcl "281" "(a)" "In the absence of actual fraud, the judgment of the directors of the dissolved corporation")
    "There was no actual fraud." (·.fraud.map (!·))
]

/-- §282: a creditor of the dissolved company asks a stockholder to give money back. -/
structure StockholderClawback where
  /-- The assets were distributed under §281(a), after notice and court, or under §281(b), by a plan. `none`: neither. -/
  afterCourt : Option Bool
  claim : Nat
  shares : Nat
  allShares : Nat
  /-- What this stockholder received in the dissolution. -/
  received : Nat
  /-- What this stockholder already gave back on other claims. -/
  repaid : Nat
  asked : Nat
  dissolved : Day
  /-- A later end that the Court of Chancery set for the 3 years. If this is left out, the answer assumes that there is none. -/
  courtExtendedTo : Option Day := none
  suitBegun : Day
deriving DecidableEq, Repr

def stockholderClawbackRules : List (Rule StockholderClawback) := [
  (Rule.dec "282a.share" (dgcl "282" "(a)"
      "shall not be liable for any claim against the corporation in an amount in excess of such stockholder’s pro rata share of the claim or the amount so distributed to such stockholder, whichever is less")
    "The stockholder is asked for no more than their share of the claim, nor more than they received."
    (fun c => c.asked * c.allShares ≤ c.claim * c.shares ∧ c.asked ≤ c.received)).when (·.afterCourt.isSome),
  (Rule.dec "282b.in-time" (dgcl "282" "(b)"
      "shall not be liable for any claim against the corporation on which an action, suit or proceeding is not begun prior to the expiration of the period described in § 278 of this title")
    "If the company went through notice and court, the lawsuit began within 3 years of the dissolution."
    (fun c => c.suitBegun ≤ windUpEnd c.dissolved c.courtExtendedTo)).when (·.afterCourt = some true),
  .dec "282c.total" (dgcl "282" "(c)"
      "shall not exceed the amount distributed to such stockholder in dissolution")
    "All claims together never cost the stockholder more than they received." (fun c => c.repaid + c.asked ≤ c.received)
]

/-! ## §§280(b)(2), 281(b): security for a claim, and too little money for all -/

/-- Must a creditor whose contract claim is not due yet be content with the security that the dissolved company offered? -/
structure SecurityOffer where
  /-- Day the creditor received the offer. -/
  received : Day
  /-- Day the company got a written rejection. -/
  rejected : Event
  /-- The offer was sent by certified or registered mail within 90 days after the claim came in, and at least 150 days before the winding
  up ends. -/
  offerProper : Option Bool
  /-- The Court of Chancery named a receiver or trustee for the company. Rare: left out, the answer assumes that it did not. -/
  receiver : Option Bool := some false
  today : Day
deriving DecidableEq, Repr

def securityOfferRules : List (Rule SecurityOffer) := [
  (Rule.dec "280b2.silence" (dgcl "280" "(b)(2)"
      "does not deliver in writing to the corporation or successor entity a notice rejecting the offer within 120 days after receipt of such offer for security")
    "The creditor sent no written rejection within 120 days, and those days are over."
    (fun o => (∀ r ∈ o.rejected.day?, 120 < o.received.until r) ∧ 120 < o.received.until o.today)).dated (·.rejected) |>.whenKnown (statuteTimes ·.receiver),
  -- The statute does not say what a fault in the offer leads to.
  .confirmed "280b2.offer" (dgcl "280" "(b)(2)" "shall mail such offer to the claimant by certified or registered mail, return receipt requested, within 90 days of receipt of such claim")
    "The offer was mailed in the right way and in time." (·.offerProper),
  noReceiver "280f.offer" (·.receiver)
]

/-- A dissolved company (§275, for example) has too little to pay everybody. How may it share out the money? Not for a company that only
stopped trading. -/
structure Shortfall where
  /-- Claims that rank higher, such as those with security, are paid first. True if there are none. -/
  higherFirst : Option Bool
  /-- Claims of the same rank all get the same share. Being an older or a closer supplier is no rank. -/
  sameShare : Bool
deriving DecidableEq, Repr

def shortfallRules : List (Rule Shortfall) := [
  .attested "281b.priority" (dgcl "281" "(b)" "shall be paid or provided for according to their priority")
    "Claims that rank higher are paid first." (·.higherFirst),
  .dec "281b.ratably" (dgcl "281" "(b)" "among claims of equal priority, ratably to the extent of assets legally available therefor")
    "Claims of the same rank all get the same share of what is owed to them." (·.sameShare = true)
]

/-! ## §§279, 291, 301: receivers -/

inductive TroubledCompany where
  /-- Dissolved, however long ago (§279). -/
  | dissolved
  /-- Not dissolved. `insolvent`: it cannot pay its debts as they fall due or, as Delaware courts see it, owes more than it owns and has no
  reasonable prospect of going on (§291). The statute has no definition: a judgment. -/
  | notDissolved (insolvent : Option Bool)
deriving DecidableEq, Repr

inductive ReceiverApplicant where
  | creditor
  | stockholder
  | director
  /-- `goodCause`: shows a good reason. -/
  | somebodyElse (goodCause : Option Bool)
deriving DecidableEq, Repr

/-- May this person ask the Court of Chancery for a receiver? The court decides whether to appoint one. For a company that disobeyed a court see
`disobeyed-order`, for a deadlock `custodian-request`. -/
structure ReceiverRequest where
  company : TroubledCompany
  applicant : ReceiverApplicant
  /-- For a dissolved company: there is something left to do, such as money or property to collect, a lawsuit, other unfinished business. Rights under an insurance policy that
  may still pay count as property (*In re Krafft-Murphy*, Del. 2013). -/
  somethingToDo : Option Bool
deriving DecidableEq, Repr

namespace ReceiverRequest
def Insolvent (r : ReceiverRequest) : Option Bool := match r.company with | .dissolved => some true | .notDissolved i => i
def GoodCause (r : ReceiverRequest) : Option Bool := match r.applicant with | .somebodyElse g => g | _ => some true
end ReceiverRequest

def receiverRequestRules : List (Rule ReceiverRequest) := [
  .attested "291.insolvent" (dgcl "291" "" "Whenever a corporation shall be insolvent")
    "If the company is not dissolved, it is insolvent." (·.Insolvent),
  (Rule.dec "291.applicant" (dgcl "291" "" "on the application of any creditor or stockholder thereof")
    "If the company is not dissolved, a creditor or a stockholder asks."
    (fun r => r.applicant = .creditor ∨ r.applicant = .stockholder)).when (·.company ≠ .dissolved),
  (Rule.attested "279.applicant" (dgcl "279" "" "on application of any creditor, stockholder or director of the corporation, or any other person who shows good cause therefor, at any time")
    "If the company is dissolved, a creditor, a stockholder or a director asks, or anybody with a good reason." (·.GoodCause)).when
    (·.company = .dissolved),
  -- No condition for asking, but the reason for appointing somebody. Without it the answer is left open.
  (Rule.confirmed "279.something" (dgcl "279" "" "to take charge of the corporation’s property, and to collect the debts and property due and belonging to the corporation")
    "If the company is dissolved, there is something left for a receiver to do." (·.somethingToDo)).when (·.company = .dissolved)
]

/-- A receiver is winding up an insolvent company. Can the company get its property back? -/
structure ReceivershipEnd where
  /-- It is shown that the reason for the winding up is gone: the debts are paid, or can be. -/
  reasonGone : Option Bool
deriving DecidableEq, Repr

def receivershipEndRules : List (Rule ReceivershipEnd) := [
  .split "301.reason-gone" (dgcl "301" "" "when it is established that cause for liquidation no longer exists")
    "The reason for the winding up must be gone. Even then the court decides, and may set conditions."
    (fun _ => False) (·.reasonGone = some false) (fun _ _ h => h)
]

/-! ## §300: wages when the company is insolvent -/

structure WageLien where
  /-- It is a Delaware corporation, or a corporation from elsewhere that does business in Delaware. -/
  coveredCompany : Option Bool
  insolvent : Option Bool
  officer : Bool
  /-- In the regular employ of the company. -/
  regularEmployee : Bool
  wagesDue : Nat
  monthlyWage : Nat
  /-- The amount the employee claims ahead of other creditors. -/
  claimed : Nat
deriving DecidableEq, Repr

def wageLienRules : List (Rule WageLien) := [
  .attested "300.company" (dgcl "300" "" "Whenever any corporation of this State, or any foreign corporation doing business in this State, shall become insolvent")
    "The company is a Delaware corporation, or one from elsewhere that does business in Delaware." (·.coveredCompany),
  .attested "300.insolvent" (dgcl "300" "" "shall become insolvent") "The company is insolvent." (·.insolvent),
  .dec "300.employee" (dgcl "300" "" "The word “employee” shall not be construed to include any of the officers of the corporation.")
    "The person is a regular employee and not an officer." (fun w => w.regularEmployee = true ∧ w.officer = false),
  .dec "300.two-months" (dgcl "300" "" "for the amount of the wages due to them, not exceeding 2 months’ wages respectively")
    "At most 2 months of unpaid wages come before the other debts."
    (fun w => w.claimed ≤ w.wagesDue ∧ w.claimed ≤ 2 * w.monthlyWage)
]

/-! ## §§311, 312: coming back -/

inductive HowItEnded where
  /-- Board and stockholders, or all the stockholders (§275). In a company without stock: the governing body and the members with a vote, if any (§276). -/
  | ordinaryDissolution
  /-- The end date in the charter passed. -/
  | expired
  /-- Given up before it began (§274), dissolved by a court, or merged away. -/
  | otherwise
deriving DecidableEq, Repr

/-- §311: undoing a dissolution. For a company without stock see `nonstock-revocation`. -/
structure DissolutionRevocation where
  ended : HowItEnded
  dissolved : Day
  /-- A later end that the Court of Chancery set for the 3 years. If this is left out, the answer assumes that there is none. -/
  courtExtendedTo : Option Day := none
  board : BoardAct
  resolved : Day
  route : Route
  /-- The votes of the holders of record on the day the company ended, by the shares then entitled to vote on dissolving it or, after
  an end date in the charter, on changing that date. -/
  electorate : Poll
  /-- If there was a meeting: everybody who held stock on the day the company ended got the notice of it or waived it, holders of shares without a vote
  too. -/
  everyHolderNotified : Option Bool
  filed : Day
  /-- In the meantime another Delaware corporation, or a foreign corporation registered in Delaware, took the name or one too close to it. Whether two
  names are too close can be a judgment. -/
  nameTaken : Option Bool
  newName : Bool
deriving DecidableEq, Repr

/-- The record date that the board fixed, if any. -/
def DissolutionRevocation.recordDate? (r : DissolutionRevocation) : Option Day :=
  match r.route with
  | .meeting m => m.recordFixed.map (·.2)
  | .consent c => c.recordFixed.map (·.2)

def revocationCore : List (Rule DissolutionRevocation) := [
  .dec "311a.kind" (dgcl "311" "(a)" "following the dissolution of a corporation pursuant to § 275 of this title")
    "The company was dissolved by its own vote, or reached the end date in its charter." (·.ended ≠ .otherwise),
  .dec "311a.three-years" (dgcl "311" "(a)" "At any time prior to the expiration of 3 years following the dissolution of a corporation")
    "The dissolution is undone within 3 years, or a longer time set by the court."
    (fun r => r.dissolved ≤ r.filed ∧ r.filed ≤ windUpEnd r.dissolved r.courtExtendedTo),
  .dec "311a2.order" (dgcl "311" "(a)(2)" "The board of directors shall adopt a resolution recommending that the dissolution be revoked")
    "The board recommended it first, then the stockholders decided, then the certificate was filed."
    (fun r => ResolvedBeforeNotice r.resolved r.route ∧ r.resolved ≤ r.route.day ∧ r.route.day ≤ r.filed),
  -- The statute does not say what follows if a regular meeting took the vote.
  .split "311a2.special-meeting" (dgcl "311" "(a)(2)"
      "directing that the question of the revocation or restoration be submitted to a vote at a special meeting of stockholders")
    "If the stockholders met, it was at a special meeting."
    (fun r => ∀ m ∈ r.route.meeting?, m.special = true),
  (Rule.attested "311a3.everyone" (dgcl "311" "(a)(3)"
      "Notice of the special meeting of stockholders shall be given in accordance with § 222 of this title to each of the stockholders.")
    "Every stockholder got the notice of the meeting, those without a vote too." (·.everyHolderNotified)).when (·.route.meeting?.isSome),
  .split "311a1.record-date" (dgcl "311" "(a)(1)"
      "shall mean the stockholders of record on the date the dissolution became effective or the date of expiration by limitation")
    "Those who voted held their stock on the day the company ended. The board does not pick another record date."
    (fun r => ∀ d ∈ r.recordDate?, d = r.dissolved),
  .dec "311a4.majority" (dgcl "311" "(a)(4)"
      "If a majority of the stock of the corporation which was outstanding and entitled to vote upon a dissolution at the time of its dissolution")
    "More than half of the votes that existed when the company was dissolved were for bringing it back."
    (fun r => r.electorate.WF ∧ (Threshold.majority : Threshold .outstanding).Met r.electorate.yes r.electorate.out),
  .split "311d.name" (dgcl "311" "(d)" "shall adopt and be reinstated or restored under some other name")
    "If another company took the name in the meantime, this one comes back under a new name."
    (fun r => r.nameTaken = some false ∨ r.newName = true) (fun r => r.nameTaken = some true ∧ r.newName = false)
    (by rintro r ⟨h1, h2⟩ (h | h) <;> simp_all)
]

/-- §311(g): what a company owes the state for the time between its dissolution and its return. The statute does not say that a missing payment undoes
the return. The Secretary of State asks for it at filing (§103(c)(2)). -/
structure ReturnTaxes where
  /-- Franchise tax for that time that is still unpaid. -/
  taxOwed : Nat
  /-- Annual reports for that time that are still missing. -/
  reportsMissing : Nat
  /-- The company has no stock. The law contradicts itself on it: §311(g) speaks of any corporation, §311(f) leaves (g) out. Left out, the answer assumes a
  company with stock. -/
  withoutStock : Option Bool := some false
deriving DecidableEq, Repr

def returnTaxDuties : List (Rule ReturnTaxes) := [
  (Rule.dec "311g.taxes" (dgcl "311" "(g)"
      "shall file all annual franchise tax reports that the corporation would have had to file if it had not dissolved or expired and shall pay all franchise taxes that the corporation would have had to pay if it had not dissolved or expired")
    "The company filed the reports and paid the franchise tax for the time in between."
    (fun r => r.taxOwed = 0 ∧ r.reportsMissing = 0)).whenKnown (fun r => if r.withoutStock = some false then some true else none)
]

/-- Without the rules of §213 on record dates: here the statute itself fixes the day. -/
def revocationRules : List (Rule DissolutionRevocation) :=
  boardRules.map (·.on DissolutionRevocation.board) ++
  (meetingRules.filter (·.cite.sec ≠ "213")).map (·.onSome (·.route.meeting?)) ++
  (consentRules.filter (·.cite.sec ≠ "213")).map (·.onSome (·.route.consent?)) ++ revocationCore

inductive HowCharterWasLost where
  /-- Void for franchise tax or reports. -/
  | unpaidTax
  /-- Forfeited because the registered agent resigned and no new one was named (§136). -/
  | noRegisteredAgent
  /-- Forfeited because a court barred the registered agent and no new one was named (§132(f)(4)). -/
  | barredAgentNotReplaced
  /-- Revoked by the Court of Chancery for abuse (§284). -/
  | revokedByCourt
deriving DecidableEq, Repr

/-- §312: reviving a charter that became void or was forfeited. There is no last day for it. In a company without stock, the governing body acts in place of the
board, and the members who may vote for that body act in place of the stockholders (§312(j)). -/
structure CharterRevival where
  lost : HowCharterWasLost
  lostOn : Day
  filed : Day
  /-- Directors who would be in office had the charter not been lost. If none is left, the stockholders elect a board first. -/
  directors : Nat
  inFavor : Nat
  /-- In the meantime another Delaware corporation, or a foreign corporation registered in Delaware, took the name or one too close to it. Whether two
  names are too close can be a judgment. -/
  nameTaken : Option Bool
  newName : Bool
  /-- Franchise tax, penalties and interest due on the day the charter was lost. -/
  dueWhenLost : Nat
  /-- One year of franchise tax at today's rate. -/
  annualTaxNow : Nat
  paid : Nat
deriving DecidableEq, Repr

/-- What reviving costs, apart from filing fees and this year's own tax: the arrears or, after more than 5 years, three years of
tax at today's rate instead. -/
def CharterRevival.price (r : CharterRevival) : Nat :=
  if r.lostOn.addYears 5 < r.filed then 3 * r.annualTaxNow else r.dueWhenLost

def charterRevivalRules : List (Rule CharterRevival) := [
  .dec "312b.not-by-court" (dgcl "312" "(b)"
      "this section shall not be applicable to a corporation whose certificate of incorporation has been revoked or forfeited pursuant to § 284 of this title")
    "The charter was not revoked by a court for abuse." (·.lost ≠ .revokedByCourt),
  .dec "312b.lost-first" (dgcl "312" "(b)" "Any corporation whose certificate of incorporation has become forfeited or void pursuant to this title may at any time procure a revival")
    "The charter was lost before the revival was filed." (fun r => r.lostOn ≤ r.filed),
  .dec "312h.directors" (dgcl "312" "(h)"
      "if a majority of the directors or members of the governing body then in office, even though less than a quorum, or the sole director or member of the governing body then in office, authorizes the revival")
    "More than half of the directors left in office agreed. No quorum is needed, and one director is enough if only one is left."
    (fun r => r.inFavor ≤ r.directors ∧ (Threshold.majority : Threshold .inOffice).Met r.inFavor ⟨r.directors⟩),
  .split "312f.name" (dgcl "312" "(f)" "but shall be revived under some other name as set forth in the certificate")
    "If another company took the name in the meantime, this one comes back under a new name."
    (fun r => r.nameTaken = some false ∨ r.newName = true) (fun r => r.nameTaken = some true ∧ r.newName = false)
    (by rintro r ⟨h1, h2⟩ (h | h) <;> simp_all),
  .dec "312g.price" (dgcl "312" "(g)"
      "shall pay to this State a sum equal to all franchise taxes, penalties and interest thereon due at the time its certificate of incorporation became forfeited or void")
    "The company paid what it owed when it lost the charter or, after more than 5 years, 3 times today's yearly tax instead."
    (fun r => r.price ≤ r.paid)
]

inductive RevivalElectionWay where
  /-- At a special meeting called by an officer or a stockholder. -/
  | meetingCalledByOfficerOrHolder
  /-- At a special meeting called by somebody else, such as the executor or guardian of a stockholder. -/
  | meetingCalledByAnother
  /-- By signing, without a meeting (§228). For the signatures see `consent-election`. -/
  | writtenConsent
deriving DecidableEq, Repr

/-- The charter is lost and no director is left. The stockholders elect a board, which can then revive the company. For the notice see
`meeting`, for the vote `election`. In a company without stock, "stockholder" means a member who may vote for the governing body, and "board" that body
(§312(j)). -/
structure RevivalElection where
  /-- Directors who would be in office had the charter not been lost, and who are available. -/
  directorsLeft : Nat
  way : RevivalElectionWay
  /-- Seats on the board under the bylaws, and how many were filled. -/
  seats : Nat
  elected : Nat
deriving DecidableEq, Repr

def revivalElectionRules : List (Rule RevivalElection) := [
  .dec "312h.none-left" (dgcl "312" "(h)" "In any case where there shall be no directors of the corporation available for the purposes aforesaid")
    "No director is left." (·.directorsLeft = 0),
  -- The sentence allows these persons to call and forbids nobody. §223(a) lets the executor or guardian of a stockholder call when no director is in office.
  .split "312h.caller" (dgcl "312" "(h)" "A special meeting of the stockholders for the purpose of electing directors may be called by any officer or stockholder")
    "An officer or a stockholder called the meeting, or the stockholders signed instead of meeting." (·.way ≠ .meetingCalledByAnother),
  -- "Full" is the word of the statute. It does not say what follows if a seat stays empty.
  .split "312h.full-board" (dgcl "312" "(h)" "the stockholders may elect a full board of directors, as provided by the bylaws of the corporation")
    "Every seat on the board was filled." (fun r => 0 < r.seats ∧ r.elected = r.seats)
    (fun r => r.elected = 0 ∨ r.seats < r.elected) (by intro r h ⟨h1, h2⟩; omega)
]

/-! ## §312(e): who is liable after a revival -/

/-- Is the company alone liable for what was done in its name while its charter was void, and not the person who did it? -/
structure RevivedLiability where
  revived : Bool
  /-- It was done in the company's name and for it. -/
  forCompany : Bool
  /-- The person gave a guarantee, or did wrong in some other way that makes them liable by themselves. -/
  ownLiability : Option Bool
deriving DecidableEq, Repr

def revivedLiabilityRules : List (Rule RevivedLiability) := [
  .split "312e.company-only" (dgcl "312" "(e)"
      "the corporation after its revival shall be as exclusively liable for all contracts, acts, matters and things made, done or performed in its name and on its behalf")
    "The charter was revived, and the act was done in the company's name and for it."
    (fun r => r.revived = true ∧ r.forCompany = true) (fun r => r.forCompany = false) (fun _ h h' => by simp [h'.2] at h),
  -- A guarantee or a wrong of one's own is a matter of contract and tort law, outside this chapter: left open.
  .confirmed "312e.no-own-ground" (dgcl "312" "(e)" "as if its certificate of incorporation had at all times remained in full force and effect")
    "Nothing else makes the person liable, such as a guarantee." (·.ownLiability.map (!·))
]

/-! ## §§325, 327: who may sue whom -/

/-- §325: a creditor of the company sues an officer, director or stockholder for its debt, on the ground of a liability set by this
chapter. A personal guarantee, fraud and piercing the corporate veil are outside. -/
structure PersonalDebtSuit where
  /-- Some provision of this chapter makes this person liable for the debt. -/
  liableUnderChapter : Option Bool
  judgmentAgainstCompany : Bool
  /-- Collecting on that judgment was tried and failed. -/
  collectionFailed : Bool
  /-- The complaint says what the company owes, and why this person should pay it. Null if it is not written yet. -/
  complaintStatesBoth : Option Bool
deriving DecidableEq, Repr

def personalDebtSuitRules : List (Rule PersonalDebtSuit) := [
  .attested "325a.ground" (dgcl "325" "(a)" "shall be liable by the provisions of this chapter to pay the debts of the corporation")
    "The law itself makes this person answer for the company's debt." (·.liableUnderChapter),
  .dec "325b.company-first" (dgcl "325" "(b)" "until judgment be obtained therefor against the corporation and execution thereon returned unsatisfied")
    "The creditor first won against the company, and could not collect."
    (fun s => s.judgmentAgainstCompany = true ∧ s.collectionFailed = true),
  -- A complaint can be amended, so a gap in it does not end the claim. The same for §327.
  .confirmed "325a.complaint" (dgcl "325" "(a)"
      "the complaint shall state the claim against the corporation, and the ground on which the plaintiff expects to charge the defendants personally")
    "The complaint states the claim against the company and why this person should pay." (·.complaintStatesBoth)
]

/-- §326: an officer, director or stockholder who paid a debt of the company wants the money back. -/
structure DebtReimbursement where
  /-- An officer, director or stockholder paid. -/
  insiderPaid : Bool
  /-- This chapter made the person liable for that debt. Paying out of kindness, or under a guarantee, is something else. -/
  liableUnderChapter : Option Bool
  /-- The money is asked from the company, not from its stockholders. A director who paid for an unlawful dividend or buyback may turn to
  stockholders who knew: see `director-subrogation`. -/
  fromCompany : Bool
deriving DecidableEq, Repr

def debtReimbursementRules : List (Rule DebtReimbursement) := [
  -- For anybody else, and for a debt that this chapter did not put on the person, §326 gives nothing. Other law, such as a contract, may.
  .split "326.paid" (dgcl "326" "" "When any officer, director or stockholder shall pay any debt of a corporation")
    "An officer, director or stockholder paid the debt." (·.insiderPaid = true),
  .confirmed "326.liable" (dgcl "326" "" "for which such person is made liable by the provisions of this chapter")
    "This law made that person liable for the debt." (·.liableUnderChapter),
  .dec "326.company-only" (dgcl "326" "" "only the property of the corporation shall be liable to be taken, and not the property of any stockholder")
    "The money comes from the company's property, not from a stockholder." (·.fromCompany = true)
]

/-- What became of the plaintiff's shares after the suit began. -/
inductive HoldingSinceSuit where
  | stillHolds
  | sold
  /-- A merger turned them into cash or other shares. `onlyToEndTheSuit`: the merger was a fraud whose one aim was to end this suit.
  `mereReorganization`: the plaintiff's relative ownership is the same after it. -/
  | takenInMerger (onlyToEndTheSuit mereReorganization : Option Bool)
deriving DecidableEq, Repr

/-- §327: a stockholder sues in the name of the company. After a merger for stock, a holder of the buyer who makes the buyer sue through its new
subsidiary brings another kind of suit, with other conditions (*Lambrecht v. O'Neal*, Del. 2010): not for this check. -/
structure DerivativePlaintiff where
  /-- The plaintiff holds stock on the day of the suit. -/
  stillHolder : Option Bool := none
  /-- Before the suit begins, `stillHolds`. This condition comes from court rulings, not from §327. -/
  since : Option HoldingSinceSuit := none
  boughtOn : Day
  wrongOn : Day
  /-- The shares passed to the plaintiff by law, as in an inheritance, from someone who held them then. -/
  byOperationOfLaw : Bool
  /-- The complaint itself says so: that the plaintiff held stock at the time of the wrong, or got it by law from somebody who did. -/
  complaintSaysSo : Option Bool := none
  /-- The plaintiff first asked the board to sue and the board wrongly refused, or the complaint gives facts that show why asking would
  be futile. This condition comes from court rulings too. -/
  boardAskedOrFutile : Option Bool := none
deriving DecidableEq, Repr

def derivativePlaintiffRules : List (Rule DerivativePlaintiff) := [
  .attested "327.holder-now" (dgcl "327" "" "In any derivative suit instituted by a stockholder of a corporation")
    "The person who sues is a stockholder on the day of the suit." (·.stillHolder),
  -- On the same day it depends on the hour.
  .split "327.owner-then" (dgcl "327" "" "the plaintiff was a stockholder of the corporation at the time of the transaction of which such stockholder complains")
    "The stockholder already held shares when the wrong happened, or inherited them from someone who did."
    (fun p => p.boughtOn < p.wrongOn ∨ p.byOperationOfLaw = true)
    (fun p => p.wrongOn < p.boughtOn ∧ p.byOperationOfLaw = false)
    (fun _ ⟨h1, h2⟩ h => by
      rcases h with h | h
      · simp only [Day.lt_def] at *; omega
      · simp [h2] at h),
  .confirmed "327.averred" (dgcl "327" "" "it shall be averred in the complaint that the plaintiff was a stockholder of the corporation at the time of the transaction")
    "The complaint says that the plaintiff held stock then, or got it by law from somebody who did." (·.complaintSaysSo)
]

/-! ## §§328, 329: old debts, and flaws in how the company was set up -/

/-- Does a company still owe its old debts after it sold its assets, changed its charter or its capital, or took part in a merger? The same answer holds for what
a stockholder, director or officer owes, such as the unpaid price of shares. If the debtor
itself disappeared in a merger, see `claim-after-merger`. -/
structure DebtsAfterChange where
  /-- This creditor agreed to let the company go, for example in favour of the buyer. -/
  creditorAgreed : Option Bool
deriving DecidableEq, Repr

def debtsAfterChangeRules : List (Rule DebtsAfterChange) := [
  -- What a creditor gives up by agreement is contract law, outside this chapter: left open.
  .split "328.not-lessened" (dgcl "328" "" "shall not in any way be lessened or impaired by the sale of its assets")
    "The creditor did not agree to a release. A contract between the company and the buyer changes nothing for the creditor."
    (·.creditorAgreed = some false)
]

inductive OrganizationSuit where
  /-- A claim for money or something else, by or against the company. -/
  | claim
  /-- A case that asks whether the company lawfully exists or has a power (§329(b)). -/
  | aboutExistence
deriving DecidableEq, Repr

/-- Can the company, or somebody it sues, defend with "this company was never set up properly"? -/
structure OrganizationDefense where
  suit : OrganizationSuit
  /-- A certificate of incorporation was filed. -/
  certificateFiled : Option Bool
deriving DecidableEq, Repr

def organizationDefenseRules : List (Rule OrganizationDefense) := [
  .split "329a.no-defense" (dgcl "329" "(a)"
      "No corporation of this State and no person sued by any such corporation shall be permitted to assert the want of legal organization as a defense to any claim")
    "Flaws in how the company was set up are no defense to a claim. Only a case about its very existence can look at them."
    (fun _ => False) (fun o => o.suit = .claim ∧ o.certificateFiled = some true) (fun _ _ h => h)
]

/-! ## §§124, 211(c), 312(e), 330, 383(b): a contract or act despite a defect -/

inductive WhoObjects where
  /-- The company itself, the other side, or anybody not listed below. -/
  | companyOrOtherSide
  /-- A stockholder who sues the company to stop the act (§124(1)). -/
  | stockholderToStopIt
  /-- The Attorney General (§124(3)). -/
  | attorneyGeneral
deriving DecidableEq, Repr

inductive Defect where
  /-- The charter or the law did not give the company this power. -/
  | noPower (who : WhoObjects)
  /-- The annual meeting was not held, or too few directors were elected: this never undoes an act (§211(c)). -/
  | noAnnualMeeting
  /-- A company of another state did business in Delaware without registering: its contracts still stand (§383(b)). -/
  | notRegisteredHere
  /-- The charter was void when the act was done, for unpaid tax for example. `revived`: it has been revived since. `withinCharter`: the
  act was one that the charter allowed. -/
  | charterWasVoid (revived : Bool) (withinCharter : Option Bool)
  /-- The company calls the interest on its own note, bond or similar debt too high: it may not (§330). -/
  | highInterest
deriving DecidableEq, Repr

/-- Does a contract or act of the company stand in spite of this one defect? Any other defect needs its own look. -/
structure ActDespiteDefect where
  defect : Defect
deriving DecidableEq, Repr

namespace ActDespiteDefect
def PowerOk (a : ActDespiteDefect) : Prop := match a.defect with | .noPower w => w = .companyOrOtherSide | _ => True
def RevivedOk (a : ActDespiteDefect) : Prop := match a.defect with | .charterWasVoid r w => r = true ∧ w = some true | _ => True
instance (a : ActDespiteDefect) : Decidable a.PowerOk := by unfold PowerOk; split <;> infer_instance
instance (a : ActDespiteDefect) : Decidable a.RevivedOk := by unfold RevivedOk; split <;> infer_instance
end ActDespiteDefect

/-- None of these defects ever gives a "no": the statute saves the act, or leaves the matter to a court. -/
def actDespiteDefectRules : List (Rule ActDespiteDefect) := [
  .split "124.no-power" (dgcl "124" ""
      "No act of a corporation and no conveyance or transfer of real or personal property to or by a corporation shall be invalid by reason of the fact that the corporation was without capacity or power to do such act")
    "A lack of power does not undo an act. Only a stockholder or the Attorney General can ask a court to stop it."
    (·.PowerOk),
  .split "312e.validated" (dgcl "312" "(e)"
      "Such revival shall validate all contracts, acts, matters and things made, done and performed within the scope of its certificate of incorporation by the corporation")
    "If the charter was void, it has been revived, and the act is one that it allowed." (·.RevivedOk)
]

/-- A contract goes beyond the powers of the company, and the company has not carried it out yet. May a court cancel it for that reason? -/
structure ContractCancellation where
  who : WhoObjects
  /-- Everybody who signed the contract is a party to the lawsuit. -/
  allPartiesInCase : Option Bool
  /-- The court finds it fair to cancel the contract. -/
  fair : Option Bool
deriving DecidableEq, Repr

def contractCancellationRules : List (Rule ContractCancellation) := [
  -- The Attorney General can have unauthorized business stopped (§124(3)). What becomes of a contract then is not said.
  .split "124.stockholder-suit" (dgcl "124" "(1)" "In a proceeding by a stockholder against the corporation to enjoin the doing of any act or acts")
    "A stockholder sues the company to stop the contract. Neither the company nor the other side can use the missing power against it."
    (·.who = .stockholderToStopIt) (·.who = .companyOrOtherSide) (fun _ h h' => by simp [h] at h'),
  (Rule.attested "124.all-parties" (dgcl "124" "(1)" "the court may, if all of the parties to the contract are parties to the proceeding")
    "Everybody who signed the contract is a party to the case." (·.allPartiesInCase)).when (·.who = .stockholderToStopIt),
  (Rule.attested "124.fair" (dgcl "124" "(1)" "if it deems the same to be equitable, set aside and enjoin the performance of such contract")
    "The court finds it fair to cancel the contract." (·.fair)).when (·.who = .stockholderToStopIt)
]

inductive BeyondPowersClaimant where
  /-- The company itself, or its receiver, trustee or other legal representative. -/
  | company
  /-- Stockholders who sue for the company, not for themselves. -/
  | stockholdersForCompany
  /-- Anybody who claims for himself or herself. -/
  | forThemselves
deriving DecidableEq, Repr

/-- Somebody at the company did something that was beyond its powers, and it lost money. Is there a claim against that person for the loss under
§124(2)? A clause in the charter may still protect the person from damages: see `exculpation-defense`. -/
structure BeyondPowersClaim where
  claimant : BeyondPowersClaimant
  /-- The person is or was a director or officer. -/
  directorOrOfficer : Bool
  /-- The act was beyond the powers of the company, and this person did it. -/
  unauthorized : Option Bool
  /-- The company lost money because of it. -/
  loss : Option Bool
deriving DecidableEq, Repr

def beyondPowersClaimRules : List (Rule BeyondPowersClaim) := [
  .dec "124.for-the-company" (dgcl "124" "(2)"
      "In a proceeding by the corporation, whether acting directly or through a receiver, trustee or other legal representative, or through stockholders in a representative suit")
    "The claim is made by the company, or for it." (·.claimant ≠ .forThemselves),
  .dec "124.officer" (dgcl "124" "(2)" "against an incumbent or former officer or director of the corporation")
    "The claim is against a director or officer, in office or not." (·.directorOrOfficer = true),
  .attested "124.unauthorized" (dgcl "124" "(2)" "due to such incumbent or former officer’s or director’s unauthorized act")
    "This person did something that was beyond the company's powers." (·.unauthorized),
  .attested "124.loss" (dgcl "124" "(2)" "for loss or damage")
    "The company lost money because of it." (·.loss)
]

/-! ## §§341-355: close corporations -/

/-- What the charter of a close corporation says. -/
structure CloseCharter where
  /-- The heading gives the name and says that it is a close corporation. -/
  headingSaysClose : Bool
  /-- The most holders of record that the charter allows. Joint holders count as one (§342(c)). -/
  maxHolders : Option Nat
  sharesCertificated : Bool
  /-- All issued stock is under a transfer restriction of a kind that §202 permits. -/
  transfersRestricted : Bool
  barsPublicOffering : Bool
deriving DecidableEq, Repr

def closeCharterRules : List (Rule CloseCharter) := [
  .dec "343.heading" (dgcl "343" "(1)" "Its certificate of incorporation shall contain a heading stating the name of the corporation and that it is a close corporation")
    "The heading of the charter says that this is a close corporation." (·.headingSaysClose = true),
  .dec "342a1.thirty" (dgcl "342" "(a)(1)" "shall be held of record by not more than a specified number of persons, not exceeding 30")
    "The charter sets a highest number of stockholders, and it is 30 or fewer." (fun c => ∃ n ∈ c.maxHolders, n ≤ 30),
  .dec "342a1.certificates" (dgcl "342" "(a)(1)"
      "All of the corporation’s issued stock of all classes, exclusive of treasury shares, shall be represented by certificates")
    "The charter says that all shares have certificates." (·.sharesCertificated = true),
  .dec "342a2.transfers" (dgcl "342" "(a)(2)" "All of the issued stock of all classes shall be subject to 1 or more of the restrictions on transfer permitted by § 202 of this title")
    "The charter restricts the transfer of all shares." (·.transfersRestricted = true),
  .dec "342a3.no-offering" (dgcl "342" "(a)(3)"
      "The corporation shall make no offering of any of its stock of any class which would constitute a “public offering”")
    "The charter rules out a public offering." (·.barsPublicOffering = true)
]

/-- At least `t` of the shares of every class, voting or not. A class with nothing outstanding is skipped. -/
def EveryClassReaches (t : Threshold .outstanding) (classes : List Poll) : Prop :=
  ∀ p ∈ classes, p.outstanding = 0 ∨ (p.WF ∧ t.Met p.yes p.out)
deriving Decidable

/-- §344: an existing company with stock outstanding becomes a close corporation. If nobody has paid for stock yet, see `early-close-election`. -/
structure CloseElection where
  amendment : Amendment
  charter : CloseCharter
  /-- Every class of stock, voting or not, counted in shares and not in votes. -/
  classShares : List Poll
  /-- Someone confirmed that `classShares` has every class with shares outstanding, nonvoting classes too. -/
  everyClassListed : Option Bool
  /-- The amendment says in words that the company elects to become a close corporation. The heading alone is not enough. -/
  electsInWords : Option Bool
deriving DecidableEq, Repr

def closeElectionCore : List (Rule CloseElection) := [
  .attested "344.statement" (dgcl "344" "" "a certificate of amendment of its certificate of incorporation which shall contain a statement that it elects to become a close corporation")
    "The amendment says that the company elects to become a close corporation." (·.electsInWords),
  .dec "344.two-thirds" (dgcl "344" "" "it must be approved by a vote of the holders of record of at least 2/3 of the shares of each class of stock of the corporation which are outstanding")
    "Two thirds of the shares of every class approved, nonvoting classes included." (fun e => EveryClassReaches (.atLeast 2 3) e.classShares),
  .confirmed "344.classes" (dgcl "344" "" "the shares of each class of stock of the corporation which are outstanding")
    "Someone confirmed that every class with shares outstanding is listed." (·.everyClassListed)
]
def closeElectionRules : List (Rule CloseElection) :=
  amendmentRules.map (·.on CloseElection.amendment) ++ closeCharterRules.map (·.on CloseElection.charter) ++ closeElectionCore

/-- §346: a close corporation becomes an ordinary one. -/
structure CloseExit where
  amendment : Amendment
  /-- Every class of stock, voting or not, counted in shares and not in votes. -/
  classShares : List Poll
  /-- Someone confirmed that `classShares` has every class with shares outstanding, nonvoting classes too. -/
  everyClassListed : Option Bool
  /-- A vote above two thirds that the charter requires of every class for this. A vote that it requires of one class only goes in
  `amendment.charterClassVotes`, counted as the charter says: a nonvoting class in shares, never as zero votes. -/
  charterVote : Option (Threshold .outstanding)
deriving DecidableEq, Repr

def closeExitCore : List (Rule CloseExit) := [
  .dec "346a.two-thirds" (dgcl "346" "(a)" "it must be approved by a vote of the holders of record of at least 2/3 of the shares of each class of stock of the corporation which are outstanding")
    "Two thirds of the shares of every class approved, nonvoting classes included." (fun e => EveryClassReaches (.atLeast 2 3) e.classShares),
  .confirmed "346a.classes" (dgcl "346" "(a)" "the shares of each class of stock of the corporation which are outstanding")
    "Someone confirmed that every class with shares outstanding is listed." (·.everyClassListed),
  .dec "346b.charter-vote" (dgcl "346" "(b)" "a vote greater than 2/3 or a vote of all shares of any class shall be required")
    "Any greater vote that the charter requires of every class for this was reached."
    (fun e => ∀ t ∈ e.charterVote, EveryClassReaches t e.classShares)
]
def closeExitRules : List (Rule CloseExit) := amendmentRules.map (·.on CloseExit.amendment) ++ closeExitCore

/-- §348: a condition was broken, such as a 31st stockholder. The status survives if the company reacts in time. -/
structure CloseBreach where
  happened : Day
  discovered : Day
  /-- The day the company filed a certificate saying which condition no longer holds. -/
  certificateFiled : Event
  /-- Every stockholder was sent a copy of the certificate within the same 30 days. -/
  copyToEachStockholder : Bool
  /-- At the same time the company took the steps needed to put things right, such as refusing the transfer or going to court. Null if only a stockholder did:
  §345(2) counts such steps, §348(a)(2) does not name them. -/
  repaired : Option Bool
  today : Day
deriving DecidableEq, Repr

def CloseBreach.last (b : CloseBreach) : Day := ⟨max b.happened.n b.discovered.n + 30⟩

def closeBreachRules : List (Rule CloseBreach) := [
  .split "348a1.thirty-days" (dgcl "348" "(a)(1)"
      "Within 30 days after the occurrence of the event, or within 30 days after the event has been discovered, whichever is later")
    "The company filed a certificate about it within 30 days of finding out."
    (fun b => InTime b.certificateFiled b.last) (fun b => Missed b.certificateFiled b.last b.today) (fun _ h => h.1),
  .split "348a1.copies" (dgcl "348" "(a)(1)" "and furnishes a copy of such certificate to each stockholder")
    "Every stockholder received a copy within the same 30 days."
    (·.copyToEachStockholder = true) (fun b => b.copyToEachStockholder = false ∧ b.last < b.today)
    (fun _ h h' => by simp [h.1] at h'),
  -- The steps go with the certificate: before it is filed, they are not late. While the 30 days run, the company may still file again.
  .split "348a2.repair" (dgcl "348" "(a)(2)"
      "concurrently with the filing of such certificate takes such steps as are necessary to correct the situation which threatens its status as a close corporation")
    "The company put things right at the same time."
    (·.repaired = some true) (fun b => b.repaired = some false ∧ b.certificateFiled.day?.isSome ∧ b.last < b.today) (fun _ h h' => by simp [h.1] at h')
]

inductive RefusalGround where
  /-- The charter does not let this person hold stock. -/
  | notEligible
  /-- There would be this many holders, and the charter allows that many. Joint holders count as one (§342(c)). -/
  | tooMany (after allowed : Nat)
  /-- The transfer, by sale, gift or otherwise, breaks a restriction on transfers of the stock. -/
  | breaksRestriction
  | none
deriving DecidableEq, Repr

/-- §347: a close corporation refuses to register a new holder. -/
structure CloseTransferRefusal where
  ground : RefusalGround
  /-- If the transfer breaks a restriction: §202 permits a restriction of that kind (see `transfer-restriction`). -/
  restrictionPermitted : Option Bool := none
  /-- The stock certificate shows the limit conspicuously. The buyer then counts as warned. -/
  shownOnCertificate : Bool
  buyerKnew : Option Bool
  allStockholdersAgreed : Bool
  /-- The company gave up its close status by amendment (§346). Subsection (d) then no longer applies, but a restriction that §202 permits may still
  hold: open. -/
  noLongerClose : Bool
deriving DecidableEq, Repr

def CloseTransferRefusal.HasGround (r : CloseTransferRefusal) : Prop :=
  match r.ground with
  | .notEligible | .breaksRestriction => True
  | .tooMany after allowed => allowed < after
  | .none => False
instance (r : CloseTransferRefusal) : Decidable r.HasGround := by
  unfold CloseTransferRefusal.HasGround; split <;> infer_instance

def closeTransferRefusalRules : List (Rule CloseTransferRefusal) := [
  .dec "347d.ground" (dgcl "347" "(d)" "the corporation may, at its option, refuse to register transfer of the stock into the name of the transferee")
    "The buyer may not hold the stock, there would be too many holders, or the transfer breaks a restriction." (·.HasGround),
  -- For a buyer who really knew of the restriction, the limit comes from §202 itself.
  (Rule.attested "347c.permitted" (dgcl "347" "(c)" "the restriction is one which is permitted by § 202 of this title")
    "A restriction that the transfer breaks is of a kind that the law permits." (·.restrictionPermitted)).when
    (·.ground = .breaksRestriction),
  .split "347d.warned" (dgcl "347" "(d)" "has, or is conclusively presumed under this section to have, notice")
    "The buyer knew, or the limit is shown conspicuously on the stock certificate."
    (fun r => r.shownOnCertificate = true ∨ r.buyerKnew = some true)
    (fun r => r.shownOnCertificate = false ∧ r.buyerKnew = some false) (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h),
  .split "347e.not-waived" (dgcl "347" "(e)" "has been consented to by all the stockholders of the close corporation")
    "Not all stockholders agreed to the transfer, and the company is still a close corporation."
    (fun r => r.allStockholdersAgreed = false ∧ r.noLongerClose = false)
    (fun r => r.allStockholdersAgreed = true ∨ (r.noLongerClose = true ∧ r.ground ≠ .breaksRestriction)) (by rintro r h ⟨h1, h2⟩; simp_all)
]

/-- §350: stockholders of a close corporation agree among themselves how the board must act. -/
structure CloseAgreement where
  closeCorporation : Bool
  written : Bool
  votes : Nat
  held : Nat
  /-- The dispute is between people who signed the agreement: the one who attacks it, and the one who relies on it. -/
  betweenSigners : Option Bool
deriving DecidableEq, Repr

def closeAgreementRules : List (Rule CloseAgreement) := [
  -- §350 is a safe harbor. Outside it other law decides (for ordinary corporations see §§122(18), 141(a)), so there is no breach.
  .split "350.safe-harbor" (dgcl "350" ""
      "A written agreement among the stockholders of a close corporation holding a majority of the outstanding stock entitled to vote")
    "At a close corporation, a written agreement of holders of more than half of the votes may tie the hands of the board."
    (fun a => a.closeCorporation = true ∧ a.written = true ∧ (Threshold.majority : Threshold .outstanding).Met a.held ⟨a.votes⟩),
  .confirmed "350.between-parties" (dgcl "350" ""
      "is not invalid, as between the parties to the agreement, on the ground that it so relates to the conduct of the business and affairs of the corporation")
    "The dispute is between people who signed the agreement. For anybody else the law gives no answer." (·.betweenSigners)
]

/-- §351: the stockholders of a close corporation run it themselves, without a board. -/
structure StockholderManagement where
  /-- True to put the clause into the charter by amendment, false to take it out. -/
  adopting : Bool
  /-- All outstanding stock, voting or not, counted in shares and not in votes. Before any is issued: all incorporators and
  subscribers, one each. -/
  shares : Poll
  /-- The clause is shown conspicuously on every stock certificate. -/
  shownOnCertificates : Bool
  /-- For the duty to show it: the charter has the clause now, from the start or by an amendment that was adopted. -/
  clauseInCharter : Option Bool := none
deriving DecidableEq, Repr

def stockholderManagementRules : List (Rule StockholderManagement) := [
  (Rule.dec "351.adopt" (dgcl "351" ""
      "all holders of record of all of the outstanding stock, whether or not having voting power, authorize such a provision")
    "Every holder of every share, voting or not, agreed to run the company without a board."
    (fun m => m.shares.WF ∧ 0 < m.shares.outstanding ∧ m.shares.yes = m.shares.outstanding)).when (·.adopting = true),
  (Rule.dec "351.drop" (dgcl "351" ""
      "shall be adopted by a vote of the holders of a majority of all outstanding stock of the corporation, whether or not otherwise entitled to vote")
    "Holders of more than half of all shares, voting or not, agreed to go back to a board."
    (fun m => m.shares.WF ∧ (Threshold.majority : Threshold .outstanding).Met m.shares.yes m.shares.out)).when (·.adopting = false)
]

/-- A duty: the statute does not say that the clause fails without it (compare §355(c)). -/
def stockholderManagementDuties : List (Rule StockholderManagement) := [
  (Rule.dec "351.shown" (dgcl "351" "" "the existence of such provision shall be noted conspicuously on the face or back of every stock certificate")
    "Every stock certificate shows that the stockholders run the company." (·.shownOnCertificates = true)).whenKnown
    (·.clauseInCharter)
]

/-- §353: the board of a close corporation is stuck, and somebody asks the Court of Chancery for one more director. Without
such a deadlock a stockholder may still have another way, see `director-not-custodian`. For the end of the office and the pay see `provisional-director-removal` and
`provisional-director-pay`. -/
structure ProvisionalDirectorPetition where
  /-- The directors are so divided that the board cannot act, and the business suffers. -/
  deadlocked : Option Bool
  directorsInOffice : Nat
  directorsAsking : Nat
  /-- Any of those asking owns stock, voting or not; so yes whenever `sharesAsking` is above zero. The court may then name a director
  in place of a custodian, even if too few ask (§§352(b), 353(d)). -/
  stockholderAsks : Option Bool := none
  /-- All shares entitled to elect directors. -/
  shares : Nat
  /-- Shares entitled to elect directors that the people asking hold. -/
  sharesAsking : Nat
  /-- If more than one class elects directors: all shares of each, and those of the petitioners. -/
  classes : List (Nat × Nat) := []
  /-- The charter lets a smaller group ask. -/
  charterAsksLess : Option Bool := none
  /-- If somebody is proposed: this person is impartial, and is neither a stockholder nor a creditor of the company or of any
  subsidiary or affiliate. Leave it empty only if nobody is proposed. -/
  candidateIndependent : Option Bool := none
deriving DecidableEq, Repr

def ProvisionalDirectorPetition.Enough (p : ProvisionalDirectorPetition) : Prop :=
  (0 < p.directorsAsking ∧ p.directorsInOffice ≤ 2 * p.directorsAsking) ∨
  (0 < p.sharesAsking ∧ (Threshold.atLeast 1 3 : Threshold .outstanding).Met p.sharesAsking ⟨p.shares⟩) ∨
  (2 ≤ p.classes.length ∧ ∃ c ∈ p.classes, 0 < c.2 ∧ (Threshold.atLeast 2 3 : Threshold .outstanding).Met c.2 ⟨c.1⟩)
instance (p : ProvisionalDirectorPetition) : Decidable p.Enough := by
  unfold ProvisionalDirectorPetition.Enough; infer_instance

def provisionalDirectorRules : List (Rule ProvisionalDirectorPetition) := [
  -- A stockholder may also get a provisional director where the court could name a custodian (§352(b)), and that needs no such deadlock.
  .split "353a.deadlock" (dgcl "353" "(a)"
      "that the votes required for action by the board of directors cannot be obtained with the consequence that the business and affairs of the corporation can no longer be conducted to the advantage of the stockholders generally")
    "The board is so divided that it cannot act, and the business suffers."
    (·.deadlocked = some true) (fun p => p.deadlocked = some false ∧ p.stockholderAsks = some false) (fun _ h h' => by simp [h.1] at h'),
  .split "353b.enough" (dgcl "353" "(b)" "by the holders of at least one third of all stock then entitled to elect directors")
    "Half of the directors ask, or holders of a third of the voting stock, or of two thirds of a class where several classes elect directors."
    (·.Enough)
    (fun p => ¬ p.Enough ∧ p.charterAsksLess = some false ∧
      p.stockholderAsks = some false ∧ p.sharesAsking = 0 ∧ ∀ c ∈ p.classes, c.2 = 0) (fun _ h => h.1),
  -- The court chooses: an unsuitable proposal does not end the petition.
  .split "353c.independent" (dgcl "353" "(c)"
      "shall be an impartial person who is neither a stockholder nor a creditor of the corporation or of any subsidiary or affiliate of the corporation")
    "The person proposed, if any, is impartial, owns no stock of the company or an affiliate, and is owed no money by them."
    (·.candidateIndependent ≠ some false)
]

/-- §355: a clause in the charter of a close corporation lets one stockholder, or some, have the company dissolved. -/
structure DissolutionOption where
  /-- The clause was in the first charter. -/
  inFirstCharter : Bool
  /-- If it came later: all outstanding stock, voting or not, counted in shares and not in votes. -/
  adoption : Poll
  /-- A vote below unanimity that the charter allowed for adding the clause. It may not go below two thirds. -/
  charterAdoptionVote : Option (Threshold .outstanding)
  /-- The clause is shown conspicuously on the face of the stock certificate. -/
  shownOnFace : Bool
  /-- Shares that the clause asks for, and shares of those using it. -/
  sharesNeeded : Nat
  sharesUsing : Nat
  /-- The event named in the clause happened, or the clause names none. -/
  eventHappened : Option Bool
  /-- Those using the clause told all other stockholders in writing. -/
  everyoneNotified : Bool
  noticeSent : Day
  /-- The day the dissolution goes ahead. -/
  proceeds : Day
deriving DecidableEq, Repr

def DissolutionOption.Adopted (o : DissolutionOption) : Prop :=
  o.inFirstCharter = true ∨ (0 < o.adoption.outstanding ∧ o.adoption.yes = o.adoption.outstanding) ∨
    o.adoption.WF ∧ ∃ t ∈ o.charterAdoptionVote, 2 * t.den ≤ 3 * t.num ∧ t.Met o.adoption.yes o.adoption.out
deriving Decidable

def dissolutionOptionRules : List (Rule DissolutionOption) := [
  .dec "355b.adopted" (dgcl "355" "(b)"
      "may be amended to include such provision if adopted by the affirmative vote of the holders of all the outstanding stock, whether or not entitled to vote")
    "The clause was in the first charter, or every share approved it, or two thirds and more if the charter allowed that."
    (·.Adopted),
  .dec "355c.shown" (dgcl "355" "(c)" "Unless noted conspicuously on the face of the stock certificate, the provision is ineffective.")
    "The clause is shown on the front of the stock certificate. Without that it has no effect." (·.shownOnFace = true),
  .dec "355a.enough" (dgcl "355" "(a)"
      "granting to any stockholder, or to the holders of any specified number or percentage of shares of any class of stock, an option to have the corporation dissolved")
    "Those using the clause hold the shares it asks for." (fun o => o.sharesNeeded ≤ o.sharesUsing ∧ 0 < o.sharesUsing),
  .attested "355a.event" (dgcl "355" "(a)" "at will or upon the occurrence of any specified event or contingency")
    "The event named in the clause happened, if it names one." (·.eventHappened),
  .dec "355a.notice" (dgcl "355" "(a)" "the stockholders exercising such option shall give written notice thereof to all other stockholders")
    "All the other stockholders were told in writing." (·.everyoneNotified = true),
  -- "After the expiration of 30 days" leaves the 30th day itself open.
  .split "355a.thirty-days" (dgcl "355" "(a)" "After the expiration of 30 days following the sending of such notice")
    "The dissolution waits until 30 days after the notice."
    (fun o => 30 < o.noticeSent.until o.proceeds) (fun o => o.noticeSent.until o.proceeds < 30) (fun _ h h' => by omega)
]

/-! ## §351(3): stockholders of a close corporation liable as directors -/

/-- Does a stockholder of a close corporation carry the liabilities of a director? For the directors themselves see `relieved-directors`. -/
structure HolderAsDirector where
  /-- The charter says that the stockholders run the company instead of a board, and that clause is in effect. -/
  noBoardClause : Bool
  /-- The person is a stockholder. How many shares, and whether they take part, makes no difference. -/
  stockholder : Bool
  /-- The person signed a written agreement of the stockholders that ties the hands of the board (§350). It can make its parties liable for
  what they decide. -/
  boardBoundByAgreement : Option Bool
deriving DecidableEq, Repr

def holderAsDirectorRules : List (Rule HolderAsDirector) := [
  .split "351.liable" (dgcl "351" "(3)" "The stockholders of the corporation shall be subject to all liabilities of directors")
    "The charter lets the stockholders run the company, and the person is one of them." (fun h => h.noBoardClause = true ∧ h.stockholder = true)
    (fun h => h.stockholder = false ∨ (h.noBoardClause = false ∧ h.boardBoundByAgreement = some false))
    (by rintro _ (h | ⟨h, _⟩) ⟨h1, h2⟩ <;> simp_all)
]

/-! ## §§361-367: public benefit corporations -/

/-- What the charter of a public benefit corporation says. -/
structure BenefitCharter where
  /-- How many specific public benefits the statement of purpose names. -/
  benefitsNamed : Nat
  /-- They are specific, and benefit people or interests other than stockholders as such. -/
  benefitsSpecific : Option Bool
  /-- The heading says that it is a public benefit corporation. -/
  headingSaysBenefit : Bool
deriving DecidableEq, Repr

def benefitCharterRules : List (Rule BenefitCharter) := [
  .dec "362a1.benefit" (dgcl "362" "(a)(1)"
      "Identify within its statement of business or purpose pursuant to § 102(a)(3) of this title one or more specific public benefits to be promoted by the corporation")
    "The statement of purpose names at least one public benefit." (fun c => 1 ≤ c.benefitsNamed),
  .attested "362a1.specific" (dgcl "362" "(a)(1)" "one or more specific public benefits to be promoted by the corporation")
    "The benefit is specific, and goes to others than the stockholders (§362(b))." (·.benefitsSpecific),
  .dec "362a2.heading" (dgcl "362" "(a)(2)" "State within its heading that it is a public benefit corporation.")
    "The heading of the charter says that this is a public benefit corporation." (·.headingSaysBenefit = true)
]

/-- An existing company becomes a public benefit corporation by an ordinary charter amendment. Subchapter XV, as archived, asks for no
greater vote and gives no appraisal right of its own. -/
structure BenefitConversion where
  amendment : Amendment
  charter : BenefitCharter
deriving DecidableEq, Repr

def benefitConversionRules : List (Rule BenefitConversion) :=
  amendmentRules.map (·.on BenefitConversion.amendment) ++ benefitCharterRules.map (·.on BenefitConversion.charter)

/-- What a public benefit corporation has to tell people. -/
structure BenefitDisclosure where
  /-- The name contains "public benefit corporation", "P.B.C." or "PBC". -/
  nameSaysIt : Bool
  /-- Those who acquire new or treasury shares were told beforehand. -/
  buyersTold : Bool
  /-- The offering is registered under the 1933 Act, or a class of securities is under the 1934 Act. -/
  federallyRegistered : Bool
  /-- Every stock certificate issued since the company became a public benefit corporation, or the notice that replaces it, says so
  conspicuously. -/
  certificatesSayIt : Bool
  /-- Every notice of a stockholder meeting says so. -/
  meetingNoticesSayIt : Bool
deriving DecidableEq, Repr

/-- Duties. The statute does not say that a breach undoes the issue of stock or the meeting. -/
def benefitDisclosureDuties : List (Rule BenefitDisclosure) := [
  .dec "362c.buyers" (dgcl "362" "(c)"
      "provide notice to any person to whom such stock is issued or who acquires such treasury shares that it is a public benefit corporation")
    "New stockholders were told that this is a public benefit corporation, unless its name says so or the securities are registered."
    (fun d => d.nameSaysIt = true ∨ d.federallyRegistered = true ∨ d.buyersTold = true),
  .dec "364.certificates" (dgcl "364" ""
      "Any stock certificate issued by a public benefit corporation shall note conspicuously that the corporation is a public benefit corporation")
    "Stock certificates issued by a public benefit corporation, or the notices that replace them, say so conspicuously."
    (·.certificatesSayIt = true),
  .dec "366a.meeting-notice" (dgcl "366" "(a)"
      "shall include in every notice of a meeting of stockholders a statement to the effect that it is a public benefit corporation formed pursuant to this subchapter")
    "Every notice of a stockholder meeting says so." (·.meetingNoticesSayIt = true)
]

inductive BenefitReportItem where
  | objectives
  | standards
  /-- Objective facts, measured by those standards. -/
  | facts
  | assessment
deriving DecidableEq, Repr

/-- §366(b): the statement to stockholders on the public benefit. -/
structure BenefitReport where
  /-- The day of the last statement or, before the first one, the day the company became a public benefit corporation. -/
  previous : Day
  provided : Event
  /-- An entry counts only if it covers both subjects: the public benefit that the charter names, and the best interests of the people whom the company's
  conduct materially affects, such as workers and neighbors. -/
  contains : List BenefitReportItem
  /-- Everything more that the charter or the bylaws ask for was done: a statement more often than every two years, open to the public, measured by the standard of a
  third party or certified by one (§366(c)). True if they ask for nothing more. -/
  ownTermsKept : Option Bool
  today : Day
deriving DecidableEq, Repr

def benefitReportDuties : List (Rule BenefitReport) := [
  -- "Biennially" may mean two years to the day or every second calendar year. After 3 years both are missed.
  .split "366b.two-years" (dgcl "366" "(b)" "shall no less than biennially provide its stockholders with a statement")
    "Stockholders receive a statement on the public benefit at least every 2 years."
    (fun r => InTime r.provided (r.previous.addYears 2))
    (fun r => ¬ InTime r.provided (r.previous.addYears 2) ∧ Missed r.provided (r.previous.addYears 3) r.today) (fun _ h => h.1),
  (Rule.dec "366b.contents" (dgcl "366" "(b)" "The statement shall include:")
    "The statement gives the objectives, the standards, the facts and an assessment."
    (fun r => StatesAll [.objectives, .standards, .facts, .assessment] r.contains)).when (·.provided.day?.isSome),
  .attested "366c.own-terms" (dgcl "366" "(c)" "The certificate of incorporation or bylaws of a public benefit corporation may require that the corporation:")
    "The company did all that its charter and bylaws ask for beyond the law." (·.ownTermsKept)
]

/-- §365(b): a decision of the board that weighs profit against the public benefit. -/
structure BenefitDecision where
  informed : Option Bool
  /-- No conflict of interest. Owning stock of the company is one only if it would be one at an ordinary corporation (§365(c)). -/
  disinterested : Option Bool
  /-- Some person of ordinary, sound judgment would approve it. -/
  defensible : Option Bool
  /-- For the duty to balance: the board weighed all three, that is the money of the stockholders, the best interests of the people whom the company's conduct
  materially affects, and the public benefit that the charter names. False if it left one out altogether. Null if only the weight of each is in dispute. -/
  weighedAllThree : Option Bool
deriving DecidableEq, Repr

def benefitDecisionRules : List (Rule BenefitDecision) := [
  -- A safe harbor. A director outside it is not thereby in breach.
  .split "365b.safe-harbor" (dgcl "365" "(b)"
      "will be deemed to satisfy such director’s fiduciary duties to stockholders and the corporation if such director’s decision is both informed and disinterested and not such that no person of ordinary, sound judgment would approve")
    "The directors were informed, had no conflict of interest, and took a decision that a sensible person could approve."
    (fun d => d.informed = some true ∧ d.disinterested = some true ∧ d.defensible = some true)
]

/-- A duty. Who may sue over it: see `benefit-suit`. -/
def benefitDecisionDuties : List (Rule BenefitDecision) := [
  .attested "365a.balanced" (dgcl "365" "(a)"
      "in a manner that balances the pecuniary interests of the stockholders, the best interests of those materially affected by the corporation’s conduct, and the specific public benefit or public benefits identified in its certificate of incorporation")
    "The board weighed the stockholders' money, the people affected, and the public benefit that the charter names." (·.weighedAllThree)
]

/-- §365(c): a director or an officer of a public benefit corporation did not balance the interests. Is that neither bad faith nor disloyalty? This matters for a clause
that protects from damages (`exculpation-defense`) and for legal costs (`indemnity`). -/
structure BenefitGoodFaith where
  /-- The claim is only that the interests were not balanced, and nothing else that would be disloyal or in bad faith. -/
  onlyBalancing : Option Bool
  /-- The person had a conflict of interest. Owning stock of the company is one only if it would be one at an ordinary corporation. -/
  conflict : Option Bool
  /-- The charter says that failing to balance does count as bad faith or as disloyal. -/
  charterSaysOtherwise : Option Bool
deriving DecidableEq, Repr

def benefitGoodFaithRules : List (Rule BenefitGoodFaith) := [
  .attested "365c.only-balancing" (dgcl "365" "(c)" "no failure to satisfy that balancing requirement shall, for the purposes of § 102(b)(7) or § 145 of this title, constitute an act or omission not in good faith, or a breach of the duty of loyalty")
    "The claim is only that the interests were not balanced." (·.onlyBalancing),
  .attested "365c.no-conflict" (dgcl "365" "(c)" "In the absence of a conflict of interest") "The person had no conflict of interest." (·.conflict.map (!·)),
  .attested "365c.charter" (dgcl "365" "(c)" "unless the certificate of incorporation so provides") "The charter does not say otherwise." (·.charterSaysOtherwise.map (!·))
]

/-- §367: stockholders sue because the board did not balance the interests. Not checked here: a derivative suit must also meet §327
(see `derivative-plaintiff`) and the rules of the court. -/
structure BenefitSuit where
  /-- Shares the plaintiffs own together on the day of the suit. -/
  owned : Nat
  outstanding : Nat
  /-- The shares are listed on a national securities exchange. -/
  listed : Bool
  /-- Market value of the plaintiffs' shares. -/
  marketValue : Nat
deriving DecidableEq, Repr

def benefitSuitRules : List (Rule BenefitSuit) := [
  .dec "367.two-percent" (dgcl "367" ""
      "at least 2% of the corporation’s outstanding shares or, in the case of a corporation with shares listed on a national securities exchange, the lesser of such percentage or shares of the corporation with a market value of at least $2,000,000")
    "The plaintiffs own at least 2% of the shares, or at a listed company shares worth $2 million if that is less."
    (fun s => 0 < s.owned ∧ ((Threshold.atLeast 2 100 : Threshold .outstanding).Met s.owned ⟨s.outstanding⟩ ∨
      (s.listed = true ∧ 2000000 ≤ s.marketValue)))
]

/-- §363: a merger that involves a nonprofit corporation without stock. -/
structure BenefitMerger where
  nonprofitNonstockParty : Bool
  /-- Another party is a public benefit corporation, or the survivor's charter is amended to name a public benefit. -/
  involvesBenefitCorporation : Bool
deriving DecidableEq, Repr

def benefitMergerRules : List (Rule BenefitMerger) := [
  .dec "363.nonprofit" (dgcl "363" ""
      "A nonprofit nonstock corporation may not be a constituent corporation to any merger or consolidation with a public benefit corporation")
    "A nonprofit corporation without stock is no party to a merger with a public benefit corporation, or to one that turns the survivor into one."
    (fun m => ¬ (m.nonprofitNonstockParty = true ∧ m.involvesBenefitCorporation = true))
]

/-! ## §365(b): outsiders of a benefit corporation -/

/-- Do the directors of a public benefit corporation owe a duty to someone who gains from the benefit, or is affected by what the company
does? The law denies one; it never grants one, so there is no "yes" here. -/
structure BenefitOutsider where
  /-- That person has some other ground that binds the directors themselves. None of these is one: the benefit named in the charter, being
  affected by what the company does, a contract with the company. -/
  otherGround : Option Bool
deriving DecidableEq, Repr

def benefitOutsiderRules : List (Rule BenefitOutsider) := [
  .split "365b.no-duty" (dgcl "365" "(b)" "have any duty to any person on account of any interest of such person in the public benefit or public benefits identified in the certificate of incorporation or on account of any interest materially affected by the corporation’s conduct")
    "The duty comes from something other than the public benefit or the effects of the company's conduct. What that is, counsel must judge."
    (fun _ => False) (·.otherGround = some false) (fun _ _ h => h)
]

/-! ## §§371-383: a company of another state or country doing business in Delaware -/

/-- What a company does in Delaware. All but `other` may be exempt under §373(a). -/
inductive ForeignActivity where
  /-- Mail, online or similar orders, accepted elsewhere and filled with goods shipped in (§373(a)(1)). -/
  | shippedOrders
  /-- Salespeople who take orders, all approved and shipped from elsewhere. Samples are for display only, and nothing is sold,
  repaired or replaced from stock in Delaware (§373(a)(2)). -/
  | ordersApprovedElsewhere
  /-- Skilled staff who install machinery, plants or equipment. The sale was made outside Delaware, its contract promises this
  service and no other, and the skill is not generally available (§373(a)(3)). -/
  | installingEquipment
  /-- The company is an insurance company, whatever else it does (§373(a)(5)). -/
  | insurance
  /-- Lending, borrowing, mortgages, collecting debts (§373(a)(6) and (7)). -/
  | lendingOrCollecting
  /-- Said to be wholly interstate for another reason (§373(a)(4)): a judgment. -/
  | saidToBeInterstate
  /-- Anything under no exemption. -/
  | other
deriving DecidableEq, Repr

structure ForeignQualification where
  /-- Everything the company does in Delaware. It is exempt if each entry is. Add `other` if any part is under no exemption. -/
  activities : List ForeignActivity
  /-- It has an office there, or somebody located there acts for it: an employee, an agent, a representative. §371(b) speaks only of business done through
  them. -/
  locatedThere : Option Bool
  /-- The day it began the business in Delaware that is under no exemption. Earlier exempt business does not count. -/
  businessBegan : Day
  /-- The day the papers were filed and the fee paid. -/
  filed : Event
  /-- The date of the certificate of existence from the home state or country. -/
  certificateDated : Day
  /-- The date of the statement of assets and liabilities. -/
  balanceDated : Day
  /-- The name differs from every registered or reserved name on the Delaware records, or its owner consented in a filed writing. -/
  nameFree : Bool
  /-- The company uses another name in Delaware, and that name is itself free. -/
  assumedName : Bool
deriving DecidableEq, Repr

namespace ForeignQualification
/-- The same day `k` months earlier, or the last day of that month if it is shorter. Counting forward (`monthsAfter`) gives another
answer at the end of a month: six months before August 31 is February 28, but six months after February 28 is August 28. -/
def monthsBefore (x : Day) (k : Nat) : Day :=
  let (y, m, d) := x.toYMD
  let i := y.toNat * 12 + (m.toNat - 1) - k
  let first := Day.ymd (i / 12) (i % 12 + 1) 1
  let next := Day.ymd ((i + 1) / 12) ((i + 1) % 12 + 1) 1
  ⟨min (next.n - 1) (first.n + d - 1)⟩

/-- Does §371 apply? An open question if nobody acts for the company in Delaware, if an entry needs a judgment, if nothing is entered, and if insurance or lending comes with other
business: by their words §373(a)(5), (6) and (7) exempt such a company whatever else it does. Paragraphs (1) to (4) do not: they
describe the whole business ("merely", "all orders", "such services only", "wholly"). -/
def MustQualify (f : ForeignQualification) : Option Bool :=
  if .other ∈ f.activities ∧ .insurance ∉ f.activities ∧ .lendingOrCollecting ∉ f.activities then (if f.locatedThere = some true then some true else none)
  else if f.activities ≠ [] ∧ .other ∉ f.activities ∧ .saidToBeInterstate ∉ f.activities then some false
  else none

def FiledFirst (f : ForeignQualification) : Prop := ∃ d ∈ f.filed.day?, d < f.businessBegan
deriving Decidable
end ForeignQualification

open ForeignQualification (monthsBefore) in
def foreignQualificationRules : List (Rule ForeignQualification) := [
  -- On the same day it depends on the hour.
  ((Rule.split "371b.before-business" (dgcl "371" "(b)"
      "No foreign corporation shall do any business in this State, through or by branch offices, agents or representatives located in this State, until")
    "The company filed its papers before doing business in Delaware, or does only what is exempt, such as shipping orders in."
    (·.FiledFirst) (fun f => ∀ d ∈ f.filed.day?, f.businessBegan < d)
    (fun _ h ⟨d, hd, h'⟩ => by have := h d hd; simp only [Day.lt_def] at *; omega)).dated (·.filed)).whenKnown (·.MustQualify),
  (Rule.dec "371b1.certificate-age" (dgcl "371" "(b)(1)" "A certificate, as of a date not earlier than 6 months prior to the filing date")
    "The home state's certificate of existence was at most 6 months old."
    (fun f => ∀ d ∈ f.filed.day?, monthsBefore d 6 ≤ f.certificateDated ∧ f.certificateDated ≤ d)).whenKnown (·.MustQualify),
  (Rule.dec "371b2.balance-age" (dgcl "371" "(b)(2)"
      "a statement, as of a date not earlier than 6 months prior to the filing date, of the assets and liabilities of the corporation")
    "The statement of assets and liabilities was at most 6 months old."
    (fun f => ∀ d ∈ f.filed.day?, monthsBefore d 6 ≤ f.balanceDated ∧ f.balanceDated ≤ d)).whenKnown (·.MustQualify),
  (Rule.dec "371c.name" (dgcl "371" "(c)"
      "the foreign corporation may qualify to do business if it adopts an assumed name which shall be used when doing business in this State")
    "The name is free in Delaware, or the company uses another one there."
    (fun f => f.filed.day?.isSome → f.nameFree = true ∨ f.assumedName = true)).whenKnown (·.MustQualify)
]

inductive ForeignEvent where
  /-- A new name, or a change in the business it does in Delaware. -/
  | nameOrBusinessChanged
  /-- A merger that it survived. What has to be filed is a certificate of its home state or country about the merger. If the merger also changed the name or
  the business, check that as `nameOrBusinessChanged` too. -/
  | survivedMerger
  /-- It ended in a merger or consolidation. What has to be filed is the withdrawal of §381. -/
  | disappearedInMerger
  /-- The registered agent died, moved away or resigned. -/
  | agentGone
  /-- The annual report for a year. As `happened`, give any day of that year. -/
  | yearBegan
deriving DecidableEq, Repr

/-- A foreign company already admitted to Delaware has to file something. -/
structure ForeignUpkeep where
  event : ForeignEvent
  happened : Day
  /-- The day of the filing that this event calls for. For the annual report: the report for that year, not an earlier one. -/
  filed : Event
  /-- For the annual report: the day the company began to do business in Delaware, admitted or not. -/
  doingBusinessSince : Option Day := none
  /-- For the annual report: it still did business in Delaware on June 30 of that year. -/
  stillOnJune30 : Option Bool := none
  /-- For everything but the annual report: all that the company does in Delaware is exempt under §373(a) (see
  `foreign-qualification`). -/
  exempt : Option Bool := none
  today : Day
deriving DecidableEq, Repr

/-- The day by which the report for the year is due. -/
def ForeignUpkeep.june30 (u : ForeignUpkeep) : Day := .ymd u.happened.toYMD.1.toNat 6 30

/-- A filing within `days` of the event. -/
def foreignDeadline (id : String) (cite : Cite) (summary : String) (last : Day → Day) : Rule ForeignUpkeep :=
  .split id cite summary (fun u => InTime u.filed (last u.happened)) (fun u => Missed u.filed (last u.happened) u.today) (fun _ h => h.1)

def foreignUpkeepRules : List (Rule ForeignUpkeep) := [
  (foreignDeadline "372a.thirty-days" (dgcl "372" "(a)" "within 30 days after the time said change becomes effective")
    "A new name, or a change of business in Delaware, was reported within 30 days." (fun d => ⟨d.n + 30⟩)).when
    (·.event = .nameOrBusinessChanged) |>.whenKnown (·.exempt.map (!·)),
  (foreignDeadline "372b.merger" (dgcl "372" "(b)" "within 30 days after the merger becomes effective")
    "A merger that the company survived was reported within 30 days." (fun d => ⟨d.n + 30⟩)).when
    (·.event = .survivedMerger) |>.whenKnown (·.exempt.map (!·)),
  -- §377(c) speaks of an agent "as required by § 371". Whether it binds a company that §373(a) exempts from §371 is open.
  (foreignDeadline "377c.new-agent" (dgcl "377" "(c)" "within 10 days after the death, removal or resignation of its agent")
    "A new registered agent was named within 10 days." (fun d => ⟨d.n + 10⟩)).when (·.event = .agentGone)
    |>.whenKnown (fun u => if u.exempt = some false then some true else none),
  -- No day is set, so a withdrawal that is not filed yet is open.
  (Rule.split "372c.ceased" (dgcl "372" "(c)"
      "Whenever a foreign corporation authorized to transact business in this State ceases to exist because of a statutory merger or consolidation, it shall comply with § 381 of this title.")
    "If the company ended in a merger, its withdrawal from Delaware was filed." (·.filed.day?.isSome)).when (·.event = .disappearedInMerger) |>.whenKnown
    (·.exempt.map (!·)),
  -- A company that came to Delaware after June 30 owes no report for that year. Left open: one that left before June 30, and a
  -- filing from an earlier year.
  (Rule.split "374.june-30" (dgcl "374" ""
      "Annually on or before June 30, a foreign corporation doing business in this State shall file a report")
    "The annual report was filed by June 30, if the company did business in Delaware then."
    (fun u => ∃ d ∈ u.filed.day?, d.toYMD.1 = u.happened.toYMD.1 ∧ d ≤ u.june30)
    (fun u => Missed u.filed u.june30 u.today ∧ u.stillOnJune30 = some true ∧ ∃ s ∈ u.doingBusinessSince, s ≤ u.june30)
    (fun _ ⟨h, _⟩ ⟨d, hd, _, hl⟩ => h.1 ⟨d, hd, hl⟩)).when
    (fun u => u.event = .yearBegan ∧ ¬ ∃ s ∈ u.doingBusinessSince, u.june30 < s)
]

/-- A foreign company lost its admission to Delaware for want of a registered agent (§§132(f)(4), 136(b)). Is it admitted again? -/
structure ForeignReinstatement where
  /-- The certificate of reinstatement is filed, with all that §377(d) asks for (see `state-paper`). -/
  certificateFiled : Bool
  /-- Every annual report for the time without admission is filed. -/
  reportsFiled : Bool
  feesPaid : Bool
deriving DecidableEq, Repr

def foreignReinstatementRules : List (Rule ForeignReinstatement) := [
  .dec "377d.certificate" (dgcl "377" "(d)" "may be reinstated by filing a certificate of reinstatement with the Secretary of State")
    "The certificate of reinstatement is filed." (·.certificateFiled = true),
  .dec "377e.arrears" (dgcl "377" "(e)" "the filing of all annual reports and the payment of all required fees that would have been required to be filed and paid")
    "All annual reports and fees for the time in between are filed and paid." (fun r => r.reportsFiled = true ∧ r.feesPaid = true)
]

/-! ## §389: a foreign entity moves to Delaware in an emergency -/

/-- An entity from outside the United States moves its home to Delaware for as long as an emergency lasts, on papers sent in before. For a
permanent move see `foreign-arrival`, for the way back `emergency-return`. -/
structure EmergencyMove where
  /-- War, revolution, occupation, long unrest, seizure of its property or another emergency of §389(a)(1), or an immediate threat of one, in the
  country whose law governs the entity. -/
  emergency : Option Bool
  /-- That country's law expressly forbids the move. -/
  forbiddenAtHome : Option Bool
  /-- Day all the papers of §389(c) were with the state: charter and bylaws, proof of existence, the list of officers and directors with their
  agreements, the certificate, and the fee. -/
  papersSent : Day
  /-- The state gave up the 30 days. -/
  thirtyDaysWaived : Bool := false
  accepted : Bool
  /-- For every year since, the certificate that the papers still hold was filed by March 1. True if no March 1 has passed. -/
  confirmedEachYear : Bool
  /-- Day of the letter to the state, signed by somebody on the list, that the entity moves now. -/
  moved : Day
  /-- If the emergency forced it to go by telegram, fax or the like, true only if a signed duplicate also reached the state within 30 days. -/
  signedByListed : Bool
  /-- The letter confirms that the statements filed before are still true and correct. -/
  confirmsStatements : Bool
deriving DecidableEq, Repr

def emergencyMoveRules : List (Rule EmergencyMove) := [
  .attested "389c.emergency" (dgcl "389" "(c)(4)f" "any transfer of domicile into this State will take place only in the event of an emergency condition")
    "There is an emergency in the home country." (·.emergency),
  .attested "389b.not-forbidden" (dgcl "389" "(b)" "so long as the law by which the internal affairs of such entity are governed does not expressly prohibit such transfer")
    "The law of the home country does not expressly forbid the move." (·.forbiddenAtHome.map (!·)),
  .dec "389c.thirty-days" (dgcl "389" "(c)" "at least 30 days prior to the proposed transfer of domicile")
    "The papers were with the state 30 days before the move, or the state gave up that time."
    (fun m => m.papersSent ≤ m.moved ∧ (m.thirtyDaysWaived = true ∨ 30 ≤ m.papersSent.until m.moved)),
  .dec "389e.accepted" (dgcl "389" "(e)" "If the Secretary of State accepts the documents submitted pursuant to subsection (c) of this section for filing")
    "The state accepted the papers." (·.accepted = true),
  .dec "389d.yearly" (dgcl "389" "(d)" "all certificates and filings made pursuant to this section shall become null and void on March 2 in such year")
    "Each year by March 1 the entity confirmed that the papers still hold." (·.confirmedEachYear = true),
  .dec "389e.signed" (dgcl "389" "(e)" "signed by 1 of the persons named on the list filed pursuant to paragraph (c)(4)d. of this section")
    "Somebody on the list signed the letter to the state." (·.signedByListed = true),
  .dec "389e.confirmed" (dgcl "389" "(e)" "confirming that the statements made pursuant to paragraph (c)(4) of this section remain true and correct")
    "The letter confirms that the earlier statements are still true." (·.confirmsStatements = true)
]

/-- §389(i): after such a move, the directors hold back a dividend or another payment to an owner, for example because it would be seized at home. -/
structure EmergencyDividendHold where
  /-- The entity moved to Delaware under §389, see `emergency-move`, and has not gone back. -/
  movedHere : Option Bool
  /-- The directors determined that this owner will not have the full benefit of the payment. -/
  foundNoBenefit : Option Bool
  /-- They saw to it that the money is kept for the owner, in escrow (with a third party) or in a similar way. -/
  keptForOwner : Option Bool
deriving DecidableEq, Repr

def emergencyDividendHoldRules : List (Rule EmergencyDividendHold) := [
  .attested "389i.moved" (dgcl "389" "(i)" "The directors of any non-United States entity which has transferred its domicile into this State may withhold")
    "The entity moved to Delaware because of an emergency, under §389." (·.movedHere),
  .attested "389i.finding" (dgcl "389" "(i)" "if the directors shall determine that such holder will not have the full benefit of such payment")
    "The directors determined that the owner will not have the full benefit of the payment." (·.foundNoBenefit),
  .attested "389i.kept" (dgcl "389" "(i)" "so long as the directors shall make provision for the retention of such withheld payment in escrow or under some similar arrangement for the benefit of such holder")
    "The money is kept for the owner, in escrow or in a similar way." (·.keptForOwner)
]

/-- §389(k): the entity goes back home. -/
structure EmergencyReturn where
  /-- An application to withdraw from Delaware was filed with the Secretary of State. -/
  applicationFiled : Bool
  /-- With a resolution of the directors that allows the return. -/
  directorsResolved : Bool
  /-- With a certificate of the home country's highest diplomat or consul in the United States: that country agrees to the return. -/
  homeAgrees : Option Bool
  /-- The entity agrees that it can still be sued in Delaware over what it owes from before, names the Secretary of State to receive the papers, and gives an
  address to send them to. -/
  agreesToBeSued : Bool
  /-- All fees and taxes owed to Delaware are paid. -/
  feesPaid : Option Bool
deriving DecidableEq, Repr

def emergencyReturnRules : List (Rule EmergencyReturn) := [
  .dec "389k.application" (dgcl "389" "(k)" "by filing with the Secretary of State an application to withdraw from this State")
    "An application to withdraw was filed." (·.applicationFiled = true),
  .dec "389k.resolution" (dgcl "389" "(k)" "accompanied by a resolution of the directors of the non-United States entity authorizing such withdrawal")
    "The directors decided on the return." (·.directorsResolved = true),
  .attested "389k.home-consent" (dgcl "389" "(k)"
      "by a certificate of the highest diplomatic or consular official of such jurisdiction accredited to the United States indicating the consent of such jurisdiction to such withdrawal")
    "The home country certified that it agrees." (·.homeAgrees),
  .dec "389k.service" (dgcl "389" "(k)"
      "it may be served with process in this State in any proceeding for enforcement of any obligation of the non-United States entity arising prior to its withdrawal from this State")
    "The entity agreed that it can still be sued in Delaware over old obligations." (·.agreesToBeSued = true),
  .attested "389k.fees" (dgcl "389" "(k)" "Upon the payment of any fees and taxes owed to this State") "All fees and taxes owed to Delaware are paid." (·.feesPaid)
]

/-- §383: a foreign company sues in Delaware. Its contracts are valid in any case, and it may always defend itself. -/
structure ForeignSuit where
  /-- The company does not sue but defends itself. It may always do that (§383(b)). -/
  defending : Bool := false
  /-- It did business in Delaware that calls for admission. `none`: nobody has looked at §373. -/
  neededAdmission : Option Bool
  /-- The plaintiff is not that company but took over the claim from it (successor in interest). The other entries still describe
  that company. Left out, the answer assumes that the plaintiff is that company itself. -/
  successor : Option Bool := none
  /-- For a successor: it did business in Delaware itself, without an admission that it needed, and has not put that right. -/
  successorInDefault : Option Bool := none
  admittedNow : Bool
  /-- Fees, penalties and franchise tax for the time without admission that are still owed. 0 if the company defends itself: it then makes
  no difference. -/
  owed : Nat
deriving DecidableEq, Repr

def foreignSuitRules : List (Rule ForeignSuit) := [
  (Rule.dec "383a.admitted" (dgcl "383" "(a)"
      "shall not maintain any action or special proceeding in this State unless and until such corporation has been authorized to do business in this State")
    "A foreign company that needed admission was admitted, and paid what it owed, before going on with its lawsuit."
    (fun s => s.admittedNow = true ∧ s.owed = 0)).whenKnown (·.neededAdmission)
    |>.whenKnown (·.successor.map (!·)) |>.when (·.defending = false),
  -- The exception is about the predecessor's failure. Whether the bar reaches a successor known to be in default itself is left open.
  (Rule.split "383a.successor" (dgcl "383" "(a)" "This prohibition shall not apply to any successor in interest of such foreign corporation.")
    "A plaintiff who took over the claim did not itself do business in Delaware without an admission that it needed."
    (·.successorInDefault ≠ some true)).when (fun s => s.defending = false ∧ s.successor = some true)
]

/-! ## §§381(c), 382: suing a company that is not registered -/

/-- Can a corporation from another state be served through Delaware's Secretary of State? For what the plaintiff hands in see `service-papers-duties`. Not for an LLC or a partnership. For one that is
registered in Delaware, §376(b) can allow it if its agent and officers cannot be reached: left open. -/
structure ServiceOnState where
  /-- It carries on business in Delaware, if only by taking orders there. The exemptions of §373 do not count here. -/
  doesBusiness : Option Bool
  registered : Bool
  /-- The lawsuit comes out of that business. -/
  fromThatBusiness : Option Bool
  /-- It is an insurance company. The rule leaves out one that does business in Delaware: left open. -/
  insurer : Bool := false
  /-- It agreed in writing to be sued in Delaware over this, and the text does not say how papers are served. -/
  agreedToCourt : Bool := false
  /-- It was registered, has officially withdrawn, and the claim arose in Delaware while it was registered (§381(c)). Enter `registered`
  false. -/
  withdrewSince : Bool := false
  /-- It took over a Delaware corporation in a merger, or was one before it converted or moved. It then had to appoint the Secretary of State
  for old obligations: left open here, see `service-on-successor` (§390 for a move abroad). -/
  tookOverDelawareCompany : Bool := false
deriving DecidableEq, Repr

namespace ServiceOnState
def ByBusiness (s : ServiceOnState) : Prop :=
  s.doesBusiness = some true ∧ s.registered = false ∧ s.fromThatBusiness = some true ∧ s.insurer = false
deriving Decidable
def ByConsent (s : ServiceOnState) : Prop := s.agreedToCourt = true ∧ (s.insurer = false ∨ s.doesBusiness = some false)
deriving Decidable
def Never (s : ServiceOnState) : Prop :=
  s.registered = false ∧ s.withdrewSince = false ∧ s.tookOverDelawareCompany = false ∧ s.agreedToCourt = false ∧
    (s.doesBusiness = some false ∨ (s.insurer = false ∧ s.fromThatBusiness = some false))
deriving Decidable
end ServiceOnState

def serviceOnStateRules : List (Rule ServiceOnState) := [
  .split "382a.service" (dgcl "382" "(a)"
      "shall be deemed to have thereby appointed and constituted the Secretary of State of this State its agent for the acceptance of legal process")
    "It does business in Delaware without registering, and the lawsuit comes out of that business; or it agreed to be sued there; or it withdrew."
    (fun s => s.withdrewSince = true ∨ s.ByBusiness ∨ s.ByConsent) (·.Never)
    (by rintro s ⟨_, _, _, _, h⟩ (h1 | ⟨h1, _, h3, _⟩ | ⟨h1, _⟩) <;> simp_all),
  (Rule.split "381c.withdrawn" (dgcl "381" "(c)"
      "based upon any cause of action arising in this State, during the time the corporation was authorized to transact business in this State, may thereafter be made by service upon the Secretary of State")
    "One that withdrew from Delaware can still be served there over claims from the time when it was registered. If it registered again, ask counsel."
    (·.registered = false)).when
    (·.withdrewSince = true)
]

/-! ## §395: "trust" in the name -/

/-- May a corporation have this name? For what it may do see `trust-business`, for its reports `trust-reports-duties`. -/
structure TrustName where
  nameHasTrust : Bool
  /-- Supervised by the State Bank Commissioner, or regulated under the federal acts on bank and savings and loan holding companies. -/
  supervised : Bool
  /-- All three hold (§395(d)): the word clearly does not refer to a trust business; it is not likely to mislead the public; and the
  Director of the Division of Corporations and the State Bank Commissioner see no risk of abuse. -/
  clearlyNotTrustBusiness : Option Bool
deriving DecidableEq, Repr

def trustNameRules : List (Rule TrustName) := [
  .split "395b.trust" (dgcl "395" "(b)" "no corporation of this State shall use the word “trust” as part of its name")
    "The name does not contain the word \"trust\", unless a bank regulator supervises the company or the word clearly means something else."
    (fun t => t.nameHasTrust = false ∨ t.supervised = true ∨ t.clearlyNotTrustBusiness = some true)
    (fun t => t.nameHasTrust = true ∧ t.supervised = false ∧ t.clearlyNotTrustBusiness = some false)
    (fun _ ⟨h1, h2, h3⟩ h => by simp [h1, h2, h3] at h)
]

/-- May a corporation do this kind of business? A name that is allowed under §395(d) does not help here. -/
structure TrustBusiness where
  /-- It advertises as a trust company, takes or seeks deposits as one, or does business as one. -/
  actsAsTrustCompany : Option Bool
  /-- It reports to and is supervised by the State Bank Commissioner, or is regulated under the federal acts on bank and savings and loan holding companies. -/
  supervised : Option Bool
deriving DecidableEq, Repr

def trustBusinessRules : List (Rule TrustBusiness) := [
  .split "395c.business" (dgcl "395" "(c)" "shall advertise or put forth any sign as a trust company, or in any way solicit or receive deposits or transact business as a trust company")
    "Only a company that a bank regulator supervises acts as a trust company, or advertises as one."
    (fun t => t.actsAsTrustCompany = some false ∨ t.supervised = some true) (fun t => t.actsAsTrustCompany = some true ∧ t.supervised = some false)
    (fun _ ⟨h1, h2⟩ h => by simp [h1, h2] at h)
]

/-- §395(a): a corporation with "trust" in its name, supervised by the State Bank Commissioner, reports to this office every year. Not for one that is regulated under the federal
acts, or whose name clearly refers to something else (§395(d)). -/
structure TrustReports where
  /-- Reports sent for one calendar year. -/
  sent : Nat
  /-- That year is over. -/
  yearOver : Bool
  /-- The president or a vice-president, and the treasurer or the secretary, swore to each report. -/
  sworn : Option Bool
  /-- How many directors signed each report. If the numbers differ, the lowest. -/
  directorsSigned : Nat
deriving DecidableEq, Repr

def trustReportsDuties : List (Rule TrustReports) := [
  .split "395a.two-reports" (dgcl "395" "(a)" "shall make not less than 2 reports during each year to the Commissioner")
    "The company sent at least 2 reports in the year." (2 ≤ ·.sent) (fun r => r.sent < 2 ∧ r.yearOver = true) (fun _ h h' => by omega),
  (Rule.attested "395a.sworn" (dgcl "395" "(a)" "verified by the oaths or affirmations of the president or vice-president, and the treasurer or secretary of the corporation")
    "The president or a vice-president, and the treasurer or the secretary, swore to the reports." (·.sworn)).when (0 < ·.sent),
  (Rule.dec "395a.directors" (dgcl "395" "(a)" "attested by the signatures of at least 3 directors")
    "At least 3 directors signed each report." (3 ≤ ·.directorsSigned)).when (0 < ·.sent)
]

/-! ## Consequences, whatever the numbers -/

/-- **Two holders with half each cannot vote to dissolve** unless both want to. -/
theorem half_never_dissolves {d : Dissolution} (h : 2 * d.electorate.yes ≤ d.electorate.outstanding) :
    ∃ b, check dissolutionRules d = .defective b ∧ "275b.majority" ∈ b := by
  refine check_broken (r := dissolutionCore[5]) (by simp [dissolutionRules, dissolutionCore]) ?_
  simp [dissolutionCore, Rule.dec, Threshold.majority_met, Poll.out]; omega

/-- **The petition for deadlocked halves needs exactly two holders**: any third stockholder rules it out. -/
theorem third_holder_ends_the_petition {p : JointVenturePetition} (h : 3 ≤ p.holdings.length) :
    ∃ b, check jointVenturePetitionRules p = .defective b ∧ "273a.two-halves" ∈ b := by
  refine check_broken (r := jointVenturePetitionRules[0]) (by simp [jointVenturePetitionRules]) ?_
  have : ¬ p.TwoEqualHolders := by unfold JointVenturePetition.TwoEqualHolders; split <;> simp_all
  simp [jointVenturePetitionRules, Rule.dec, this]

/-- **No stockholder ever pays back more than they received** in a dissolution. -/
theorem clawback_never_exceeds_received {c : StockholderClawback} (h : Lawful stockholderClawbackRules c) :
    c.repaid + c.asked ≤ c.received :=
  h stockholderClawbackRules[2] (by simp [stockholderClawbackRules])

/-- **It is never too late to revive a charter**: of the rules that hold on the day the charter was lost, only the price can
fail on a later day. -/
theorem revival_has_no_deadline {r : CharterRevival} (later : Day) (h : Lawful charterRevivalRules r) (hlost : r.lostOn ≤ later)
    (hp : ({ r with filed := later } : CharterRevival).price ≤ r.paid) :
    Lawful charterRevivalRules { r with filed := later } := by
  simp only [Lawful, charterRevivalRules, Rule.dec, List.forall_mem_cons] at h ⊢
  exact ⟨h.1, hlost, h.2.2.1, h.2.2.2.1, hp, by simp⟩

/-! ## §§295, 296: claims against an insolvent company -/

/-- A creditor wants a share of what a receiver or trustee pays out. A last day that falls on a weekend or a holiday is not looked at. -/
structure InsolvencyClaim where
  underOath : Bool
  /-- Day the proof of the claim was filed with the Register in Chancery. -/
  filed : Event
  /-- The last day that the court's rules or its order allow. -/
  deadline : Day
  /-- Day the creditor received the notice that the receiver or trustee rejected the claim, all or part. -/
  rejected : Event := .never
  /-- If there is no such notice: the receiver or trustee has allowed the whole claim. -/
  allowed : Option Bool := none
  /-- If the claim is disputed: the creditor answered the questions of the receiver or trustee, and brought the books and papers asked for. True if nothing was asked. -/
  answeredQuestions : Option Bool := none
  /-- If part of the claim was allowed: only the rest is lost without an appeal. -/
  partAllowed : Option Bool := none
  /-- Day of the appeal to the Court of Chancery. -/
  appealed : Event := .never
  today : Day
deriving DecidableEq, Repr

namespace InsolvencyClaim
def ProvenInTime (c : InsolvencyClaim) : Prop := c.underOath = true ∧ InTime c.filed c.deadline
deriving Decidable
def AppealLost (c : InsolvencyClaim) : Prop := ∃ r ∈ c.rejected.day?, Missed c.appealed ⟨r.n + 30⟩ c.today
deriving Decidable
end InsolvencyClaim

def insolvencyClaimRules : List (Rule InsolvencyClaim) := [
  -- "May, by direction of the Court, be barred": a late creditor is not surely out.
  .split "295.proof" (dgcl "295" "" "All creditors shall make proof under oath of their respective claims against the corporation")
    "The creditor filed the claim under oath and in time. If not, the court may shut the creditor out." (·.ProvenInTime),
  -- What follows if the creditor does not is not said.
  (Rule.confirmed "296a.examined" (dgcl "296" "(a)" "the creditors shall produce such books and papers relating to their claims as shall be required")
    "A creditor whose claim is disputed answered the questions and brought the papers asked for." (·.answeredQuestions)).when (·.allowed ≠ some true),
  -- An appeal in time is not yet a won one.
  .split "296b.appeal" (dgcl "296" "(b)" "may appeal to the Court of Chancery within 30 days thereafter")
    "The receiver or trustee allowed the whole claim. If they rejected any of it, the creditor has 30 days to appeal."
    (fun c => c.rejected = .never ∧ c.allowed = some true) (fun c => c.AppealLost ∧ c.partAllowed = some false)
    (fun _ ⟨⟨_, hr, _⟩, _⟩ h => by simp [h.1, Event.day?] at hr)
]

/-! ## §§284, 322, 323: the state or a court acts against the company -/

inductive RevocationGround where
  | abuseOrMisuse
  /-- The company does not use its powers. -/
  | nonuse
  | another
deriving DecidableEq, Repr

/-- Can the Court of Chancery take away the charter for abuse? What amounts to abuse is for the court. For other ways to lose it see
`charter-revival` (unpaid taxes), `agent-resignation` and `agent-barred` (no registered agent) and `disobeyed-writ`. -/
structure CharterRevocation where
  byAttorneyGeneral : Bool
  ground : RevocationGround
  incorporated : Day
  /-- Day the proceeding began. -/
  started : Day
deriving DecidableEq, Repr

def charterRevocationRules : List (Rule CharterRevocation) := [
  .dec "284a.attorney-general" (dgcl "284" "(a)" "Upon motion by the Attorney General, the Court of Chancery shall have jurisdiction to revoke or forfeit the charter of any corporation")
    "The Attorney General asks." (·.byAttorneyGeneral = true),
  .dec "284a.ground" (dgcl "284" "(a)" "for abuse, misuse or nonuse of its corporate powers, privileges or franchises")
    "The reason is abuse, misuse or nonuse of the company's powers." (·.ground ≠ .another),
  -- Whether the anniversary itself is still "during the first 2 years" is left open.
  (Rule.split "284c.two-years" (dgcl "284" "(c)" "during the first 2 years after its incorporation")
    "For nonuse, the proceeding began more than 2 years after the incorporation."
    (fun r => r.incorporated.addYears 2 < r.started) (fun r => r.started < r.incorporated.addYears 2)
    (fun _ h h' => by simp only [Day.lt_def] at h h'; omega)).when (·.ground = .nonuse)
]

/-- A corporation did not obey a court. Is that a sufficient reason for the Court of Chancery to name a receiver? For a company from elsewhere, the
receiver gets only its assets in Delaware. -/
structure DisobeyedOrder where
  /-- The order came from a court of the State of Delaware. -/
  delawareCourt : Bool
  /-- The last day that the court gave. -/
  deadline : Day
  obeyed : Event
  today : Day
deriving DecidableEq, Repr

def disobeyedOrderRules : List (Rule DisobeyedOrder) := [
  .dec "322.court" (dgcl "322" "" "any order or decree of any court of this State") "The order came from a court of Delaware." (·.delawareCourt = true),
  .dec "322.disobeyed" (dgcl "322" "" "within the time fixed by the court for its observance, such refusal, failure or neglect shall be a sufficient ground for the appointment of a receiver")
    "The company did not obey within the time that the court gave." (fun o => Missed o.obeyed o.deadline o.today)
]

/-- A corporation did not obey a peremptory writ of mandamus, a final court order to do an official act. Must the Attorney General go to court to have its
charter forfeited? -/
structure DisobeyedWrit where
  /-- The writ came from a court of the State of Delaware. -/
  delawareCourt : Bool
  served : Day
  obeyed : Event
  /-- A party with an interest in the case filed a statement about it with the Attorney General. -/
  statementFiled : Bool
  today : Day
deriving DecidableEq, Repr

def disobeyedWritRules : List (Rule DisobeyedWrit) := [
  .dec "323.court" (dgcl "323" "" "any peremptory writ of mandamus issued by a court of competent jurisdiction of this State")
    "A Delaware court issued the writ." (·.delawareCourt = true),
  .dec "323.thirty-days" (dgcl "323" "" "for a period of 30 days after the serving of the writ upon the corporation")
    "The company has not obeyed for 30 days after the writ was served." (fun w => Missed w.obeyed ⟨w.served.n + 30⟩ w.today),
  .dec "323.statement" (dgcl "323" "" "any party in interest in the proceeding in which the writ of mandamus issued may file a statement of such fact")
    "A party with an interest in the case told the Attorney General in a statement." (·.statementFiled = true)
]

/-! ## §303: a company in federal bankruptcy -/

/-- May a company in bankruptcy take a corporate step, such as amending the charter or merging, without its board or its stockholders? -/
structure BankruptcyStep where
  /-- An order for relief under the federal Bankruptcy Code was entered. -/
  orderForRelief : Bool
  /-- A decree or order of the bankruptcy court provides for this step or directs it. -/
  courtDirectsIt : Option Bool
  /-- The trustee takes it or, if there is none, the officers or the representative whom the court named. -/
  rightPerson : Option Bool
  /-- A final decree closed the case before this step. -/
  caseClosed : Bool
deriving DecidableEq, Repr

def bankruptcyStepRules : List (Rule BankruptcyStep) := [
  .dec "303a.case" (dgcl "303" "(a)" "an order for relief with respect to which has been entered pursuant to the Federal Bankruptcy Code")
    "The company is in a bankruptcy case with an order for relief." (·.orderForRelief = true),
  .attested "303a.directed" (dgcl "303" "(a)" "may take any corporate action provided or directed by such decrees and orders, without further action by its directors or stockholders")
    "The bankruptcy court's order provides for this step." (·.courtDirectsIt),
  .attested "303a.person" (dgcl "303" "(a)" "by the trustee or trustees of such corporation appointed or elected in the bankruptcy proceeding")
    "The trustee takes the step or, without a trustee, the persons whom the court named." (·.rightPerson),
  .dec "303d.open" (dgcl "303" "(d)" "This section shall cease to apply to such corporation upon the entry of a final decree in the bankruptcy proceeding closing the case")
    "The case was still open." (·.caseClosed = false)
]

/-! ## §313: a charity or another exempt company gets its charter back -/

/-- Revival without paying the taxes. For all other companies see `charter-revival`. -/
structure ExemptRevival where
  lost : HowCharterWasLost
  /-- The Secretary of State received satisfactory proof that the company is exempt under §501(b) of Title 8, and was already when the unpaid
  taxes arose. -/
  exemptionProven : Option Bool
  /-- A certificate of revival, as §312 asks, was filed, and the filing fees were paid (§313(b)). -/
  certificateFiled : Bool
deriving DecidableEq, Repr

def exemptRevivalRules : List (Rule ExemptRevival) := [
  -- The section names §136(b) and §510, and not §132(f)(4): left open.
  .split "313a.not-by-court" (dgcl "313" "(a)" "or inoperative and void, by operation of § 510 of this title")
    "The charter was lost because the agent resigned, or over taxes and reports. It was not revoked by a court."
    (fun e => e.lost = .unpaidTax ∨ e.lost = .noRegisteredAgent) (·.lost = .revokedByCourt) (by rintro e h (h' | h') <;> simp [h] at h'),
  .attested "313a.exempt" (dgcl "313" "(a)" "upon satisfactory proof submitted to the Secretary of State of its right to be classified as an exempt corporation")
    "The company proved that it is exempt." (·.exemptionProven),
  .dec "313a.certificate" (dgcl "313" "(a)" "upon filing with the Secretary of State a certificate of revival in manner and form as required by § 312 of this title")
    "A certificate of revival was filed." (·.certificateFiled = true)
]

/-! ## §324: a creditor seizes shares -/

/-- Can a creditor have the shares of a debtor sold by a court? For the notice to the debtor and the sale itself see `seized-shares-sale`. -/
structure ShareSeizure where
  /-- The books of the company show the debtor as the holder of the shares, or of a right to them. -/
  onTheBooks : Option Bool
  finalJudgment : Bool
  certificated : Bool
  /-- For shares with a certificate: §8-112 of the commercial code is satisfied, usually because an officer seized the certificate. -/
  certificateSeized : Option Bool := none
deriving DecidableEq, Repr

def shareSeizureRules : List (Rule ShareSeizure) := [
  .attested "324a.on-books" (dgcl "324" "(a)" "if such person appears on the books of the corporation to hold or own such shares, option, right or interest")
    "The books of the company show the debtor as the holder." (·.onTheBooks),
  .dec "324a.judgment" (dgcl "324" "(a)" "No order of sale shall be issued until after final judgment shall have been rendered in any case.")
    "The creditor has a final judgment." (·.finalJudgment = true),
  (Rule.attested "324a.certificate" (dgcl "324" "(a)" "the attachment is not laid and no order of sale shall issue unless § 8-112 of Title 6 has been satisfied")
    "The certificate was seized, as the commercial code asks." (·.certificateSeized)).when (·.certificated = true)
]

/-- §324(b): a court seizes shares for a debt, and the company has to tell the creditor what the debtor holds. -/
structure SeizureReply where
  /-- A certified copy of the court's papers was left in Delaware with an officer, a director or the registered agent. -/
  servedOnCompany : Bool
  served : Day
  /-- Day the company served its certificate on the creditor. -/
  replied : Event
  /-- It gives the number of shares and what identifies them. For an option or another right, it repeats the words in the books. -/
  repliedInFull : Option Bool := none
  today : Day
deriving DecidableEq, Repr

def seizureReplyDuties : List (Rule SeizureReply) := [
  (Rule.split "324b.twenty-days" (dgcl "324" "(b)" "Within 20 days after service of the process, the corporation shall serve upon the plaintiff a certificate")
    "The company answered within 20 days."
    (fun r => InTime r.replied ⟨r.served.n + 20⟩) (fun r => Missed r.replied ⟨r.served.n + 20⟩ r.today) (fun _ h => h.1)).when (·.servedOnCompany = true),
  (Rule.attested "324b.content" (dgcl "324" "(b)" "a certificate of the number of shares held or owned by the debtor in the corporation, with the number or other marks distinguishing the same")
    "The answer says what the debtor holds." (·.repliedInFull)).when (fun r => r.servedOnCompany = true ∧ r.replied.day?.isSome = true)
]

/-- Where the debtor lives decides how the debtor and the public are told about the sale. -/
inductive DebtorHome where
  /-- In the county of the court that issued the seizure. This section then asks for no notice of its own. -/
  | sameCounty
  /-- In another county of Delaware. `mailed`: a copy of the order went by registered or certified mail to the last known address. `published`: day it appeared in a
  newspaper of the county where the debtor last lived. Null if that county has none: the answer is then open. -/
  | otherCounty (mailed : Option Bool) (published : Event)
  /-- Outside Delaware. `weeksInARow`: weeks in a row with a publication in a newspaper of the county where the seizure was issued. `lastPublished`: day of the last one.
  "At least twice for 2 successive weeks" is read here as once a week, two weeks in a row. -/
  | outsideDelaware (mailed : Option Bool) (weeksInARow : Nat) (lastPublished : Event)
deriving DecidableEq, Repr

/-- §324(a): a court sells seized shares. The notice that the law asks for before every sale of seized goods is not looked at. -/
structure SeizedSharesSale where
  /-- The sale was open to the public, and the highest bidder got the shares. -/
  publicToHighestBidder : Option Bool
  /-- More shares were sold than it takes to pay the debt, the interest and the costs. -/
  soldMoreThanNeeded : Option Bool
  debtor : DebtorHome
  /-- Day of the sale. -/
  sold : Day
deriving DecidableEq, Repr

namespace SeizedSharesSale
def mailed (s : SeizedSharesSale) : Option Bool :=
  match s.debtor with | .sameCounty => some true | .otherCounty m _ | .outsideDelaware m _ _ => m
def lastPublished (s : SeizedSharesSale) : Event :=
  match s.debtor with | .sameCounty => .never | .otherCounty _ p | .outsideDelaware _ _ p => p
def weeks (s : SeizedSharesSale) : Nat := match s.debtor with | .outsideDelaware _ w _ => w | _ => 0
/-- The last publication was at least 10 days before the sale. -/
def TenDays (s : SeizedSharesSale) : Prop := ∃ d ∈ s.lastPublished.day?, 10 ≤ d.until s.sold
deriving Decidable
end SeizedSharesSale

def seizedSharesSaleRules : List (Rule SeizedSharesSale) := [
  .attested "324a.public-sale" (dgcl "324" "(a)" "may be sold at public sale to the highest bidder")
    "The shares were sold in public, to the highest bidder." (·.publicToHighestBidder),
  .attested "324a.no-more" (dgcl "324" "(a)" "as shall be sufficient to satisfy the debt, or other demand, interest and costs")
    "No more shares were sold than it takes to pay the debt, the interest and the costs." (·.soldMoreThanNeeded.map (!·)),
  .attested "324a.mailed" (dgcl "324" "(a)" "a copy of the order shall be sent by registered or certified mail, return receipt requested, to such debtor’s last known address")
    "A debtor who lives outside the county got a copy of the order by registered or certified mail." (·.mailed),
  (Rule.dec "324a.published" (dgcl "324" "(a)" "shall also be published in a newspaper published in the county of such debtor’s last known residence, if there be any, 10 days before the sale")
    "For a debtor from another county of Delaware, the order was in a newspaper there at least 10 days before the sale." (·.TenDays)).dated (·.lastPublished)
    |>.when (·.debtor matches .otherCounty ..),
  (Rule.dec "324a.published-twice" (dgcl "324" "(a)" "published at least twice for 2 successive weeks, the last publication to be at least 10 days before the sale")
    "For a debtor from outside Delaware, the order was in a newspaper two weeks in a row, the last time at least 10 days before the sale."
    (fun s => 2 ≤ s.weeks ∧ s.TenDays)).dated (·.lastPublished) |>.when (·.debtor matches .outsideDelaware ..)
]

/-- A debtor passes on shares that a court seizes. Does §324 leave that transfer alone? Whether it is good for other reasons is not looked at. -/
structure TransferOfSeizedShares where
  seized : Day
  /-- Day the debtor transferred the shares. -/
  transferred : Day
  /-- The court sold these shares because of the seizure. False only if the seizure ended without a sale, null as long as a sale may still come. -/
  soldByCourt : Option Bool
deriving DecidableEq, Repr

def transferOfSeizedSharesRules : List (Rule TransferOfSeizedShares) := [
  -- On the same day it depends on the hour.
  .split "324a.transfer-void" (dgcl "324" "(a)" "be so sold, any assignment, or transfer thereof, by the debtor, after attachment, shall be void")
    "The debtor transferred the shares before the seizure, or the court never sold them. A transfer after the seizure is void once the court has sold the shares."
    (fun t => t.transferred < t.seized ∨ t.soldByCourt = some false) (fun t => t.seized < t.transferred ∧ t.soldByCourt = some true)
    (fun _ ⟨h1, h2⟩ h => by simp only [h2, Day.lt_def, Option.some.injEq, Bool.true_eq_false, or_false] at *; omega)
]

/-- §324(c): does the buyer at the court's sale own the seized shares? -/
structure SeizedSharesBought where
  /-- The sale took place and the court confirmed it. -/
  saleConfirmed : Bool
  /-- A certified copy of the order of sale and of its return, with the stock certificate if there is one, was left with an officer, a
  director or the registered agent. -/
  papersLeft : Bool
deriving DecidableEq, Repr

def seizedSharesBoughtRules : List (Rule SeizedSharesBought) := [
  .dec "324c.confirmed" (dgcl "324" "(c)" "Such sale, returned and confirmed, shall transfer the shares or the option to acquire shares")
    "The court confirmed the sale." (·.saleConfirmed = true),
  -- The next sentence passes the shares by the confirmed sale and does not mention the papers, so without them the answer is open.
  .split "324c.papers" (dgcl "324" "(c)" "be left with any officer or director or with the registered agent of the corporation, the purchaser shall be thereby entitled to the shares")
    "The company got the order of sale and any stock certificate. The charter and the bylaws cannot prevent the transfer." (·.papersLeft = true)
]

/-- §324(c): the buyer of seized shares wants a dividend too. -/
structure SeizedSharesDividend where
  purchase : SeizedSharesBought
  seized : Day
  /-- Day the dividend was declared or, if that is later, became payable. -/
  payable : Day
deriving DecidableEq, Repr

def seizedSharesDividendRules : List (Rule SeizedSharesDividend) := seizedSharesBoughtRules.map (·.on SeizedSharesDividend.purchase) ++ [
  .split "324c.income" (dgcl "324" "(c)" "all income, or dividends which may have been declared, or become payable thereon since the attachment laid")
    "The dividend was declared, or became payable, after the seizure."
    (fun d => d.seized < d.payable) (fun d => d.payable < d.seized) (fun _ h h' => by simp only [Day.lt_def] at *; omega)
]

/-! ## §§349, 352: close corporations in trouble -/

/-- A court struck down a limit on selling shares of a close corporation. Can the company still buy them? At the price agreed or, without an agreement, at the
fair value that the court finds. -/
structure StruckRestriction where
  closeCorporation : Bool
  /-- Day the judgment became final. -/
  judgmentFinal : Day
  /-- Day the company used its option. -/
  used : Event
  today : Day
deriving DecidableEq, Repr

namespace StruckRestriction
def InWindow (s : StruckRestriction) : Prop :=
  s.judgmentFinal ≤ s.used.day?.getD s.today ∧ s.used.day?.getD s.today ≤ ⟨s.judgmentFinal.n + 30⟩
deriving Decidable

theorem missed_not_in_window (s : StruckRestriction) (h : Missed s.used ⟨s.judgmentFinal.n + 30⟩ s.today) : ¬ s.InWindow := by
  rintro ⟨_, hw⟩
  obtain ⟨hn, h⟩ := h
  cases hu : s.used.day? with
  | none => simp [hu] at h hw; simp only [Day.lt_def, Day.le_def] at h hw; omega
  | some u => exact hn ⟨u, hu, by simpa [hu] using hw⟩
end StruckRestriction

def struckRestrictionRules : List (Rule StruckRestriction) := [
  .dec "349.close" (dgcl "349" "" "If a restriction on transfer of a security of a close corporation is held not to be authorized by § 202 of this title")
    "It is a close corporation." (·.closeCorporation = true),
  -- An option used before the judgment became final is left open: it did not exist yet.
  .split "349.thirty-days" (dgcl "349" "" "for a period of 30 days after the judgment setting aside the restriction becomes final")
    "The company used its option within 30 days after the judgment became final, or still has some of those days."
    (·.InWindow) (fun s => Missed s.used ⟨s.judgmentFinal.n + 30⟩ s.today) StruckRestriction.missed_not_in_window
]

inductive CloseCustodianGround where
  /-- The stockholders run the company (§351) and are divided. `harm`: the business suffers, or irreparable injury threatens. `remedyFailed`: any way out
  of a deadlock that the charter, the bylaws or an agreement offers has failed. True if they offer none. -/
  | holdersDivided (harm remedyFailed : Option Bool)
  /-- The stockholder who asks has a right under §355 to have the company dissolved. -/
  | rightToDissolve (has : Option Bool)
deriving DecidableEq, Repr

/-- May the Court of Chancery name a custodian for a close corporation on these grounds? For those that apply to every corporation see `custodian-request`. -/
structure CloseCustodian where
  closeCorporation : Bool
  stockholderAsks : Bool
  ground : CloseCustodianGround
deriving DecidableEq, Repr

namespace CloseCustodian
def harm (c : CloseCustodian) : Option Bool := match c.ground with | .holdersDivided h _ => h | _ => none
def remedyFailed (c : CloseCustodian) : Option Bool := match c.ground with | .holdersDivided _ f => f | _ => none
def mayDissolve (c : CloseCustodian) : Option Bool := match c.ground with | .rightToDissolve h => h | _ => none
def byDivision (c : CloseCustodian) : Bool := c.ground matches .holdersDivided ..
end CloseCustodian

def closeCustodianRules : List (Rule CloseCustodian) := [
  .dec "352a.applicant" (dgcl "352" "(a)" "the Court of Chancery, upon application of any stockholder, may appoint 1 or more persons to be custodians")
    "A stockholder of a close corporation asks." (fun c => c.closeCorporation = true ∧ c.stockholderAsks = true),
  (Rule.attested "352a1.harm" (dgcl "352" "(a)(1)" "they are so divided that the business of the corporation is suffering or is threatened with irreparable injury")
    "The stockholders who run the company are divided, and the business suffers or is in danger." (·.harm)).when (·.byDivision = true),
  (Rule.attested "352a1.remedy-failed" (dgcl "352" "(a)(1)"
      "any remedy with respect to such deadlock provided in the certificate of incorporation or bylaws or in any written agreement of the stockholders has failed")
    "Any way out that the charter, the bylaws or an agreement offers has failed." (·.remedyFailed)).when (·.byDivision = true),
  (Rule.attested "352a2.right" (dgcl "352" "(a)(2)" "The petitioning stockholder has the right to the dissolution of the corporation")
    "The stockholder has a right under the charter to have the company dissolved." (·.mayDissolve)).when (·.byDivision = false)
]

/-- May the court name a provisional director for a close corporation in place of a custodian? For a board that cannot decide, see
`provisional-director-petition`. -/
structure DirectorNotCustodian where
  closeCorporation : Bool
  /-- The court could name a custodian. See `close-custodian` and `custodian-request`. -/
  custodianPossible : Option Bool
  /-- A provisional director is the better way for the company. The court decides this. -/
  bestForCompany : Option Bool
deriving DecidableEq, Repr

def directorNotCustodianRules : List (Rule DirectorNotCustodian) := [
  .dec "352b.close" (dgcl "352" "(b)" "In lieu of appointing a custodian for a close corporation under this section or § 226 of this title")
    "It is a close corporation." (·.closeCorporation = true),
  .attested "352b.instead" (dgcl "352" "(b)" "In lieu of appointing a custodian for a close corporation under this section or § 226 of this title")
    "The court could name a custodian." (·.custodianPossible),
  .attested "352b.best-interest" (dgcl "352" "(b)" "if the Court determines that it would be in the best interest of the corporation")
    "The court finds that this is best for the company." (·.bestForCompany)
]

end GovLean.US.DE
