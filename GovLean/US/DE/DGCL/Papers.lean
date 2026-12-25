import GovLean.US.DE.DGCL.Basic

/-! # What the papers filed with the Secretary of State must say -/

namespace GovLean.US.DE

/-- A paper filed with the Secretary of State. Not here: the charter (`charter-filing`), a validation (`validation-filing`), a dissolution by vote
(`dissolution-filing-duties`), and a restated charter (`restated-charter`). -/
inductive StatePaper where
  /-- The company ends on the date in its charter. Names and date of the charter's filing, that end date, the names and addresses of directors
  and officers, and the agreement of §275(i): that the company can still be sued in Delaware, that the Secretary of State receives legal papers for
  it, and the address to send them to. -/
  | endByCharterDate
  /-- A dissolution is undone or an expired company restored. The heading says which of the two the certificate is. Name, registered office and agent, names and addresses of officers and
  directors, the filing dates of the charter and of the dissolution, that a majority voted for it (or consented in writing), and for a restored
  company its new end date or that it has none. If the name was taken in the meantime: the old name and the new one. -/
  | dissolutionUndone
  /-- A lost charter is revived. The charter's filing date, the names of the company at first and when it lost the charter, any new name, registered
  office and agent, that it is a Delaware company, the date of the loss (or that an earlier revival is in doubt), and that the board authorized the
  filing. -/
  | revival
  /-- A step ordered in bankruptcy: that an order of the bankruptcy court provides for this paper. -/
  | bankruptcyStep
  /-- The registered agent resigns: that it wrote to the company at least 30 days before, the date of that letter, and the company's contact
  person. -/
  | agentResigns
  /-- An LLC or other entity becomes a Delaware corporation. When and where it was formed, if that changed, under whose law it was last, its old name and kind, its new
  name and, with a plan of conversion, that all of the plan is approved before the certificate takes effect. -/
  | conversionIntoCorporation
  /-- A foreign entity becomes a Delaware corporation. When and where it was formed, its old and new name, where it was based last, and that the
  move, and any plan for it, is approved under its own rules before the certificate takes effect. -/
  | domestication
  /-- A foreign company asks to do business in Delaware. A certificate that it exists at home, with a sworn translation if it is not in English;
  its registered agent; its assets and liabilities (both no older than 6 months); the business it plans and that it may do that business at home; and the fee of $80. -/
  | foreignAdmission
  /-- A foreign company changed its name or business. Its name on record, its home, the date of its admission, and the change: the old and the new
  name, the date, and that the change was made under the law of its home, or the new business and that it may do that business at home. -/
  | foreignChange
  /-- A foreign company's annual report. Registered office and agent, main place of business, names and addresses of all directors and of the officer
  who signs, signed by an officer or a director with their title. An incorporator may sign the first one if there is no board yet. -/
  | foreignAnnualReport
  /-- A foreign company changes its registered agent. The new agent's name and address, and that all earlier appointments are revoked. -/
  | foreignNewAgent
  /-- A foreign company comes back after it lost its admission. Its name, the date of the loss, and its registered agent. -/
  | foreignReinstatement
  /-- A foreign company leaves Delaware. That it gives up its admission, and the address where the state can send legal papers. If it was
  dissolved at home, it may add a certified copy of that order: leaving it out does no harm. -/
  | foreignWithdrawal
  /-- A foreign company with admission in Delaware survived a merger. A certificate from the authority of its home that says that the merger took
  place. A new name or a new business needs the paper for that too. -/
  | foreignMerger
  /-- The charter is changed. The text of the change, and that it was duly adopted in accordance with §242. -/
  | charterAmendment
  /-- Delaware corporations merge, and a certificate is filed in place of the agreement. Name and state of each corporation; that each approved,
  adopted, signed and acknowledged the agreement as the law asks; the survivor's name; the changes to its charter, or that there are none (for a
  consolidation, the new charter is attached); at which office the signed agreement is kept, with its address; and that a stockholder of any of the
  corporations gets a copy on request, free of charge. -/
  | mergerCertificate
  /-- The same for a merger with a corporation from elsewhere, a partnership, an LLC or an association. Its home, and for a partnership or an association its type of
  entity, are named too. If the survivor is not from Delaware, nothing on a Delaware charter is needed, but its agreement to be sued in Delaware,
  with the Secretary of State to receive legal papers and an address. -/
  | mixedMergerCertificate
  /-- Corporations merge, and the agreement itself is filed. The secretary or an assistant secretary of each corporation certified on it that the
  stockholders adopted it. If no vote was needed: that this is so, and that the conditions for it are met. -/
  | mergerAgreement
  /-- A parent corporation with at least 90% merges with its subsidiary. A copy of the resolution of the parent's board and its date. If the parent
  does not survive: that a majority of its stock approved at a meeting with 20 days' notice or, for a parent from elsewhere, that it approved as its
  own law asks. -/
  | parentMerger
  /-- The same for a parent that is an LLC, a partnership or another entity that is not a corporation. That it authorized the merger as its documents
  and its law ask; the type of entity of each party; and, if others hold shares, the terms of the merger and what these holders get. If the survivor
  is not from Delaware, its agreement to be sued in Delaware too. -/
  | parentEntityMerger
  /-- A corporation becomes an entity of another state or country. Its name, and its first name if that was another one; when its charter was filed;
  the name and home of the new entity; that the conversion, and any plan for it, was approved as §266 asks; its agreement to be sued in Delaware, with
  the Secretary of State to receive legal papers; and the address for them. -/
  | conversionAway
  /-- A corporation moves abroad. Its name, and its first name if that was another one; when its charter was filed; the country and the new entity's
  name; that the move, and any plan for it, was approved as §390 asks. If it stays a Delaware corporation too: that it does. If not: that it ends as
  one, its agreement to be sued in Delaware, with the Secretary of State to receive legal papers, and an address. That address is not the registered
  agent's, unless the agent agreed in writing and this is filed too. -/
  | transferAbroad
  /-- A company closes before it issued shares or before it began business. Which of the two; when its charter was filed; that no capital was paid in,
  or that it was returned less the expenses; if it began business, that its debts are paid; if it issued certificates, that they were given back and
  cancelled; and that it gives up all its rights and franchises. A company without stock follows this list as nearly as may be (§276(b)). -/
  | closingBeforeStart
  /-- A paper with a later effective day is called off or changed before that day. Which paper it is, and that it is ended or how it changes. -/
  | filedPaperChanged
deriving DecidableEq, Repr

/-- Something about the approval that the paper has to say as well. -/
inductive ApprovalNote where
  /-- Stockholders or members approved in writing, without a meeting. The paper says that consent was given in accordance with §228. -/
  | writtenConsent
  /-- Somebody who is owed notice got none, because the law forbids contact with that person. The paper says that everybody else who is owed notice got it.
  Mail that came back for two years need not be mentioned (§230(b)). -/
  | noticeSkipped
  /-- Nobody in the corporation acted: the step was in the plan by which it became a Delaware corporation. The paper says that no action by the board,
  the stockholders or the members is required. -/
  | inPlanOfArrival
deriving DecidableEq, Repr

/-- Does the paper say everything that the law asks for? Who signs it and when it takes effect: see `state-filing`. -/
structure PaperContents where
  paper : StatePaper
  /-- It has everything listed for this kind of paper. -/
  complete : Option Bool
  /-- What is special about the approval. An empty list if nothing is. -/
  notes : List ApprovalNote
  /-- The paper says it, for every item in that list. Not used if the list is empty. -/
  saysNotes : Option Bool
deriving DecidableEq, Repr

def contentRule (paper : StatePaper) (id : String) (cite : Cite) (summary : String) : Rule PaperContents :=
  (Rule.attested id cite summary (·.complete)).when (·.paper = paper)

def noteRule (note : ApprovalNote) (id : String) (cite : Cite) (summary : String) : Rule PaperContents :=
  (Rule.attested id cite summary (·.saysNotes)).when (note ∈ ·.notes)

def paperContentRules : List (Rule PaperContents) := [
  contentRule .endByCharterDate "275f.contents" (dgcl "275" "(f)(2)" "The date specified in the corporation’s certificate of incorporation limiting the duration of its existence")
    "The certificate gives names, dates, directors, officers and the agreement on legal papers.",
  contentRule .dissolutionUndone "311a4.contents" (dgcl "311" "(a)(4)" "which shall be specifically designated as a certificate of revocation of dissolution or a certificate of restoration in its heading and shall state:")
    "The certificate has its proper heading and gives names, addresses, dates and the vote.",
  contentRule .revival "312d.contents" (dgcl "312" "(d)" "The certificate required by subsection (c) of this section shall state:")
    "The certificate gives the names, dates, registered agent and the authority of the board.",
  contentRule .bankruptcyStep "303c.contents" (dgcl "303" "(c)" "shall certify that provision for the making of such certificate, agreement or instrument is contained in a decree or order of a court or judge")
    "The paper says that an order of the bankruptcy court provides for it.",
  contentRule .agentResigns "136a.contents" (dgcl "136" "(a)" "shall contain a statement that written notice of resignation was given to the corporation at least 30 days prior to the filing of the certificate")
    "The agent's certificate gives the date of its letter to the company and the company's contact person.",
  contentRule .conversionIntoCorporation "265c.contents" (dgcl "265" "(c)" "The certificate of conversion to corporation shall state:")
    "The certificate gives the origin, the old name and kind, the new name and any approval of a plan.",
  contentRule .domestication "388c.contents" (dgcl "388" "(c)" "The certificate of corporate domestication shall certify:")
    "The certificate gives the origin, both names, the last base and the approval.",
  contentRule .foreignAdmission "371b.contents" (dgcl "371" "(b)(2)" "the business it proposes to do in this State, and a statement that it is authorized to do that business in the jurisdiction of its incorporation")
    "The company filed proof that it exists, its agent, its assets, its business, and paid the fee.",
  contentRule .foreignChange "372a.contents" (dgcl "372" "(a)" "file with the Secretary of State a certificate, which shall set forth:")
    "The certificate gives the name on record, the home, the date of admission and the change.",
  contentRule .foreignAnnualReport "374.contents" (dgcl "374" "" "The report shall contain the following information:")
    "The report gives office, agent, main place of business and directors, and an officer or director signed it.",
  contentRule .foreignNewAgent "377a.contents" (dgcl "377" "(a)" "may change its registered agent and substitute another registered agent by filing a certificate with the Secretary of State")
    "The certificate names the new agent and revokes earlier appointments.",
  contentRule .foreignReinstatement "377d.contents" (dgcl "377" "(d)" "may be reinstated by filing a certificate of reinstatement with the Secretary of State, acknowledged in accordance with § 103 of this title, setting forth:")
    "The certificate gives the name, the date of the loss and the registered agent.",
  contentRule .foreignWithdrawal "381a.contents" (dgcl "381" "(a)" "may surrender its authority to do business in this State and may withdraw therefrom by filing with the Secretary of State:")
    "The certificate gives up the admission and gives an address for legal papers.",
  contentRule .foreignMerger "372b.certificate" (dgcl "372" "(b)" "file a certificate, issued by the proper officer of the state or country of its incorporation, attesting to the occurrence of such event")
    "The certificate comes from the authority of the company's home and says that the merger took place.",
  contentRule .charterAmendment "242b1.certificate" (dgcl "242" "(b)(1)" "a certificate setting forth the amendment and certifying that such amendment has been duly adopted in accordance with this section")
    "The certificate sets out the change and says that it was duly adopted.",
  contentRule .mergerCertificate "251c.certificate" (dgcl "251" "(c)" "That the executed agreement of consolidation or merger is on file at an office of the surviving or resulting corporation, stating the address thereof")
    "The certificate names the parties, says that each approved, covers the charter and says where the agreement is kept.",
  -- §§254(d), 256(c), 258(b), 263(c) and 264(c) repeat this list for the other kinds of entities.
  contentRule .mixedMergerCertificate "252c.certificate" (dgcl "252" "(c)" "The name and jurisdiction of organization of each of the constituent corporations")
    "The certificate names the parties and their homes, says that each approved, and has any agreement on legal papers.",
  contentRule .mergerAgreement "251c.certified" (dgcl "251" "(c)" "that fact shall be certified on the agreement by the secretary or assistant secretary of the corporation")
    "The secretary certified on the agreement how it was approved.",
  contentRule .parentMerger "253a.certificate" (dgcl "253" "(a)" "a certificate of such ownership and merger setting forth a copy of the resolution of its board of directors to so merge and the date of the adoption")
    "The certificate contains the resolution of the parent's board, its date and any approval of the parent's stockholders.",
  contentRule .parentEntityMerger "267a.certificate" (dgcl "267" "(a)" "that such merger was authorized in accordance with such entity’s governing documents and the laws of the jurisdiction under which such entity is formed or organized")
    "The certificate says that the parent authorized the merger, what each party is, and what other holders get.",
  contentRule .conversionAway "266c.contents" (dgcl "266" "(c)" "the corporation shall file with the Secretary of State a certificate of conversion executed in accordance with § 103 of this title, which certifies:")
    "The certificate gives names, dates, the new entity, the approval and the agreement on legal papers.",
  contentRule .transferAbroad "390b.contents" (dgcl "390" "(b)(4)" "That the transfer, domestication or continuance of the corporation has been approved in accordance with the provisions of this section.")
    "The certificate gives names, dates, the new entity, the approval, and whether the Delaware corporation ends.",
  contentRule .closingBeforeStart "274.contents" (dgcl "274" "" "the date of filing of the corporation’s original certificate of incorporation with the Secretary of State")
    "The certificate says what was not begun, that capital, debts and certificates are settled, and gives up all rights.",
  contentRule .filedPaperChanged "103d.change-contents" (dgcl "103" "(d)" "shall identify the instrument which has been terminated or amended and shall state that the instrument has been terminated or the manner in which it has been amended")
    "The certificate names the earlier paper and says that it is ended or how it changes.",
  noteRule .writtenConsent "228e.certificate" (dgcl "228" "(e)" "that consent has been given in accordance with this section")
    "After an approval in writing, the paper says that consent was given in accordance with §228.",
  -- §230(b), on people whose mail came back, says that the certificate need not state it.
  noteRule .noticeSkipped "230a.certificate" (dgcl "230" "(a)" "that notice was given to all persons entitled to receive notice except such persons with whom communication is unlawful")
    "If somebody lawfully got no notice, the paper says that all others got it.",
  -- §265(l) says the same after a conversion.
  noteRule .inPlanOfArrival "388m.statement" (dgcl "388" "(m)" "the certificate shall state that in accordance with this section, no action by the board of directors, stockholders, members or as otherwise required by such other section of this title is required")
    "If the plan of arrival covers the step, the paper says that no further action is required."
]

end GovLean.US.DE
