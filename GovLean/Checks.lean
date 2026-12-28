import GovLean.Unknown
import GovLean.Registry

/-!
# The checks that take JSON

One line per list of rules: its name on the command line, a title, what a "yes" is about, the rules, and the form for the facts.
To expose a new list, add its structure to `json_forms` and a line to one of the lists that make up `checks`.
-/

namespace GovLean
open Lean GovLean.US.DE GovLean.Form

/-- What a "no" means, or "missed" for a duty. -/
inductive Kind where
  /-- The law does not allow the act as described, or a required step is missing. -/
  | act
  /-- A duty was not met. The statute does not say that this undoes the act it belongs to. -/
  | duty
  /-- The claim or the right does not exist on these facts. -/
  | claim
  /-- The law's protection does not apply. The act is not void for that, but a court may review it. -/
  | protection
  /-- No exemption applies, so the restriction it would lift stands. -/
  | exemption
  /-- A plain question about how things stand, such as whether a seat is empty. -/
  | status
deriving DecidableEq, Repr

def Kind.noMeans : Kind → String
  | .act => "The law does not allow this as described, or a required step is missing."
  | .duty => "A duty was not met. The statute does not say that this undoes the act."
  | .claim => "The claim or right does not exist on these facts."
  | .protection => "The protection does not apply. The act is not void for that reason, but a court may review it."
  | .exemption => "No exemption applies: the restriction itself stands, unless one of its own exceptions is met."
  | .status => "On these facts the answer is no, for the reasons listed."

/-- The words for "every rule is met" and "a rule is not". A duty is met or missed: "yes" would say which question was asked. -/
def Kind.words : Kind → String × String
  | .duty => ("met", "missed")
  | _ => ("yes", "no")

structure Check where
  name : String
  title : String
  kind : Kind
  rules : List Entry
  form : Form
  /-- The places in the facts, and for each rule which of them it ignores: see `Trace`. -/
  places : List String
  ignored : List (List Bool)
  /-- The answer when the facts at these paths are unknown. -/
  run : (unknown : List String) → Json → Except String Verdict

/-- The place that holds the fact at this path. A fact inside a list belongs to the place of the list. Without a place the index is too large, and
every rule counts as using the fact. -/
def placeOf (places : List String) (path : String) : Nat :=
  let holds := places.zipIdx.filter fun (p, _) => p = path || path.startsWith (p ++ ".") || path.startsWith (p ++ "[")
  (holds.foldl (fun best (p, i) => if best.1 ≤ p.length then (p.length, i) else best) (0, places.length)).2

#guard placeOf ["board", "board.total", "boards"] "board.total" = 1
#guard placeOf ["classes", "poll"] "classes[2].poll.yes" = 0
#guard placeOf ["classes", "poll"] "quorum" = 2  -- no such place

def Check.of {α : Type} [FromJson α] (name title : String) (kind : Kind) (rs : List (Rule α)) (form : Form)
    (trace : Trace rs := by trace_rules) : Check where
  name := name
  title := title
  kind := kind
  rules := rs.map Rule.entry
  form := form
  places := trace.names
  ignored := trace.ignored
  run unknown j := do return check (blur (unknown.map (placeOf trace.names)) rs trace.ignored) (← form.read j)

json_forms
  BoardAct CommitteeAct Issuance OptionGrant Meeting MeetingSetup OrdinaryVote Consent ConsentVotes MemberConsent ConsentElection VacancyFill Election
  DirectorRemoval Amendment AmendmentDetails BoardOnlyAmendment ListedAmendment Merger SmallMerger Combination Ratification RatifiableAct RatificationEffect BylawText
  ShareBuyback MembershipRedemption HeldVoteCount DividendDeclaration DirectorPayoutClaim CapitalDecision CapitalIncrease ShareRetirement
  CapitalReduction SeriesCreation SeriesUpdate OutsideFormula ShareConversion FractionHandling StockRecord
  GoverningBodyAct OlderCommittee ClassRight FractionRights PaperAndPaperless CertificateRequest
  SharePayment TreasurySale StockholderPrice ShareCall DelinquentSale ShareForfeiture UnpaidShareClaim InsiderDeal
  Indemnity DefenseWon CostsSuitCourt Advancement ClauseCutBack CaptivePolicy CharterFiling NameWaiver PreemptiveClaim DebtClaim NameHold
  FirstAct DelayedConsent BoardConsentRecord EmergencyBylaws DividendDelay BusinessDecision CommitteeVote StaggeredBoard
  StaggeredElection SpecialDirector Reliance DirectorPay RemoteAttendance OfficerSetup OfficerChoice InsiderLoan
  TransferRestriction ProxyVote HolderVote VotingAgreement VotingTrust TrusteeProtection InspectionDemand InspectionTerms InspectionSuit
  DirectorInspection ValidationFiling RatificationNotice RatificationChallenge AnnualMeetingClock AnnualMeetingSuit SpecialMeetingCall
  RemoteMeeting DirectorBallot VoterList AdjournedMeeting HolderNotice NoticeAffidavit MissingNotice SuccessorChoice
  ShortBoardElection CustodianRequest CustodianPower CharityCopy CourtRemoval SignedConsent PollRecord ProxyExpenseClaim ForumClause AssetSale
  Exit ForeignTransfer Arrival MergerPapers CrossMerger MergerRevision HoldingReorganization TenderMerger
  ShortFormMerger MergerPartner NonstockMerger MembersDecide NonstockTransfer AppraisalClaim AppraisalNotice AppraisalWithdrawal RepresentativeAct TakeoverFacts
  NonstockAssetSale NonstockConversion AppraisalStatement AppraisalList SharesUnderAppraisal AppraisalInterest AppraisalPrepayment
  AppraisalCosts
  StockholderContract Guaranty OpportunityWaiver StateFiling FilingCorrection ElectronicDelivery RegisteredAgent
  AgentChange AgentResignation BylawAdoption EarlyAmendment EarlyAmendmentReach EarlyDissolution NonstockAmendment BoardAbandonment
  SpendingPower FiledPaperUpdate EmergencyFilingDate AgentInPlace
  Restatement Dissolution ConsentDissolution DissolutionFiling ExpiryFiling NonstockDissolution JointVenturePetition
  JointVentureSettlement WindingUpAct ClaimsNotice ClaimRejection CreditorClaim LiquidatingDistribution
  StockholderClawback WageLien DissolutionRevocation ReturnTaxes CharterRevival PersonalDebtSuit DerivativePlaintiff CloseCharter
  TaxesBeforeDeal CharityPetition DissolutionDay AgentAfterDissolution ServicePapers ClaimsReview NonstockRevocation RevivedProperty ValidationTaxes
  EarlyCloseElection CloseStatusSuit RelievedDirectors ProvisionalDirectorRemoval ProvisionalDirectorPay BenefitGoodFaith TrustBusiness TrustReports
  SeizedSharesSale TransferOfSeizedShares SeizedSharesDividend
  CloseElection CloseExit CloseBreach CloseTransferRefusal CloseAgreement StockholderManagement
  ProvisionalDirectorPetition DissolutionOption BenefitCharter BenefitConversion BenefitDisclosure BenefitReport
  BenefitDecision BenefitSuit BenefitMerger ForeignQualification ForeignUpkeep ForeignSuit TrustName MoneyBusiness Subscription LenderRights
  DirectorChoice Incorporators CorporateBirth CorporateLife DirectorResignation OfficerExit BoardMeetingCall BoardSizeChange SeatFilledByHolders EmptyBoard
  PaymentRecordDate CourtOrderedMeeting VoterStanding VotesClause AdvanceClaim DirectorInsurance ExculpationDefense ControlTest
  DirectorInterest HolderAsDirector BenefitOutsider ActDespiteDefect ContractCancellation BeyondPowersClaim RevivedLiability ClaimAfterMerger LostPremium MergerVoteNeeded
  CompanyAfterMerger MergerAgreementCopy CharterAfterMerger CharterAfterBuyout PlannedStep ServiceOnSuccessor
  AssetSalePrice AssetSaleDropped InterestedHolder SecurityOffer Shortfall FirstBoardRatified ValidityRequest ReceiverRequest
  ElectronicSignature ServiceOnState DirectorHoldover ReplacementTerm OfficeDispute OfficePapers ListRefused NonvotingHolder PromiseToSubmit
  CostsForHeirs CancelledContract DebtsAfterChange PenaltyForHolders CreditorCompromise OrganizationDefense ReceivershipEnd
  DirectorContribution DirectorSubrogation DisinterestPresumption ControllerDamages NoticeTime
  AfterFormChange LostCertificateSuit ReissueClaim DebtReimbursement WindUpProtection ReserveJudgment ShareJudgment InsolvencyClaim
  ProxyAccess ElectronicRecord PaperCopy DegreeGranting PledgeEntry ForeignReportGap ForeignBanking ForeignFiduciary
  AgentSuccession CharterRevocation DisobeyedOrder DisobeyedWrit BankruptcyStep ExemptRevival ShareSeizure
  StruckRestriction CloseCustodian
  EmergencyPostponement EmergencyBoardMeeting EmergencyConduct DocumentApproval CoveredDeal CountedTogether
  AccidentalHolder BigDeal CompetingDeal BigDealNotice TakeoverClauses TradeSchool ReplacedFiling CorrectionReach AgentBarred NonstockEarlyClosing CreditorPayments RevivalElection
  SeizureReply SeizedSharesBought DirectorNotCustodian ForeignReinstatement EmergencyMove EmergencyDividendHold EmergencyReturn ApprovalNote PaperContents
  MemberVote MemberProxy MemberRecordDate MemberElection MissedMemberElection MemberElectionSuit OrderedMemberElection
  MemberStanding MembershipSetup
  Documents CreditorSuit CostsOfClaiming

-- `trace_rules` looks at every rule and every fact of a check, and each list below has dozens of checks.
set_option maxHeartbeats 2000000

def coreChecks : List Check := [
  .of "board-act" "Board action" .act boardRules (form% BoardAct),
  .of "governing-body-act" "Decisions of the governing body of a company without stock" .act governingBodyRules (form% GoverningBodyAct),
  .of "committee-act" "Committees" .act committeeRules (form% CommitteeAct),
  .of "older-committee" "Committees of a company formed before July 1996" .act olderCommitteeRules (form% OlderCommittee),
  .of "issuance" "Stock issuance" .act issuanceRules (form% Issuance),
  .of "option-grant" "Option grants" .act optionRules (form% OptionGrant),
  .of "meeting" "Stockholder meetings" .act meetingRules (form% Meeting),
  .of "meeting-setup" "Place, day and voting record date of a stockholder meeting" .act meetingSetupRules (form% MeetingSetup),
  .of "ordinary-vote" "Ordinary stockholder votes" .act ordinaryVoteRules (form% OrdinaryVote),
  .of "consent" "Written consent" .act consentRules (form% Consent),
  .of "consent-votes" "Did enough stockholders sign" .act consentVotesRules (form% ConsentVotes),
  .of "member-consent" "Written consent of members" .act memberConsentVoteRules (form% MemberConsent),
  .of "consent-duties" "Written consent" .duty consentDuties (form% Consent),
  .of "consent-election" "Electing directors by consent" .act consentElectionRules (form% ConsentElection),
  .of "vacancy-fill" "Filling vacancies" .act vacancyRules (form% VacancyFill),
  .of "election" "Electing directors at a meeting" .act electionRules (form% Election),
  .of "director-removal" "Removing a director" .act (removalRules ++ removalRulings) (form% DirectorRemoval),
  .of "amendment" "Charter amendments" .act amendmentRules (form% Amendment),
  .of "amendment-details" "What a charter amendment and the resolution on it say" .act amendmentDetailsRules (form% AmendmentDetails),
  .of "board-only-amendment" "Charter amendments by the board alone" .act boardOnlyRules (form% BoardOnlyAmendment),
  .of "listed-amendment" "Charter amendments of listed classes" .act listedAmendmentRules (form% ListedAmendment),
  .of "merger" "Mergers" .act (mergerRules ++ mergerRulings) (form% Merger),
  .of "small-merger" "Mergers without a stockholder vote" .act smallMergerRules (form% SmallMerger),
  .of "combination" "Business combinations" .act combinationRules (form% Combination),
  .of "ratification" "Ratification" .act ratificationRules (form% Ratification),
  .of "ratifiable-act" "Can this mistake be ratified" .status ratifiableActRules (form% RatifiableAct),
  .of "ratification-in-effect" "Had a ratification taken effect" .status ratificationEffectRules (form% RatificationEffect),
  .of "bylaw-text" "The text of the bylaws" .act (bylawRules ++ bylawRulings) (form% BylawText),
  .of "documents" "Charter, bylaws and statute compared" .act documentRules (form% Documents)]

def companyChecks : List Check := [
  .of "share-buyback" "Buying back shares" .act (buybackRules ++ buybackRulings) (form% ShareBuyback),
  .of "membership-redemption" "A company without stock takes memberships back" .act membershipRedemptionRules (form% MembershipRedemption),
  .of "held-vote-count" "Shares that do not vote" .act heldVoteRules (form% HeldVoteCount),
  .of "dividend-declaration" "Dividends" .act (dividendRules ++ dividendRulings) (form% DividendDeclaration),
  .of "director-payout-claim" "Claims against directors for an unlawful payment" .claim directorPayoutRules (form% DirectorPayoutClaim),
  .of "capital-decision" "How much of the price becomes capital" .act capitalDecisionRules (form% CapitalDecision),
  .of "capital-increase" "Moving surplus into capital" .act (capitalIncreaseRules ++ capitalIncreaseRulings) (form% CapitalIncrease),
  .of "share-retirement" "Retiring shares" .act retirementRules (form% ShareRetirement),
  .of "share-retirement-duties" "Retiring shares" .duty retirementDuties (form% ShareRetirement),
  .of "capital-reduction" "Reducing capital" .act capitalReductionRules (form% CapitalReduction),
  .of "series-creation" "New series created by the board" .act seriesCreationRules (form% SeriesCreation),
  .of "series-update" "Changing or removing a series" .act seriesUpdateRules (form% SeriesUpdate),
  .of "outside-formula" "Stock terms that depend on an outside fact" .act outsideFormulaRules (form% OutsideFormula),
  .of "class-right" "Does a class of stock have a special right" .claim classRightRules (form% ClassRight),
  .of "share-conversion" "Converting shares" .act shareConversionRules (form% ShareConversion),
  .of "fraction-handling" "Fractions of a share" .act fractionRules (form% FractionHandling),
  .of "fraction-rights" "What the owner of a fraction of a share, or of scrip, can claim" .claim fractionRightsRules (form% FractionRights),
  .of "stock-record" "Stock certificates" .act stockRecordRules (form% StockRecord),
  .of "paper-and-paperless" "Holders with and without a paper certificate" .act paperAndPaperlessRules (form% PaperAndPaperless),
  .of "certificate-request" "Can a holder ask for a paper certificate" .claim certificateRequestRules (form% CertificateRequest),
  .of "share-payment" "Are the shares fully paid" .act sharePaymentRules (form% SharePayment),
  .of "treasury-sale" "Selling treasury shares" .act treasurySaleRules (form% TreasurySale),
  .of "stockholder-price" "Price set by the stockholders" .act stockholderPriceRules (form% StockholderPrice),
  .of "share-call" "Calling in the unpaid price" .act shareCallRules (form% ShareCall),
  .of "delinquent-sale" "Selling the shares of a holder who did not pay" .act delinquentSaleRules (form% DelinquentSale),
  .of "share-forfeiture" "Forfeiting unpaid shares" .act forfeitureRules (form% ShareForfeiture),
  .of "unpaid-share-claim" "Claims against holders of unpaid shares" .claim unpaidShareRules (form% UnpaidShareClaim),
  .of "insider-deal" "Deals with insiders: is the deal protected" .protection insiderDealRules (form% InsiderDeal),
  .of "indemnity" "Indemnification" .act indemnityRules (form% Indemnity),
  .of "defense-won-duties" "Indemnification" .duty defenseWonDuties (form% DefenseWon),
  .of "costs-suit-court" "Is this the right court for a claim to legal costs" .status costsSuitCourtRules (form% CostsSuitCourt),
  .of "advancement" "Advancing legal fees" .act advancementRules (form% Advancement),
  .of "clause-cut-back" "Cutting back protective clauses" .act clauseCutBackRules (form% ClauseCutBack),
  .of "captive-policy" "Captive insurance" .act captivePolicyRules (form% CaptivePolicy),
  .of "charter-filing" "Contents of the certificate of incorporation" .act charterFilingRules (form% CharterFiling),
  .of "name-waiver" "A name without \"Inc.\" or a word like it: may the company ask for it" .claim nameWaiverRules (form% NameWaiver),
  .of "preemptive-claim" "Right to join a new issue" .claim preemptiveClaimRules (form% PreemptiveClaim),
  .of "debt-claim" "Stockholder liability for debts" .claim debtClaimRules (form% DebtClaim),
  .of "name-hold" "Reserving a name" .act nameHoldRules (form% NameHold),
  .of "first-act" "First acts after filing" .act firstActRules (form% FirstAct),
  .of "delayed-first-consent" "First consents that take effect later" .act delayedConsentRules (form% DelayedConsent),
  .of "delayed-director-consent" "Director consents that take effect later" .act delayedDirectorConsentRules (form% DelayedConsent),
  .of "board-consent-duties" "Filing the directors' written consent" .duty boardConsentDuties (form% BoardConsentRecord),
  .of "emergency-bylaws" "Emergency bylaws" .act emergencyBylawRules (form% EmergencyBylaws),
  .of "dividend-delay" "Moving a dividend in an emergency" .act dividendDelayRules (form% DividendDelay),
  .of "business-decision" "Who decides" .act businessDecisionRules (form% BusinessDecision),
  .of "committee-vote" "Votes inside a committee" .act committeeVoteRules (form% CommitteeVote),
  .of "staggered-board" "Setting up a staggered board" .act staggeredBoardRules (form% StaggeredBoard),
  .of "staggered-election" "Electing a staggered board" .act staggeredElectionRules (form% StaggeredElection),
  .of "special-director" "Class directors and special votes" .act specialDirectorRules (form% SpecialDirector),
  .of "reliance" "Relying on others" .protection relianceRules (form% Reliance),
  .of "director-pay" "Directors' pay" .act directorPayRules (form% DirectorPay),
  .of "remote-attendance" "Board meetings by phone or video" .act remoteAttendanceRules (form% RemoteAttendance),
  .of "officer-setup-duties" "Officers" .duty officerDuties (form% OfficerSetup),
  .of "officer-choice" "Officers" .act officerChoiceRules (form% OfficerChoice),
  .of "insider-loan" "Loans to officers and employees" .act insiderLoanRules (form% InsiderLoan),
  .of "transfer-restriction" "Restricting the sale or ownership of shares" .act (transferRestrictionRules ++ transferRestrictionRulings) (form% TransferRestriction),
  .of "proxy-vote" "Voting by proxy" .act (proxyRules ++ proxyRulings) (form% ProxyVote),
  .of "holder-vote" "Pledged or co-owned shares" .act holderVoteRules (form% HolderVote),
  .of "voting-agreement" "Voting agreements" .act votingAgreementRules (form% VotingAgreement),
  .of "voting-trust" "Voting trusts" .act votingTrustRules (form% VotingTrust),
  .of "voting-trust-duties" "Voting trusts" .duty votingTrustDuties (form% VotingTrust),
  .of "trustee-protection" "Voting trusts: is the trustee protected" .protection trusteeProtectionRules (form% TrusteeProtection),
  .of "inspection-demand" "A stockholder asks for the books" .claim (inspectionRules ++ inspectionRulings) (form% InspectionDemand),
  .of "inspection-terms" "Confidentiality of the books" .act inspectionTermsRules (form% InspectionTerms),
  .of "inspection-suit" "Going to court over the books" .claim inspectionSuitRules (form% InspectionSuit),
  .of "director-inspection" "A director asks for records" .claim directorInspectionRules (form% DirectorInspection),
  .of "validation-filing" "Certificate of validation" .act validationFilingRules (form% ValidationFiling),
  .of "validation-taxes-duties" "Validating an act from a time without a charter: taxes first" .duty validationTaxesDuties (form% ValidationTaxes),
  .of "ratification-notice-duties" "Notice of a ratification" .duty ratificationNoticeDuties (form% RatificationNotice),
  .of "ratification-challenge" "Challenging a ratification" .claim ratificationChallengeRules (form% RatificationChallenge),
  .of "annual-meeting-clock-duties" "Annual meeting overdue" .duty annualMeetingDuties (form% AnnualMeetingClock),
  .of "annual-meeting-suit" "Asking the court to order the annual meeting" .claim annualMeetingSuitRules (form% AnnualMeetingSuit),
  .of "special-meeting-call" "Who may call a special meeting" .act specialMeetingCallRules (form% SpecialMeetingCall),
  .of "remote-meeting" "Remote stockholder meetings" .act remoteMeetingRules (form% RemoteMeeting),
  .of "director-ballot" "Ballots for directors" .act directorBallotRules (form% DirectorBallot),
  .of "voter-list-duties" "The list of stockholders" .duty voterListDuties (form% VoterList),
  .of "adjourned-meeting" "Adjourned meetings" .act adjournmentRules (form% AdjournedMeeting),
  .of "holder-notice" "Content and delivery of a notice" .act holderNoticeRules (form% HolderNotice),
  .of "notice-affidavit" "Does a sworn statement prove that notice was given" .status noticeAffidavitRules (form% NoticeAffidavit),
  .of "missing-notice" "A stockholder without notice" .act missingNoticeRules (form% MissingNotice),
  .of "successor-choice" "Replacing a director who resigns later" .act successorChoiceRules (form% SuccessorChoice),
  .of "short-board-election" "Court-ordered election on a short board" .act shortBoardElectionRules (form% ShortBoardElection),
  .of "custodian-request" "Deadlock and custodians" .claim custodianRules (form% CustodianRequest),
  .of "custodian-power" "What a custodian may do" .act custodianPowerRules (form% CustodianPower),
  .of "charity-copy" "Custodian for a charity: telling the Attorney General" .duty charityCopyDuties (form% CharityCopy),
  .of "court-removal" "Removal of a director by the court" .claim courtRemovalRules (form% CourtRemoval),
  .of "signed-consent" "One signed consent" .act signedConsentRules (form% SignedConsent),
  .of "poll-record" "Inspectors of elections" .act lateVoteRules (form% PollRecord)]

def laterChecks : List Check := [
  .of "poll-record-duties" "Inspectors of elections" .duty inspectorDuties (form% PollRecord),
  .of "proxy-expense-claim" "Proxy expense bylaws" .act proxyExpenseRules (form% ProxyExpenseClaim),
  .of "forum-clause" "Forum clauses" .act forumClauseRules (form% ForumClause),
  .of "asset-sale" "Selling or pledging the assets" .act assetSaleRules (form% AssetSale),
  .of "nonstock-asset-sale" "Selling or pledging the assets, without stock" .act nonstockAssetSaleRules (form% NonstockAssetSale),
  .of "conversion" "Converting to an LLC or leaving for another state" .act entityConversionRules (form% Exit),
  .of "nonstock-conversion" "Converting a corporation without stock" .act nonstockConversionRules (form% NonstockConversion),
  .of "foreign-transfer" "Moving abroad" .act foreignTransferRules (form% ForeignTransfer),
  .of "nonstock-transfer" "A company without stock moves abroad" .act nonstockTransferRules (form% NonstockTransfer),
  .of "taxes-before-deal-duties" "Taxes before a merger, a conversion or a move abroad" .duty taxesBeforeDealDuties (form% TaxesBeforeDeal),
  .of "arrival" "Becoming a Delaware corporation" .act toDelawareRules (form% Arrival),
  .of "foreign-arrival" "Foreign companies becoming Delaware corporations" .act domesticationRules (form% Arrival),
  .of "merger-papers" "What the merger agreement says" .act mergerPaperRules (form% MergerPapers),
  .of "cross-merger" "Mergers with other kinds of entities" .act crossMergerRules (form% CrossMerger),
  .of "merger-revision" "Changing or ending a merger agreement" .act mergerRevisionRules (form% MergerRevision),
  .of "holding-reorganization" "Holding company reorganization" .act holdingRules (form% HoldingReorganization),
  .of "tender-merger" "Tender offer, then merger" .act tenderMergerRules (form% TenderMerger),
  .of "short-form-merger" "Merger with a 90% subsidiary" .act shortFormRules (form% ShortFormMerger),
  .of "nonstock-merger" "Nonstock mergers" .act nonstockMergerRules (form% NonstockMerger),
  .of "appraisal-claim" "Appraisal rights" .claim (appraisalRules ++ appraisalRulings) (form% AppraisalClaim),
  .of "appraisal-notice-duties" "Notice of appraisal rights" .duty appraisalNoticeDuties (form% AppraisalNotice),
  .of "appraisal-withdrawal" "Withdrawing an appraisal demand" .act appraisalWithdrawalRules (form% AppraisalWithdrawal),
  .of "appraisal-statement-duties" "Telling holders how many shares demand an appraisal" .duty appraisalStatementDuties (form% AppraisalStatement),
  .of "appraisal-list-duties" "The list of appraisal demands for the court" .duty appraisalListDuties (form% AppraisalList),
  .of "shares-under-appraisal" "What shares can do while an appraisal is pending" .status sharesUnderAppraisalRules (form% SharesUnderAppraisal),
  .of "appraisal-interest" "Interest on the value set in an appraisal" .status appraisalInterestRules (form% AppraisalInterest),
  .of "appraisal-prepayment" "Paying before the appraisal judgment: does interest stop" .status appraisalPrepaymentRules (form% AppraisalPrepayment),
  .of "appraisal-costs" "Sharing the costs of an appraisal case" .claim appraisalCostsRules (form% AppraisalCosts),
  .of "representative-act" "Stockholders' representative" .act representativeRules (form% RepresentativeAct),
  .of "takeover-facts" "Exemptions from the business combination rule" .exemption takeoverExemptionRules (form% TakeoverFacts),
  .of "stockholder-contract" "Contracts with stockholders" .act stockholderContractRules (form% StockholderContract),
  .of "guaranty" "Guaranties" .act guarantyRules (form% Guaranty),
  .of "company-spending" "Gifts, loans and life insurance: does the law name this power" .act spendingPowerRules (form% SpendingPower),
  .of "opportunity-waiver" "Waiving business opportunities" .act opportunityWaiverRules (form% OpportunityWaiver),
  .of "state-filing" "Signing and dating a state filing" .act stateFilingRules (form% StateFiling),
  .of "filed-paper-change" "Calling off or moving a filing that has not taken effect yet" .act filedPaperUpdateRules (form% FiledPaperUpdate),
  .of "filing-correction" "Correcting a filing" .act filingCorrectionRules (form% FilingCorrection),
  .of "electronic-delivery" "Delivery by email" .act electronicDeliveryRules (form% ElectronicDelivery),
  .of "registered-agent-duties" "Registered agent and office" .duty registeredAgentDuties (form% RegisteredAgent),
  .of "agent-change" "Changing the registered agent" .act agentChangeRules (form% AgentChange),
  .of "agent-resignation" "When the registered agent resigns" .act agentResignationRules (form% AgentResignation),
  .of "agent-still-in-place" "Is a registered agent who resigned still the agent" .status agentInPlaceRules (form% AgentInPlace),
  .of "bylaw-adoption" "Who may change the bylaws" .act bylawAdoptionRules (form% BylawAdoption),
  .of "early-amendment" "Charter changes before stock is paid for" .act earlyAmendmentRules (form% EarlyAmendment),
  .of "early-amendment-reach" "From when an early charter change counts" .status earlyAmendmentReachRules (form% EarlyAmendmentReach),
  .of "early-dissolution" "Closing a company that never started" .act earlyDissolutionRules (form% EarlyDissolution),
  .of "nonstock-amendment" "Charter amendments without stock" .act nonstockAmendmentRules (form% NonstockAmendment),
  .of "board-abandonment" "Dropping an approved amendment, dissolution or repair" .act boardAbandonmentRules (form% BoardAbandonment),
  .of "restatement" "Restated charter" .act restatementRules (form% Restatement),
  .of "dissolution" "Dissolution by board and stockholders" .act dissolutionRules (form% Dissolution),
  .of "consent-dissolution" "Dissolution by all stockholders" .act consentDissolutionRules (form% ConsentDissolution),
  .of "dissolution-filing-duties" "Papers and taxes for a dissolution" .duty dissolutionFilingDuties (form% DissolutionFiling),
  .of "dissolution-day" "Was the company dissolved by a certain day" .status dissolutionDayRules (form% DissolutionDay),
  .of "agent-after-dissolution" "Does the registered agent still act for a dissolved company" .status agentAfterDissolutionRules (form% AgentAfterDissolution),
  .of "expiry-filing-duties" "Papers for a company that ends on a set date" .duty expiryFilingDuties (form% ExpiryFiling),
  .of "nonstock-dissolution" "Dissolution without stock" .act nonstockDissolutionRules (form% NonstockDissolution),
  .of "joint-venture-petition" "Two equal holders who are stuck" .claim jointVenturePetitionRules (form% JointVenturePetition),
  .of "joint-venture-settlement" "Two equal holders who are stuck" .act jointVentureSettlementRules (form% JointVentureSettlement),
  .of "charity-petition-duties" "A charity asks the court to end a joint venture: telling the Attorney General" .duty charityPetitionDuties (form% CharityPetition),
  .of "winding-up-act" "Winding up" .act windingUpRules (form% WindingUpAct),
  .of "claims-notice" "Notice to creditors" .act claimsNoticeRules (form% ClaimsNotice),
  .of "claim-rejection" "Turning down a claim" .act claimRejectionRules (form% ClaimRejection),
  .of "creditor-claim" "Is a creditor's claim still alive" .claim creditorClaimRules (form% CreditorClaim),
  .of "liquidating-distribution" "Paying stockholders after dissolution" .act liquidatingDistributionRules (form% LiquidatingDistribution),
  .of "stockholder-clawback" "Asking stockholders to pay back" .claim stockholderClawbackRules (form% StockholderClawback),
  .of "wage-lien" "Unpaid wages at an insolvent company" .claim wageLienRules (form% WageLien),
  .of "dissolution-revocation" "Undoing a dissolution" .act revocationRules (form% DissolutionRevocation),
  .of "nonstock-revocation" "Undoing the dissolution of a company without stock" .act nonstockRevocationRules (form% NonstockRevocation),
  .of "return-taxes" "Taxes owed after undoing a dissolution" .duty returnTaxDuties (form% ReturnTaxes),
  .of "charter-revival" "Reviving a void charter" .act charterRevivalRules (form% CharterRevival),
  .of "personal-debt-suit" "Suing people for company debt" .claim personalDebtSuitRules (form% PersonalDebtSuit),
  .of "derivative-plaintiff" "A stockholder suing for the company" .claim (derivativePlaintiffRules ++ derivativePlaintiffRulings) (form% DerivativePlaintiff),
  .of "close-charter" "Charter of a close corporation" .act closeCharterRules (form% CloseCharter),
  .of "close-election" "Becoming a close corporation" .act closeElectionRules (form% CloseElection),
  .of "early-close-election" "Becoming a close corporation before stock is paid for" .act earlyCloseElectionRules (form% EarlyCloseElection),
  .of "close-exit" "Ceasing to be a close corporation" .act closeExitRules (form% CloseExit),
  .of "close-breach" "Close corporation: a broken condition" .act closeBreachRules (form% CloseBreach),
  .of "close-status-suit" "Close corporation: asking the court to protect the status" .claim closeStatusSuitRules (form% CloseStatusSuit),
  .of "close-transfer-refusal" "Close corporation: refusing a new holder" .act closeTransferRefusalRules (form% CloseTransferRefusal),
  .of "close-agreement" "Close corporation: agreements that bind the board" .act closeAgreementRules (form% CloseAgreement),
  .of "stockholder-management" "Close corporation: running without a board" .act stockholderManagementRules (form% StockholderManagement),
  .of "stockholder-management-duties" "Close corporation: running without a board" .duty stockholderManagementDuties (form% StockholderManagement),
  .of "provisional-director-petition" "Close corporation: provisional director for a stuck board" .claim provisionalDirectorRules (form% ProvisionalDirectorPetition),
  .of "provisional-director-removal" "Close corporation: removing a provisional director" .act provisionalDirectorRemovalRules (form% ProvisionalDirectorRemoval),
  .of "provisional-director-pay" "Close corporation: pay of a provisional director" .act provisionalDirectorPayRules (form% ProvisionalDirectorPay),
  .of "dissolution-option" "Close corporation: right to have it dissolved" .claim dissolutionOptionRules (form% DissolutionOption),
  .of "benefit-charter" "Public benefit corporation: charter" .act benefitCharterRules (form% BenefitCharter),
  .of "benefit-conversion" "Becoming a public benefit corporation" .act benefitConversionRules (form% BenefitConversion),
  .of "benefit-disclosure-duties" "Public benefit corporation: what to tell people" .duty benefitDisclosureDuties (form% BenefitDisclosure),
  .of "benefit-report-duties" "Public benefit corporation: periodic statement" .duty benefitReportDuties (form% BenefitReport),
  .of "benefit-decision" "Public benefit corporation: board decisions" .act benefitDecisionRules (form% BenefitDecision),
  .of "benefit-decision-duties" "Public benefit corporation: did the board balance the interests" .duty benefitDecisionDuties (form% BenefitDecision),
  .of "benefit-suit" "Public benefit corporation: who may sue" .claim benefitSuitRules (form% BenefitSuit),
  .of "benefit-merger" "Public benefit corporation: mergers with nonprofits" .act benefitMergerRules (form% BenefitMerger),
  .of "foreign-qualification" "Foreign company entering Delaware" .act foreignQualificationRules (form% ForeignQualification),
  .of "foreign-upkeep" "Foreign company: later filings" .act foreignUpkeepRules (form% ForeignUpkeep),
  .of "foreign-suit" "Foreign company suing" .claim foreignSuitRules (form% ForeignSuit),
  .of "trust-name" "\"Trust\" in the name" .act trustNameRules (form% TrustName),
  .of "trust-business" "Doing business as a trust company" .act trustBusinessRules (form% TrustBusiness),
  .of "trust-reports-duties" "\"Trust\" in the name: reports to the bank commissioner" .duty trustReportsDuties (form% TrustReports),
  .of "money-business" "Banking and money" .act moneyBusinessRules (form% MoneyBusiness),
  .of "subscription" "Promises to buy stock: is the buyer bound" .claim subscriptionRules (form% Subscription),
  .of "lender-rights" "Votes and records for lenders" .claim lenderRightsRules (form% LenderRights),
  .of "director-choice" "Who may be a director" .act directorChoiceRules (form% DirectorChoice)]

def everydayChecks : List Check := [
  .of "incorporators" "Who may form a corporation" .act incorporatorRules (form% Incorporators),
  .of "corporate-birth" "Did the corporation exist on a certain day" .status corporateBirthRules (form% CorporateBirth),
  .of "corporate-life" "Could the corporation still do business on a certain day" .status corporateLifeRules (form% CorporateLife),
  .of "director-resignation" "Has a director's resignation taken effect" .status directorResignationRules (form% DirectorResignation),
  .of "officer-exit" "Has an officer left office" .status officerExitRules (form% OfficerExit),
  .of "board-meeting-call" "Notice and place of a board meeting" .act (boardMeetingCallRules ++ boardMeetingCallRulings) (form% BoardMeetingCall),
  .of "board-size" "Changing the number of directors" .act (boardSizeRules ++ boardSizeRulings) (form% BoardSizeChange),
  .of "seat-filled-by-holders" "Stockholders fill a board seat" .act (seatFilledByHoldersRules ++ seatFilledByHoldersRulings) (form% SeatFilledByHolders),
  .of "empty-board" "No director left: who may ask for an election" .claim emptyBoardRules (form% EmptyBoard),
  .of "payment-record-date" "Record date for a dividend" .act paymentRecordDateRules (form% PaymentRecordDate),
  .of "court-ordered-meeting" "Quorum at a meeting ordered by the court" .act courtOrderedMeetingRules (form% CourtOrderedMeeting),
  .of "voter-standing" "Who may vote certain shares" .status voterStandingRules (form% VoterStanding),
  .of "votes-clause" "A clause that departs from one vote per share" .act votesClauseRules (form% VotesClause),
  .of "advance-claim" "Must the company pay legal costs in advance" .claim advanceClaimRules (form% AdvanceClaim),
  .of "director-insurance" "Insurance for directors and officers" .act directorInsuranceRules (form% DirectorInsurance),
  .of "exculpation-defense" "Does the charter protect from paying damages" .protection exculpationDefenseRules (form% ExculpationDefense),
  .of "benefit-good-faith" "Benefit corporation: a failure to balance is not bad faith" .protection benefitGoodFaithRules (form% BenefitGoodFaith),
  .of "control-test" "Is somebody a controlling stockholder" .status controlTestRules (form% ControlTest),
  .of "director-interest" "Is a director disinterested" .status directorInterestRules (form% DirectorInterest),
  .of "holder-as-director" "Close corporation: stockholder liable as a director" .status holderAsDirectorRules (form% HolderAsDirector),
  .of "relieved-directors" "Close corporation: directors bound by an agreement of the stockholders" .protection relievedDirectorsRules (form% RelievedDirectors),
  .of "benefit-outsider" "Benefit corporation: duty to an outsider" .status benefitOutsiderRules (form% BenefitOutsider),
  .of "act-despite-defect" "Does a contract or act stand despite a defect" .status actDespiteDefectRules (form% ActDespiteDefect),
  .of "contract-cancellation" "May a court cancel a contract that goes beyond the company's powers" .claim contractCancellationRules (form% ContractCancellation),
  .of "beyond-powers-claim" "Who pays for an act beyond the company's powers" .claim beyondPowersClaimRules (form% BeyondPowersClaim),
  .of "revived-liability" "After a revival: is only the company liable" .status revivedLiabilityRules (form% RevivedLiability),
  .of "revived-property" "After a revival: does the company still own its property" .status revivedPropertyRules (form% RevivedProperty),
  .of "claim-after-merger" "Debts, claims, property and offices of a company that merged" .claim claimAfterMergerRules (form% ClaimAfterMerger),
  .of "exists-after-merger" "Does a company still exist after a merger" .status companyAfterMergerRules (form% CompanyAfterMerger),
  .of "merger-agreement-copy" "A free copy of the merger agreement" .claim mergerAgreementCopyRules (form% MergerAgreementCopy),
  .of "charter-after-merger" "Did the merger change the charter" .status charterAfterMergerRules (form% CharterAfterMerger),
  .of "charter-after-buyout" "Setting the charter when every share is bought out" .exemption charterAfterBuyoutRules (form% CharterAfterBuyout),
  .of "plan-of-conversion-step" "Has the plan of conversion already decided this" .status (plannedStepRules .conversion) (form% PlannedStep),
  .of "plan-of-domestication-step" "Has the plan of domestication already decided this" .status (plannedStepRules .domestication) (form% PlannedStep),
  .of "lost-premium" "Collecting the profit lost when a merger fails" .claim lostPremiumRules (form% LostPremium),
  .of "merger-vote-needed" "Must these stockholders vote on the merger" .status mergerVoteNeededRules (form% MergerVoteNeeded),
  .of "asset-sale-price" "The price for all the assets" .act assetSalePriceRules (form% AssetSalePrice),
  .of "asset-sale-dropped" "Dropping an approved sale of assets" .act assetSaleDroppedRules (form% AssetSaleDropped),
  .of "interested-holder" "Is somebody an interested stockholder" .status interestedHolderRules (form% InterestedHolder),
  .of "security-offer" "Is a creditor bound to the security offered" .status securityOfferRules (form% SecurityOffer),
  .of "shortfall" "A dissolved company with too little for all creditors" .act shortfallRules (form% Shortfall),
  .of "first-board-ratified" "Ratifying the election of the first board" .act firstBoardRatifiedRules (form% FirstBoardRatified),
  .of "validity-request" "Who may ask the court about validity" .claim validityRequestRules (form% ValidityRequest),
  .of "receiver-request" "Who may ask for a receiver" .claim receiverRequestRules (form% ReceiverRequest),
  .of "electronic-signature" "Signing electronically" .act electronicSignatureRules (form% ElectronicSignature),
  .of "service-papers-duties" "Suing through the state: what the plaintiff hands in" .duty servicePapersDuties (form% ServicePapers),
  .of "service-on-successor" "Suing the successor of a Delaware corporation through the state" .act serviceOnSuccessorRules (form% ServiceOnSuccessor),
  .of "service-on-state" "Suing an unregistered corporation through the state" .claim serviceOnStateRules (form% ServiceOnState)]

def disputesChecks : List Check := [
  .of "director-holdover" "Still a director after the term is over" .status directorHoldoverRules (form% DirectorHoldover),
  .of "replacement-term" "Must a replacement director stand for election now" .status replacementTermRules (form% ReplacementTerm),
  .of "office-dispute" "Asking the court who holds an office, or how a vote came out" .claim officeDisputeRules (form% OfficeDispute),
  .of "office-papers" "A suit over an office: did the registered agent pass on the papers" .duty officePapersDuties (form% OfficePapers),
  .of "list-refused" "The voter list was refused: going to court" .claim listRefusedRules (form% ListRefused),
  .of "nonvoting-holder" "Do shares without a vote get one on this matter" .status nonvotingHolderRules (form% NonvotingHolder),
  .of "promise-to-submit" "Promising a stockholder vote whatever the board thinks later" .act promiseToSubmitRules (form% PromiseToSubmit),
  .of "costs-for-heirs" "Legal costs: claim of the heirs, or after leaving office" .claim costsForHeirsRules (form% CostsForHeirs),
  .of "cancelled-contract" "Compensation after a court cancelled a contract" .status cancelledContractRules (form% CancelledContract),
  .of "debts-after-change" "Does a company still owe old debts after a sale or change" .status debtsAfterChangeRules (form% DebtsAfterChange),
  .of "penalty-for-holders" "Can stockholders claim the payment for a failed merger" .status penaltyForHoldersRules (form% PenaltyForHolders),
  .of "creditor-compromise" "Is a creditor bound by a compromise of the others" .status creditorCompromiseRules (form% CreditorCompromise),
  .of "organization-defense" "Is \"never set up properly\" a defense" .status organizationDefenseRules (form% OrganizationDefense),
  .of "receivership-end" "Does the company get its property back from a receiver" .status receivershipEndRules (form% ReceivershipEnd)]

def sectionChecks : List Check := [
  .of "director-contribution" "A director who paid for an unlawful dividend: sharing the cost" .claim directorContributionRules (form% DirectorContribution),
  .of "director-subrogation" "A director who paid: getting money back from stockholders" .claim directorSubrogationRules (form% DirectorSubrogation),
  .of "disinterest-presumption" "Is a director of a listed company presumed disinterested" .status disinterestPresumptionRules (form% DisinterestPresumption),
  .of "controller-damages" "Is a controlling stockholder safe from paying damages" .protection controllerDamagesRules (form% ControllerDamages),
  .of "notice-time" "Was a notice given in time" .duty noticeTimeRules (form% NoticeTime),
  .of "after-form-change" "What a company keeps when it changes its form or home" .status afterFormChangeRules (form% AfterFormChange),
  .of "lost-certificate-suit" "A lost stock certificate: going to court" .claim lostCertificateSuitRules (form% LostCertificateSuit),
  .of "reissue-claim" "A claim over a replaced certificate" .claim reissueClaimRules (form% ReissueClaim),
  .of "debt-reimbursement" "Paid a debt of the company: getting it back" .claim debtReimbursementRules (form% DebtReimbursement),
  .of "wind-up-protection" "Are the directors of a dissolved company safe from its creditors" .protection windUpProtectionRules (form% WindUpProtection),
  .of "reserve-judgment" "Is the directors' judgment on what to set aside final" .protection reserveJudgmentRules (form% ReserveJudgment),
  .of "share-judgment" "Is the board's judgment on doubtful shares final" .protection shareJudgmentRules (form% ShareJudgment),
  .of "insolvency-claim" "A creditor's claim against an insolvent company" .claim insolvencyClaimRules (form% InsolvencyClaim),
  .of "claims-review-duties" "A receiver or trustee looks at the creditors' claims" .duty claimsReviewDuties (form% ClaimsReview),
  .of "proxy-access" "A stockholder's candidate in the company's proxy papers" .claim proxyAccessRules (form% ProxyAccess),
  .of "electronic-record" "Keeping records electronically" .act electronicRecordRules (form% ElectronicRecord),
  .of "paper-copy" "An electronic record asked for on paper" .duty paperCopyDuties (form% PaperCopy),
  .of "degree-granting" "Conferring academic degrees" .act degreeGrantingRules (form% DegreeGranting),
  .of "trade-school" "Running a private business or trade school" .act tradeSchoolRules (form% TradeSchool),
  .of "pledge-entry" "Must the ledger say that shares are only pledged" .duty pledgeEntryDuties (form% PledgeEntry),
  .of "foreign-report-gap" "A foreign company without annual reports" .status foreignReportGapRules (form% ForeignReportGap),
  .of "foreign-banking" "A foreign company doing banking business" .act foreignBankingRules (form% ForeignBanking),
  .of "foreign-fiduciary" "A foreign company as executor or trustee" .act foreignFiduciaryRules (form% ForeignFiduciary),
  .of "agent-succession" "The registered agent named a successor" .status agentSuccessionRules (form% AgentSuccession),
  .of "charter-revocation" "Can the court take away the charter for abuse" .claim charterRevocationRules (form% CharterRevocation),
  .of "disobeyed-order" "Disobeying a court: can a receiver be named" .claim disobeyedOrderRules (form% DisobeyedOrder),
  .of "disobeyed-writ" "Disobeying a writ: must the state act against the charter" .claim disobeyedWritRules (form% DisobeyedWrit),
  .of "bankruptcy-step" "A corporate step ordered in bankruptcy" .act bankruptcyStepRules (form% BankruptcyStep),
  .of "exempt-revival" "An exempt company gets its charter back" .act exemptRevivalRules (form% ExemptRevival),
  .of "share-seizure" "Selling a debtor's shares" .claim shareSeizureRules (form% ShareSeizure),
  .of "seized-shares-sale" "A court sells seized shares" .act seizedSharesSaleRules (form% SeizedSharesSale),
  .of "transfer-of-seized-shares" "A debtor passes on seized shares: does the transfer stand" .status transferOfSeizedSharesRules (form% TransferOfSeizedShares),
  .of "struck-restriction" "Buying shares after a sale limit was struck down" .claim struckRestrictionRules (form% StruckRestriction),
  .of "close-custodian" "A custodian for a close corporation" .claim closeCustodianRules (form% CloseCustodian),
  .of "emergency-postponement" "Moving a stockholder meeting in an emergency" .act emergencyPostponementRules (form% EmergencyPostponement),
  .of "emergency-board-meeting" "A board meeting in an emergency" .act emergencyBoardMeetingRules (form% EmergencyBoardMeeting),
  .of "emergency-conduct" "Acting under emergency bylaws: safe from liability" .protection emergencyConductRules (form% EmergencyConduct),
  .of "document-approval" "Was the document final enough when the board approved it" .act documentApprovalRules (form% DocumentApproval),
  .of "covered-deal" "Is a deal with a 15% holder a \"business combination\"" .status coveredDealRules (form% CoveredDeal),
  .of "counted-together" "Is somebody an affiliate or associate of a holder" .status countedTogetherRules (form% CountedTogether),
  .of "accidental-holder" "Crossed the 15% line by accident" .exemption accidentalHolderRules (form% AccidentalHolder),
  .of "competing-deal" "A deal that competes with a pending one" .exemption competingDealRules (form% CompetingDeal),
  .of "big-deal-notice-duties" "Telling 15% holders about a big deal" .duty bigDealNoticeDuties (form% BigDealNotice),
  .of "takeover-clauses" "Charter and bylaw clauses on §203" .act takeoverClauseRules (form% TakeoverClauses),
  .of "replaced-filing" "A state filing was refused: can a new one keep the old date" .claim replacedFilingRules (form% ReplacedFiling),
  .of "emergency-filing-date" "An emergency stopped a filing: can it keep the first date" .claim emergencyFilingDateRules (form% EmergencyFilingDate),
  .of "correction-reach" "Does a correction or an emergency filing count from the earlier day" .status correctionReachRules (form% CorrectionReach),
  .of "agent-barred" "The court barred the registered agent: was a new one named in time" .duty agentBarredDuties (form% AgentBarred),
  .of "nonstock-early-closing" "A company without stock closes before it began" .act nonstockEarlyClosingRules (form% NonstockEarlyClosing),
  .of "creditor-payments" "Paying creditors after a dissolution" .duty creditorPaymentDuties (form% CreditorPayments),
  .of "revival-election" "Electing directors to revive a company" .act revivalElectionRules (form% RevivalElection),
  .of "seizure-reply" "Answering the sheriff who seized shares" .duty seizureReplyDuties (form% SeizureReply),
  .of "seized-shares-bought" "Bought seized shares: is the buyer a stockholder" .claim seizedSharesBoughtRules (form% SeizedSharesBought),
  .of "seized-shares-dividend" "Bought seized shares: does the buyer get a dividend too" .claim seizedSharesDividendRules (form% SeizedSharesDividend),
  .of "director-not-custodian" "Close corporation: a provisional director instead of a custodian" .claim directorNotCustodianRules (form% DirectorNotCustodian),
  .of "foreign-reinstatement" "Is a foreign company back in good standing" .status foreignReinstatementRules (form% ForeignReinstatement),
  .of "emergency-move" "A foreign company moves to Delaware in an emergency" .act emergencyMoveRules (form% EmergencyMove),
  .of "emergency-dividend-hold" "After an emergency move: holding back a dividend" .act emergencyDividendHoldRules (form% EmergencyDividendHold),
  .of "emergency-return" "After an emergency move: going back home" .act emergencyReturnRules (form% EmergencyReturn),
  .of "state-paper" "What a paper for the state must say" .act paperContentRules (form% PaperContents),
  .of "member-standing" "Is somebody a member of a company without stock" .status memberStandingRules (form% MemberStanding),
  .of "membership-duties" "Membership of a company without stock" .duty membershipDuties (form% MembershipSetup),
  .of "member-vote" "A vote of the members of a company without stock" .act memberVoteRules (form% MemberVote),
  .of "member-proxy" "A member of a company without stock votes by proxy" .act memberProxyRules (form% MemberProxy),
  .of "member-record-date" "Which members count for a meeting" .act memberRecordDateRules (form% MemberRecordDate),
  .of "member-election" "Members elect the governing body" .act memberElectionRules (form% MemberElection),
  .of "missed-member-election" "The members' election was not held on its day" .duty missedMemberElectionDuties (form% MissedMemberElection),
  .of "member-election-suit" "A member asks the court to order an election" .claim memberElectionSuitRules (form% MemberElectionSuit),
  .of "ordered-member-election" "Quorum at an election of members that a court ordered" .act orderedMemberElectionRules (form% OrderedMemberElection)]

/-- Matters that only courts settle. -/
def rulingChecks : List Check := [
  .of "creditor-suit" "A creditor sues the directors over their duties" .claim creditorSuitRulings (form% CreditorSuit),
  .of "costs-of-claiming" "The costs of suing to be paid for legal costs" .claim costsOfClaimingRulings (form% CostsOfClaiming)]

def checks : List Check :=
  coreChecks ++ companyChecks ++ laterChecks ++ everydayChecks ++ disputesChecks ++ sectionChecks ++ rulingChecks

def Check.word (c : Check) : Verdict → String
  | .valid => c.kind.words.1
  | .defective _ => c.kind.words.2
  | .deferToCounsel _ => "open"

/-- The answer as JSON. Each open point names the unknown facts that its rule uses. -/
def Check.answer (c : Check) (unknown : List String) (v : Verdict) : Json :=
  let (ids, status) := match v with
    | .valid => ([], "")
    | .defective ids => (ids, "not met")
    | .deferToCounsel ids => (ids, "to settle")
  let source (c : Cite) : String × Json := if c.isRuling then ("ruling", c.label) else ("section", s!"{c.sec}{c.para}")
  let reasons := ((c.rules.zip c.ignored).filter (fun (e, _) => ids.contains e.id)).map fun (e, ignored) =>
    let needs := if status = "to settle" then unknown.filter fun path => !ignoresAll ignored [placeOf c.places path] else []
    Json.mkObj <| [("rule", (e.id : Json)), ("status", status), ("requirement", e.summary), source e.cite, ("quote", e.cite.quote)] ++
      if needs.isEmpty then [] else [("needs", toJson needs)]
  Json.mkObj <| [("check", (c.name : Json)), ("answer", c.word v), ("rules_checked", c.rules.length), ("reasons", .arr reasons.toArray)] ++
    match v with
    | .defective _ => [("meaning", c.kind.noMeans)]
    | .deferToCounsel _ => [("meaning", "No rule is broken, but the points listed need a fact or a judgment.")]
    | .valid => [("meaning", "Every rule checked is met. Contracts, fairness, tax and securities law are not checked.")]

/-- The answers of several versions of the facts, as one: the answer they share, or "open". -/
def Check.joint (c : Check) (vs : List Verdict) : String :=
  match (vs.map c.word).eraseDups with | [w] => w | _ => "open"

/-- Run facts that may contain `one_of` or `"unknown"`: every version with its verdict. At most 1,000, and 100 for the unknown facts. -/
def Check.runAll (c : Check) (facts : Json) : Except String (List (List (String × Json) × Verdict)) := do
  let versions ← spread "" facts
  versions.flatMapM fun (used, j) => (c.form.expand (min 100 (1000 / versions.length)) j).mapM fun f =>
    return (used ++ f.tried, ← c.run f.hidden f.facts)

/-- The paths of the unknown facts. -/
def Check.unknown (c : Check) (facts : Json) : Except String (List String) := do
  return ((← spread "" facts).flatMap fun (_, j) => (c.form.unknown j).map (·.path)).eraseDups

/-- The optional facts that were left blank and what the rules read instead. Each one that is true or false is tried both ways, alone:
if the answer would change, that is said too. The effect of a missing number or date is not tried. -/
def Check.notGiven (c : Check) (facts : Json) (word : String) : List Json :=
  (c.form.leftBlank facts).map fun b =>
    let tries := if b.isBool then [true, false].filterMap fun (x : Bool) => do
        let w ← (return c.joint ((← c.runAll (b.fill (.bool x))).map (·.2)) : Except String String).toOption
        if w = word then none else some (s!"answer_if_{x}", (w : Json))
      else []
    Json.mkObj <| [("fact", (b.path : Json)), ("read_as", b.readAs)] ++ tries ++ if tries.isEmpty then [] else [("means", (b.doc : Json))]

/-- The answer for facts known only in part. If every version gives the same answer, that is the answer. If not, it is open, and the
rules listed are those that some version does not meet. -/
def Check.answerAll (c : Check) (unknown : List String) (all : List (List (String × Json) × Verdict)) : Json :=
  let words := (all.map (c.word ·.2)).eraseDups
  let open_ := all.flatMap fun (_, v) => match v with | .valid => [] | .defective ids | .deferToCounsel ids => ids
  let base := match words, all with
    | [_], (_, v) :: _ => c.answer unknown v
    | _, _ => (c.answer unknown (.deferToCounsel open_)).setObjVal! "meaning" <|
        if unknown.isEmpty then "The answer depends on a fact that is known only in part." else "The answer depends on a fact that nobody knows."
  base.setObjVal! "versions" <| .arr <| (words.map fun w =>
    let those := all.filter (c.word ·.2 = w)
    Json.mkObj [("answer", w), ("count", those.length), ("first", Json.mkObj ((those.head?.map (·.1)).getD [])),
      ("last", Json.mkObj ((those.getLast?.map (·.1)).getD []))]).toArray

/-- Run one check by name. -/
def runCheck (name : String) (facts : Json) : Except String Json := do
  let some c := checks.find? (·.name = name) | throw s!"no check called \"{name}\"; see lake exe check --list"
  let all ← c.runAll facts
  let unknown ← c.unknown facts
  let answer := match all with | [([], v)] => c.answer unknown v | all => c.answerAll unknown all
  return answer.setObjVal! "not_given" (.arr (c.notGiven facts (c.joint (all.map (·.2)))).toArray)

-- An answer that rests on a blank says so.
#guard match runCheck "name-hold" (Json.mkObj [("reserved", "2026-01-01"), ("neededOn", "2026-02-01"), ("applicant", "founder"),
    ("applicationComplete", true), ("renewedBySameApplicant", true), ("usedBy", "applicant"), ("cancelled", "never")]) with
  | .ok j => (j.getObjValD "not_given").compress = "[{\"fact\":\"renewals\",\"read_as\":[]}]"
  | .error _ => false

-- A fact known only in part: two directors choose, one voted yes, and nobody knows how the other voted.
def halfKnown (yes : Json) : String :=
  match runCheck "vacancy-fill" (Json.mkObj [("classSeat", true), ("otherwiseProvided", false), ("electorsInOffice", (2 : Nat)), ("yes", yes)]) with
  | .ok j => (j.getObjValD "answer").compress ++ (j.getObjValD "versions").compress
  | .error e => e
def oneOf (j : Json) : Json := Json.mkObj [("one_of", j)]
def range (a b : Json) : Json := oneOf (Json.mkObj [("from", a), ("to", b)])
#guard halfKnown (oneOf (.arr #[(1 : Nat), (2 : Nat)])) =
  "\"open\"[{\"answer\":\"no\",\"count\":1,\"first\":{\"yes\":1},\"last\":{\"yes\":1}},{\"answer\":\"yes\",\"count\":1,\"first\":{\"yes\":2},\"last\":{\"yes\":2}}]"
#guard halfKnown (range (0 : Nat) (1 : Nat)) = "\"no\"[{\"answer\":\"no\",\"count\":2,\"first\":{\"yes\":0},\"last\":{\"yes\":1}}]"
#guard halfKnown (2 : Nat) = "\"yes\"null"
#guard halfKnown (oneOf (.arr #[])) = "one_of: no value given"
#guard halfKnown (range (2 : Nat) (1 : Nat)) = "one_of: \"to\" comes before \"from\""
#guard halfKnown (range (0 : Nat) (5000 : Nat)) = "one_of: more than 1000 values"
#guard halfKnown (oneOf (2 : Nat)) = "one_of: expected a list of values, or {\"from\": ..., \"to\": ...} with two dates or two whole numbers"

#guard (checks.map (·.name)).eraseDups.length = checks.length

end GovLean
