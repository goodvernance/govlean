# (rule id, what the mutant does, file, text to find exactly once, replacement)
[
 ("271a.members", "asked even if no member has a vote", "GovLean/US/DE/DGCL/NonstockDeals.lean", "(·.membersVote = true),\n  -- The section", "(fun _ => True),\n  -- The section"),
 ("271a.members", "the vote of the members is not checked", "GovLean/US/DE/DGCL/NonstockDeals.lean", "|>.on NonstockAssetSale.sale).when (·.membersVote = true)", "|>.on NonstockAssetSale.sale).when (fun _ => False)"),
 ("271a.no-voting-members", "without voting members the governing body surely sells alone", "GovLean/US/DE/DGCL/NonstockDeals.lean", "(·.sale.voteNeeded = some false)", "(fun _ => True)"),
 ("271a.no-voting-members", "asked even if §271 asks for no vote", "GovLean/US/DE/DGCL/NonstockDeals.lean", "(·.sale.voteNeeded = some false)", "(fun _ => False)"),
 ("271a.no-voting-members", "asked even if members vote", "GovLean/US/DE/DGCL/NonstockDeals.lean", "    (·.membersVote = false)\n]", "    (fun _ => True)\n]"),
 ("141j.charter", "a charter with rules of its own is ignored", "GovLean/US/DE/DGCL/NonstockDeals.lean", "this section shall apply to such a corporation\")\n    \"The charter does not say that the governing body decides in another way than a board.\" (·.2.map (!·))", "this section shall apply to such a corporation\")\n    \"The charter does not say that the governing body decides in another way than a board.\" (fun _ => some true)"),
 ("141j.charter", "the rules on boards bind whatever the charter says", "GovLean/US/DE/DGCL/NonstockDeals.lean", "(r.on fun b => { act := b.1 }).whenKnown (·.2.map (!·))", "(r.on fun b => { act := b.1 })"),
 ("composition", "the governing body is not checked in a sale", "GovLean/US/DE/DGCL/NonstockDeals.lean", "  nonstockBoardRules.map (fun r => (r.on fun s => (s.sale.board, s.charterDiffers)).whenKnown (·.sale.boardNeeded)) ++\n", ""),
 ("composition", "the consents of the members are not checked in a sale", "GovLean/US/DE/DGCL/NonstockDeals.lean", "  memberVoteForm.map (fun r => (r.onSome fun s => s.sale.vote).whenKnown (·.sale.voteMatters)) ++\n", ""),
 ("composition", "the other rules on a sale of the assets are left out", "GovLean/US/DE/DGCL/NonstockDeals.lean", "nonstockAssetSaleCore ++ (assetSaleCore.drop 1).map (·.on NonstockAssetSale.sale)", "nonstockAssetSaleCore"),
 ("composition", "the governing body is not checked in a conversion", "GovLean/US/DE/DGCL/NonstockDeals.lean", "  nonstockBoardRules.map (·.on fun c => (c.exit.board, c.charterDiffers)) ++ memberVoteForm", "  memberVoteForm"),
 ("composition", "the consents of the members are not checked in a conversion", "GovLean/US/DE/DGCL/NonstockDeals.lean", " ++ memberVoteForm.map (·.onSome (·.exit.neededVote)) ++\n", " ++\n"),
 ("composition", "the rules on a conversion are left out", "GovLean/US/DE/DGCL/NonstockDeals.lean", "  (exitCore .conversion).map (·.on NonstockConversion.exit) ++ nonstockConversionCore", "  nonstockConversionCore"),
 ("266j.charity", "a charity may lose its status", "GovLean/US/DE/DGCL/NonstockDeals.lean", "(·.keepsCharity)", "(fun _ => some true)"),
 ("266b.members", "without voting members nothing is asked", "GovLean/US/DE/DGCL/NonstockDeals.lean", "(·.exit.sharesIssued = true)", "(fun _ => True)"),
]
