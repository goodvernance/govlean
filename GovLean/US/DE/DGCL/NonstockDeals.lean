import GovLean.US.DE.DGCL.Deals
import GovLean.US.DE.DGCL.Governance

/-!
# §§266, 271 for corporations without stock

A nonstock corporation has members, and a "governing body" in place of a board. §114(a) reads §266 that way, §271(a) names the members itself. The rules on
stockholder meetings (§§213, 222) do not apply to members (§§114(b)(2), 215(a)). For a merger see `nonstock-merger`.
-/

namespace GovLean.US.DE

/-- §141(j): the governing body decides as in `governing-body-act`, unless the charter has other rules. The second fact says whether it has.
Who set a quorum of less than a third is not asked, so that is open. -/
def nonstockBoardRules : List (Rule (BoardAct × Option Bool)) :=
  governingBodyRules.map (fun r => (r.on fun b => { act := b.1 }).whenKnown (·.2.map (!·))) ++ [
  .confirmed "141j.charter" (dgcl "141" "(j)" "Except as may be otherwise provided by the certificate of incorporation, this section shall apply to such a corporation")
    "The charter does not say that the governing body decides in another way than a board." (·.2.map (!·))]

/-- The members' consent in writing. The rules on meetings do not apply to them. -/
def memberVoteForm : List (Rule DealVote) := memberConsentRules.map (·.onSome (·.route.consent?))

/-! ## §271(a): selling the assets -/

/-- In `sale`, read "governing body" for the board and "members" for stockholders. For the votes count members, not votes: all who may elect the governing
body, and any others whom the charter or the bylaws let vote on such a sale. -/
structure NonstockAssetSale where
  sale : AssetSale
  /-- Some members may elect the governing body or vote on the sale. -/
  membersVote : Bool
  /-- The charter says that the governing body decides in another way than a board. A smaller quorum is no such rule: enter it with the board. -/
  charterDiffers : Option Bool := some false
deriving DecidableEq, Repr

def nonstockAssetSaleCore : List (Rule NonstockAssetSale) := [
  ({ assetSaleCore[0] with
      id := "271a.members"
      cite := dgcl "271" "(a)"
        "by a majority of the members having the right to vote for the election of the members of the governing body and any other members entitled to vote thereon under the certificate of incorporation or the bylaws of such corporation"
      summary := "More than half of all members with a vote approved the sale, not just of those who came, or §271 does not ask for their vote." }
    |>.on NonstockAssetSale.sale).when (·.membersVote = true),
  -- The section has no words for this case, as §276(a) has for a dissolution.
  (Rule.split "271a.no-voting-members" (dgcl "271" "(a)" "if the corporation is a nonstock corporation, by a majority of the members having the right to vote")
    "If no member has a vote, the law does not say who approves a sale of all the assets, besides the governing body." (·.sale.voteNeeded = some false)).when
    (·.membersVote = false)
]

example : (assetSaleCore.map (·.id))[0]? = some "271a.vote" := by decide

def nonstockAssetSaleRules : List (Rule NonstockAssetSale) :=
  nonstockBoardRules.map (fun r => (r.on fun s => (s.sale.board, s.charterDiffers)).whenKnown (·.sale.boardNeeded)) ++
  memberVoteForm.map (fun r => (r.onSome fun s => s.sale.vote).whenKnown (·.sale.voteMatters)) ++
  nonstockAssetSaleCore ++ (assetSaleCore.drop 1).map (·.on NonstockAssetSale.sale)

/-! ## §266: conversion -/

/-- In `exit`, read "governing body" for the board, "members" for stockholders, and "there are members with a vote" for issued stock. -/
structure NonstockConversion where
  exit : Exit
  /-- The corporation is no charity (a nonprofit that is exempt from tax under §501(c)(3) of the tax code, §114(d)(1)), or it keeps its charitable status in full after the conversion. -/
  keepsCharity : Option Bool
  /-- The charter says that the governing body decides in another way than a board. A smaller quorum is no such rule: enter it with the board. -/
  charterDiffers : Option Bool := some false
deriving DecidableEq, Repr

def nonstockConversionCore : List (Rule NonstockConversion) := [
  .attested "266j.charity" (dgcl "266" "(j)" "if the charitable status of such charitable nonstock corporation would thereby be lost or impaired")
    "The conversion does not cost a charity its charitable status." (·.keepsCharity),
  -- §266(i) needs no vote before the first stock is issued. It does not speak of members who have no vote.
  .split "266b.members" (dgcl "114" "(a)(1)" "All references to stockholders of the corporation shall be deemed to refer to members of the corporation")
    "There are members with a vote, who take the place of the stockholders. If there are none, the law does not say who approves." (·.exit.sharesIssued = true)
]

def nonstockConversionRules : List (Rule NonstockConversion) :=
  nonstockBoardRules.map (·.on fun c => (c.exit.board, c.charterDiffers)) ++ memberVoteForm.map (·.onSome (·.exit.neededVote)) ++
  (exitCore .conversion).map (·.on NonstockConversion.exit) ++ nonstockConversionCore

end GovLean.US.DE
