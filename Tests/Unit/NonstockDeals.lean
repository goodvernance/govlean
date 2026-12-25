import Tests.Unit.Deals
import GovLean.US.DE.DGCL.NonstockDeals

/-! # Sales and conversions of corporations without stock: controls and boundaries. All facts here are invented. -/

namespace GovLean.Tests.NonstockDeals
open GovLean GovLean.US.DE GovLean.Tests.Deals

/-- 100 members, of whom 51 approved. -/
def members (yes : Nat) (m : Meeting := twentyDays) : DealVote :=
  { route := .meeting m, electorate := ⟨100, yes, 0, 0⟩, nonvotingNotified := true }
def signed (forbidden : Bool) : DealVote := { bySigning forbidden with electorate := ⟨100, 51, 0, 0⟩ }
def oddBoard : BoardAct := { goodBoard with form := .meeting 1 1, quorum := some (.atLeast 1 5) }

/-- A club sells its only building. -/
def clubSale : NonstockAssetSale := { sale := { wholeSale with vote := some (members 51) }, membersVote := true }
def saleWith (v : Option DealVote) : NonstockAssetSale := { clubSale with sale := { clubSale.sale with vote := v } }
example : check nonstockAssetSaleRules clubSale = .valid := by decide
example : check nonstockAssetSaleRules (saleWith (members 50)) = .defective ["271a.members"] := by decide
example : check nonstockAssetSaleRules (saleWith none) = .defective ["271a.members"] := by decide
example : check nonstockAssetSaleRules (saleWith (members 51 nineteenDays)) = .defective ["271a.twenty-days"] := by decide
example : check nonstockAssetSaleRules (saleWith (signed false)) = .valid := by decide
example : check nonstockAssetSaleRules (saleWith (signed true)) = .defective ["228b.permitted"] := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with substantiallyAll := none, vote := none } } =
    .deferToCounsel ["271a.members"] := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with substantiallyAll := some false, vote := none } } = .valid := by decide
/-- §222 counts at most 60 days of notice for stockholders. It does not apply to members. -/
example : check nonstockAssetSaleRules (saleWith (members 51 { twentyDays with noticeGiven := .ymd 2026 2 1 })) = .valid := by decide
/-- Nobody but the governing body has a vote. -/
example : check nonstockAssetSaleRules { saleWith none with membersVote := false } = .deferToCounsel ["271a.no-voting-members"] := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with substantiallyAll := some false, vote := none }, membersVote := false } =
    .valid := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with board := badBoard } } = .defective ["141b.vote"] := by decide
/-- One of five is a quorum only if the charter of a nonstock corporation says so. -/
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with board := oddBoard } } = .deferToCounsel ["141j.quorum"] := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with board := { oddBoard with quorum := some (.atLeast 1 3), form := .meeting 2 2 } } } =
    .valid := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with board := badBoard }, charterDiffers := some true } =
    .deferToCounsel ["141j.charter"] := by decide
example : check nonstockAssetSaleRules { clubSale with sale := { clubSale.sale with board := badBoard }, charterDiffers := none } =
    .deferToCounsel ["141b.vote", "141j.charter"] := by decide

/-- A club becomes an LLC of another state. -/
def clubToLLC : NonstockConversion := { exit := { toLLC with vote := some (members 51) }, keepsCharity := some true }
def convertWith (v : Option DealVote) : NonstockConversion := { clubToLLC with exit := { clubToLLC.exit with vote := v } }
example : check nonstockConversionRules clubToLLC = .valid := by decide
example : check nonstockConversionRules (convertWith (members 50)) = .defective ["266b.vote"] := by decide
example : check nonstockConversionRules (convertWith none) = .defective ["266b.vote"] := by decide
example : check nonstockConversionRules (convertWith (members 51 nineteenDays)) = .defective ["266b.twenty-days"] := by decide
example : check nonstockConversionRules (convertWith (signed false)) = .valid := by decide
example : check nonstockConversionRules (convertWith (signed true)) = .defective ["228b.permitted"] := by decide
example : check nonstockConversionRules { clubToLLC with exit := { clubToLLC.exit with sharesIssued := false } } = .deferToCounsel ["266b.members"] := by decide
example : check nonstockConversionRules { clubToLLC with keepsCharity := some false } = .defective ["266j.charity"] := by decide
example : check nonstockConversionRules { clubToLLC with keepsCharity := none } = .deferToCounsel ["266j.charity"] := by decide
example : check nonstockConversionRules { clubToLLC with exit := { clubToLLC.exit with board := oddBoard } } = .deferToCounsel ["141j.quorum"] := by decide
example : check nonstockConversionRules { clubToLLC with exit := { clubToLLC.exit with board := badBoard } } = .defective ["141b.vote"] := by decide
example : check nonstockConversionRules { clubToLLC with charterDiffers := none } = .deferToCounsel ["141j.charter"] := by decide

end GovLean.Tests.NonstockDeals
