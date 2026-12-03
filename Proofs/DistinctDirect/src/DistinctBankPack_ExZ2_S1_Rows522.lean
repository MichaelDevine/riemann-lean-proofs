/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Radix-`2^144` bank packing shard `DistinctBankPack_ExZ2_S1` (`m = 2`). Apache-2.0. -/
import DistinctBankData_ExZ2
import DistinctBankRows
set_option Elab.async false
namespace DistinctBankPack_ExZ2_S1
open DistinctBankData_ExZ2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem yzPackB9_row522 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 522 5 = true := by decide +kernel
private theorem yzPackB9_row527 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 527 5 = true := by decide +kernel
private theorem yzPackB9_row532 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 532 5 = true := by decide +kernel
private theorem yzPackB9_row537 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 537 5 = true := by decide +kernel
private theorem yzPackB9_row542 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 542 5 = true := by decide +kernel
private theorem yzPackB9_row547 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 547 5 = true := by decide +kernel
private theorem yzPackB9_row552 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 552 5 = true := by decide +kernel
private theorem yzPackB9_row557 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 557 5 = true := by decide +kernel
private theorem yzPackB9_row562 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 562 5 = true := by decide +kernel
private theorem yzPackB9_row567 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 567 5 = true := by decide +kernel
private theorem yzPackB9_row572 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 572 5 = true := by decide +kernel
private theorem yzPackB9_row577 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 577 3 = true := by decide +kernel
theorem yzPackB9 : runBatch 522 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 522 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 522 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 522 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 522 5 10 yzPackB9_row522 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 527 5 5 yzPackB9_row527 yzPackB9_row532)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 537 5 10 yzPackB9_row537 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 542 5 5 yzPackB9_row542 yzPackB9_row547))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 552 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 552 5 10 yzPackB9_row552 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 557 5 5 yzPackB9_row557 yzPackB9_row562)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 567 5 8 yzPackB9_row567 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 572 5 3 yzPackB9_row572 yzPackB9_row577))))
end DistinctBankPack_ExZ2_S1
