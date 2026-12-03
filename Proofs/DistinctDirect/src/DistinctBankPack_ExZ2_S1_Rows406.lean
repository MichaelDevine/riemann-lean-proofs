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

private theorem yzPackB7_row406 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 406 5 = true := by decide +kernel
private theorem yzPackB7_row411 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 411 5 = true := by decide +kernel
private theorem yzPackB7_row416 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 416 5 = true := by decide +kernel
private theorem yzPackB7_row421 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 421 5 = true := by decide +kernel
private theorem yzPackB7_row426 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 426 5 = true := by decide +kernel
private theorem yzPackB7_row431 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 431 5 = true := by decide +kernel
private theorem yzPackB7_row436 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 436 5 = true := by decide +kernel
private theorem yzPackB7_row441 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 441 5 = true := by decide +kernel
private theorem yzPackB7_row446 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 446 5 = true := by decide +kernel
private theorem yzPackB7_row451 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 451 5 = true := by decide +kernel
private theorem yzPackB7_row456 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 456 5 = true := by decide +kernel
private theorem yzPackB7_row461 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 461 3 = true := by decide +kernel
theorem yzPackB7 : runBatch 406 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 406 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 406 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 406 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 406 5 10 yzPackB7_row406 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 411 5 5 yzPackB7_row411 yzPackB7_row416)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 421 5 10 yzPackB7_row421 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 426 5 5 yzPackB7_row426 yzPackB7_row431))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 436 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 436 5 10 yzPackB7_row436 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 441 5 5 yzPackB7_row441 yzPackB7_row446)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 451 5 8 yzPackB7_row451 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 456 5 3 yzPackB7_row456 yzPackB7_row461))))
end DistinctBankPack_ExZ2_S1
