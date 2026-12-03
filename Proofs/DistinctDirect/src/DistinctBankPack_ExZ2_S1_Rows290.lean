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

private theorem yzPackB5_row290 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 290 5 = true := by decide +kernel
private theorem yzPackB5_row295 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 295 5 = true := by decide +kernel
private theorem yzPackB5_row300 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 300 5 = true := by decide +kernel
private theorem yzPackB5_row305 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 305 5 = true := by decide +kernel
private theorem yzPackB5_row310 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 310 5 = true := by decide +kernel
private theorem yzPackB5_row315 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 315 5 = true := by decide +kernel
private theorem yzPackB5_row320 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 320 5 = true := by decide +kernel
private theorem yzPackB5_row325 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 325 5 = true := by decide +kernel
private theorem yzPackB5_row330 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 330 5 = true := by decide +kernel
private theorem yzPackB5_row335 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 335 5 = true := by decide +kernel
private theorem yzPackB5_row340 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 340 5 = true := by decide +kernel
private theorem yzPackB5_row345 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 345 3 = true := by decide +kernel
theorem yzPackB5 : runBatch 290 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 290 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 290 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 290 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 290 5 10 yzPackB5_row290 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 295 5 5 yzPackB5_row295 yzPackB5_row300)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 305 5 10 yzPackB5_row305 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 310 5 5 yzPackB5_row310 yzPackB5_row315))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 320 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 320 5 10 yzPackB5_row320 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 325 5 5 yzPackB5_row325 yzPackB5_row330)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 335 5 8 yzPackB5_row335 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 340 5 3 yzPackB5_row340 yzPackB5_row345))))
end DistinctBankPack_ExZ2_S1
