/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Radix-`2^144` bank packing shard `DistinctBankPack_ExZ2_S0` (`m = 2`). Apache-2.0. -/
import DistinctBankData_ExZ2
import DistinctBankRows
set_option Elab.async false
namespace DistinctBankPack_ExZ2_S0
open DistinctBankData_ExZ2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem yzPackB0_row0 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 0 5 = true := by decide +kernel
private theorem yzPackB0_row5 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 5 5 = true := by decide +kernel
private theorem yzPackB0_row10 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 10 5 = true := by decide +kernel
private theorem yzPackB0_row15 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 15 5 = true := by decide +kernel
private theorem yzPackB0_row20 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 20 5 = true := by decide +kernel
private theorem yzPackB0_row25 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 25 5 = true := by decide +kernel
private theorem yzPackB0_row30 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 30 5 = true := by decide +kernel
private theorem yzPackB0_row35 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 35 5 = true := by decide +kernel
private theorem yzPackB0_row40 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 40 5 = true := by decide +kernel
private theorem yzPackB0_row45 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 45 5 = true := by decide +kernel
private theorem yzPackB0_row50 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 50 5 = true := by decide +kernel
private theorem yzPackB0_row55 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 55 3 = true := by decide +kernel
theorem yzPackB0 : runBatch 0 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 0 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 0 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 0 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 0 5 10 yzPackB0_row0 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 5 5 5 yzPackB0_row5 yzPackB0_row10)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 15 5 10 yzPackB0_row15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 20 5 5 yzPackB0_row20 yzPackB0_row25))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 30 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 30 5 10 yzPackB0_row30 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 35 5 5 yzPackB0_row35 yzPackB0_row40)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 45 5 8 yzPackB0_row45 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 50 5 3 yzPackB0_row50 yzPackB0_row55))))
end DistinctBankPack_ExZ2_S0
