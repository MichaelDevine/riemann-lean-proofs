/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Radix-`2^144` bank packing shard `DistinctBankPack_ExY1_S0` (`m = 1`). Apache-2.0. -/
import DistinctBankData_ExY1
import DistinctBankRows
set_option Elab.async false
namespace DistinctBankPack_ExY1_S0
open DistinctBankData_ExY1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem yzPackB2_row116 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 116 5 = true := by decide +kernel
private theorem yzPackB2_row121 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 121 5 = true := by decide +kernel
private theorem yzPackB2_row126 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 126 5 = true := by decide +kernel
private theorem yzPackB2_row131 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 131 5 = true := by decide +kernel
private theorem yzPackB2_row136 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 136 5 = true := by decide +kernel
private theorem yzPackB2_row141 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 141 5 = true := by decide +kernel
private theorem yzPackB2_row146 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 146 5 = true := by decide +kernel
private theorem yzPackB2_row151 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 151 5 = true := by decide +kernel
private theorem yzPackB2_row156 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 156 5 = true := by decide +kernel
private theorem yzPackB2_row161 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 161 5 = true := by decide +kernel
private theorem yzPackB2_row166 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 166 5 = true := by decide +kernel
private theorem yzPackB2_row171 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 171 3 = true := by decide +kernel
theorem yzPackB2 : runBatch 116 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 116 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 116 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 116 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 116 5 10 yzPackB2_row116 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 121 5 5 yzPackB2_row121 yzPackB2_row126)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 131 5 10 yzPackB2_row131 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 136 5 5 yzPackB2_row136 yzPackB2_row141))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 146 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 146 5 10 yzPackB2_row146 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 151 5 5 yzPackB2_row151 yzPackB2_row156)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 161 5 8 yzPackB2_row161 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 166 5 3 yzPackB2_row166 yzPackB2_row171))))
end DistinctBankPack_ExY1_S0
