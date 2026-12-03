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

private theorem yzPackB3_row174 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 174 5 = true := by decide +kernel
private theorem yzPackB3_row179 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 179 5 = true := by decide +kernel
private theorem yzPackB3_row184 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 184 5 = true := by decide +kernel
private theorem yzPackB3_row189 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 189 5 = true := by decide +kernel
private theorem yzPackB3_row194 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 194 5 = true := by decide +kernel
private theorem yzPackB3_row199 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 199 5 = true := by decide +kernel
private theorem yzPackB3_row204 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 204 5 = true := by decide +kernel
private theorem yzPackB3_row209 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 209 5 = true := by decide +kernel
private theorem yzPackB3_row214 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 214 5 = true := by decide +kernel
private theorem yzPackB3_row219 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 219 5 = true := by decide +kernel
private theorem yzPackB3_row224 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 224 5 = true := by decide +kernel
private theorem yzPackB3_row229 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 229 3 = true := by decide +kernel
theorem yzPackB3 : runBatch 174 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 174 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 174 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 174 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 174 5 10 yzPackB3_row174 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 179 5 5 yzPackB3_row179 yzPackB3_row184)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 189 5 10 yzPackB3_row189 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 194 5 5 yzPackB3_row194 yzPackB3_row199))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 204 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 204 5 10 yzPackB3_row204 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 209 5 5 yzPackB3_row209 yzPackB3_row214)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 219 5 8 yzPackB3_row219 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 224 5 3 yzPackB3_row224 yzPackB3_row229))))
end DistinctBankPack_ExY1_S0
