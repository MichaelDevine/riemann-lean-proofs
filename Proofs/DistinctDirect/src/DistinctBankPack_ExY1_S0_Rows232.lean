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

private theorem yzPackB4_row232 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 232 5 = true := by decide +kernel
private theorem yzPackB4_row237 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 237 5 = true := by decide +kernel
private theorem yzPackB4_row242 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 242 5 = true := by decide +kernel
private theorem yzPackB4_row247 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 247 5 = true := by decide +kernel
private theorem yzPackB4_row252 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 252 5 = true := by decide +kernel
private theorem yzPackB4_row257 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 257 5 = true := by decide +kernel
private theorem yzPackB4_row262 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 262 5 = true := by decide +kernel
private theorem yzPackB4_row267 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 267 5 = true := by decide +kernel
private theorem yzPackB4_row272 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 272 5 = true := by decide +kernel
private theorem yzPackB4_row277 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 277 5 = true := by decide +kernel
private theorem yzPackB4_row282 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 282 5 = true := by decide +kernel
private theorem yzPackB4_row287 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 287 3 = true := by decide +kernel
theorem yzPackB4 : runBatch 232 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 232 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 232 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 232 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 232 5 10 yzPackB4_row232 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 237 5 5 yzPackB4_row237 yzPackB4_row242)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 247 5 10 yzPackB4_row247 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 252 5 5 yzPackB4_row252 yzPackB4_row257))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 262 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 262 5 10 yzPackB4_row262 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 267 5 5 yzPackB4_row267 yzPackB4_row272)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 277 5 8 yzPackB4_row277 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 282 5 3 yzPackB4_row282 yzPackB4_row287))))
end DistinctBankPack_ExY1_S0
