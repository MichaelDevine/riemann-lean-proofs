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

private theorem yzPackB6_row348 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 348 5 = true := by decide +kernel
private theorem yzPackB6_row353 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 353 5 = true := by decide +kernel
private theorem yzPackB6_row358 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 358 5 = true := by decide +kernel
private theorem yzPackB6_row363 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 363 5 = true := by decide +kernel
private theorem yzPackB6_row368 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 368 5 = true := by decide +kernel
private theorem yzPackB6_row373 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 373 5 = true := by decide +kernel
private theorem yzPackB6_row378 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 378 5 = true := by decide +kernel
private theorem yzPackB6_row383 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 383 5 = true := by decide +kernel
private theorem yzPackB6_row388 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 388 5 = true := by decide +kernel
private theorem yzPackB6_row393 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 393 5 = true := by decide +kernel
private theorem yzPackB6_row398 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 398 5 = true := by decide +kernel
private theorem yzPackB6_row403 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 403 3 = true := by decide +kernel
theorem yzPackB6 : runBatch 348 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 348 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 348 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 348 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 348 5 10 yzPackB6_row348 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 353 5 5 yzPackB6_row353 yzPackB6_row358)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 363 5 10 yzPackB6_row363 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 368 5 5 yzPackB6_row368 yzPackB6_row373))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 378 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 378 5 10 yzPackB6_row378 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 383 5 5 yzPackB6_row383 yzPackB6_row388)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 393 5 8 yzPackB6_row393 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExZ2.toList 398 5 3 yzPackB6_row398 yzPackB6_row403))))
end DistinctBankPack_ExZ2_S1
