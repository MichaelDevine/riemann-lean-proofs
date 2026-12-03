/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Radix-`2^144` bank packing shard `DistinctBankPack_ExY1_S1` (`m = 1`). Apache-2.0. -/
import DistinctBankData_ExY1
import DistinctBankRows
set_option Elab.async false
namespace DistinctBankPack_ExY1_S1
open DistinctBankData_ExY1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem yzPackB8_row464 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 464 5 = true := by decide +kernel
private theorem yzPackB8_row469 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 469 5 = true := by decide +kernel
private theorem yzPackB8_row474 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 474 5 = true := by decide +kernel
private theorem yzPackB8_row479 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 479 5 = true := by decide +kernel
private theorem yzPackB8_row484 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 484 5 = true := by decide +kernel
private theorem yzPackB8_row489 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 489 5 = true := by decide +kernel
private theorem yzPackB8_row494 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 494 5 = true := by decide +kernel
private theorem yzPackB8_row499 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 499 5 = true := by decide +kernel
private theorem yzPackB8_row504 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 504 5 = true := by decide +kernel
private theorem yzPackB8_row509 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 509 5 = true := by decide +kernel
private theorem yzPackB8_row514 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 514 5 = true := by decide +kernel
private theorem yzPackB8_row519 : DistinctBankRows.window (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 519 3 = true := by decide +kernel
theorem yzPackB8 : runBatch 464 58 = true :=
  (DistinctBankRows.full_eq (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 464 58).trans (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 464 30 28 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 464 15 15 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 464 5 10 yzPackB8_row464 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 469 5 5 yzPackB8_row469 yzPackB8_row474)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 479 5 10 yzPackB8_row479 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 484 5 5 yzPackB8_row484 yzPackB8_row489))) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 494 15 13 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 494 5 10 yzPackB8_row494 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 499 5 5 yzPackB8_row499 yzPackB8_row504)) (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 509 5 8 yzPackB8_row509 (DistinctBankRows.join (2 ^ 141) FrontierPriceVB4.xVec.toList (fastSumCols6 allCols) sym_ExY1.toList 514 5 3 yzPackB8_row514 yzPackB8_row519))))
end DistinctBankPack_ExY1_S1
