/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S4a` (`batch 8`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S4a
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB8_row494 : runPackBatchH 202 580 95 5 494 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row499 : runPackBatchH 202 580 95 5 499 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row504 : runPackBatchH 202 580 95 5 504 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row509 : runPackBatchH 202 580 95 5 509 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row514 : runPackBatchH 202 580 95 5 514 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row519 : runPackBatchH 202 580 95 3 519 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB8_group494 : runPackBatchH 202 580 95 28 494 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 494 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 494 tabLT_M1 pb_M1 grPackB8_row494 (Frontier580RowSplit.pack 202 580 95 5 5 499 tabLT_M1 pb_M1 grPackB8_row499 grPackB8_row504)) (Frontier580RowSplit.pack 202 580 95 5 8 509 tabLT_M1 pb_M1 grPackB8_row509 (Frontier580RowSplit.pack 202 580 95 5 3 514 tabLT_M1 pb_M1 grPackB8_row514 grPackB8_row519)))
private theorem grDotB8_row494 : runDotBatchH 202 580 580 95 190 5 494 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row499 : runDotBatchH 202 580 580 95 190 5 499 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row504 : runDotBatchH 202 580 580 95 190 5 504 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row509 : runDotBatchH 202 580 580 95 190 5 509 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row514 : runDotBatchH 202 580 580 95 190 5 514 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row519 : runDotBatchH 202 580 580 95 190 3 519 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB8_group494 : runDotBatchH 202 580 580 95 190 28 494 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 494 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 494 pb_M1 tabL_M1 tabGram_M1 grDotB8_row494 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 499 pb_M1 tabL_M1 tabGram_M1 grDotB8_row499 grDotB8_row504)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 509 pb_M1 tabL_M1 tabGram_M1 grDotB8_row509 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 514 pb_M1 tabL_M1 tabGram_M1 grDotB8_row514 grDotB8_row519)))
end DistinctChol_M1_S4a
