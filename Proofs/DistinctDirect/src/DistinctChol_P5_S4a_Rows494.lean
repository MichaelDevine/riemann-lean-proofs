/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S4a` (`batch 8`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S4a
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB8_row494 : runPackBatchH 206 580 97 5 494 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row499 : runPackBatchH 206 580 97 5 499 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row504 : runPackBatchH 206 580 97 5 504 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row509 : runPackBatchH 206 580 97 5 509 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row514 : runPackBatchH 206 580 97 5 514 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row519 : runPackBatchH 206 580 97 3 519 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB8_group494 : runPackBatchH 206 580 97 28 494 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 494 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 494 tabLT_P5 pb_P5 grPackB8_row494 (Frontier580RowSplit.pack 206 580 97 5 5 499 tabLT_P5 pb_P5 grPackB8_row499 grPackB8_row504)) (Frontier580RowSplit.pack 206 580 97 5 8 509 tabLT_P5 pb_P5 grPackB8_row509 (Frontier580RowSplit.pack 206 580 97 5 3 514 tabLT_P5 pb_P5 grPackB8_row514 grPackB8_row519)))
private theorem grDotB8_row494 : runDotBatchH 206 580 580 97 193 5 494 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row499 : runDotBatchH 206 580 580 97 193 5 499 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row504 : runDotBatchH 206 580 580 97 193 5 504 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row509 : runDotBatchH 206 580 580 97 193 5 509 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row514 : runDotBatchH 206 580 580 97 193 5 514 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row519 : runDotBatchH 206 580 580 97 193 3 519 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB8_group494 : runDotBatchH 206 580 580 97 193 28 494 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 494 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 494 pb_P5 tabL_P5 tabGram_P5 grDotB8_row494 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 499 pb_P5 tabL_P5 tabGram_P5 grDotB8_row499 grDotB8_row504)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 509 pb_P5 tabL_P5 tabGram_P5 grDotB8_row509 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 514 pb_P5 tabL_P5 tabGram_P5 grDotB8_row514 grDotB8_row519)))
end DistinctChol_P5_S4a
