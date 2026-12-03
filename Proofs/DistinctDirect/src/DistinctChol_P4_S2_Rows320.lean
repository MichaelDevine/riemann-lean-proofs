/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P4_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P4
namespace DistinctChol_P4_S2
open Frontier580ProductHelper DistinctCholData_P4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB5_row320 : runPackBatchH 206 580 97 5 320 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB5_row325 : runPackBatchH 206 580 97 5 325 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB5_row330 : runPackBatchH 206 580 97 5 330 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB5_row335 : runPackBatchH 206 580 97 5 335 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB5_row340 : runPackBatchH 206 580 97 5 340 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB5_row345 : runPackBatchH 206 580 97 3 345 tabLT_P4 pb_P4 = true := by decide +kernel
theorem grPackB5_group320 : runPackBatchH 206 580 97 28 320 tabLT_P4 pb_P4 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 320 tabLT_P4 pb_P4 (Frontier580RowSplit.pack 206 580 97 5 10 320 tabLT_P4 pb_P4 grPackB5_row320 (Frontier580RowSplit.pack 206 580 97 5 5 325 tabLT_P4 pb_P4 grPackB5_row325 grPackB5_row330)) (Frontier580RowSplit.pack 206 580 97 5 8 335 tabLT_P4 pb_P4 grPackB5_row335 (Frontier580RowSplit.pack 206 580 97 5 3 340 tabLT_P4 pb_P4 grPackB5_row340 grPackB5_row345)))
private theorem grDotB5_row320 : runDotBatchH 206 580 580 97 193 5 320 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB5_row325 : runDotBatchH 206 580 580 97 193 5 325 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB5_row330 : runDotBatchH 206 580 580 97 193 5 330 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB5_row335 : runDotBatchH 206 580 580 97 193 5 335 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB5_row340 : runDotBatchH 206 580 580 97 193 5 340 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB5_row345 : runDotBatchH 206 580 580 97 193 3 345 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
theorem grDotB5_group320 : runDotBatchH 206 580 580 97 193 28 320 pb_P4 tabL_P4 tabGram_P4 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 320 pb_P4 tabL_P4 tabGram_P4 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 320 pb_P4 tabL_P4 tabGram_P4 grDotB5_row320 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 325 pb_P4 tabL_P4 tabGram_P4 grDotB5_row325 grDotB5_row330)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 335 pb_P4 tabL_P4 tabGram_P4 grDotB5_row335 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 340 pb_P4 tabL_P4 tabGram_P4 grDotB5_row340 grDotB5_row345)))
end DistinctChol_P4_S2
