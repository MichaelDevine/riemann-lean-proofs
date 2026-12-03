/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S2
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB5_row320 : runPackBatchH 202 580 95 5 320 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row325 : runPackBatchH 202 580 95 5 325 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row330 : runPackBatchH 202 580 95 5 330 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row335 : runPackBatchH 202 580 95 5 335 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row340 : runPackBatchH 202 580 95 5 340 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row345 : runPackBatchH 202 580 95 3 345 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB5_group320 : runPackBatchH 202 580 95 28 320 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 320 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 320 tabLT_M1 pb_M1 grPackB5_row320 (Frontier580RowSplit.pack 202 580 95 5 5 325 tabLT_M1 pb_M1 grPackB5_row325 grPackB5_row330)) (Frontier580RowSplit.pack 202 580 95 5 8 335 tabLT_M1 pb_M1 grPackB5_row335 (Frontier580RowSplit.pack 202 580 95 5 3 340 tabLT_M1 pb_M1 grPackB5_row340 grPackB5_row345)))
private theorem grDotB5_row320 : runDotBatchH 202 580 580 95 190 5 320 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row325 : runDotBatchH 202 580 580 95 190 5 325 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row330 : runDotBatchH 202 580 580 95 190 5 330 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row335 : runDotBatchH 202 580 580 95 190 5 335 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row340 : runDotBatchH 202 580 580 95 190 5 340 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row345 : runDotBatchH 202 580 580 95 190 3 345 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB5_group320 : runDotBatchH 202 580 580 95 190 28 320 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 320 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 320 pb_M1 tabL_M1 tabGram_M1 grDotB5_row320 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 325 pb_M1 tabL_M1 tabGram_M1 grDotB5_row325 grDotB5_row330)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 335 pb_M1 tabL_M1 tabGram_M1 grDotB5_row335 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 340 pb_M1 tabL_M1 tabGram_M1 grDotB5_row340 grDotB5_row345)))
end DistinctChol_M1_S2
