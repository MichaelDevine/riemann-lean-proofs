/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S2
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB5_row290 : runPackBatchH 202 580 95 5 290 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row295 : runPackBatchH 202 580 95 5 295 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row300 : runPackBatchH 202 580 95 5 300 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row305 : runPackBatchH 202 580 95 5 305 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row310 : runPackBatchH 202 580 95 5 310 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB5_row315 : runPackBatchH 202 580 95 5 315 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB5_group290 : runPackBatchH 202 580 95 30 290 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 290 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 290 tabLT_M1 pb_M1 grPackB5_row290 (Frontier580RowSplit.pack 202 580 95 5 5 295 tabLT_M1 pb_M1 grPackB5_row295 grPackB5_row300)) (Frontier580RowSplit.pack 202 580 95 5 10 305 tabLT_M1 pb_M1 grPackB5_row305 (Frontier580RowSplit.pack 202 580 95 5 5 310 tabLT_M1 pb_M1 grPackB5_row310 grPackB5_row315)))
private theorem grDotB5_row290 : runDotBatchH 202 580 580 95 190 5 290 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row295 : runDotBatchH 202 580 580 95 190 5 295 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row300 : runDotBatchH 202 580 580 95 190 5 300 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row305 : runDotBatchH 202 580 580 95 190 5 305 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row310 : runDotBatchH 202 580 580 95 190 5 310 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB5_row315 : runDotBatchH 202 580 580 95 190 5 315 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB5_group290 : runDotBatchH 202 580 580 95 190 30 290 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 290 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 290 pb_M1 tabL_M1 tabGram_M1 grDotB5_row290 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 295 pb_M1 tabL_M1 tabGram_M1 grDotB5_row295 grDotB5_row300)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 305 pb_M1 tabL_M1 tabGram_M1 grDotB5_row305 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 310 pb_M1 tabL_M1 tabGram_M1 grDotB5_row310 grDotB5_row315)))
end DistinctChol_M1_S2
