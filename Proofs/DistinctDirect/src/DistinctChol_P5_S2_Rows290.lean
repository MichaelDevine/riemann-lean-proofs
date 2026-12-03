/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S2
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB5_row290 : runPackBatchH 206 580 97 5 290 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB5_row295 : runPackBatchH 206 580 97 5 295 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB5_row300 : runPackBatchH 206 580 97 5 300 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB5_row305 : runPackBatchH 206 580 97 5 305 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB5_row310 : runPackBatchH 206 580 97 5 310 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB5_row315 : runPackBatchH 206 580 97 5 315 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB5_group290 : runPackBatchH 206 580 97 30 290 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 290 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 290 tabLT_P5 pb_P5 grPackB5_row290 (Frontier580RowSplit.pack 206 580 97 5 5 295 tabLT_P5 pb_P5 grPackB5_row295 grPackB5_row300)) (Frontier580RowSplit.pack 206 580 97 5 10 305 tabLT_P5 pb_P5 grPackB5_row305 (Frontier580RowSplit.pack 206 580 97 5 5 310 tabLT_P5 pb_P5 grPackB5_row310 grPackB5_row315)))
private theorem grDotB5_row290 : runDotBatchH 206 580 580 97 193 5 290 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB5_row295 : runDotBatchH 206 580 580 97 193 5 295 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB5_row300 : runDotBatchH 206 580 580 97 193 5 300 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB5_row305 : runDotBatchH 206 580 580 97 193 5 305 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB5_row310 : runDotBatchH 206 580 580 97 193 5 310 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB5_row315 : runDotBatchH 206 580 580 97 193 5 315 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB5_group290 : runDotBatchH 206 580 580 97 193 30 290 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 290 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 290 pb_P5 tabL_P5 tabGram_P5 grDotB5_row290 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 295 pb_P5 tabL_P5 tabGram_P5 grDotB5_row295 grDotB5_row300)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 305 pb_P5 tabL_P5 tabGram_P5 grDotB5_row305 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 310 pb_P5 tabL_P5 tabGram_P5 grDotB5_row310 grDotB5_row315)))
end DistinctChol_P5_S2
