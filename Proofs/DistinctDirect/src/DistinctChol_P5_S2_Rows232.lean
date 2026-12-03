/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S2
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB4_row232 : runPackBatchH 206 580 97 5 232 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB4_row237 : runPackBatchH 206 580 97 5 237 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB4_row242 : runPackBatchH 206 580 97 5 242 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB4_row247 : runPackBatchH 206 580 97 5 247 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB4_row252 : runPackBatchH 206 580 97 5 252 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB4_row257 : runPackBatchH 206 580 97 5 257 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB4_group232 : runPackBatchH 206 580 97 30 232 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 232 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 232 tabLT_P5 pb_P5 grPackB4_row232 (Frontier580RowSplit.pack 206 580 97 5 5 237 tabLT_P5 pb_P5 grPackB4_row237 grPackB4_row242)) (Frontier580RowSplit.pack 206 580 97 5 10 247 tabLT_P5 pb_P5 grPackB4_row247 (Frontier580RowSplit.pack 206 580 97 5 5 252 tabLT_P5 pb_P5 grPackB4_row252 grPackB4_row257)))
private theorem grDotB4_row232 : runDotBatchH 206 580 580 97 193 5 232 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB4_row237 : runDotBatchH 206 580 580 97 193 5 237 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB4_row242 : runDotBatchH 206 580 580 97 193 5 242 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB4_row247 : runDotBatchH 206 580 580 97 193 5 247 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB4_row252 : runDotBatchH 206 580 580 97 193 5 252 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB4_row257 : runDotBatchH 206 580 580 97 193 5 257 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB4_group232 : runDotBatchH 206 580 580 97 193 30 232 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 232 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 232 pb_P5 tabL_P5 tabGram_P5 grDotB4_row232 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 237 pb_P5 tabL_P5 tabGram_P5 grDotB4_row237 grDotB4_row242)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 247 pb_P5 tabL_P5 tabGram_P5 grDotB4_row247 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 252 pb_P5 tabL_P5 tabGram_P5 grDotB4_row252 grDotB4_row257)))
end DistinctChol_P5_S2
