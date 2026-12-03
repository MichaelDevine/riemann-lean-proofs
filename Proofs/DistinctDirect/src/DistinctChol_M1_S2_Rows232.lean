/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S2
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB4_row232 : runPackBatchH 202 580 95 5 232 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row237 : runPackBatchH 202 580 95 5 237 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row242 : runPackBatchH 202 580 95 5 242 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row247 : runPackBatchH 202 580 95 5 247 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row252 : runPackBatchH 202 580 95 5 252 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row257 : runPackBatchH 202 580 95 5 257 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB4_group232 : runPackBatchH 202 580 95 30 232 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 232 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 232 tabLT_M1 pb_M1 grPackB4_row232 (Frontier580RowSplit.pack 202 580 95 5 5 237 tabLT_M1 pb_M1 grPackB4_row237 grPackB4_row242)) (Frontier580RowSplit.pack 202 580 95 5 10 247 tabLT_M1 pb_M1 grPackB4_row247 (Frontier580RowSplit.pack 202 580 95 5 5 252 tabLT_M1 pb_M1 grPackB4_row252 grPackB4_row257)))
private theorem grDotB4_row232 : runDotBatchH 202 580 580 95 190 5 232 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row237 : runDotBatchH 202 580 580 95 190 5 237 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row242 : runDotBatchH 202 580 580 95 190 5 242 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row247 : runDotBatchH 202 580 580 95 190 5 247 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row252 : runDotBatchH 202 580 580 95 190 5 252 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row257 : runDotBatchH 202 580 580 95 190 5 257 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB4_group232 : runDotBatchH 202 580 580 95 190 30 232 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 232 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 232 pb_M1 tabL_M1 tabGram_M1 grDotB4_row232 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 237 pb_M1 tabL_M1 tabGram_M1 grDotB4_row237 grDotB4_row242)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 247 pb_M1 tabL_M1 tabGram_M1 grDotB4_row247 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 252 pb_M1 tabL_M1 tabGram_M1 grDotB4_row252 grDotB4_row257)))
end DistinctChol_M1_S2
