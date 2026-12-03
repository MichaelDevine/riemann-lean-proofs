/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S1
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB3_row204 : runPackBatchH 202 580 95 5 204 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row209 : runPackBatchH 202 580 95 5 209 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row214 : runPackBatchH 202 580 95 5 214 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row219 : runPackBatchH 202 580 95 5 219 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row224 : runPackBatchH 202 580 95 5 224 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row229 : runPackBatchH 202 580 95 3 229 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB3_group204 : runPackBatchH 202 580 95 28 204 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 204 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 204 tabLT_M1 pb_M1 grPackB3_row204 (Frontier580RowSplit.pack 202 580 95 5 5 209 tabLT_M1 pb_M1 grPackB3_row209 grPackB3_row214)) (Frontier580RowSplit.pack 202 580 95 5 8 219 tabLT_M1 pb_M1 grPackB3_row219 (Frontier580RowSplit.pack 202 580 95 5 3 224 tabLT_M1 pb_M1 grPackB3_row224 grPackB3_row229)))
private theorem grDotB3_row204 : runDotBatchH 202 580 580 95 190 5 204 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row209 : runDotBatchH 202 580 580 95 190 5 209 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row214 : runDotBatchH 202 580 580 95 190 5 214 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row219 : runDotBatchH 202 580 580 95 190 5 219 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row224 : runDotBatchH 202 580 580 95 190 5 224 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row229 : runDotBatchH 202 580 580 95 190 3 229 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB3_group204 : runDotBatchH 202 580 580 95 190 28 204 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 204 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 204 pb_M1 tabL_M1 tabGram_M1 grDotB3_row204 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 209 pb_M1 tabL_M1 tabGram_M1 grDotB3_row209 grDotB3_row214)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 219 pb_M1 tabL_M1 tabGram_M1 grDotB3_row219 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 224 pb_M1 tabL_M1 tabGram_M1 grDotB3_row224 grDotB3_row229)))
end DistinctChol_M1_S1
