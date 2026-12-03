/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S1
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB3_row204 : runPackBatchH 206 580 97 5 204 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB3_row209 : runPackBatchH 206 580 97 5 209 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB3_row214 : runPackBatchH 206 580 97 5 214 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB3_row219 : runPackBatchH 206 580 97 5 219 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB3_row224 : runPackBatchH 206 580 97 5 224 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB3_row229 : runPackBatchH 206 580 97 3 229 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB3_group204 : runPackBatchH 206 580 97 28 204 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 204 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 204 tabLT_P5 pb_P5 grPackB3_row204 (Frontier580RowSplit.pack 206 580 97 5 5 209 tabLT_P5 pb_P5 grPackB3_row209 grPackB3_row214)) (Frontier580RowSplit.pack 206 580 97 5 8 219 tabLT_P5 pb_P5 grPackB3_row219 (Frontier580RowSplit.pack 206 580 97 5 3 224 tabLT_P5 pb_P5 grPackB3_row224 grPackB3_row229)))
private theorem grDotB3_row204 : runDotBatchH 206 580 580 97 193 5 204 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB3_row209 : runDotBatchH 206 580 580 97 193 5 209 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB3_row214 : runDotBatchH 206 580 580 97 193 5 214 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB3_row219 : runDotBatchH 206 580 580 97 193 5 219 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB3_row224 : runDotBatchH 206 580 580 97 193 5 224 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB3_row229 : runDotBatchH 206 580 580 97 193 3 229 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB3_group204 : runDotBatchH 206 580 580 97 193 28 204 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 204 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 204 pb_P5 tabL_P5 tabGram_P5 grDotB3_row204 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 209 pb_P5 tabL_P5 tabGram_P5 grDotB3_row209 grDotB3_row214)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 219 pb_P5 tabL_P5 tabGram_P5 grDotB3_row219 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 224 pb_P5 tabL_P5 tabGram_P5 grDotB3_row224 grDotB3_row229)))
end DistinctChol_P5_S1
