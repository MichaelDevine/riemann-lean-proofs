/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
namespace DistinctChol_P3_S2
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB4_row262 : runPackBatchH 206 580 97 5 262 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB4_row267 : runPackBatchH 206 580 97 5 267 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB4_row272 : runPackBatchH 206 580 97 5 272 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB4_row277 : runPackBatchH 206 580 97 5 277 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB4_row282 : runPackBatchH 206 580 97 5 282 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB4_row287 : runPackBatchH 206 580 97 3 287 tabLT_P3 pb_P3 = true := by decide +kernel
theorem grPackB4_group262 : runPackBatchH 206 580 97 28 262 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 262 tabLT_P3 pb_P3 (Frontier580RowSplit.pack 206 580 97 5 10 262 tabLT_P3 pb_P3 grPackB4_row262 (Frontier580RowSplit.pack 206 580 97 5 5 267 tabLT_P3 pb_P3 grPackB4_row267 grPackB4_row272)) (Frontier580RowSplit.pack 206 580 97 5 8 277 tabLT_P3 pb_P3 grPackB4_row277 (Frontier580RowSplit.pack 206 580 97 5 3 282 tabLT_P3 pb_P3 grPackB4_row282 grPackB4_row287)))
private theorem grDotB4_row262 : runDotBatchH 206 580 580 97 193 5 262 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB4_row267 : runDotBatchH 206 580 580 97 193 5 267 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB4_row272 : runDotBatchH 206 580 580 97 193 5 272 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB4_row277 : runDotBatchH 206 580 580 97 193 5 277 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB4_row282 : runDotBatchH 206 580 580 97 193 5 282 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB4_row287 : runDotBatchH 206 580 580 97 193 3 287 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
theorem grDotB4_group262 : runDotBatchH 206 580 580 97 193 28 262 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 262 pb_P3 tabL_P3 tabGram_P3 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 262 pb_P3 tabL_P3 tabGram_P3 grDotB4_row262 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 267 pb_P3 tabL_P3 tabGram_P3 grDotB4_row267 grDotB4_row272)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 277 pb_P3 tabL_P3 tabGram_P3 grDotB4_row277 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 282 pb_P3 tabL_P3 tabGram_P3 grDotB4_row282 grDotB4_row287)))
end DistinctChol_P3_S2
