/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S2
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB4_row262 : runPackBatchH 202 580 95 5 262 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row267 : runPackBatchH 202 580 95 5 267 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row272 : runPackBatchH 202 580 95 5 272 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row277 : runPackBatchH 202 580 95 5 277 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row282 : runPackBatchH 202 580 95 5 282 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB4_row287 : runPackBatchH 202 580 95 3 287 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB4_group262 : runPackBatchH 202 580 95 28 262 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 262 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 262 tabLT_M1 pb_M1 grPackB4_row262 (Frontier580RowSplit.pack 202 580 95 5 5 267 tabLT_M1 pb_M1 grPackB4_row267 grPackB4_row272)) (Frontier580RowSplit.pack 202 580 95 5 8 277 tabLT_M1 pb_M1 grPackB4_row277 (Frontier580RowSplit.pack 202 580 95 5 3 282 tabLT_M1 pb_M1 grPackB4_row282 grPackB4_row287)))
private theorem grDotB4_row262 : runDotBatchH 202 580 580 95 190 5 262 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row267 : runDotBatchH 202 580 580 95 190 5 267 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row272 : runDotBatchH 202 580 580 95 190 5 272 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row277 : runDotBatchH 202 580 580 95 190 5 277 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row282 : runDotBatchH 202 580 580 95 190 5 282 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB4_row287 : runDotBatchH 202 580 580 95 190 3 287 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB4_group262 : runDotBatchH 202 580 580 95 190 28 262 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 262 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 262 pb_M1 tabL_M1 tabGram_M1 grDotB4_row262 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 267 pb_M1 tabL_M1 tabGram_M1 grDotB4_row267 grDotB4_row272)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 277 pb_M1 tabL_M1 tabGram_M1 grDotB4_row277 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 282 pb_M1 tabL_M1 tabGram_M1 grDotB4_row282 grDotB4_row287)))
end DistinctChol_M1_S2
