/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S3a` (`batch 6`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S3a
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB6_row348 : runPackBatchH 202 580 95 5 348 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row353 : runPackBatchH 202 580 95 5 353 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row358 : runPackBatchH 202 580 95 5 358 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row363 : runPackBatchH 202 580 95 5 363 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row368 : runPackBatchH 202 580 95 5 368 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row373 : runPackBatchH 202 580 95 5 373 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB6_group348 : runPackBatchH 202 580 95 30 348 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 348 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 348 tabLT_M1 pb_M1 grPackB6_row348 (Frontier580RowSplit.pack 202 580 95 5 5 353 tabLT_M1 pb_M1 grPackB6_row353 grPackB6_row358)) (Frontier580RowSplit.pack 202 580 95 5 10 363 tabLT_M1 pb_M1 grPackB6_row363 (Frontier580RowSplit.pack 202 580 95 5 5 368 tabLT_M1 pb_M1 grPackB6_row368 grPackB6_row373)))
private theorem grDotB6_row348 : runDotBatchH 202 580 580 95 190 5 348 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row353 : runDotBatchH 202 580 580 95 190 5 353 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row358 : runDotBatchH 202 580 580 95 190 5 358 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row363 : runDotBatchH 202 580 580 95 190 5 363 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row368 : runDotBatchH 202 580 580 95 190 5 368 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row373 : runDotBatchH 202 580 580 95 190 5 373 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB6_group348 : runDotBatchH 202 580 580 95 190 30 348 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 348 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 348 pb_M1 tabL_M1 tabGram_M1 grDotB6_row348 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 353 pb_M1 tabL_M1 tabGram_M1 grDotB6_row353 grDotB6_row358)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 363 pb_M1 tabL_M1 tabGram_M1 grDotB6_row363 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 368 pb_M1 tabL_M1 tabGram_M1 grDotB6_row368 grDotB6_row373)))
end DistinctChol_M1_S3a
