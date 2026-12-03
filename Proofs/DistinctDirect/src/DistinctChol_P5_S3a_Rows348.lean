/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S3a` (`batch 6`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S3a
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB6_row348 : runPackBatchH 206 580 97 5 348 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB6_row353 : runPackBatchH 206 580 97 5 353 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB6_row358 : runPackBatchH 206 580 97 5 358 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB6_row363 : runPackBatchH 206 580 97 5 363 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB6_row368 : runPackBatchH 206 580 97 5 368 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB6_row373 : runPackBatchH 206 580 97 5 373 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB6_group348 : runPackBatchH 206 580 97 30 348 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 348 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 348 tabLT_P5 pb_P5 grPackB6_row348 (Frontier580RowSplit.pack 206 580 97 5 5 353 tabLT_P5 pb_P5 grPackB6_row353 grPackB6_row358)) (Frontier580RowSplit.pack 206 580 97 5 10 363 tabLT_P5 pb_P5 grPackB6_row363 (Frontier580RowSplit.pack 206 580 97 5 5 368 tabLT_P5 pb_P5 grPackB6_row368 grPackB6_row373)))
private theorem grDotB6_row348 : runDotBatchH 206 580 580 97 193 5 348 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB6_row353 : runDotBatchH 206 580 580 97 193 5 353 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB6_row358 : runDotBatchH 206 580 580 97 193 5 358 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB6_row363 : runDotBatchH 206 580 580 97 193 5 363 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB6_row368 : runDotBatchH 206 580 580 97 193 5 368 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB6_row373 : runDotBatchH 206 580 580 97 193 5 373 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB6_group348 : runDotBatchH 206 580 580 97 193 30 348 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 348 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 348 pb_P5 tabL_P5 tabGram_P5 grDotB6_row348 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 353 pb_P5 tabL_P5 tabGram_P5 grDotB6_row353 grDotB6_row358)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 363 pb_P5 tabL_P5 tabGram_P5 grDotB6_row363 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 368 pb_P5 tabL_P5 tabGram_P5 grDotB6_row368 grDotB6_row373)))
end DistinctChol_P5_S3a
