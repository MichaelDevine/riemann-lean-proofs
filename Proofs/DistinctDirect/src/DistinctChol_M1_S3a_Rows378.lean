/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S3a` (`batch 6`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S3a
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB6_row378 : runPackBatchH 202 580 95 5 378 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row383 : runPackBatchH 202 580 95 5 383 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row388 : runPackBatchH 202 580 95 5 388 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row393 : runPackBatchH 202 580 95 5 393 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row398 : runPackBatchH 202 580 95 5 398 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB6_row403 : runPackBatchH 202 580 95 3 403 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB6_group378 : runPackBatchH 202 580 95 28 378 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 378 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 378 tabLT_M1 pb_M1 grPackB6_row378 (Frontier580RowSplit.pack 202 580 95 5 5 383 tabLT_M1 pb_M1 grPackB6_row383 grPackB6_row388)) (Frontier580RowSplit.pack 202 580 95 5 8 393 tabLT_M1 pb_M1 grPackB6_row393 (Frontier580RowSplit.pack 202 580 95 5 3 398 tabLT_M1 pb_M1 grPackB6_row398 grPackB6_row403)))
private theorem grDotB6_row378 : runDotBatchH 202 580 580 95 190 5 378 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row383 : runDotBatchH 202 580 580 95 190 5 383 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row388 : runDotBatchH 202 580 580 95 190 5 388 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row393 : runDotBatchH 202 580 580 95 190 5 393 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row398 : runDotBatchH 202 580 580 95 190 5 398 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB6_row403 : runDotBatchH 202 580 580 95 190 3 403 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB6_group378 : runDotBatchH 202 580 580 95 190 28 378 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 378 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 378 pb_M1 tabL_M1 tabGram_M1 grDotB6_row378 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 383 pb_M1 tabL_M1 tabGram_M1 grDotB6_row383 grDotB6_row388)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 393 pb_M1 tabL_M1 tabGram_M1 grDotB6_row393 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 398 pb_M1 tabL_M1 tabGram_M1 grDotB6_row398 grDotB6_row403)))
end DistinctChol_M1_S3a
