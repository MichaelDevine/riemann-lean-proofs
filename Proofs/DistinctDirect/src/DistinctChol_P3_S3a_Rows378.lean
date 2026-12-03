/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S3a` (`batch 6`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
namespace DistinctChol_P3_S3a
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB6_row378 : runPackBatchH 206 580 97 5 378 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB6_row383 : runPackBatchH 206 580 97 5 383 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB6_row388 : runPackBatchH 206 580 97 5 388 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB6_row393 : runPackBatchH 206 580 97 5 393 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB6_row398 : runPackBatchH 206 580 97 5 398 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB6_row403 : runPackBatchH 206 580 97 3 403 tabLT_P3 pb_P3 = true := by decide +kernel
theorem grPackB6_group378 : runPackBatchH 206 580 97 28 378 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 378 tabLT_P3 pb_P3 (Frontier580RowSplit.pack 206 580 97 5 10 378 tabLT_P3 pb_P3 grPackB6_row378 (Frontier580RowSplit.pack 206 580 97 5 5 383 tabLT_P3 pb_P3 grPackB6_row383 grPackB6_row388)) (Frontier580RowSplit.pack 206 580 97 5 8 393 tabLT_P3 pb_P3 grPackB6_row393 (Frontier580RowSplit.pack 206 580 97 5 3 398 tabLT_P3 pb_P3 grPackB6_row398 grPackB6_row403)))
private theorem grDotB6_row378 : runDotBatchH 206 580 580 97 193 5 378 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB6_row383 : runDotBatchH 206 580 580 97 193 5 383 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB6_row388 : runDotBatchH 206 580 580 97 193 5 388 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB6_row393 : runDotBatchH 206 580 580 97 193 5 393 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB6_row398 : runDotBatchH 206 580 580 97 193 5 398 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB6_row403 : runDotBatchH 206 580 580 97 193 3 403 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
theorem grDotB6_group378 : runDotBatchH 206 580 580 97 193 28 378 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 378 pb_P3 tabL_P3 tabGram_P3 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 378 pb_P3 tabL_P3 tabGram_P3 grDotB6_row378 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 383 pb_P3 tabL_P3 tabGram_P3 grDotB6_row383 grDotB6_row388)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 393 pb_P3 tabL_P3 tabGram_P3 grDotB6_row393 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 398 pb_P3 tabL_P3 tabGram_P3 grDotB6_row398 grDotB6_row403)))
end DistinctChol_P3_S3a
