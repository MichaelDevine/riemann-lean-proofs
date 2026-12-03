/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S3b
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB7_row436 : runPackBatchH 202 580 95 5 436 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row441 : runPackBatchH 202 580 95 5 441 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row446 : runPackBatchH 202 580 95 5 446 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row451 : runPackBatchH 202 580 95 5 451 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row456 : runPackBatchH 202 580 95 5 456 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row461 : runPackBatchH 202 580 95 3 461 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB7_group436 : runPackBatchH 202 580 95 28 436 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 436 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 436 tabLT_M1 pb_M1 grPackB7_row436 (Frontier580RowSplit.pack 202 580 95 5 5 441 tabLT_M1 pb_M1 grPackB7_row441 grPackB7_row446)) (Frontier580RowSplit.pack 202 580 95 5 8 451 tabLT_M1 pb_M1 grPackB7_row451 (Frontier580RowSplit.pack 202 580 95 5 3 456 tabLT_M1 pb_M1 grPackB7_row456 grPackB7_row461)))
private theorem grDotB7_row436 : runDotBatchH 202 580 580 95 190 5 436 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row441 : runDotBatchH 202 580 580 95 190 5 441 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row446 : runDotBatchH 202 580 580 95 190 5 446 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row451 : runDotBatchH 202 580 580 95 190 5 451 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row456 : runDotBatchH 202 580 580 95 190 5 456 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row461 : runDotBatchH 202 580 580 95 190 3 461 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB7_group436 : runDotBatchH 202 580 580 95 190 28 436 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 436 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 436 pb_M1 tabL_M1 tabGram_M1 grDotB7_row436 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 441 pb_M1 tabL_M1 tabGram_M1 grDotB7_row441 grDotB7_row446)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 451 pb_M1 tabL_M1 tabGram_M1 grDotB7_row451 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 456 pb_M1 tabL_M1 tabGram_M1 grDotB7_row456 grDotB7_row461)))
end DistinctChol_M1_S3b
