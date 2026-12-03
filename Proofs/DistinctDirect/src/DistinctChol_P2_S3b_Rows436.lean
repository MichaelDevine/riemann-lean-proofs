/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P2_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P2
namespace DistinctChol_P2_S3b
open Frontier580ProductHelper DistinctCholData_P2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB7_row436 : runPackBatchH 206 580 97 5 436 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB7_row441 : runPackBatchH 206 580 97 5 441 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB7_row446 : runPackBatchH 206 580 97 5 446 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB7_row451 : runPackBatchH 206 580 97 5 451 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB7_row456 : runPackBatchH 206 580 97 5 456 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB7_row461 : runPackBatchH 206 580 97 3 461 tabLT_P2 pb_P2 = true := by decide +kernel
theorem grPackB7_group436 : runPackBatchH 206 580 97 28 436 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 436 tabLT_P2 pb_P2 (Frontier580RowSplit.pack 206 580 97 5 10 436 tabLT_P2 pb_P2 grPackB7_row436 (Frontier580RowSplit.pack 206 580 97 5 5 441 tabLT_P2 pb_P2 grPackB7_row441 grPackB7_row446)) (Frontier580RowSplit.pack 206 580 97 5 8 451 tabLT_P2 pb_P2 grPackB7_row451 (Frontier580RowSplit.pack 206 580 97 5 3 456 tabLT_P2 pb_P2 grPackB7_row456 grPackB7_row461)))
private theorem grDotB7_row436 : runDotBatchH 206 580 580 97 193 5 436 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB7_row441 : runDotBatchH 206 580 580 97 193 5 441 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB7_row446 : runDotBatchH 206 580 580 97 193 5 446 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB7_row451 : runDotBatchH 206 580 580 97 193 5 451 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB7_row456 : runDotBatchH 206 580 580 97 193 5 456 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB7_row461 : runDotBatchH 206 580 580 97 193 3 461 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
theorem grDotB7_group436 : runDotBatchH 206 580 580 97 193 28 436 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 436 pb_P2 tabL_P2 tabGram_P2 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 436 pb_P2 tabL_P2 tabGram_P2 grDotB7_row436 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 441 pb_P2 tabL_P2 tabGram_P2 grDotB7_row441 grDotB7_row446)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 451 pb_P2 tabL_P2 tabGram_P2 grDotB7_row451 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 456 pb_P2 tabL_P2 tabGram_P2 grDotB7_row456 grDotB7_row461)))
end DistinctChol_P2_S3b
