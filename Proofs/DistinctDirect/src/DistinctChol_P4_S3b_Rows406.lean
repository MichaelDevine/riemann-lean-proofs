/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P4_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P4
namespace DistinctChol_P4_S3b
open Frontier580ProductHelper DistinctCholData_P4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB7_row406 : runPackBatchH 206 580 97 5 406 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB7_row411 : runPackBatchH 206 580 97 5 411 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB7_row416 : runPackBatchH 206 580 97 5 416 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB7_row421 : runPackBatchH 206 580 97 5 421 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB7_row426 : runPackBatchH 206 580 97 5 426 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB7_row431 : runPackBatchH 206 580 97 5 431 tabLT_P4 pb_P4 = true := by decide +kernel
theorem grPackB7_group406 : runPackBatchH 206 580 97 30 406 tabLT_P4 pb_P4 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 406 tabLT_P4 pb_P4 (Frontier580RowSplit.pack 206 580 97 5 10 406 tabLT_P4 pb_P4 grPackB7_row406 (Frontier580RowSplit.pack 206 580 97 5 5 411 tabLT_P4 pb_P4 grPackB7_row411 grPackB7_row416)) (Frontier580RowSplit.pack 206 580 97 5 10 421 tabLT_P4 pb_P4 grPackB7_row421 (Frontier580RowSplit.pack 206 580 97 5 5 426 tabLT_P4 pb_P4 grPackB7_row426 grPackB7_row431)))
private theorem grDotB7_row406 : runDotBatchH 206 580 580 97 193 5 406 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB7_row411 : runDotBatchH 206 580 580 97 193 5 411 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB7_row416 : runDotBatchH 206 580 580 97 193 5 416 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB7_row421 : runDotBatchH 206 580 580 97 193 5 421 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB7_row426 : runDotBatchH 206 580 580 97 193 5 426 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB7_row431 : runDotBatchH 206 580 580 97 193 5 431 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
theorem grDotB7_group406 : runDotBatchH 206 580 580 97 193 30 406 pb_P4 tabL_P4 tabGram_P4 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 406 pb_P4 tabL_P4 tabGram_P4 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 406 pb_P4 tabL_P4 tabGram_P4 grDotB7_row406 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 411 pb_P4 tabL_P4 tabGram_P4 grDotB7_row411 grDotB7_row416)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 421 pb_P4 tabL_P4 tabGram_P4 grDotB7_row421 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 426 pb_P4 tabL_P4 tabGram_P4 grDotB7_row426 grDotB7_row431)))
end DistinctChol_P4_S3b
