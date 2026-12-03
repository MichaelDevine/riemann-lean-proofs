/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S3b
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB7_row406 : runPackBatchH 202 580 95 5 406 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row411 : runPackBatchH 202 580 95 5 411 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row416 : runPackBatchH 202 580 95 5 416 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row421 : runPackBatchH 202 580 95 5 421 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row426 : runPackBatchH 202 580 95 5 426 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB7_row431 : runPackBatchH 202 580 95 5 431 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB7_group406 : runPackBatchH 202 580 95 30 406 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 406 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 406 tabLT_M1 pb_M1 grPackB7_row406 (Frontier580RowSplit.pack 202 580 95 5 5 411 tabLT_M1 pb_M1 grPackB7_row411 grPackB7_row416)) (Frontier580RowSplit.pack 202 580 95 5 10 421 tabLT_M1 pb_M1 grPackB7_row421 (Frontier580RowSplit.pack 202 580 95 5 5 426 tabLT_M1 pb_M1 grPackB7_row426 grPackB7_row431)))
private theorem grDotB7_row406 : runDotBatchH 202 580 580 95 190 5 406 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row411 : runDotBatchH 202 580 580 95 190 5 411 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row416 : runDotBatchH 202 580 580 95 190 5 416 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row421 : runDotBatchH 202 580 580 95 190 5 421 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row426 : runDotBatchH 202 580 580 95 190 5 426 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB7_row431 : runDotBatchH 202 580 580 95 190 5 431 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB7_group406 : runDotBatchH 202 580 580 95 190 30 406 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 406 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 406 pb_M1 tabL_M1 tabGram_M1 grDotB7_row406 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 411 pb_M1 tabL_M1 tabGram_M1 grDotB7_row411 grDotB7_row416)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 421 pb_M1 tabL_M1 tabGram_M1 grDotB7_row421 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 426 pb_M1 tabL_M1 tabGram_M1 grDotB7_row426 grDotB7_row431)))
end DistinctChol_M1_S3b
