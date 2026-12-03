/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S4b` (`batch 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S4b
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB9_row552 : runPackBatchH 202 580 95 5 552 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB9_row557 : runPackBatchH 202 580 95 5 557 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB9_row562 : runPackBatchH 202 580 95 5 562 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB9_row567 : runPackBatchH 202 580 95 5 567 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB9_row572 : runPackBatchH 202 580 95 5 572 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB9_row577 : runPackBatchH 202 580 95 3 577 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB9_group552 : runPackBatchH 202 580 95 28 552 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 552 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 552 tabLT_M1 pb_M1 grPackB9_row552 (Frontier580RowSplit.pack 202 580 95 5 5 557 tabLT_M1 pb_M1 grPackB9_row557 grPackB9_row562)) (Frontier580RowSplit.pack 202 580 95 5 8 567 tabLT_M1 pb_M1 grPackB9_row567 (Frontier580RowSplit.pack 202 580 95 5 3 572 tabLT_M1 pb_M1 grPackB9_row572 grPackB9_row577)))
private theorem grDotB9_row552 : runDotBatchH 202 580 580 95 190 5 552 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB9_row557 : runDotBatchH 202 580 580 95 190 5 557 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB9_row562 : runDotBatchH 202 580 580 95 190 5 562 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB9_row567 : runDotBatchH 202 580 580 95 190 5 567 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB9_row572 : runDotBatchH 202 580 580 95 190 5 572 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB9_row577 : runDotBatchH 202 580 580 95 190 3 577 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB9_group552 : runDotBatchH 202 580 580 95 190 28 552 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 552 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 552 pb_M1 tabL_M1 tabGram_M1 grDotB9_row552 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 557 pb_M1 tabL_M1 tabGram_M1 grDotB9_row557 grDotB9_row562)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 567 pb_M1 tabL_M1 tabGram_M1 grDotB9_row567 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 572 pb_M1 tabL_M1 tabGram_M1 grDotB9_row572 grDotB9_row577)))
end DistinctChol_M1_S4b
