/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S4b` (`batch 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
namespace DistinctChol_P3_S4b
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB9_row552 : runPackBatchH 206 580 97 5 552 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB9_row557 : runPackBatchH 206 580 97 5 557 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB9_row562 : runPackBatchH 206 580 97 5 562 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB9_row567 : runPackBatchH 206 580 97 5 567 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB9_row572 : runPackBatchH 206 580 97 5 572 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB9_row577 : runPackBatchH 206 580 97 3 577 tabLT_P3 pb_P3 = true := by decide +kernel
theorem grPackB9_group552 : runPackBatchH 206 580 97 28 552 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 552 tabLT_P3 pb_P3 (Frontier580RowSplit.pack 206 580 97 5 10 552 tabLT_P3 pb_P3 grPackB9_row552 (Frontier580RowSplit.pack 206 580 97 5 5 557 tabLT_P3 pb_P3 grPackB9_row557 grPackB9_row562)) (Frontier580RowSplit.pack 206 580 97 5 8 567 tabLT_P3 pb_P3 grPackB9_row567 (Frontier580RowSplit.pack 206 580 97 5 3 572 tabLT_P3 pb_P3 grPackB9_row572 grPackB9_row577)))
private theorem grDotB9_row552 : runDotBatchH 206 580 580 97 193 5 552 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB9_row557 : runDotBatchH 206 580 580 97 193 5 557 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB9_row562 : runDotBatchH 206 580 580 97 193 5 562 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB9_row567 : runDotBatchH 206 580 580 97 193 5 567 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB9_row572 : runDotBatchH 206 580 580 97 193 5 572 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB9_row577 : runDotBatchH 206 580 580 97 193 3 577 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
theorem grDotB9_group552 : runDotBatchH 206 580 580 97 193 28 552 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 552 pb_P3 tabL_P3 tabGram_P3 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 552 pb_P3 tabL_P3 tabGram_P3 grDotB9_row552 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 557 pb_P3 tabL_P3 tabGram_P3 grDotB9_row557 grDotB9_row562)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 567 pb_P3 tabL_P3 tabGram_P3 grDotB9_row567 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 572 pb_P3 tabL_P3 tabGram_P3 grDotB9_row572 grDotB9_row577)))
end DistinctChol_P3_S4b
