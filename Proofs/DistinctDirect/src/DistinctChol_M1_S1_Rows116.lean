/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S1
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB2_row116 : runPackBatchH 202 580 95 5 116 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row121 : runPackBatchH 202 580 95 5 121 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row126 : runPackBatchH 202 580 95 5 126 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row131 : runPackBatchH 202 580 95 5 131 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row136 : runPackBatchH 202 580 95 5 136 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row141 : runPackBatchH 202 580 95 5 141 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB2_group116 : runPackBatchH 202 580 95 30 116 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 116 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 116 tabLT_M1 pb_M1 grPackB2_row116 (Frontier580RowSplit.pack 202 580 95 5 5 121 tabLT_M1 pb_M1 grPackB2_row121 grPackB2_row126)) (Frontier580RowSplit.pack 202 580 95 5 10 131 tabLT_M1 pb_M1 grPackB2_row131 (Frontier580RowSplit.pack 202 580 95 5 5 136 tabLT_M1 pb_M1 grPackB2_row136 grPackB2_row141)))
private theorem grDotB2_row116 : runDotBatchH 202 580 580 95 190 5 116 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row121 : runDotBatchH 202 580 580 95 190 5 121 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row126 : runDotBatchH 202 580 580 95 190 5 126 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row131 : runDotBatchH 202 580 580 95 190 5 131 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row136 : runDotBatchH 202 580 580 95 190 5 136 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row141 : runDotBatchH 202 580 580 95 190 5 141 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB2_group116 : runDotBatchH 202 580 580 95 190 30 116 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 116 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 116 pb_M1 tabL_M1 tabGram_M1 grDotB2_row116 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 121 pb_M1 tabL_M1 tabGram_M1 grDotB2_row121 grDotB2_row126)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 131 pb_M1 tabL_M1 tabGram_M1 grDotB2_row131 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 136 pb_M1 tabL_M1 tabGram_M1 grDotB2_row136 grDotB2_row141)))
end DistinctChol_M1_S1
