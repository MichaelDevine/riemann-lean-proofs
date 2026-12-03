/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P4_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P4
namespace DistinctChol_P4_S1
open Frontier580ProductHelper DistinctCholData_P4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB2_row116 : runPackBatchH 206 580 97 5 116 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB2_row121 : runPackBatchH 206 580 97 5 121 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB2_row126 : runPackBatchH 206 580 97 5 126 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB2_row131 : runPackBatchH 206 580 97 5 131 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB2_row136 : runPackBatchH 206 580 97 5 136 tabLT_P4 pb_P4 = true := by decide +kernel
private theorem grPackB2_row141 : runPackBatchH 206 580 97 5 141 tabLT_P4 pb_P4 = true := by decide +kernel
theorem grPackB2_group116 : runPackBatchH 206 580 97 30 116 tabLT_P4 pb_P4 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 116 tabLT_P4 pb_P4 (Frontier580RowSplit.pack 206 580 97 5 10 116 tabLT_P4 pb_P4 grPackB2_row116 (Frontier580RowSplit.pack 206 580 97 5 5 121 tabLT_P4 pb_P4 grPackB2_row121 grPackB2_row126)) (Frontier580RowSplit.pack 206 580 97 5 10 131 tabLT_P4 pb_P4 grPackB2_row131 (Frontier580RowSplit.pack 206 580 97 5 5 136 tabLT_P4 pb_P4 grPackB2_row136 grPackB2_row141)))
private theorem grDotB2_row116 : runDotBatchH 206 580 580 97 193 5 116 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB2_row121 : runDotBatchH 206 580 580 97 193 5 121 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB2_row126 : runDotBatchH 206 580 580 97 193 5 126 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB2_row131 : runDotBatchH 206 580 580 97 193 5 131 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB2_row136 : runDotBatchH 206 580 580 97 193 5 136 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
private theorem grDotB2_row141 : runDotBatchH 206 580 580 97 193 5 141 pb_P4 tabL_P4 tabGram_P4 = true := by decide +kernel
theorem grDotB2_group116 : runDotBatchH 206 580 580 97 193 30 116 pb_P4 tabL_P4 tabGram_P4 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 116 pb_P4 tabL_P4 tabGram_P4 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 116 pb_P4 tabL_P4 tabGram_P4 grDotB2_row116 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 121 pb_P4 tabL_P4 tabGram_P4 grDotB2_row121 grDotB2_row126)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 131 pb_P4 tabL_P4 tabGram_P4 grDotB2_row131 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 136 pb_P4 tabL_P4 tabGram_P4 grDotB2_row136 grDotB2_row141)))
end DistinctChol_P4_S1
