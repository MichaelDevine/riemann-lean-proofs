/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
namespace DistinctChol_P3_S1
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB2_row146 : runPackBatchH 206 580 97 5 146 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB2_row151 : runPackBatchH 206 580 97 5 151 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB2_row156 : runPackBatchH 206 580 97 5 156 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB2_row161 : runPackBatchH 206 580 97 5 161 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB2_row166 : runPackBatchH 206 580 97 5 166 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB2_row171 : runPackBatchH 206 580 97 3 171 tabLT_P3 pb_P3 = true := by decide +kernel
theorem grPackB2_group146 : runPackBatchH 206 580 97 28 146 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 146 tabLT_P3 pb_P3 (Frontier580RowSplit.pack 206 580 97 5 10 146 tabLT_P3 pb_P3 grPackB2_row146 (Frontier580RowSplit.pack 206 580 97 5 5 151 tabLT_P3 pb_P3 grPackB2_row151 grPackB2_row156)) (Frontier580RowSplit.pack 206 580 97 5 8 161 tabLT_P3 pb_P3 grPackB2_row161 (Frontier580RowSplit.pack 206 580 97 5 3 166 tabLT_P3 pb_P3 grPackB2_row166 grPackB2_row171)))
private theorem grDotB2_row146 : runDotBatchH 206 580 580 97 193 5 146 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB2_row151 : runDotBatchH 206 580 580 97 193 5 151 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB2_row156 : runDotBatchH 206 580 580 97 193 5 156 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB2_row161 : runDotBatchH 206 580 580 97 193 5 161 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB2_row166 : runDotBatchH 206 580 580 97 193 5 166 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB2_row171 : runDotBatchH 206 580 580 97 193 3 171 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
theorem grDotB2_group146 : runDotBatchH 206 580 580 97 193 28 146 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 146 pb_P3 tabL_P3 tabGram_P3 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 146 pb_P3 tabL_P3 tabGram_P3 grDotB2_row146 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 151 pb_P3 tabL_P3 tabGram_P3 grDotB2_row151 grDotB2_row156)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 161 pb_P3 tabL_P3 tabGram_P3 grDotB2_row161 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 166 pb_P3 tabL_P3 tabGram_P3 grDotB2_row166 grDotB2_row171)))
end DistinctChol_P3_S1
