/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S1
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB2_row146 : runPackBatchH 202 580 95 5 146 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row151 : runPackBatchH 202 580 95 5 151 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row156 : runPackBatchH 202 580 95 5 156 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row161 : runPackBatchH 202 580 95 5 161 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row166 : runPackBatchH 202 580 95 5 166 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB2_row171 : runPackBatchH 202 580 95 3 171 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB2_group146 : runPackBatchH 202 580 95 28 146 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 146 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 146 tabLT_M1 pb_M1 grPackB2_row146 (Frontier580RowSplit.pack 202 580 95 5 5 151 tabLT_M1 pb_M1 grPackB2_row151 grPackB2_row156)) (Frontier580RowSplit.pack 202 580 95 5 8 161 tabLT_M1 pb_M1 grPackB2_row161 (Frontier580RowSplit.pack 202 580 95 5 3 166 tabLT_M1 pb_M1 grPackB2_row166 grPackB2_row171)))
private theorem grDotB2_row146 : runDotBatchH 202 580 580 95 190 5 146 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row151 : runDotBatchH 202 580 580 95 190 5 151 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row156 : runDotBatchH 202 580 580 95 190 5 156 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row161 : runDotBatchH 202 580 580 95 190 5 161 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row166 : runDotBatchH 202 580 580 95 190 5 166 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB2_row171 : runDotBatchH 202 580 580 95 190 3 171 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB2_group146 : runDotBatchH 202 580 580 95 190 28 146 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 146 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 146 pb_M1 tabL_M1 tabGram_M1 grDotB2_row146 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 151 pb_M1 tabL_M1 tabGram_M1 grDotB2_row151 grDotB2_row156)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 161 pb_M1 tabL_M1 tabGram_M1 grDotB2_row161 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 166 pb_M1 tabL_M1 tabGram_M1 grDotB2_row166 grDotB2_row171)))
end DistinctChol_M1_S1
