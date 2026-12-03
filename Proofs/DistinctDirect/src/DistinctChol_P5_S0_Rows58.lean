/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S0
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB1_row58 : runPackBatchH 206 580 97 5 58 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB1_row63 : runPackBatchH 206 580 97 5 63 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB1_row68 : runPackBatchH 206 580 97 5 68 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB1_row73 : runPackBatchH 206 580 97 5 73 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB1_row78 : runPackBatchH 206 580 97 5 78 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB1_row83 : runPackBatchH 206 580 97 5 83 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB1_group58 : runPackBatchH 206 580 97 30 58 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 58 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 58 tabLT_P5 pb_P5 grPackB1_row58 (Frontier580RowSplit.pack 206 580 97 5 5 63 tabLT_P5 pb_P5 grPackB1_row63 grPackB1_row68)) (Frontier580RowSplit.pack 206 580 97 5 10 73 tabLT_P5 pb_P5 grPackB1_row73 (Frontier580RowSplit.pack 206 580 97 5 5 78 tabLT_P5 pb_P5 grPackB1_row78 grPackB1_row83)))
private theorem grDotB1_row58 : runDotBatchH 206 580 580 97 193 5 58 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB1_row63 : runDotBatchH 206 580 580 97 193 5 63 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB1_row68 : runDotBatchH 206 580 580 97 193 5 68 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB1_row73 : runDotBatchH 206 580 580 97 193 5 73 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB1_row78 : runDotBatchH 206 580 580 97 193 5 78 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB1_row83 : runDotBatchH 206 580 580 97 193 5 83 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB1_group58 : runDotBatchH 206 580 580 97 193 30 58 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 58 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 58 pb_P5 tabL_P5 tabGram_P5 grDotB1_row58 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 63 pb_P5 tabL_P5 tabGram_P5 grDotB1_row63 grDotB1_row68)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 73 pb_P5 tabL_P5 tabGram_P5 grDotB1_row73 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 78 pb_P5 tabL_P5 tabGram_P5 grDotB1_row78 grDotB1_row83)))
end DistinctChol_P5_S0
