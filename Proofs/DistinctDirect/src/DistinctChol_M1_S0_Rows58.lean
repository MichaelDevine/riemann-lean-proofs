/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S0
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB1_row58 : runPackBatchH 202 580 95 5 58 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row63 : runPackBatchH 202 580 95 5 63 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row68 : runPackBatchH 202 580 95 5 68 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row73 : runPackBatchH 202 580 95 5 73 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row78 : runPackBatchH 202 580 95 5 78 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row83 : runPackBatchH 202 580 95 5 83 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB1_group58 : runPackBatchH 202 580 95 30 58 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 58 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 58 tabLT_M1 pb_M1 grPackB1_row58 (Frontier580RowSplit.pack 202 580 95 5 5 63 tabLT_M1 pb_M1 grPackB1_row63 grPackB1_row68)) (Frontier580RowSplit.pack 202 580 95 5 10 73 tabLT_M1 pb_M1 grPackB1_row73 (Frontier580RowSplit.pack 202 580 95 5 5 78 tabLT_M1 pb_M1 grPackB1_row78 grPackB1_row83)))
private theorem grDotB1_row58 : runDotBatchH 202 580 580 95 190 5 58 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row63 : runDotBatchH 202 580 580 95 190 5 63 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row68 : runDotBatchH 202 580 580 95 190 5 68 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row73 : runDotBatchH 202 580 580 95 190 5 73 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row78 : runDotBatchH 202 580 580 95 190 5 78 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row83 : runDotBatchH 202 580 580 95 190 5 83 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB1_group58 : runDotBatchH 202 580 580 95 190 30 58 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 58 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 58 pb_M1 tabL_M1 tabGram_M1 grDotB1_row58 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 63 pb_M1 tabL_M1 tabGram_M1 grDotB1_row63 grDotB1_row68)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 73 pb_M1 tabL_M1 tabGram_M1 grDotB1_row73 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 78 pb_M1 tabL_M1 tabGram_M1 grDotB1_row78 grDotB1_row83)))
end DistinctChol_M1_S0
