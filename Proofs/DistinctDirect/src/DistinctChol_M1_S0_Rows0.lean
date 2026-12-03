/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S0
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB0_row0 : runPackBatchH 202 580 95 5 0 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row5 : runPackBatchH 202 580 95 5 5 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row10 : runPackBatchH 202 580 95 5 10 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row15 : runPackBatchH 202 580 95 5 15 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row20 : runPackBatchH 202 580 95 5 20 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row25 : runPackBatchH 202 580 95 5 25 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB0_group0 : runPackBatchH 202 580 95 30 0 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 0 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 0 tabLT_M1 pb_M1 grPackB0_row0 (Frontier580RowSplit.pack 202 580 95 5 5 5 tabLT_M1 pb_M1 grPackB0_row5 grPackB0_row10)) (Frontier580RowSplit.pack 202 580 95 5 10 15 tabLT_M1 pb_M1 grPackB0_row15 (Frontier580RowSplit.pack 202 580 95 5 5 20 tabLT_M1 pb_M1 grPackB0_row20 grPackB0_row25)))
private theorem grDotB0_row0 : runDotBatchH 202 580 580 95 190 5 0 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row5 : runDotBatchH 202 580 580 95 190 5 5 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row10 : runDotBatchH 202 580 580 95 190 5 10 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row15 : runDotBatchH 202 580 580 95 190 5 15 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row20 : runDotBatchH 202 580 580 95 190 5 20 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row25 : runDotBatchH 202 580 580 95 190 5 25 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB0_group0 : runDotBatchH 202 580 580 95 190 30 0 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 0 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 0 pb_M1 tabL_M1 tabGram_M1 grDotB0_row0 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 5 pb_M1 tabL_M1 tabGram_M1 grDotB0_row5 grDotB0_row10)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 15 pb_M1 tabL_M1 tabGram_M1 grDotB0_row15 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 20 pb_M1 tabL_M1 tabGram_M1 grDotB0_row20 grDotB0_row25)))
end DistinctChol_M1_S0
