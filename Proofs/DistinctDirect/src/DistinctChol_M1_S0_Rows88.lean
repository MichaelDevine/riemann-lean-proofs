/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S0
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB1_row88 : runPackBatchH 202 580 95 5 88 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row93 : runPackBatchH 202 580 95 5 93 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row98 : runPackBatchH 202 580 95 5 98 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row103 : runPackBatchH 202 580 95 5 103 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row108 : runPackBatchH 202 580 95 5 108 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB1_row113 : runPackBatchH 202 580 95 3 113 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB1_group88 : runPackBatchH 202 580 95 28 88 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 88 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 88 tabLT_M1 pb_M1 grPackB1_row88 (Frontier580RowSplit.pack 202 580 95 5 5 93 tabLT_M1 pb_M1 grPackB1_row93 grPackB1_row98)) (Frontier580RowSplit.pack 202 580 95 5 8 103 tabLT_M1 pb_M1 grPackB1_row103 (Frontier580RowSplit.pack 202 580 95 5 3 108 tabLT_M1 pb_M1 grPackB1_row108 grPackB1_row113)))
private theorem grDotB1_row88 : runDotBatchH 202 580 580 95 190 5 88 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row93 : runDotBatchH 202 580 580 95 190 5 93 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row98 : runDotBatchH 202 580 580 95 190 5 98 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row103 : runDotBatchH 202 580 580 95 190 5 103 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row108 : runDotBatchH 202 580 580 95 190 5 108 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB1_row113 : runDotBatchH 202 580 580 95 190 3 113 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB1_group88 : runDotBatchH 202 580 580 95 190 28 88 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 88 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 88 pb_M1 tabL_M1 tabGram_M1 grDotB1_row88 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 93 pb_M1 tabL_M1 tabGram_M1 grDotB1_row93 grDotB1_row98)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 103 pb_M1 tabL_M1 tabGram_M1 grDotB1_row103 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 108 pb_M1 tabL_M1 tabGram_M1 grDotB1_row108 grDotB1_row113)))
end DistinctChol_M1_S0
