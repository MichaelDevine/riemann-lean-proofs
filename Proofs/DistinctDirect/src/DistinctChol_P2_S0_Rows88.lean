/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P2_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P2
namespace DistinctChol_P2_S0
open Frontier580ProductHelper DistinctCholData_P2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB1_row88 : runPackBatchH 206 580 97 5 88 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB1_row93 : runPackBatchH 206 580 97 5 93 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB1_row98 : runPackBatchH 206 580 97 5 98 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB1_row103 : runPackBatchH 206 580 97 5 103 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB1_row108 : runPackBatchH 206 580 97 5 108 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB1_row113 : runPackBatchH 206 580 97 3 113 tabLT_P2 pb_P2 = true := by decide +kernel
theorem grPackB1_group88 : runPackBatchH 206 580 97 28 88 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 88 tabLT_P2 pb_P2 (Frontier580RowSplit.pack 206 580 97 5 10 88 tabLT_P2 pb_P2 grPackB1_row88 (Frontier580RowSplit.pack 206 580 97 5 5 93 tabLT_P2 pb_P2 grPackB1_row93 grPackB1_row98)) (Frontier580RowSplit.pack 206 580 97 5 8 103 tabLT_P2 pb_P2 grPackB1_row103 (Frontier580RowSplit.pack 206 580 97 5 3 108 tabLT_P2 pb_P2 grPackB1_row108 grPackB1_row113)))
private theorem grDotB1_row88 : runDotBatchH 206 580 580 97 193 5 88 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB1_row93 : runDotBatchH 206 580 580 97 193 5 93 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB1_row98 : runDotBatchH 206 580 580 97 193 5 98 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB1_row103 : runDotBatchH 206 580 580 97 193 5 103 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB1_row108 : runDotBatchH 206 580 580 97 193 5 108 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB1_row113 : runDotBatchH 206 580 580 97 193 3 113 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
theorem grDotB1_group88 : runDotBatchH 206 580 580 97 193 28 88 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 88 pb_P2 tabL_P2 tabGram_P2 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 88 pb_P2 tabL_P2 tabGram_P2 grDotB1_row88 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 93 pb_P2 tabL_P2 tabGram_P2 grDotB1_row93 grDotB1_row98)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 103 pb_P2 tabL_P2 tabGram_P2 grDotB1_row103 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 108 pb_P2 tabL_P2 tabGram_P2 grDotB1_row108 grDotB1_row113)))
end DistinctChol_P2_S0
