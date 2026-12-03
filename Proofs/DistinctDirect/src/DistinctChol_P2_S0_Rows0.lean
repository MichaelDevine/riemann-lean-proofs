/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P2_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P2
namespace DistinctChol_P2_S0
open Frontier580ProductHelper DistinctCholData_P2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB0_row0 : runPackBatchH 206 580 97 5 0 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB0_row5 : runPackBatchH 206 580 97 5 5 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB0_row10 : runPackBatchH 206 580 97 5 10 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB0_row15 : runPackBatchH 206 580 97 5 15 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB0_row20 : runPackBatchH 206 580 97 5 20 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB0_row25 : runPackBatchH 206 580 97 5 25 tabLT_P2 pb_P2 = true := by decide +kernel
theorem grPackB0_group0 : runPackBatchH 206 580 97 30 0 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 0 tabLT_P2 pb_P2 (Frontier580RowSplit.pack 206 580 97 5 10 0 tabLT_P2 pb_P2 grPackB0_row0 (Frontier580RowSplit.pack 206 580 97 5 5 5 tabLT_P2 pb_P2 grPackB0_row5 grPackB0_row10)) (Frontier580RowSplit.pack 206 580 97 5 10 15 tabLT_P2 pb_P2 grPackB0_row15 (Frontier580RowSplit.pack 206 580 97 5 5 20 tabLT_P2 pb_P2 grPackB0_row20 grPackB0_row25)))
private theorem grDotB0_row0 : runDotBatchH 206 580 580 97 193 5 0 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB0_row5 : runDotBatchH 206 580 580 97 193 5 5 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB0_row10 : runDotBatchH 206 580 580 97 193 5 10 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB0_row15 : runDotBatchH 206 580 580 97 193 5 15 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB0_row20 : runDotBatchH 206 580 580 97 193 5 20 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB0_row25 : runDotBatchH 206 580 580 97 193 5 25 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
theorem grDotB0_group0 : runDotBatchH 206 580 580 97 193 30 0 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 0 pb_P2 tabL_P2 tabGram_P2 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 0 pb_P2 tabL_P2 tabGram_P2 grDotB0_row0 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 5 pb_P2 tabL_P2 tabGram_P2 grDotB0_row5 grDotB0_row10)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 15 pb_P2 tabL_P2 tabGram_P2 grDotB0_row15 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 20 pb_P2 tabL_P2 tabGram_P2 grDotB0_row20 grDotB0_row25)))
end DistinctChol_P2_S0
