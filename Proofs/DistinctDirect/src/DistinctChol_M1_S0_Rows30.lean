/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S0
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB0_row30 : runPackBatchH 202 580 95 5 30 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row35 : runPackBatchH 202 580 95 5 35 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row40 : runPackBatchH 202 580 95 5 40 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row45 : runPackBatchH 202 580 95 5 45 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row50 : runPackBatchH 202 580 95 5 50 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB0_row55 : runPackBatchH 202 580 95 3 55 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB0_group30 : runPackBatchH 202 580 95 28 30 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 13 30 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 30 tabLT_M1 pb_M1 grPackB0_row30 (Frontier580RowSplit.pack 202 580 95 5 5 35 tabLT_M1 pb_M1 grPackB0_row35 grPackB0_row40)) (Frontier580RowSplit.pack 202 580 95 5 8 45 tabLT_M1 pb_M1 grPackB0_row45 (Frontier580RowSplit.pack 202 580 95 5 3 50 tabLT_M1 pb_M1 grPackB0_row50 grPackB0_row55)))
private theorem grDotB0_row30 : runDotBatchH 202 580 580 95 190 5 30 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row35 : runDotBatchH 202 580 580 95 190 5 35 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row40 : runDotBatchH 202 580 580 95 190 5 40 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row45 : runDotBatchH 202 580 580 95 190 5 45 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row50 : runDotBatchH 202 580 580 95 190 5 50 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB0_row55 : runDotBatchH 202 580 580 95 190 3 55 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB0_group30 : runDotBatchH 202 580 580 95 190 28 30 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 13 30 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 30 pb_M1 tabL_M1 tabGram_M1 grDotB0_row30 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 35 pb_M1 tabL_M1 tabGram_M1 grDotB0_row35 grDotB0_row40)) (Frontier580RowSplit.dot 202 580 580 95 190 5 8 45 pb_M1 tabL_M1 tabGram_M1 grDotB0_row45 (Frontier580RowSplit.dot 202 580 580 95 190 5 3 50 pb_M1 tabL_M1 tabGram_M1 grDotB0_row50 grDotB0_row55)))
end DistinctChol_M1_S0
