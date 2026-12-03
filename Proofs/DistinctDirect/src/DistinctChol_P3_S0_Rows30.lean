/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
namespace DistinctChol_P3_S0
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB0_row30 : runPackBatchH 206 580 97 5 30 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB0_row35 : runPackBatchH 206 580 97 5 35 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB0_row40 : runPackBatchH 206 580 97 5 40 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB0_row45 : runPackBatchH 206 580 97 5 45 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB0_row50 : runPackBatchH 206 580 97 5 50 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB0_row55 : runPackBatchH 206 580 97 3 55 tabLT_P3 pb_P3 = true := by decide +kernel
theorem grPackB0_group30 : runPackBatchH 206 580 97 28 30 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 13 30 tabLT_P3 pb_P3 (Frontier580RowSplit.pack 206 580 97 5 10 30 tabLT_P3 pb_P3 grPackB0_row30 (Frontier580RowSplit.pack 206 580 97 5 5 35 tabLT_P3 pb_P3 grPackB0_row35 grPackB0_row40)) (Frontier580RowSplit.pack 206 580 97 5 8 45 tabLT_P3 pb_P3 grPackB0_row45 (Frontier580RowSplit.pack 206 580 97 5 3 50 tabLT_P3 pb_P3 grPackB0_row50 grPackB0_row55)))
private theorem grDotB0_row30 : runDotBatchH 206 580 580 97 193 5 30 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB0_row35 : runDotBatchH 206 580 580 97 193 5 35 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB0_row40 : runDotBatchH 206 580 580 97 193 5 40 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB0_row45 : runDotBatchH 206 580 580 97 193 5 45 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB0_row50 : runDotBatchH 206 580 580 97 193 5 50 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB0_row55 : runDotBatchH 206 580 580 97 193 3 55 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
theorem grDotB0_group30 : runDotBatchH 206 580 580 97 193 28 30 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 13 30 pb_P3 tabL_P3 tabGram_P3 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 30 pb_P3 tabL_P3 tabGram_P3 grDotB0_row30 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 35 pb_P3 tabL_P3 tabGram_P3 grDotB0_row35 grDotB0_row40)) (Frontier580RowSplit.dot 206 580 580 97 193 5 8 45 pb_P3 tabL_P3 tabGram_P3 grDotB0_row45 (Frontier580RowSplit.dot 206 580 580 97 193 5 3 50 pb_P3 tabL_P3 tabGram_P3 grDotB0_row50 grDotB0_row55)))
end DistinctChol_P3_S0
