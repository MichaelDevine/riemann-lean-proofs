/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S1
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB3_row174 : runPackBatchH 202 580 95 5 174 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row179 : runPackBatchH 202 580 95 5 179 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row184 : runPackBatchH 202 580 95 5 184 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row189 : runPackBatchH 202 580 95 5 189 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row194 : runPackBatchH 202 580 95 5 194 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB3_row199 : runPackBatchH 202 580 95 5 199 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB3_group174 : runPackBatchH 202 580 95 30 174 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 174 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 174 tabLT_M1 pb_M1 grPackB3_row174 (Frontier580RowSplit.pack 202 580 95 5 5 179 tabLT_M1 pb_M1 grPackB3_row179 grPackB3_row184)) (Frontier580RowSplit.pack 202 580 95 5 10 189 tabLT_M1 pb_M1 grPackB3_row189 (Frontier580RowSplit.pack 202 580 95 5 5 194 tabLT_M1 pb_M1 grPackB3_row194 grPackB3_row199)))
private theorem grDotB3_row174 : runDotBatchH 202 580 580 95 190 5 174 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row179 : runDotBatchH 202 580 580 95 190 5 179 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row184 : runDotBatchH 202 580 580 95 190 5 184 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row189 : runDotBatchH 202 580 580 95 190 5 189 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row194 : runDotBatchH 202 580 580 95 190 5 194 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB3_row199 : runDotBatchH 202 580 580 95 190 5 199 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB3_group174 : runDotBatchH 202 580 580 95 190 30 174 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 174 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 174 pb_M1 tabL_M1 tabGram_M1 grDotB3_row174 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 179 pb_M1 tabL_M1 tabGram_M1 grDotB3_row179 grDotB3_row184)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 189 pb_M1 tabL_M1 tabGram_M1 grDotB3_row189 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 194 pb_M1 tabL_M1 tabGram_M1 grDotB3_row194 grDotB3_row199)))
end DistinctChol_M1_S1
