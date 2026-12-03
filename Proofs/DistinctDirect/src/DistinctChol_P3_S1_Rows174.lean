/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
namespace DistinctChol_P3_S1
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB3_row174 : runPackBatchH 206 580 97 5 174 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB3_row179 : runPackBatchH 206 580 97 5 179 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB3_row184 : runPackBatchH 206 580 97 5 184 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB3_row189 : runPackBatchH 206 580 97 5 189 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB3_row194 : runPackBatchH 206 580 97 5 194 tabLT_P3 pb_P3 = true := by decide +kernel
private theorem grPackB3_row199 : runPackBatchH 206 580 97 5 199 tabLT_P3 pb_P3 = true := by decide +kernel
theorem grPackB3_group174 : runPackBatchH 206 580 97 30 174 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 174 tabLT_P3 pb_P3 (Frontier580RowSplit.pack 206 580 97 5 10 174 tabLT_P3 pb_P3 grPackB3_row174 (Frontier580RowSplit.pack 206 580 97 5 5 179 tabLT_P3 pb_P3 grPackB3_row179 grPackB3_row184)) (Frontier580RowSplit.pack 206 580 97 5 10 189 tabLT_P3 pb_P3 grPackB3_row189 (Frontier580RowSplit.pack 206 580 97 5 5 194 tabLT_P3 pb_P3 grPackB3_row194 grPackB3_row199)))
private theorem grDotB3_row174 : runDotBatchH 206 580 580 97 193 5 174 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB3_row179 : runDotBatchH 206 580 580 97 193 5 179 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB3_row184 : runDotBatchH 206 580 580 97 193 5 184 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB3_row189 : runDotBatchH 206 580 580 97 193 5 189 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB3_row194 : runDotBatchH 206 580 580 97 193 5 194 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
private theorem grDotB3_row199 : runDotBatchH 206 580 580 97 193 5 199 pb_P3 tabL_P3 tabGram_P3 = true := by decide +kernel
theorem grDotB3_group174 : runDotBatchH 206 580 580 97 193 30 174 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 174 pb_P3 tabL_P3 tabGram_P3 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 174 pb_P3 tabL_P3 tabGram_P3 grDotB3_row174 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 179 pb_P3 tabL_P3 tabGram_P3 grDotB3_row179 grDotB3_row184)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 189 pb_P3 tabL_P3 tabGram_P3 grDotB3_row189 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 194 pb_P3 tabL_P3 tabGram_P3 grDotB3_row194 grDotB3_row199)))
end DistinctChol_P3_S1
