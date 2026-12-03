/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
import DistinctChol_M1_S1_Rows116
import DistinctChol_M1_S1_Rows146
import DistinctChol_M1_S1_Rows174
import DistinctChol_M1_S1_Rows204
namespace DistinctChol_M1_S1
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB2 : runPackBatchH 202 580 95 58 116 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 116 tabLT_M1 pb_M1 grPackB2_group116 grPackB2_group146)
theorem grPackB3 : runPackBatchH 202 580 95 58 174 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 174 tabLT_M1 pb_M1 grPackB3_group174 grPackB3_group204)
theorem grDotB2 : runDotBatchH 202 580 580 95 190 58 116 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 116 pb_M1 tabL_M1 tabGram_M1 grDotB2_group116 grDotB2_group146)
theorem grDotB3 : runDotBatchH 202 580 580 95 190 58 174 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 174 pb_M1 tabL_M1 tabGram_M1 grDotB3_group174 grDotB3_group204)
end DistinctChol_M1_S1
