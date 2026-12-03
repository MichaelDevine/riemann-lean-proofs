/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P2_S1` (`batches 2, 3`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P2
import DistinctChol_P2_S1_Rows116
import DistinctChol_P2_S1_Rows146
import DistinctChol_P2_S1_Rows174
import DistinctChol_P2_S1_Rows204
namespace DistinctChol_P2_S1
open Frontier580ProductHelper DistinctCholData_P2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB2 : runPackBatchH 206 580 97 58 116 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 116 tabLT_P2 pb_P2 grPackB2_group116 grPackB2_group146)
theorem grPackB3 : runPackBatchH 206 580 97 58 174 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 174 tabLT_P2 pb_P2 grPackB3_group174 grPackB3_group204)
theorem grDotB2 : runDotBatchH 206 580 580 97 193 58 116 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 116 pb_P2 tabL_P2 tabGram_P2 grDotB2_group116 grDotB2_group146)
theorem grDotB3 : runDotBatchH 206 580 580 97 193 58 174 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 174 pb_P2 tabL_P2 tabGram_P2 grDotB3_group174 grDotB3_group204)
end DistinctChol_P2_S1
