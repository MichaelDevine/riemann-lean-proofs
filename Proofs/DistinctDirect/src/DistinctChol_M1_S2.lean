/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
import DistinctChol_M1_S2_Rows232
import DistinctChol_M1_S2_Rows262
import DistinctChol_M1_S2_Rows290
import DistinctChol_M1_S2_Rows320
namespace DistinctChol_M1_S2
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB4 : runPackBatchH 202 580 95 58 232 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 232 tabLT_M1 pb_M1 grPackB4_group232 grPackB4_group262)
theorem grPackB5 : runPackBatchH 202 580 95 58 290 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 290 tabLT_M1 pb_M1 grPackB5_group290 grPackB5_group320)
theorem grDotB4 : runDotBatchH 202 580 580 95 190 58 232 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 232 pb_M1 tabL_M1 tabGram_M1 grDotB4_group232 grDotB4_group262)
theorem grDotB5 : runDotBatchH 202 580 580 95 190 58 290 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 290 pb_M1 tabL_M1 tabGram_M1 grDotB5_group290 grDotB5_group320)
end DistinctChol_M1_S2
