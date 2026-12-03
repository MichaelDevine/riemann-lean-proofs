/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S2` (`batches 4, 5`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
import DistinctChol_P5_S2_Rows232
import DistinctChol_P5_S2_Rows262
import DistinctChol_P5_S2_Rows290
import DistinctChol_P5_S2_Rows320
namespace DistinctChol_P5_S2
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB4 : runPackBatchH 206 580 97 58 232 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 232 tabLT_P5 pb_P5 grPackB4_group232 grPackB4_group262)
theorem grPackB5 : runPackBatchH 206 580 97 58 290 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 290 tabLT_P5 pb_P5 grPackB5_group290 grPackB5_group320)
theorem grDotB4 : runDotBatchH 206 580 580 97 193 58 232 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 232 pb_P5 tabL_P5 tabGram_P5 grDotB4_group232 grDotB4_group262)
theorem grDotB5 : runDotBatchH 206 580 580 97 193 58 290 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 290 pb_P5 tabL_P5 tabGram_P5 grDotB5_group290 grDotB5_group320)
end DistinctChol_P5_S2
