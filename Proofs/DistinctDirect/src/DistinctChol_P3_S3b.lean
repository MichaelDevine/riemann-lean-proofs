/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
import DistinctChol_P3_S3b_Rows406
import DistinctChol_P3_S3b_Rows436
namespace DistinctChol_P3_S3b
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB7 : runPackBatchH 206 580 97 58 406 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 406 tabLT_P3 pb_P3 grPackB7_group406 grPackB7_group436)
theorem grDotB7 : runDotBatchH 206 580 580 97 193 58 406 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 406 pb_P3 tabL_P3 tabGram_P3 grDotB7_group406 grDotB7_group436)
end DistinctChol_P3_S3b
