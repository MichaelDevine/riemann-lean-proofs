/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P4_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P4
import DistinctChol_P4_S3b_Rows406
import DistinctChol_P4_S3b_Rows436
namespace DistinctChol_P4_S3b
open Frontier580ProductHelper DistinctCholData_P4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB7 : runPackBatchH 206 580 97 58 406 tabLT_P4 pb_P4 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 406 tabLT_P4 pb_P4 grPackB7_group406 grPackB7_group436)
theorem grDotB7 : runDotBatchH 206 580 580 97 193 58 406 pb_P4 tabL_P4 tabGram_P4 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 406 pb_P4 tabL_P4 tabGram_P4 grDotB7_group406 grDotB7_group436)
end DistinctChol_P4_S3b
