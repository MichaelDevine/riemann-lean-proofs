/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S3b` (`batch 7`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
import DistinctChol_M1_S3b_Rows406
import DistinctChol_M1_S3b_Rows436
namespace DistinctChol_M1_S3b
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB7 : runPackBatchH 202 580 95 58 406 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 406 tabLT_M1 pb_M1 grPackB7_group406 grPackB7_group436)
theorem grDotB7 : runDotBatchH 202 580 580 95 190 58 406 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 406 pb_M1 tabL_M1 tabGram_M1 grDotB7_group406 grDotB7_group436)
end DistinctChol_M1_S3b
