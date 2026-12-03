/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P3_S3a` (`batch 6`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P3
import DistinctChol_P3_S3a_Rows348
import DistinctChol_P3_S3a_Rows378
namespace DistinctChol_P3_S3a
open Frontier580ProductHelper DistinctCholData_P3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB6 : runPackBatchH 206 580 97 58 348 tabLT_P3 pb_P3 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 348 tabLT_P3 pb_P3 grPackB6_group348 grPackB6_group378)
theorem grDotB6 : runDotBatchH 206 580 580 97 193 58 348 pb_P3 tabL_P3 tabGram_P3 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 348 pb_P3 tabL_P3 tabGram_P3 grDotB6_group348 grDotB6_group378)
end DistinctChol_P3_S3a
