/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S4a` (`batch 8`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
import DistinctChol_P5_S4a_Rows464
import DistinctChol_P5_S4a_Rows494
namespace DistinctChol_P5_S4a
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB8 : runPackBatchH 206 580 97 58 464 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 464 tabLT_P5 pb_P5 grPackB8_group464 grPackB8_group494)
theorem grDotB8 : runDotBatchH 206 580 580 97 193 58 464 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 464 pb_P5 tabL_P5 tabGram_P5 grDotB8_group464 grDotB8_group494)
end DistinctChol_P5_S4a
