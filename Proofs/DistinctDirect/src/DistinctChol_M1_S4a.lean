/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S4a` (`batch 8`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
import DistinctChol_M1_S4a_Rows464
import DistinctChol_M1_S4a_Rows494
namespace DistinctChol_M1_S4a
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB8 : runPackBatchH 202 580 95 58 464 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 464 tabLT_M1 pb_M1 grPackB8_group464 grPackB8_group494)
theorem grDotB8 : runDotBatchH 202 580 580 95 190 58 464 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 464 pb_M1 tabL_M1 tabGram_M1 grDotB8_group464 grDotB8_group494)
end DistinctChol_M1_S4a
