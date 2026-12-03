/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S4b` (`batch 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
import DistinctChol_M1_S4b_Rows522
import DistinctChol_M1_S4b_Rows552
namespace DistinctChol_M1_S4b
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB9 : runPackBatchH 202 580 95 58 522 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 522 tabLT_M1 pb_M1 grPackB9_group522 grPackB9_group552)
theorem grDotB9 : runDotBatchH 202 580 580 95 190 58 522 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 522 pb_M1 tabL_M1 tabGram_M1 grDotB9_group522 grDotB9_group552)
end DistinctChol_M1_S4b
