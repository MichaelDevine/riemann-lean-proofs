/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S4b` (`batch 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
import DistinctChol_P5_S4b_Rows522
import DistinctChol_P5_S4b_Rows552
namespace DistinctChol_P5_S4b
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB9 : runPackBatchH 206 580 97 58 522 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 522 tabLT_P5 pb_P5 grPackB9_group522 grPackB9_group552)
theorem grDotB9 : runDotBatchH 206 580 580 97 193 58 522 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 522 pb_P5 tabL_P5 tabGram_P5 grDotB9_group522 grDotB9_group552)
end DistinctChol_P5_S4b
