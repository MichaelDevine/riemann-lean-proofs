/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P2_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P2
import DistinctChol_P2_S0_Rows0
import DistinctChol_P2_S0_Rows30
import DistinctChol_P2_S0_Rows58
import DistinctChol_P2_S0_Rows88
namespace DistinctChol_P2_S0
open Frontier580ProductHelper DistinctCholData_P2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB0 : runPackBatchH 206 580 97 58 0 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 0 tabLT_P2 pb_P2 grPackB0_group0 grPackB0_group30)
theorem grPackB1 : runPackBatchH 206 580 97 58 58 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 30 28 58 tabLT_P2 pb_P2 grPackB1_group58 grPackB1_group88)
theorem grDotB0 : runDotBatchH 206 580 580 97 193 58 0 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 0 pb_P2 tabL_P2 tabGram_P2 grDotB0_group0 grDotB0_group30)
theorem grDotB1 : runDotBatchH 206 580 580 97 193 58 58 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 30 28 58 pb_P2 tabL_P2 tabGram_P2 grDotB1_group58 grDotB1_group88)
end DistinctChol_P2_S0
