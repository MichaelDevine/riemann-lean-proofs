/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S0` (`batches 0, 1`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
import DistinctChol_M1_S0_Rows0
import DistinctChol_M1_S0_Rows30
import DistinctChol_M1_S0_Rows58
import DistinctChol_M1_S0_Rows88
namespace DistinctChol_M1_S0
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem grPackB0 : runPackBatchH 202 580 95 58 0 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 0 tabLT_M1 pb_M1 grPackB0_group0 grPackB0_group30)
theorem grPackB1 : runPackBatchH 202 580 95 58 58 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 30 28 58 tabLT_M1 pb_M1 grPackB1_group58 grPackB1_group88)
theorem grDotB0 : runDotBatchH 202 580 580 95 190 58 0 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 0 pb_M1 tabL_M1 tabGram_M1 grDotB0_group0 grDotB0_group30)
theorem grDotB1 : runDotBatchH 202 580 580 95 190 58 58 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 30 28 58 pb_M1 tabL_M1 tabGram_M1 grDotB1_group58 grDotB1_group88)
end DistinctChol_M1_S0
