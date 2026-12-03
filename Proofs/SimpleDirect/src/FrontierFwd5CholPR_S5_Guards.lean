/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholPR_S5` for `FrontierFwd5CholPR`. -/
import FrontierFwd5CholPR_S5_Guards_Rows0
import FrontierFwd5CholPR_S5_Guards_Rows1
import FrontierFwd5CholPR_S5_Guards_Rows2
import FrontierFwd5CholPR_S5_Guards_Rows3
import FrontierFwd5CholPR_S5_Guards_Rows4
import FrontierFwd5CholPR_S5_Guards_Rows5
import FrontierFwd5CholPR_S5_Guards_Rows6
import FrontierFwd5CholPR_S5_Guards_Rows7
import FrontierFwd5CholPR_S5_Guards_Rows8
import FrontierFwd5CholPR_S5_Guards_Rows9
namespace FrontierFwd5CholPR_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholPR
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem guardsFastOk : checkGuardsFast pRFwd tabG = true := by
  rw [fullGuardBatch]
  exact (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 0 300 280 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 0 120 180 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 0 60 60 guardGroup0 guardGroup1) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 120 60 120 guardGroup2 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 180 60 60 guardGroup3 guardGroup4))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 300 120 160 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 300 60 60 guardGroup5 guardGroup6) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 420 60 100 guardGroup7 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 580 pRFwd tabG 480 60 40 guardGroup8 guardGroup9))))

end
end FrontierFwd5CholPR_S5
