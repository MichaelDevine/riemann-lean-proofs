/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQS1_S5` for `FrontierFwd5CholQS1`. -/
import FrontierFwd5CholQS1_S5_Guards_Rows0
import FrontierFwd5CholQS1_S5_Guards_Rows1
import FrontierFwd5CholQS1_S5_Guards_Rows2
import FrontierFwd5CholQS1_S5_Guards_Rows3
import FrontierFwd5CholQS1_S5_Guards_Rows4
import FrontierFwd5CholQS1_S5_Guards_Rows5
import FrontierFwd5CholQS1_S5_Guards_Rows6
import FrontierFwd5CholQS1_S5_Guards_Rows7
import FrontierFwd5CholQS1_S5_Guards_Rows8
import FrontierFwd5CholQS1_S5_Guards_Rows9
namespace FrontierFwd5CholQS1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQS1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem guardsFastOk : checkGuardsFast qS1Fwd tabG = true := by
  rw [fullGuardBatch]
  exact (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 0 300 279 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 0 120 180 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 0 60 60 guardGroup0 guardGroup1) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 120 60 120 guardGroup2 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 180 60 60 guardGroup3 guardGroup4))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 300 120 159 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 300 60 60 guardGroup5 guardGroup6) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 420 60 99 guardGroup7 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 480 60 39 guardGroup8 guardGroup9))))

end
end FrontierFwd5CholQS1_S5
