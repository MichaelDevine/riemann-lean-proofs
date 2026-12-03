/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQS1_S5` for `FrontierFwd5CholQS1`. -/
import FrontierFwd5CholQS1_S5_Guards_Core
namespace FrontierFwd5CholQS1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQS1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private theorem guardRows540 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 540 5 = true := by decide +kernel
private theorem guardRows545 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 545 5 = true := by decide +kernel
private theorem guardRows550 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 550 5 = true := by decide +kernel
private theorem guardRows555 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 555 5 = true := by decide +kernel
private theorem guardRows560 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 560 5 = true := by decide +kernel
private theorem guardRows565 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 565 5 = true := by decide +kernel
private theorem guardRows570 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 570 5 = true := by decide +kernel
private theorem guardRows575 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 575 4 = true := by decide +kernel
theorem guardGroup9 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 540 39 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 540 20 19 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 540 10 10 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 540 5 5 guardRows540 guardRows545) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 550 5 5 guardRows550 guardRows555)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 560 10 9 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 560 5 5 guardRows560 guardRows565) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 570 5 4 guardRows570 guardRows575)))
end
end FrontierFwd5CholQS1_S5
