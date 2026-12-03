/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQR1_S5` for `FrontierFwd5CholQR1`. -/
import FrontierFwd5CholQR1_S5_Guards_Core
namespace FrontierFwd5CholQR1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQR1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private theorem guardRows420 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 420 5 = true := by decide +kernel
private theorem guardRows425 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 425 5 = true := by decide +kernel
private theorem guardRows430 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 430 5 = true := by decide +kernel
private theorem guardRows435 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 435 5 = true := by decide +kernel
private theorem guardRows440 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 440 5 = true := by decide +kernel
private theorem guardRows445 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 445 5 = true := by decide +kernel
private theorem guardRows450 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 450 5 = true := by decide +kernel
private theorem guardRows455 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 455 5 = true := by decide +kernel
private theorem guardRows460 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 460 5 = true := by decide +kernel
private theorem guardRows465 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 465 5 = true := by decide +kernel
private theorem guardRows470 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 470 5 = true := by decide +kernel
private theorem guardRows475 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 475 5 = true := by decide +kernel
theorem guardGroup7 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 420 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 420 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 420 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 420 5 10 guardRows420 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 425 5 5 guardRows425 guardRows430)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 435 5 10 guardRows435 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 440 5 5 guardRows440 guardRows445))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 450 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 450 5 10 guardRows450 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 455 5 5 guardRows455 guardRows460)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 465 5 10 guardRows465 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 470 5 5 guardRows470 guardRows475))))
end
end FrontierFwd5CholQR1_S5
