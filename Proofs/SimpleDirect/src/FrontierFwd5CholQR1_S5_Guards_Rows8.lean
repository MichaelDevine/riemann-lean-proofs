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
private theorem guardRows480 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 480 5 = true := by decide +kernel
private theorem guardRows485 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 485 5 = true := by decide +kernel
private theorem guardRows490 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 490 5 = true := by decide +kernel
private theorem guardRows495 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 495 5 = true := by decide +kernel
private theorem guardRows500 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 500 5 = true := by decide +kernel
private theorem guardRows505 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 505 5 = true := by decide +kernel
private theorem guardRows510 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 510 5 = true := by decide +kernel
private theorem guardRows515 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 515 5 = true := by decide +kernel
private theorem guardRows520 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 520 5 = true := by decide +kernel
private theorem guardRows525 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 525 5 = true := by decide +kernel
private theorem guardRows530 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 530 5 = true := by decide +kernel
private theorem guardRows535 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 535 5 = true := by decide +kernel
theorem guardGroup8 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 480 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 480 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 480 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 480 5 10 guardRows480 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 485 5 5 guardRows485 guardRows490)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 495 5 10 guardRows495 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 500 5 5 guardRows500 guardRows505))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 510 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 510 5 10 guardRows510 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 515 5 5 guardRows515 guardRows520)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 525 5 10 guardRows525 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 530 5 5 guardRows530 guardRows535))))
end
end FrontierFwd5CholQR1_S5
