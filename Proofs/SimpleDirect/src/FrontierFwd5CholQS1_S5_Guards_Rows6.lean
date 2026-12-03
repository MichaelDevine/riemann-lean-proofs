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
private theorem guardRows360 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 360 5 = true := by decide +kernel
private theorem guardRows365 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 365 5 = true := by decide +kernel
private theorem guardRows370 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 370 5 = true := by decide +kernel
private theorem guardRows375 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 375 5 = true := by decide +kernel
private theorem guardRows380 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 380 5 = true := by decide +kernel
private theorem guardRows385 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 385 5 = true := by decide +kernel
private theorem guardRows390 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 390 5 = true := by decide +kernel
private theorem guardRows395 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 395 5 = true := by decide +kernel
private theorem guardRows400 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 400 5 = true := by decide +kernel
private theorem guardRows405 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 405 5 = true := by decide +kernel
private theorem guardRows410 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 410 5 = true := by decide +kernel
private theorem guardRows415 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 415 5 = true := by decide +kernel
theorem guardGroup6 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 360 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 360 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 360 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 360 5 10 guardRows360 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 365 5 5 guardRows365 guardRows370)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 375 5 10 guardRows375 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 380 5 5 guardRows380 guardRows385))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 390 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 390 5 10 guardRows390 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 395 5 5 guardRows395 guardRows400)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 405 5 10 guardRows405 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qS1Fwd tabG 410 5 5 guardRows410 guardRows415))))
end
end FrontierFwd5CholQS1_S5
