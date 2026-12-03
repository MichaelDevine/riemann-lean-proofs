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
private theorem guardRows0 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 0 5 = true := by decide +kernel
private theorem guardRows5 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 5 5 = true := by decide +kernel
private theorem guardRows10 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 10 5 = true := by decide +kernel
private theorem guardRows15 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 15 5 = true := by decide +kernel
private theorem guardRows20 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 20 5 = true := by decide +kernel
private theorem guardRows25 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 25 5 = true := by decide +kernel
private theorem guardRows30 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 30 5 = true := by decide +kernel
private theorem guardRows35 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 35 5 = true := by decide +kernel
private theorem guardRows40 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 40 5 = true := by decide +kernel
private theorem guardRows45 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 45 5 = true := by decide +kernel
private theorem guardRows50 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 50 5 = true := by decide +kernel
private theorem guardRows55 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 55 5 = true := by decide +kernel
theorem guardGroup0 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 0 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 0 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 0 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 0 5 10 guardRows0 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 5 5 5 guardRows5 guardRows10)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 15 5 10 guardRows15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 20 5 5 guardRows20 guardRows25))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 30 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 30 5 10 guardRows30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 35 5 5 guardRows35 guardRows40)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 45 5 10 guardRows45 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 50 5 5 guardRows50 guardRows55))))
end
end FrontierFwd5CholQR1_S5
