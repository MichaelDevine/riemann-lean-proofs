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
private theorem guardRows60 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 60 5 = true := by decide +kernel
private theorem guardRows65 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 65 5 = true := by decide +kernel
private theorem guardRows70 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 70 5 = true := by decide +kernel
private theorem guardRows75 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 75 5 = true := by decide +kernel
private theorem guardRows80 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 80 5 = true := by decide +kernel
private theorem guardRows85 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 85 5 = true := by decide +kernel
private theorem guardRows90 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 90 5 = true := by decide +kernel
private theorem guardRows95 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 95 5 = true := by decide +kernel
private theorem guardRows100 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 100 5 = true := by decide +kernel
private theorem guardRows105 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 105 5 = true := by decide +kernel
private theorem guardRows110 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 110 5 = true := by decide +kernel
private theorem guardRows115 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 115 5 = true := by decide +kernel
theorem guardGroup1 : guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 60 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 60 30 30 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 60 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 60 5 10 guardRows60 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 65 5 5 guardRows65 guardRows70)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 75 5 10 guardRows75 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 80 5 5 guardRows80 guardRows85))) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 90 15 15 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 90 5 10 guardRows90 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 95 5 5 guardRows95 guardRows100)) (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 105 5 10 guardRows105 (guardBatchJoin (Int.ofNat (2 ^ 118)) dFwd5 579 qR1Fwd tabG 110 5 5 guardRows110 guardRows115))))
end
end FrontierFwd5CholQR1_S5
