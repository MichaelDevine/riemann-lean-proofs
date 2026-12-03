/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctCholData_P5
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580RowSplit
import FrontierFwd5CholPR_S5_Guards_Core
namespace DistinctPos_P5_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_P5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
open FrontierFwd5CholPR_S5 (guardBatch guardBatchJoin)
private theorem guardRows0 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 0 5 = true := by decide +kernel
private theorem guardRows5 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 5 5 = true := by decide +kernel
private theorem guardRows10 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 10 5 = true := by decide +kernel
private theorem guardRows15 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 15 5 = true := by decide +kernel
private theorem guardRows20 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 20 5 = true := by decide +kernel
private theorem guardRows25 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 25 5 = true := by decide +kernel
private theorem guardRows30 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 30 5 = true := by decide +kernel
private theorem guardRows35 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 35 5 = true := by decide +kernel
private theorem guardRows40 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 40 5 = true := by decide +kernel
private theorem guardRows45 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 45 5 = true := by decide +kernel
private theorem guardRows50 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 50 5 = true := by decide +kernel
private theorem guardRows55 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 55 5 = true := by decide +kernel
theorem guardGroup0 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 0 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 0 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 0 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 0 5 10 guardRows0 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 5 5 5 guardRows5 guardRows10)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 15 5 10 guardRows15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 20 5 5 guardRows20 guardRows25))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 30 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 30 5 10 guardRows30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 35 5 5 guardRows35 guardRows40)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 45 5 10 guardRows45 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 50 5 5 guardRows50 guardRows55))))
end
end DistinctPos_P5_Checks
