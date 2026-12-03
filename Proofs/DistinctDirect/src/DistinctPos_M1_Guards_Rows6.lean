/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctCholData_M1
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580RowSplit
import FrontierFwd5CholPR_S5_Guards_Core
namespace DistinctPos_M1_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_M1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
open FrontierFwd5CholPR_S5 (guardBatch guardBatchJoin)
private theorem guardRows360 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 360 5 = true := by decide +kernel
private theorem guardRows365 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 365 5 = true := by decide +kernel
private theorem guardRows370 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 370 5 = true := by decide +kernel
private theorem guardRows375 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 375 5 = true := by decide +kernel
private theorem guardRows380 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 380 5 = true := by decide +kernel
private theorem guardRows385 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 385 5 = true := by decide +kernel
private theorem guardRows390 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 390 5 = true := by decide +kernel
private theorem guardRows395 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 395 5 = true := by decide +kernel
private theorem guardRows400 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 400 5 = true := by decide +kernel
private theorem guardRows405 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 405 5 = true := by decide +kernel
private theorem guardRows410 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 410 5 = true := by decide +kernel
private theorem guardRows415 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 415 5 = true := by decide +kernel
theorem guardGroup6 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 360 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 360 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 360 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 360 5 10 guardRows360 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 365 5 5 guardRows365 guardRows370)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 375 5 10 guardRows375 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 380 5 5 guardRows380 guardRows385))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 390 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 390 5 10 guardRows390 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 395 5 5 guardRows395 guardRows400)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 405 5 10 guardRows405 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 410 5 5 guardRows410 guardRows415))))
end
end DistinctPos_M1_Checks
