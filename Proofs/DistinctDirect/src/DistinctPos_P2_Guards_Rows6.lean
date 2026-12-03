/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctCholData_P2
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580RowSplit
import FrontierFwd5CholPR_S5_Guards_Core
namespace DistinctPos_P2_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_P2
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
open FrontierFwd5CholPR_S5 (guardBatch guardBatchJoin)
private theorem guardRows360 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 360 5 = true := by decide +kernel
private theorem guardRows365 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 365 5 = true := by decide +kernel
private theorem guardRows370 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 370 5 = true := by decide +kernel
private theorem guardRows375 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 375 5 = true := by decide +kernel
private theorem guardRows380 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 380 5 = true := by decide +kernel
private theorem guardRows385 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 385 5 = true := by decide +kernel
private theorem guardRows390 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 390 5 = true := by decide +kernel
private theorem guardRows395 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 395 5 = true := by decide +kernel
private theorem guardRows400 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 400 5 = true := by decide +kernel
private theorem guardRows405 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 405 5 = true := by decide +kernel
private theorem guardRows410 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 410 5 = true := by decide +kernel
private theorem guardRows415 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 415 5 = true := by decide +kernel
theorem guardGroup6 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 360 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 360 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 360 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 360 5 10 guardRows360 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 365 5 5 guardRows365 guardRows370)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 375 5 10 guardRows375 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 380 5 5 guardRows380 guardRows385))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 390 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 390 5 10 guardRows390 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 395 5 5 guardRows395 guardRows400)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 405 5 10 guardRows405 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP2Dist tabGram_P2 410 5 5 guardRows410 guardRows415))))
end
end DistinctPos_P2_Checks
