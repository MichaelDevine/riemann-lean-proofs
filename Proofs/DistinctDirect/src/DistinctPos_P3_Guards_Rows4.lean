/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctCholData_P3
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580RowSplit
import FrontierFwd5CholPR_S5_Guards_Core
namespace DistinctPos_P3_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_P3
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
open FrontierFwd5CholPR_S5 (guardBatch guardBatchJoin)
private theorem guardRows240 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 240 5 = true := by decide +kernel
private theorem guardRows245 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 245 5 = true := by decide +kernel
private theorem guardRows250 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 250 5 = true := by decide +kernel
private theorem guardRows255 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 255 5 = true := by decide +kernel
private theorem guardRows260 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 260 5 = true := by decide +kernel
private theorem guardRows265 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 265 5 = true := by decide +kernel
private theorem guardRows270 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 270 5 = true := by decide +kernel
private theorem guardRows275 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 275 5 = true := by decide +kernel
private theorem guardRows280 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 280 5 = true := by decide +kernel
private theorem guardRows285 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 285 5 = true := by decide +kernel
private theorem guardRows290 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 290 5 = true := by decide +kernel
private theorem guardRows295 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 295 5 = true := by decide +kernel
theorem guardGroup4 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 240 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 240 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 240 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 240 5 10 guardRows240 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 245 5 5 guardRows245 guardRows250)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 255 5 10 guardRows255 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 260 5 5 guardRows260 guardRows265))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 270 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 270 5 10 guardRows270 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 275 5 5 guardRows275 guardRows280)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 285 5 10 guardRows285 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 290 5 5 guardRows290 guardRows295))))
end
end DistinctPos_P3_Checks
