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
private theorem guardRows300 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 300 5 = true := by decide +kernel
private theorem guardRows305 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 305 5 = true := by decide +kernel
private theorem guardRows310 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 310 5 = true := by decide +kernel
private theorem guardRows315 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 315 5 = true := by decide +kernel
private theorem guardRows320 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 320 5 = true := by decide +kernel
private theorem guardRows325 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 325 5 = true := by decide +kernel
private theorem guardRows330 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 330 5 = true := by decide +kernel
private theorem guardRows335 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 335 5 = true := by decide +kernel
private theorem guardRows340 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 340 5 = true := by decide +kernel
private theorem guardRows345 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 345 5 = true := by decide +kernel
private theorem guardRows350 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 350 5 = true := by decide +kernel
private theorem guardRows355 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 355 5 = true := by decide +kernel
theorem guardGroup5 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 300 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 300 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 300 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 300 5 10 guardRows300 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 305 5 5 guardRows305 guardRows310)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 315 5 10 guardRows315 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 320 5 5 guardRows320 guardRows325))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 330 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 330 5 10 guardRows330 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 335 5 5 guardRows335 guardRows340)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 345 5 10 guardRows345 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 350 5 5 guardRows350 guardRows355))))
end
end DistinctPos_P5_Checks
