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
private theorem guardRows420 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 420 5 = true := by decide +kernel
private theorem guardRows425 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 425 5 = true := by decide +kernel
private theorem guardRows430 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 430 5 = true := by decide +kernel
private theorem guardRows435 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 435 5 = true := by decide +kernel
private theorem guardRows440 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 440 5 = true := by decide +kernel
private theorem guardRows445 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 445 5 = true := by decide +kernel
private theorem guardRows450 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 450 5 = true := by decide +kernel
private theorem guardRows455 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 455 5 = true := by decide +kernel
private theorem guardRows460 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 460 5 = true := by decide +kernel
private theorem guardRows465 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 465 5 = true := by decide +kernel
private theorem guardRows470 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 470 5 = true := by decide +kernel
private theorem guardRows475 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 475 5 = true := by decide +kernel
theorem guardGroup7 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 420 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 420 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 420 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 420 5 10 guardRows420 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 425 5 5 guardRows425 guardRows430)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 435 5 10 guardRows435 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 440 5 5 guardRows440 guardRows445))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 450 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 450 5 10 guardRows450 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 455 5 5 guardRows455 guardRows460)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 465 5 10 guardRows465 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 470 5 5 guardRows470 guardRows475))))
end
end DistinctPos_P3_Checks
