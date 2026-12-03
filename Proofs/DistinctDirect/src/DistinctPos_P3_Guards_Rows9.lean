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
private theorem guardRows540 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 540 5 = true := by decide +kernel
private theorem guardRows545 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 545 5 = true := by decide +kernel
private theorem guardRows550 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 550 5 = true := by decide +kernel
private theorem guardRows555 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 555 5 = true := by decide +kernel
private theorem guardRows560 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 560 5 = true := by decide +kernel
private theorem guardRows565 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 565 5 = true := by decide +kernel
private theorem guardRows570 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 570 5 = true := by decide +kernel
private theorem guardRows575 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 575 5 = true := by decide +kernel
theorem guardGroup9 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 540 40 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 540 20 20 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 540 10 10 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 540 5 5 guardRows540 guardRows545) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 550 5 5 guardRows550 guardRows555)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 560 10 10 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 560 5 5 guardRows560 guardRows565) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP3Dist tabGram_P3 570 5 5 guardRows570 guardRows575)))
end
end DistinctPos_P3_Checks
