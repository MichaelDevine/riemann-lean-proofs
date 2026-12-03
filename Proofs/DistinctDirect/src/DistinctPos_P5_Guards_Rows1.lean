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
private theorem guardRows60 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 60 5 = true := by decide +kernel
private theorem guardRows65 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 65 5 = true := by decide +kernel
private theorem guardRows70 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 70 5 = true := by decide +kernel
private theorem guardRows75 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 75 5 = true := by decide +kernel
private theorem guardRows80 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 80 5 = true := by decide +kernel
private theorem guardRows85 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 85 5 = true := by decide +kernel
private theorem guardRows90 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 90 5 = true := by decide +kernel
private theorem guardRows95 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 95 5 = true := by decide +kernel
private theorem guardRows100 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 100 5 = true := by decide +kernel
private theorem guardRows105 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 105 5 = true := by decide +kernel
private theorem guardRows110 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 110 5 = true := by decide +kernel
private theorem guardRows115 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 115 5 = true := by decide +kernel
theorem guardGroup1 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 60 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 60 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 60 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 60 5 10 guardRows60 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 65 5 5 guardRows65 guardRows70)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 75 5 10 guardRows75 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 80 5 5 guardRows80 guardRows85))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 90 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 90 5 10 guardRows90 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 95 5 5 guardRows95 guardRows100)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 105 5 10 guardRows105 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP5Dist tabGram_P5 110 5 5 guardRows110 guardRows115))))
end
end DistinctPos_P5_Checks
