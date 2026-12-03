/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctCholData_P4
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580RowSplit
import FrontierFwd5CholPR_S5_Guards_Core
namespace DistinctPos_P4_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_P4
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
open FrontierFwd5CholPR_S5 (guardBatch guardBatchJoin)
private theorem guardRows180 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 180 5 = true := by decide +kernel
private theorem guardRows185 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 185 5 = true := by decide +kernel
private theorem guardRows190 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 190 5 = true := by decide +kernel
private theorem guardRows195 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 195 5 = true := by decide +kernel
private theorem guardRows200 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 200 5 = true := by decide +kernel
private theorem guardRows205 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 205 5 = true := by decide +kernel
private theorem guardRows210 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 210 5 = true := by decide +kernel
private theorem guardRows215 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 215 5 = true := by decide +kernel
private theorem guardRows220 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 220 5 = true := by decide +kernel
private theorem guardRows225 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 225 5 = true := by decide +kernel
private theorem guardRows230 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 230 5 = true := by decide +kernel
private theorem guardRows235 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 235 5 = true := by decide +kernel
theorem guardGroup3 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 180 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 180 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 180 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 180 5 10 guardRows180 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 185 5 5 guardRows185 guardRows190)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 195 5 10 guardRows195 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 200 5 5 guardRows200 guardRows205))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 210 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 210 5 10 guardRows210 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 215 5 5 guardRows215 guardRows220)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 225 5 10 guardRows225 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 230 5 5 guardRows230 guardRows235))))
end
end DistinctPos_P4_Checks
