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
private theorem guardRows120 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 120 5 = true := by decide +kernel
private theorem guardRows125 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 125 5 = true := by decide +kernel
private theorem guardRows130 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 130 5 = true := by decide +kernel
private theorem guardRows135 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 135 5 = true := by decide +kernel
private theorem guardRows140 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 140 5 = true := by decide +kernel
private theorem guardRows145 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 145 5 = true := by decide +kernel
private theorem guardRows150 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 150 5 = true := by decide +kernel
private theorem guardRows155 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 155 5 = true := by decide +kernel
private theorem guardRows160 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 160 5 = true := by decide +kernel
private theorem guardRows165 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 165 5 = true := by decide +kernel
private theorem guardRows170 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 170 5 = true := by decide +kernel
private theorem guardRows175 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 175 5 = true := by decide +kernel
theorem guardGroup2 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 120 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 120 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 120 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 120 5 10 guardRows120 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 125 5 5 guardRows125 guardRows130)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 135 5 10 guardRows135 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 140 5 5 guardRows140 guardRows145))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 150 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 150 5 10 guardRows150 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 155 5 5 guardRows155 guardRows160)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 165 5 10 guardRows165 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 170 5 5 guardRows170 guardRows175))))
end
end DistinctPos_P4_Checks
