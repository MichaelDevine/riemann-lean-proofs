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
private theorem guardRows480 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 480 5 = true := by decide +kernel
private theorem guardRows485 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 485 5 = true := by decide +kernel
private theorem guardRows490 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 490 5 = true := by decide +kernel
private theorem guardRows495 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 495 5 = true := by decide +kernel
private theorem guardRows500 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 500 5 = true := by decide +kernel
private theorem guardRows505 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 505 5 = true := by decide +kernel
private theorem guardRows510 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 510 5 = true := by decide +kernel
private theorem guardRows515 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 515 5 = true := by decide +kernel
private theorem guardRows520 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 520 5 = true := by decide +kernel
private theorem guardRows525 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 525 5 = true := by decide +kernel
private theorem guardRows530 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 530 5 = true := by decide +kernel
private theorem guardRows535 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 535 5 = true := by decide +kernel
theorem guardGroup8 : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 480 60 = true :=
  (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 480 30 30 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 480 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 480 5 10 guardRows480 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 485 5 5 guardRows485 guardRows490)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 495 5 10 guardRows495 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 500 5 5 guardRows500 guardRows505))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 510 15 15 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 510 5 10 guardRows510 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 515 5 5 guardRows515 guardRows520)) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 525 5 10 guardRows525 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabM1Dist tabGram_M1 530 5 5 guardRows530 guardRows535))))
end
end DistinctPos_M1_Checks
