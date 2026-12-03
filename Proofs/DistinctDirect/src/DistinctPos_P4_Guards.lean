/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctPos_P4_Guards_Rows0
import DistinctPos_P4_Guards_Rows1
import DistinctPos_P4_Guards_Rows2
import DistinctPos_P4_Guards_Rows3
import DistinctPos_P4_Guards_Rows4
import DistinctPos_P4_Guards_Rows5
import DistinctPos_P4_Guards_Rows6
import DistinctPos_P4_Guards_Rows7
import DistinctPos_P4_Guards_Rows8
import DistinctPos_P4_Guards_Rows9
namespace DistinctPos_P4_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_P4
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
open FrontierFwd5CholPR_S5 (guardBatch guardBatchJoin)
theorem guardsFastOk : guardBatch (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 0 580 = true := by
  exact (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 0 300 280 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 0 120 180 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 0 60 60 guardGroup0 guardGroup1) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 120 60 120 guardGroup2 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 180 60 60 guardGroup3 guardGroup4))) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 300 120 160 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 300 60 60 guardGroup5 guardGroup6) (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 420 60 100 guardGroup7 (guardBatchJoin (Int.ofNat (2 ^ 176)) denomDist5 580 tabP4Dist tabGram_P4 480 60 40 guardGroup8 guardGroup9))))
end
end DistinctPos_P4_Checks
