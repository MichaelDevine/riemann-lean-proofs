/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabKDist`, `tabM1Dist`, `tabP3Dist`, `tabP4Dist`, `tabP5Dist`,
   and symmetry of `tabKDist` and `tabM1Dist`. Apache-2.0. -/
import DistinctLinKMP5_AffineCore
namespace DistinctLinKMP5
open Frontier580Finite5 FrontierDistinctAssembly5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem chk_p5_row120 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 120 5 = true := by decide +kernel

private theorem chk_p5_row125 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 125 5 = true := by decide +kernel

private theorem chk_p5_row130 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 130 5 = true := by decide +kernel

private theorem chk_p5_row135 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 135 5 = true := by decide +kernel

private theorem chk_p5_row140 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 140 5 = true := by decide +kernel

private theorem chk_p5_row145 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 145 5 = true := by decide +kernel

private theorem chk_p5_row150 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 150 5 = true := by decide +kernel

private theorem chk_p5_row155 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 155 5 = true := by decide +kernel

private theorem chk_p5_row160 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 160 5 = true := by decide +kernel

private theorem chk_p5_row165 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 165 5 = true := by decide +kernel

private theorem chk_p5_row170 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 170 5 = true := by decide +kernel

private theorem chk_p5_row175 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 175 5 = true := by decide +kernel

theorem chk_p5_group2 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 120 60 = true :=
  (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 120 30 30 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 120 15 15 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 120 5 10 chk_p5_row120 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 125 5 5 chk_p5_row125 chk_p5_row130)) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 135 5 10 chk_p5_row135 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 140 5 5 chk_p5_row140 chk_p5_row145))) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 150 15 15 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 150 5 10 chk_p5_row150 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 155 5 5 chk_p5_row155 chk_p5_row160)) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 165 5 10 chk_p5_row165 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 170 5 5 chk_p5_row170 chk_p5_row175))))

end
end DistinctLinKMP5
