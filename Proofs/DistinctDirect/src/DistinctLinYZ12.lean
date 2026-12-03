/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise linear checks for `tabY1Dist` and `tabZ2Dist`. Apache-2.0. -/
import DistinctLinYZ12_y1_chk_Rows0
import DistinctLinYZ12_y1_chk_Rows1
import DistinctLinYZ12_y1_chk_Rows2
import DistinctLinYZ12_y1_chk_Rows3
import DistinctLinYZ12_y1_chk_Rows4
import DistinctLinYZ12_y1_chk_Rows5
import DistinctLinYZ12_y1_chk_Rows6
import DistinctLinYZ12_y1_chk_Rows7
import DistinctLinYZ12_y1_chk_Rows8
import DistinctLinYZ12_y1_chk_Rows9
import DistinctLinYZ12_z2_chk_Rows0
import DistinctLinYZ12_z2_chk_Rows1
import DistinctLinYZ12_z2_chk_Rows2
import DistinctLinYZ12_z2_chk_Rows3
import DistinctLinYZ12_z2_chk_Rows4
import DistinctLinYZ12_z2_chk_Rows5
import DistinctLinYZ12_z2_chk_Rows6
import DistinctLinYZ12_z2_chk_Rows7
import DistinctLinYZ12_z2_chk_Rows8
import DistinctLinYZ12_z2_chk_Rows9
namespace DistinctLinYZ12
open Frontier580Finite5 FrontierPriceTrial5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem y1_chk : checkAdd100 tabY1Dist.toList tabY5.toList DistinctBankData_ExY1.sym_ExY1.toList 580 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 300 280 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 120 180 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 60 60 y1_chk_group0 y1_chk_group1) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 120 60 120 y1_chk_group2 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 180 60 60 y1_chk_group3 y1_chk_group4))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 120 160 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 60 60 y1_chk_group5 y1_chk_group6) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 420 60 100 y1_chk_group7 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 480 60 40 y1_chk_group8 y1_chk_group9))))

private theorem z2_chk : checkAdd100 tabZ2Dist.toList tabZ5.toList DistinctBankData_ExZ2.sym_ExZ2.toList 580 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 300 280 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 120 180 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 60 60 z2_chk_group0 z2_chk_group1) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 120 60 120 z2_chk_group2 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 180 60 60 z2_chk_group3 z2_chk_group4))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 120 160 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 60 60 z2_chk_group5 z2_chk_group6) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 420 60 100 z2_chk_group7 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 480 60 40 z2_chk_group8 z2_chk_group9))))


theorem tabY1Dist_eq (i j : W4) :
    (read tabY1Dist : Matrix W4 W4 ℤ) i j =
      (read tabY5 : Matrix W4 W4 ℤ) i j + 100 * (read DistinctBankData_ExY1.sym_ExY1 : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAdd100_get tabY1Dist.toList tabY5.toList DistinctBankData_ExY1.sym_ExY1.toList 580 i.val y1_chk i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heq, add100Row_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt)]

theorem tabZ2Dist_eq (i j : W4) :
    (read tabZ2Dist : Matrix W4 W4 ℤ) i j =
      (read tabZ5 : Matrix W4 W4 ℤ) i j + 100 * (read DistinctBankData_ExZ2.sym_ExZ2 : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAdd100_get tabZ2Dist.toList tabZ5.toList DistinctBankData_ExZ2.sym_ExZ2.toList 580 i.val z2_chk i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heq, add100Row_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt)]
end
end DistinctLinYZ12
