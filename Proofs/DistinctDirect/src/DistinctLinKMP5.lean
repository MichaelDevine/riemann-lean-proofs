/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabKDist`, `tabM1Dist`, `tabP3Dist`, `tabP4Dist`, `tabP5Dist`,
   and symmetry of `tabKDist` and `tabM1Dist`. Apache-2.0. -/
import DistinctLinKMP5_chk_k_Rows0
import DistinctLinKMP5_chk_k_Rows1
import DistinctLinKMP5_chk_k_Rows2
import DistinctLinKMP5_chk_k_Rows3
import DistinctLinKMP5_chk_k_Rows4
import DistinctLinKMP5_chk_k_Rows5
import DistinctLinKMP5_chk_k_Rows6
import DistinctLinKMP5_chk_k_Rows7
import DistinctLinKMP5_chk_k_Rows8
import DistinctLinKMP5_chk_k_Rows9
import DistinctLinKMP5_chk_m1_Rows0
import DistinctLinKMP5_chk_m1_Rows1
import DistinctLinKMP5_chk_m1_Rows2
import DistinctLinKMP5_chk_m1_Rows3
import DistinctLinKMP5_chk_m1_Rows4
import DistinctLinKMP5_chk_m1_Rows5
import DistinctLinKMP5_chk_m1_Rows6
import DistinctLinKMP5_chk_m1_Rows7
import DistinctLinKMP5_chk_m1_Rows8
import DistinctLinKMP5_chk_m1_Rows9
import DistinctLinKMP5_chk_p3_Rows0
import DistinctLinKMP5_chk_p3_Rows1
import DistinctLinKMP5_chk_p3_Rows2
import DistinctLinKMP5_chk_p3_Rows3
import DistinctLinKMP5_chk_p3_Rows4
import DistinctLinKMP5_chk_p3_Rows5
import DistinctLinKMP5_chk_p3_Rows6
import DistinctLinKMP5_chk_p3_Rows7
import DistinctLinKMP5_chk_p3_Rows8
import DistinctLinKMP5_chk_p3_Rows9
import DistinctLinKMP5_chk_p4_Rows0
import DistinctLinKMP5_chk_p4_Rows1
import DistinctLinKMP5_chk_p4_Rows2
import DistinctLinKMP5_chk_p4_Rows3
import DistinctLinKMP5_chk_p4_Rows4
import DistinctLinKMP5_chk_p4_Rows5
import DistinctLinKMP5_chk_p4_Rows6
import DistinctLinKMP5_chk_p4_Rows7
import DistinctLinKMP5_chk_p4_Rows8
import DistinctLinKMP5_chk_p4_Rows9
import DistinctLinKMP5_chk_p5_Rows0
import DistinctLinKMP5_chk_p5_Rows1
import DistinctLinKMP5_chk_p5_Rows2
import DistinctLinKMP5_chk_p5_Rows3
import DistinctLinKMP5_chk_p5_Rows4
import DistinctLinKMP5_chk_p5_Rows5
import DistinctLinKMP5_chk_p5_Rows6
import DistinctLinKMP5_chk_p5_Rows7
import DistinctLinKMP5_chk_p5_Rows8
import DistinctLinKMP5_chk_p5_Rows9
import DistinctLinKMP5_SymK
import DistinctLinKMP5_SymM1
namespace DistinctLinKMP5
open Frontier580Finite5 FrontierDistinctAssembly5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem chk_k : checkAffRows true c_neg_den5 0 tabKDist.toList tabZ2Dist.toList tabP2Dist.toList 580 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 300 280 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 120 180 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 60 60 chk_k_group0 chk_k_group1) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 120 60 120 chk_k_group2 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 180 60 60 chk_k_group3 chk_k_group4))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 120 160 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 60 60 chk_k_group5 chk_k_group6) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 420 60 100 chk_k_group7 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 480 60 40 chk_k_group8 chk_k_group9))))

private theorem chk_m1 : checkAffRows false c_denDist5 0 tabM1Dist.toList tabKDist.toList tabY1Dist.toList 580 = true :=
  (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 300 280 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 120 180 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 60 60 chk_m1_group0 chk_m1_group1) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 120 60 120 chk_m1_group2 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 180 60 60 chk_m1_group3 chk_m1_group4))) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 300 120 160 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 300 60 60 chk_m1_group5 chk_m1_group6) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 420 60 100 chk_m1_group7 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 480 60 40 chk_m1_group8 chk_m1_group9))))

private theorem chk_p3 : checkAffRows false c_w3_denDist5 0 tabP3Dist.toList tabKDist.toList tabZ3Dist.toList 580 = true :=
  (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 0 300 280 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 0 120 180 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 0 60 60 chk_p3_group0 chk_p3_group1) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 120 60 120 chk_p3_group2 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 180 60 60 chk_p3_group3 chk_p3_group4))) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 120 160 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 60 60 chk_p3_group5 chk_p3_group6) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 420 60 100 chk_p3_group7 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 480 60 40 chk_p3_group8 chk_p3_group9))))

private theorem chk_p4 : checkAffRows false c_w4_denDist5 0 tabP4Dist.toList tabKDist.toList tabZ4Dist.toList 580 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 0 300 280 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 0 120 180 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 0 60 60 chk_p4_group0 chk_p4_group1) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 120 60 120 chk_p4_group2 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 180 60 60 chk_p4_group3 chk_p4_group4))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 120 160 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 60 60 chk_p4_group5 chk_p4_group6) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 420 60 100 chk_p4_group7 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 480 60 40 chk_p4_group8 chk_p4_group9))))

private theorem chk_p5 : checkAffRows false 0 0 tabP5Dist.toList tabKDist.toList tabZ5Dist.toList 580 = true :=
  (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 0 300 280 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 0 120 180 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 0 60 60 chk_p5_group0 chk_p5_group1) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 120 60 120 chk_p5_group2 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 180 60 60 chk_p5_group3 chk_p5_group4))) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 300 120 160 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 300 60 60 chk_p5_group5 chk_p5_group6) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 420 60 100 chk_p5_group7 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 480 60 40 chk_p5_group8 chk_p5_group9))))



private theorem diag_ite_eq (c : ℤ) (i j : W4) :
    (if i.val = 0 ∧ j.val = 0 then c else 0) = (if i = 0 ∧ j = 0 then c else 0) := by
  have hi : (i.val = 0) ↔ (i = 0) := ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
  have hj : (j.val = 0) ↔ (j = 0) := ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
  by_cases h : i = 0 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i.val = 0 ∧ j.val = 0) := by rwa [hi, hj]
    simp only [h, h', ↓reduceIte]

theorem tabKDist_eq (i j : W4) :
    (read tabKDist : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then -denom5 else 0) + (read tabZ2Dist : Matrix W4 W4 ℤ) i j + (read tabP2Dist : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAffRows_get true c_neg_den5 0 tabKDist.toList tabZ2Dist.toList tabP2Dist.toList 580 i.val chk_k i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _; simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget, Nat.zero_add, ↓reduceIte] at heq ⊢
  rw [heq, addDiag00_getD _ _ _ _ (by rw [zipAddI_len _ _ h1 h2]; exact j.isLt),
      zipAddI_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt),
      diag_ite_eq]
  have hc : c_neg_den5 = -denom5 := by norm_num [c_neg_den5, denom5]
  rw [hc]; ring

theorem tabM1Dist_eq (i j : W4) :
    (read tabM1Dist : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then denomDist5 else 0) + (read tabKDist : Matrix W4 W4 ℤ) i j - (read tabY1Dist : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAffRows_get false c_denDist5 0 tabM1Dist.toList tabKDist.toList tabY1Dist.toList 580 i.val chk_m1 i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _; simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at heq ⊢
  rw [heq, addDiag00_getD _ _ _ _ (by rw [zipSubI_len _ _ h1 h2]; exact j.isLt),
      zipSubI_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt),
      diag_ite_eq]
  have hc : c_denDist5 = denomDist5 := by norm_num [c_denDist5, denomDist5, denom5]
  rw [hc]; ring

theorem tabP3Dist_eq (i j : W4) :
    (read tabP3Dist : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then 587859994121400000000000000000000 else 0) + (read tabKDist : Matrix W4 W4 ℤ) i j - (read tabZ3Dist : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAffRows_get false c_w3_denDist5 0 tabP3Dist.toList tabKDist.toList tabZ3Dist.toList 580 i.val chk_p3 i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _; simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at heq ⊢
  rw [heq, addDiag00_getD _ _ _ _ (by rw [zipSubI_len _ _ h1 h2]; exact j.isLt),
      zipSubI_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt),
      diag_ite_eq]
  unfold c_w3_denDist5; ring

theorem tabP4Dist_eq (i j : W4) :
    (read tabP4Dist : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then 440894995591050000000000000000000 else 0) + (read tabKDist : Matrix W4 W4 ℤ) i j - (read tabZ4Dist : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAffRows_get false c_w4_denDist5 0 tabP4Dist.toList tabKDist.toList tabZ4Dist.toList 580 i.val chk_p4 i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _; simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at heq ⊢
  rw [heq, addDiag00_getD _ _ _ _ (by rw [zipSubI_len _ _ h1 h2]; exact j.isLt),
      zipSubI_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt),
      diag_ite_eq]
  unfold c_w4_denDist5; ring

theorem tabP5Dist_eq (i j : W4) :
    (read tabP5Dist : Matrix W4 W4 ℤ) i j =
      (read tabKDist : Matrix W4 W4 ℤ) i j - (read tabZ5Dist : Matrix W4 W4 ℤ) i j := by
  obtain ⟨h1, h2, heq⟩ := checkAffRows_get false 0 0 tabP5Dist.toList tabKDist.toList tabZ5Dist.toList 580 i.val chk_p5 i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _; simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at heq ⊢
  rw [heq, addDiag00_getD _ _ _ _ (by rw [zipSubI_len _ _ h1 h2]; exact j.isLt),
      zipSubI_getD _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt)]
  simp
end
end DistinctLinKMP5
