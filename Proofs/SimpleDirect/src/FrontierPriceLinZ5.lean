/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` single-pass row verification of `tabZ5 = 100 * symZ5Blocks + scaleFwdToDen5 * (sRFwd + lRFwd)`. -/
import FrontierPriceTrialZ5
import FrontierFwd5DataR
namespace FrontierPriceLinZ5
open Frontier580Finite5 FrontierPriceTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def combZRow : List ℤ → List ℤ → List ℤ → List ℤ
  | zb :: zbs, sr :: srs, lr :: lrs =>
    Int.add (Int.mul (.ofNat 100) zb) (Int.mul scaleFwdToDen5 (Int.add sr lr)) :: combZRow zbs srs lrs
  | _, _, _ => []

private theorem combZRow_getD :
    ∀ (l1 l2 l3 : List ℤ) (k : ℕ),
      k < l1.length → k < l2.length → k < l3.length →
      (combZRow l1 l2 l3).getD k 0 = 100 * l1.getD k 0 + scaleFwdToDen5 * (l2.getD k 0 + l3.getD k 0)
  | [], _, _, _, h1, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, _, h2, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, [], _, _, _, h3 => absurd h3 (by simp)
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => by
    simp only [combZRow, List.getD_cons_zero]; rfl
  | _ :: l1, _ :: l2, _ :: l3, k + 1, h1, h2, h3 => by
    simp only [combZRow, List.getD_cons_succ]
    exact combZRow_getD l1 l2 l3 k (by simpa using h1) (by simpa using h2) (by simpa using h3)

private def checkZRows : List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, _, 0 => true
  | rz :: zs, rzb :: zbs, rsr :: srs, rlr :: lrs, k + 1 =>
    let l1 := rzb.toList
    let l2 := rsr.toList
    let l3 := rlr.toList
    Nat.beq l1.length 580 && Nat.beq l2.length 580 && Nat.beq l3.length 580 &&
    eqListIntH rz.toList (combZRow l1 l2 l3) &&
    checkZRows zs zbs srs lrs k
  | _, _, _, _, _ + 1 => false

private theorem checkZRows_get :
    ∀ (zs zbs srs lrs : List (Array ℤ)) (L k : ℕ),
      checkZRows zs zbs srs lrs L = true → k < L →
      let l1 := ((zbs[k]?).getD #[]).toList
      let l2 := ((srs[k]?).getD #[]).toList
      let l3 := ((lrs[k]?).getD #[]).toList
      l1.length = 580 ∧ l2.length = 580 ∧ l3.length = 580 ∧
      ((zs[k]?).getD #[]).toList = combZRow l1 l2 l3
  | _, _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _, _, _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, [], _, _, _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, _ :: _, [], _, _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkZRows, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, eqListIntH_eq h.1.2⟩
  | _ :: zs, _ :: zbs, _ :: srs, _ :: lrs, L + 1, k + 1, h, hk => by
    simp only [checkZRows, Bool.and_eq_true] at h
    exact checkZRows_get zs zbs srs lrs L k h.2 (by omega)

private theorem tabZ5_chk :
    checkZRows tabZ5.toList symZ5Blocks.toList sRFwd.toList lRFwd.toList 580 = true := by
  decide +kernel

theorem tabZ5_eq (i j : W4) :
    (read tabZ5 : Matrix W4 W4 ℤ) i j =
      100 * (read symZ5Blocks : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read sRFwd : Matrix W4 W4 ℤ) i j + (read lRFwd : Matrix W4 W4 ℤ) i j) := by
  obtain ⟨h1, h2, h3, heq⟩ :=
    checkZRows_get tabZ5.toList symZ5Blocks.toList sRFwd.toList lRFwd.toList 580 i.val tabZ5_chk i.isLt
  have hrow (m : FortyBoxArray.Rows) : (m.toList[i.val]?).getD #[] = row m i.val := by
    simp [row, Array.getElem?_toList]
  simp only [hrow] at h1 h2 h3 heq
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = (row m i.val).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heq, combZRow_getD _ _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt) (by rw [h3]; exact j.isLt)]

#print axioms tabZ5_eq
end
end FrontierPriceLinZ5
