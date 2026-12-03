/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Strict positive-definiteness of `tabM5 / denom5` via `2^174` integer Cholesky Gram repair. -/
import FrontierPricePositivity5_Transpose
import FrontierPricePositivity5_Checked
namespace FrontierPricePositivity5
open Frontier580Finite5 Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceGram5
open Frontier318Finite (rationalTable toReal massList rowSurplus guards_of_tests)
open Frontier318Product (All)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private def liftZ5 (m : Matrix W4 W4 ℤ) : Matrix W4 W4 ℝ := fun i j => (m i j : ℝ)

theorem tabM5_posDef : (toReal (rationalTable (read tabM5 : Matrix W4 W4 ℤ) denom5)).PosDef := by
  have hlt : (read tabLT5 : Matrix W4 W4 ℤ) = (read tabL5 : Matrix W4 W4 ℤ).transpose := by
    have hr : ∀ r ∈ tabL5.toList, r.size = 580 := fun r hr => by simpa using List.all_eq_true.mp lRect5 r hr
    have htr : eqMatIntH (tabLT5.toList.map Array.toList) (transposeLH 580 (tabL5.toList.map Array.toList)) = true := by
      simpa only [mapToList_eq, fastTrans_eq] using lTransFast5
    exact read_transpose_of_listsH tabL5 tabLT5 580 580 hr (eqMatIntH_eq htr)
  have hprod : (read tabGram5 : Matrix W4 W4 ℤ) = (read tabL5 : Matrix W4 W4 ℤ) * (read tabL5 : Matrix W4 W4 ℤ).transpose := by
    rw [← hlt]; exact confirmedGram5
  have hmsym : (read tabM5 : Matrix W4 W4 ℤ).transpose = (read tabM5 : Matrix W4 W4 ℤ) :=
    FrontierPriceLinNM5.tabM5_sym
  have hsym : (toReal (rationalTable (read tabM5 : Matrix W4 W4 ℤ) denom5)).IsHermitian := by
    change (toReal (rationalTable (read tabM5 : Matrix W4 W4 ℤ) denom5)).conjTranspose = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [toReal, rationalTable, Matrix.transpose_apply]
    have hij := congrFun (congrFun hmsym i) j
    simp only [Matrix.transpose_apply] at hij
    rw [hij]
  have hok := guardsFastOk5
  unfold checkGuardsFast5 at hok
  rw [forceIntH_eq, forceIntH_eq] at hok
  have hguards : All (fun i => rowSurplus tabM5 tabGram5 (2 ^ 174) denom5 580 i = true) 580 := by
    refine all_of_lt5 580 (fun i hi => ?_)
    have hs := surplusRows5_sound (Int.ofNat (2 ^ 174)) denom5 580 0 tabM5.toList tabGram5.toList 580 i hok hi
    have hrow1 : tabM5.toList.getD i #[] = row tabM5 i := by simp [row, List.getD_eq_getElem?_getD]
    have hrow2 : tabGram5.toList.getD i #[] = row tabGram5 i := by simp [row, List.getD_eq_getElem?_getD]
    rw [Nat.zero_add, hrow1, hrow2, show (Int.ofNat (2 ^ 174) : ℤ) = (2 : ℤ) ^ 174 by norm_num] at hs
    unfold rowSurplus
    exact decide_eq_true hs
  let w : Matrix W4 W4 ℝ := (((2 : ℤ) ^ 174 : ℝ) * (denom5 : ℝ)) • toReal (rationalTable (read tabM5 : Matrix W4 W4 ℤ) denom5)
  let v : Matrix W4 W4 ℝ := (denom5 : ℝ) • liftZ5 (read tabGram5 : Matrix W4 W4 ℤ)
  have dp : (0 : ℤ) < denom5 := by norm_num [denom5]
  have sp : (0 : ℤ) < (2 : ℤ) ^ 174 := by norm_num
  have hrg : liftZ5 ((read tabL5 : Matrix W4 W4 ℤ) * (read tabL5 : Matrix W4 W4 ℤ).transpose) =
      liftZ5 (read tabL5 : Matrix W4 W4 ℤ) * (liftZ5 (read tabL5 : Matrix W4 W4 ℤ)).conjTranspose := by
    ext i j; simp [liftZ5, Matrix.mul_apply]
  have venc : v.PosSemidef := by
    have hg : (liftZ5 (read tabGram5 : Matrix W4 W4 ℤ)).PosSemidef := by
      rw [hprod, hrg]; exact Matrix.posSemidef_self_mul_conjTranspose _
    exact hg.smul (by exact_mod_cast dp.le)
  have ws : w.IsHermitian := by
    change ((((2 : ℤ) ^ 174 : ℝ) * (denom5 : ℝ)) • toReal (rationalTable (read tabM5 : Matrix W4 W4 ℤ) denom5)).conjTranspose = _
    rw [Matrix.conjTranspose_smul, hsym.eq]; simp [w]
  let r := w - v - 1
  have rs : r.IsHermitian := (ws.sub venc.1).sub (by simp)
  have wp : (((2 : ℤ) ^ 174 : ℝ) * (denom5 : ℝ)) > 0 := mul_pos (by exact_mod_cast sp) (by exact_mod_cast dp)
  have cell (i j : W4) : (w - v) i j = (((2 : ℤ) ^ 174 * (read tabM5 : Matrix W4 W4 ℤ) i j - denom5 * (read tabGram5 : Matrix W4 W4 ℤ) i j : ℤ) : ℝ) := by
    change ((2 : ℤ) ^ 174 : ℝ) * (denom5 : ℝ) * ((((read tabM5 : Matrix W4 W4 ℤ) i j : ℤ) : ℚ) / (denom5 : ℚ) : ℚ) -
      (denom5 : ℝ) * ((read tabGram5 : Matrix W4 W4 ℤ) i j : ℝ) = _
    push_cast; field_simp [(by exact_mod_cast dp.ne' : (denom5 : ℝ) ≠ 0)]; norm_num; ring
  have rr (i j : W4) : r i j = (((2 : ℤ) ^ 174 * (read tabM5 : Matrix W4 W4 ℤ) i j - denom5 * (read tabGram5 : Matrix W4 W4 ℤ) i j : ℤ) : ℝ) - (if i = j then 1 else 0) := by
    simp only [r, Matrix.sub_apply, Matrix.one_apply] at *
    exact congrArg (fun z => z - (if i = j then (1 : ℝ) else 0)) (cell i j)
  have surplus := guards_of_tests tabM5 tabGram5 ((2 : ℤ) ^ 174) denom5 hguards
  have rpos : r.PosSemidef := by
    apply FortyBoxSimpleRelease.diag_dominant r rs
    intro i
    have h : (1 : ℝ) + (∑ j : W4, if i = j then (0 : ℝ) else |(((2 : ℤ) ^ 174 * (read tabM5 : Matrix W4 W4 ℤ) i j - denom5 * (read tabGram5 : Matrix W4 W4 ℤ) i j : ℤ) : ℝ)|)
        ≤ (((2 : ℤ) ^ 174 * (read tabM5 : Matrix W4 W4 ℤ) i i - denom5 * (read tabGram5 : Matrix W4 W4 ℤ) i i : ℤ) : ℝ) := by exact_mod_cast surplus i
    have hdiag : r i i = (((2 : ℤ) ^ 174 * (read tabM5 : Matrix W4 W4 ℤ) i i - denom5 * (read tabGram5 : Matrix W4 W4 ℤ) i i : ℤ) : ℝ) - 1 := by
      rw [rr]; simp only [↓reduceIte]
    rw [hdiag]
    have eh (j : W4) : (if i = j then (0 : ℝ) else |r i j|) =
        (if i = j then (0 : ℝ) else |(((2 : ℤ) ^ 174 * (read tabM5 : Matrix W4 W4 ℤ) i j - denom5 * (read tabGram5 : Matrix W4 W4 ℤ) i j : ℤ) : ℝ)|) := by
      split_ifs with d
      · rfl
      · rw [rr]; simp only [d, ↓reduceIte, sub_zero]
    simp_rw [eh]; linarith
  have pos : (v + r + 1).PosDef := Matrix.PosDef.one.posSemidef_add (venc.add rpos)
  have heqw : v + r + 1 = w := by change v + (w - v - 1) + 1 = w; abel
  rw [heqw] at pos
  have pos' := pos.smul (inv_pos.mpr wp)
  change (((((2 : ℤ) ^ 174 : ℝ) * (denom5 : ℝ))⁻¹) • ((((2 : ℤ) ^ 174 : ℝ) * (denom5 : ℝ)) • toReal (rationalTable (read tabM5 : Matrix W4 W4 ℤ) denom5))).PosDef at pos'
  rwa [smul_smul, inv_mul_cancel₀ wp.ne', one_smul] at pos'

#print axioms tabM5_posDef
end
end FrontierPricePositivity5
