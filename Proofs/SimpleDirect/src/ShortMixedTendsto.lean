/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `tripleMM_tendsto`: the public main term for the triple (mollifier, forward one-prime kernel
   with the small primes removed, conjugated one-prime kernel) tends to `tripleValue`.
   `mollifier_main_tendsto`: the main term of the short mollifier alone tends to the rational
   `shortMixedWord (shortH c) n []` (the archive's marked limit at the empty label and the
   evaluation of its integral for the empty word). -/
import ShortMixedMain
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

theorem tripleMM_tendsto (n : ℕ) {θ R h : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 ≤ R)
    (hR1 : R ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (Kv Kw : (Fin 1 → ℝ) → ℝ) (hKv : FnRegular Kv)
    (hKw : FnRegular Kw) (hKvR : ∀ u, Kv u ≠ 0 → ∑ i, u i ≤ R)
    (hKwh : ∀ u, Kw u ≠ 0 → ∑ i, u i ≤ h) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) {mp : ℝ}
    (hM0 : Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ 2 *
      ∑ m ∈ Krange θ T, molB n θ T m * cexp T m 1) atTop (𝓝 mp)) :
    Tendsto (fun T : ℝ => WPD.MM T
      (coefSf θ R T (molB n θ T) (bigCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)))
      (WPD.kernCoef 1 Kw T)) atTop (𝓝 (tripleValue n θ Kv Kw mp)) := by
  obtain ⟨CKv, hCKv⟩ := hKv.bdd
  obtain ⟨CKw, hCKw⟩ := hKw.bdd
  have hCKv0 : 0 ≤ CKv := (abs_nonneg _).trans (hCKv 0)
  have hCKw0 : 0 ≤ CKw := (abs_nonneg _).trans (hCKw 0)
  have hsv := support_one hKv hKvR
  have hsw := support_one hKw hKwh
  have hGD := regular_mul_coord hKv hKw hR hKvR
  have hGu1 : FnRegular (fun x : Fin 1 → ℝ => Kw x * (x 0 - 1)) :=
    fnRegular_of_mul hKw.meas hCKw hKw.ae_cont (B := fun x : Fin 1 → ℝ => x 0 - 1)
      (by fun_prop) (R := h) (fun x hx i => hsw x (left_ne_zero_of_mul hx) i)
  have hGP : FnRegular (fun x : Fin 1 → ℝ => Kw x * Pc (Polynomial.X ^ (n + 1)) θ (x 0)) :=
    fnRegular_of_mul hKw.meas hCKw hKw.ae_cont
      (B := fun x : Fin 1 → ℝ => Pc (Polynomial.X ^ (n + 1)) θ (x 0))
      ((Pc_continuous _ θ).comp (continuous_apply 0)) (R := h)
      (fun x hx i => hsw x (left_ne_zero_of_mul hx) i)
  have hGa : FnRegular (fun x : Fin 1 → ℝ => Kv x * x 0) :=
    fnRegular_of_mul hKv.meas hCKv hKv.ae_cont (B := fun x : Fin 1 → ℝ => x 0)
      (by fun_prop) (R := R) (fun x hx i => hsv x (left_ne_zero_of_mul hx) i)
  have hGa2 : FnRegular (fun x : Fin 1 → ℝ => Kv x * (x 0 ^ 2 / 2)) :=
    fnRegular_of_mul hKv.meas hCKv hKv.ae_cont (B := fun x : Fin 1 → ℝ => x 0 ^ 2 / 2)
      (by fun_prop) (R := R) (fun x hx i => hsv x (left_ne_zero_of_mul hx) i)
  obtain ⟨hGW, hGWs⟩ := pairKernel_regular n hθ hKw hKwh
  have hD := lam_prime_sum_cut_tendsto _ hGD (R := h)
    (fun u hu i => (hsw u (left_ne_zero_of_mul hu) i).2) δ hδ
  have hv1 := prime_sum_cut_tendsto _ hGa hR
    (fun u hu i => (hsv u (left_ne_zero_of_mul hu) i).2) δ hδ
  have hv2 := prime_sum_cut_tendsto _ hGa2 hR
    (fun u hu i => (hsv u (left_ne_zero_of_mul hu) i).2) δ hδ
  have hs1 := lam_prime_sum_tendsto _ hGu1 (R := h)
    (fun u hu i => (hsw u (left_ne_zero_of_mul hu) i).2)
  have hs2 := lam_prime_sum_tendsto _ hGP (R := h)
    (fun u hu i => (hsw u (left_ne_zero_of_mul hu) i).2)
  have hs3 := lam_prime_sum_tendsto Kw hKw (R := h) (fun u hu i => (hsw u hu i).2)
  have hsm := taper_sum_tendsto n hθ
  have hs4 := lam_c2_pair_tendsto _ hGW (R := max h θ) (hh.trans (le_max_left _ _))
    (fun u hu i => (hGWs u hu i).2)
  have hmain := ((hD.mul hM0).add ((((hs1.add hs2).add (hs3.mul hsm)).add hs4).mul hv1)).add
    ((hs3.sub hs2).mul hv2)
  set c1 : ℝ := Real.log 4 + 4 with hc1
  have hBlim : Tendsto (fun T : ℝ => 10 * (R * CKv) * CKw *
      (((Real.log T)⁻¹ + mertC * (Real.log T)⁻¹ ^ 2) * (h + c1 * (Real.log T)⁻¹))) atTop
      (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have := ((hinv.add ((hinv.pow 2).const_mul mertC)).mul
      ((tendsto_const_nhds (x := h)).add (hinv.const_mul c1))).const_mul (10 * (R * CKv) * CKw)
    simpa using this
  unfold tripleValue
  refine tendsto_of_close hmain hBlim ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  have key := MM_triple_close hT hθ.le hθ1 hR hR1 hh1 (molB n θ T)
    (bigCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)) (WPD.kernCoef 1 Kw T) (Av := R * CKv)
    (molB_one n hθ.le T) (fun k hk => molB_squarefree hk) (fun k hk => molB_supp hT hk)
    (abs_molB_le_one' n hθ hT)
    (fun m hm => kern_supp_prime hKvR hT (bigCoef_ne_zero hm).1)
    (fun m => (abs_bigCoef_le _ _ m).trans (abs_kern_one_le hKv hR hCKv hKvR hT m))
    (fun m hm => kern_supp_prime hKwh hT hm)
  rw [triple_identity n hθ hT Kv Kw hKw hKwh (δ T)] at key
  refine key.trans ?_
  have hsumA := sum_abs_kern_div_le (K := Kw) hh hCKw hT
  have hC := mertC_nonneg
  calc (Real.log T)⁻¹ ^ 2 * (10 * (R * CKv) * (Real.log T + mertC) *
        ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, |WPD.kernCoef 1 Kw T p / p|)
      ≤ (Real.log T)⁻¹ ^ 2 * (10 * (R * CKv) * (Real.log T + mertC) *
          (CKw * ((Real.log T)⁻¹ * (h * Real.log T + c1)))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_pos.mpr hL).le 2)
        exact mul_le_mul_of_nonneg_left hsumA (by positivity)
    _ = 10 * (R * CKv) * CKw * (((Real.log T)⁻¹ + mertC * (Real.log T)⁻¹ ^ 2) *
          (h + c1 * (Real.log T)⁻¹)) := by
        field_simp

#print axioms tripleMM_tendsto
end Frontier580
end
