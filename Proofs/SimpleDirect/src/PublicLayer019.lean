/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer018
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainT2_HypRows

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem rowS_zero (F : ℝ → ℝ) (β c : ℝ) : rowS F β c 0 = 0 := by
  unfold rowS
  simp [vterm_zero_left]

theorem colS_zero {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β c : ℝ) : colS F β c 0 = 0 := by
  unfold colS
  simp [vterm_zero_right h]

namespace HR

theorem rowS_eq (F : ℝ → ℝ) (β c : ℝ) (m : ℕ) :
    rowS F β c m = (al c m : ℂ) * ∑' i : ℕ,
      ((F (2 * π * β * m * ((m : ℝ) + 1 + i)) : ℝ) : ℂ)
        * e (((m : ℝ) + 1 + i) * (-((m : ℝ) * β))) := by
  unfold rowS vterm
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have h1 : ((m + 1 + i : ℕ) : ℝ) = (m : ℝ) + 1 + i := by push_cast; ring
  have h2 : -(((m : ℝ) + 1 + i) * m * β) = ((m : ℝ) + 1 + i) * (-((m : ℝ) * β)) := by ring
  rw [h1, h2]
  ring

theorem colS_eq (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) :
    colS F β c j = ∑' i : ℕ,
      ((al c ((j : ℝ) + 1 + i) * F (2 * π * β * j * ((j : ℝ) + 1 + i)) : ℝ) : ℂ)
        * e (((j : ℝ) + 1 + i) * (-((j : ℝ) * β))) := by
  unfold colS vterm
  refine tsum_congr fun i => ?_
  have h1 : ((j + 1 + i : ℕ) : ℝ) = (j : ℝ) + 1 + i := by push_cast; ring
  have h2 : -((j : ℝ) * ((j : ℝ) + 1 + i) * β) = ((j : ℝ) + 1 + i) * (-((j : ℝ) * β)) := by ring
  have h3 : 2 * π * β * ((j : ℝ) + 1 + i) * j = 2 * π * β * j * ((j : ℝ) + 1 + i) := by ring
  rw [h1, h2, h3]
  push_cast
  ring

theorem e_principal {m : ℕ} {β : ℝ} {N : ℕ} (hN : (m : ℝ) * β = N) (J i : ℕ) :
    e (((J : ℝ) + 1 + i) * (-((m : ℝ) * β))) = 1 := by
  rw [hN]
  have h : ((J : ℝ) + 1 + i) * (-(N : ℝ)) = ((-(((J + 1 + i) * N : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e_intCast]

theorem norm_rowS_le_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      Real.sin (π * ((m : ℝ) * β)) ≠ 0 →
      ‖rowS F β c m‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T m / |Real.sin (π * ((m : ℝ) * β))| := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_row_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc m hm hsin => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc m hm
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (2 * π * β * m * x))
      (2 * π * β * m * deriv F (2 * π * β * m * x)) x := hasDerivAt_row hF β m
  have hfi := integrableOn_row hF hT0 hβ0 hm
  have hsum := (sum_sub_integral_le (J := m) (fun x _ => hder x) hfi hint).1
  have hα : Real.sin (π * (-((m : ℝ) * β))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  have habs : |Real.sin (π * (-((m : ℝ) * β)))| = |Real.sin (π * ((m : ℝ) * β))| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have hsub : Set.Ioi ((m : ℝ) + 1) ⊆ Set.Ioi (m : ℝ) := Set.Ioi_subset_Ioi (by linarith)
  have habel := abel_tsum_le (J := m) hα (fun x _ => hder x) (hint.mono_set hsub) hsum
  rw [habs] at habel
  have hmono : ∫ x in Set.Ioi ((m : ℝ) + 1), |2 * π * β * m * deriv F (2 * π * β * m * x)|
      ≤ ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)| :=
    setIntegral_mono_set hint.abs (Eventually.of_forall fun x => abs_nonneg _)
      (Eventually.of_forall hsub)
  have hpos : 0 < |Real.sin (π * ((m : ℝ) * β))| := abs_pos.mpr hsin
  rw [rowS_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |al c m| * ‖∑' i : ℕ, ((F (2 * π * β * m * ((m : ℝ) + 1 + i)) : ℝ) : ℂ)
          * e (((m : ℝ) + 1 + i) * (-((m : ℝ) * β)))‖
      ≤ |al c m| * (1 / |Real.sin (π * ((m : ℝ) * β))|
          * ∫ x in Set.Ioi ((m : ℝ) + 1), |2 * π * β * m * deriv F (2 * π * β * m * x)|) :=
        mul_le_mul_of_nonneg_left habel (abs_nonneg _)
    _ ≤ |al c m| * (1 / |Real.sin (π * ((m : ℝ) * β))|
          * ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)|) := by
        gcongr
    _ = (|al c m| * ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)|)
          / |Real.sin (π * ((m : ℝ) * β))| := by ring
    _ ≤ wfun (Cw * K * Real.log T ^ 2) β T m / |Real.sin (π * ((m : ℝ) * β))| :=
        div_le_div_of_nonneg_right hvar hpos.le

theorem norm_colS_le_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      Real.sin (π * ((j : ℝ) * β)) ≠ 0 →
      ‖colS F β c j‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T j / |Real.sin (π * ((j : ℝ) * β))| := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_col_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc j hj hsin => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hder : ∀ x : ℝ, (j : ℝ) ≤ x →
      HasDerivAt (fun x : ℝ => al c x * F (2 * π * β * j * x)) (dcol F β c j x) x :=
    fun x hx => hasDerivAt_col hF β c j (lt_of_lt_of_le hj0 hx)
  have hfi := integrableOn_col hF hT0 hβ0 c hj
  have hsum := (sum_sub_integral_le (J := j) hder hfi hint).1
  have hα : Real.sin (π * (-((j : ℝ) * β))) ≠ 0 := by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.mpr hsin
  have habs : |Real.sin (π * (-((j : ℝ) * β)))| = |Real.sin (π * ((j : ℝ) * β))| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have hsub : Set.Ioi ((j : ℝ) + 1) ⊆ Set.Ioi (j : ℝ) := Set.Ioi_subset_Ioi (by linarith)
  have habel := abel_tsum_le (J := j) hα (fun x hx => hder x (by linarith))
    (hint.mono_set hsub) hsum
  rw [habs] at habel
  have hmono : ∫ x in Set.Ioi ((j : ℝ) + 1), |dcol F β c j x|
      ≤ ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x| :=
    setIntegral_mono_set hint.abs (Eventually.of_forall fun x => abs_nonneg _)
      (Eventually.of_forall hsub)
  have hpos : 0 < |Real.sin (π * ((j : ℝ) * β))| := abs_pos.mpr hsin
  rw [colS_eq]
  calc ‖∑' i : ℕ, ((al c ((j : ℝ) + 1 + i) * F (2 * π * β * j * ((j : ℝ) + 1 + i)) : ℝ) : ℂ)
          * e (((j : ℝ) + 1 + i) * (-((j : ℝ) * β)))‖
      ≤ 1 / |Real.sin (π * ((j : ℝ) * β))|
          * ∫ x in Set.Ioi ((j : ℝ) + 1), |dcol F β c j x| := habel
    _ ≤ 1 / |Real.sin (π * ((j : ℝ) * β))| * ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x| := by
        gcongr
    _ = (∫ x in Set.Ioi (j : ℝ), |dcol F β c j x|) / |Real.sin (π * ((j : ℝ) * β))| := by ring
    _ ≤ wfun (Cw * K * Real.log T ^ 2) β T j / |Real.sin (π * ((j : ℝ) * β))| :=
        div_le_div_of_nonneg_right hvar hpos.le

theorem rowS_principal_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      ∀ N : ℕ, (m : ℝ) * β = N →
      ‖rowS F β c m - ((al c m * ∫ x in Set.Ioi (m : ℝ), F (2 * π * β * m * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T m := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_row_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc m hm N hN => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc m hm
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F (2 * π * β * m * x))
      (2 * π * β * m * deriv F (2 * π * β * m * x)) x := hasDerivAt_row hF β m
  have hfi := integrableOn_row hF hT0 hβ0 hm
  obtain ⟨-, hdiff⟩ := sum_sub_integral_le (J := m) (fun x _ => hder x) hfi hint
  have hrow : rowS F β c m
      = ((al c m * ∑' i : ℕ, F (2 * π * β * m * ((m : ℝ) + 1 + i)) : ℝ) : ℂ) := by
    rw [rowS_eq, Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun i => ?_
    rw [e_principal hN, mul_one]
  rw [hrow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans hvar

theorem colS_principal_gen : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      ∀ N : ℕ, (j : ℝ) * β = N →
      ‖colS F β c j - ((∫ x in Set.Ioi (j : ℝ), al c x * F (2 * π * β * j * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) β T j := by
  obtain ⟨Cw, T₀, hCw, hv⟩ := variation_col_le
  refine ⟨Cw, max T₀ 1, hCw, fun T hT K F hF β c hβ1 hβ2 hc j hj N hN => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  obtain ⟨hint, hvar⟩ := hv T (le_trans (le_max_left _ _) hT) K F hF β c hβ1 hβ2 hc j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hder : ∀ x : ℝ, (j : ℝ) ≤ x →
      HasDerivAt (fun x : ℝ => al c x * F (2 * π * β * j * x)) (dcol F β c j x) x :=
    fun x hx => hasDerivAt_col hF β c j (lt_of_lt_of_le hj0 hx)
  have hfi := integrableOn_col hF hT0 hβ0 c hj
  obtain ⟨-, hdiff⟩ := sum_sub_integral_le (J := j) hder hfi hint
  have hcol : colS F β c j
      = ((∑' i : ℕ, al c ((j : ℝ) + 1 + i) * F (2 * π * β * j * ((j : ℝ) + 1 + i)) : ℝ) : ℂ) := by
    rw [colS_eq, Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    rw [e_principal hN, mul_one]
  rw [hcol, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hdiff.trans hvar

theorem rowS_principal_c : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T → ∀ n : ℕ, 1 ≤ n →
      ‖rowS F ((a₁ : ℝ) / q) c (q * n)
          - ((al c ((q : ℝ) * n)
              * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T ((q : ℝ) * n) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := rowS_principal_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp c hc n hn => ?_⟩
  obtain ⟨hb1, hb2, -⟩ := hp.beta_mem
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
    linarith
  have hm : 1 ≤ q * n := Nat.mul_pos hp.hq hn
  have hN : ((q * n : ℕ) : ℝ) * ((a₁ : ℝ) / q) = ((n * a₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  have key := h T hT K F hF _ c hb1 hb2 hc (q * n) hm (n * a₁) hN
  have h2 : ∀ x : ℝ, 2 * π * ((a₁ : ℝ) / q) * ((q * n : ℕ) : ℝ) * x = 2 * π * a₁ * n * x := by
    intro x
    push_cast
    field_simp
  simp only [h2] at key
  simpa only [Nat.cast_mul] using key

theorem colS_principal_c : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T → ∀ n : ℕ, 1 ≤ n →
      ‖colS F ((a₁ : ℝ) / q) c (q * n)
          - ((∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x) : ℝ) : ℂ)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T ((q : ℝ) * n) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := colS_principal_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp c hc n hn => ?_⟩
  obtain ⟨hb1, hb2, -⟩ := hp.beta_mem
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
    linarith
  have hm : 1 ≤ q * n := Nat.mul_pos hp.hq hn
  have hN : ((q * n : ℕ) : ℝ) * ((a₁ : ℝ) / q) = ((n * a₁ : ℕ) : ℝ) := by
    push_cast
    field_simp
  have key := h T hT K F hF _ c hb1 hb2 hc (q * n) hm (n * a₁) hN
  have h2 : ∀ x : ℝ, 2 * π * ((a₁ : ℝ) / q) * ((q * n : ℕ) : ℝ) * x = 2 * π * a₁ * n * x := by
    intro x
    push_cast
    field_simp
  simp only [h2] at key
  simpa only [Nat.cast_mul] using key

theorem nonprincipal_abstract {r : ℕ → ℂ} {v : ℕ → ℝ} {q : ℕ}
    (hv : Summable (fun m : ℕ => if q ∣ m then 0 else v m))
    (hb : ∀ m : ℕ, ¬ q ∣ m → ‖r m‖ ≤ v m) :
    ‖∑' m : ℕ, if q ∣ m then (0 : ℂ) else r m‖ ≤ ∑' m : ℕ, if q ∣ m then 0 else v m := by
  have hle : ∀ m : ℕ, ‖if q ∣ m then (0 : ℂ) else r m‖ ≤ if q ∣ m then 0 else v m := by
    intro m
    by_cases h : q ∣ m
    · simp [h]
    · simpa [h] using hb m h
  have hn : Summable (fun m : ℕ => ‖if q ∣ m then (0 : ℂ) else r m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hle hv
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hle hn hv)

theorem principal_abstract {r : ℕ → ℂ} {a u : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hr : Summable r)
    (hr0 : r 0 = 0) (ha0 : a 0 = 0) (hu : Summable u)
    (hb : ∀ n : ℕ, ‖r (q * (n + 1)) - (a (n + 1) : ℂ)‖ ≤ u n) :
    Summable a ∧
    ‖(∑' m : ℕ, if q ∣ m then r m else 0) - ((∑' n : ℕ, a n : ℝ) : ℂ)‖ ≤ ∑' n : ℕ, u n := by
  have hinj : Function.Injective (fun n : ℕ => q * n) :=
    mul_right_injective₀ (by omega : q ≠ 0)
  have hrq : Summable (fun n : ℕ => r (q * n)) := hr.comp_injective hinj
  have hd1 : Summable (fun n : ℕ => r (q * (n + 1)) - (a (n + 1) : ℂ)) :=
    Summable.of_norm_bounded hu hb
  have hd : Summable (fun n : ℕ => r (q * n) - (a n : ℂ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => r (q * n) - (a n : ℂ)) 1).mp hd1
  have hac : Summable (fun n : ℕ => (a n : ℂ)) :=
    (hrq.sub hd).congr fun n => by ring
  have ha : Summable a := Complex.summable_ofReal.mp hac
  refine ⟨ha, ?_⟩
  have hsupp : Function.support (fun m : ℕ => if q ∣ m then r m else 0)
      ⊆ Set.range (fun n : ℕ => q * n) := by
    intro m hm
    by_cases h : q ∣ m
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, rfl⟩
    · exact absurd (by simp [h]) (Function.mem_support.mp hm)
  have e1 : (∑' m : ℕ, if q ∣ m then r m else 0) = ∑' n : ℕ, r (q * n) := by
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    simp
  have hd0 : r (q * 0) - (a 0 : ℂ) = 0 := by simp [hr0, ha0]
  rw [e1, Complex.ofReal_tsum, ← hrq.tsum_sub hac]
  calc ‖∑' n : ℕ, (r (q * n) - (a n : ℂ))‖
      ≤ ∑' n : ℕ, ‖r (q * n) - (a n : ℂ)‖ := norm_tsum_le_tsum_norm hd.norm
    _ = ‖r (q * 0) - (a 0 : ℂ)‖ + ∑' n : ℕ, ‖r (q * (n + 1)) - (a (n + 1) : ℂ)‖ :=
        hd.norm.tsum_eq_zero_add
    _ = ∑' n : ℕ, ‖r (q * (n + 1)) - (a (n + 1) : ℂ)‖ := by rw [hd0, norm_zero, zero_add]
    _ ≤ ∑' n : ℕ, u n := Summable.tsum_le_tsum hb hd1.norm hu

theorem multiples_bound {T W β : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hβ : 0 < β) {q : ℕ}
    (hq : 1 ≤ q) :
    Summable (fun n : ℕ => wfun W β T ((q : ℝ) * ((n : ℝ) + 1))) ∧
    ∑' n : ℕ, wfun W β T ((q : ℝ) * ((n : ℝ) + 1)) ≤ 2 * W * (1 + Real.sqrt (T / β)) := by
  obtain ⟨hi, hI⟩ := integral_wfun_le hW hβ hT
  obtain ⟨hs, hle⟩ := tsum_multiples_le hq (wfun_antitoneOn hW hβ.le hT)
    (fun x _ => wfun_nonneg hW hβ.le hT x) hi
  refine ⟨hs, hle.trans ?_⟩
  have h1 := wfun_one_le hW hβ.le hT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hS : 0 ≤ Real.sqrt (T / β) := Real.sqrt_nonneg _
  have hI0 : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), wfun W β T x :=
    setIntegral_nonneg measurableSet_Ioi (fun x _ => wfun_nonneg hW hβ.le hT x)
  have h2 : 1 / (q : ℝ) * ∫ x in Set.Ioi (1 : ℝ), wfun W β T x
      ≤ 1 * (2 * W * Real.sqrt (T / β)) := by
    refine mul_le_mul ?_ hI hI0 zero_le_one
    rw [div_le_one (by linarith)]
    exact hq1
  have h3 : 2 * W * (1 + Real.sqrt (T / β)) = 2 * W + 2 * W * Real.sqrt (T / β) := by ring
  linarith

theorem rows_principal_c : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T →
      Summable (fun n : ℕ =>
        al c ((q : ℝ) * n) * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)) ∧
      ‖(∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) c m else 0) - (I1 F a₁ q c : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := rowS_principal_c
  refine ⟨2 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp c hc => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hβ := hp.beta_pos
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := multiples_bound hT0 hW hβ hp.hq
  have hmain := principal_abstract (r := rowS F ((a₁ : ℝ) / q) c)
    (a := fun n : ℕ =>
      al c ((q : ℝ) * n) * ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x))
    hp.hq (summable_rowS hF hT0 hβ c) (rowS_zero F _ c) (by simp [al]) hs
    (fun n => by
      have := h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp c hc (n + 1) (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using this)
  refine ⟨hmain.1, ?_⟩
  unfold I1
  refine hmain.2.trans (hle.trans (le_of_eq ?_))
  rw [div_div_eq_mul_div]
  ring

theorem cols_principal_c : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ c : ℝ, |c| ≤ Real.log T →
      Summable (fun n : ℕ =>
        ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)) ∧
      ‖(∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) c j else 0) - (I2 F a₁ q c : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := colS_principal_c
  refine ⟨2 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp c hc => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hβ := hp.beta_pos
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := multiples_bound hT0 hW hβ hp.hq
  have hmain := principal_abstract (r := colS F ((a₁ : ℝ) / q) c)
    (a := fun n : ℕ => ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x))
    hp.hq (summable_colS hF hT0 hβ c) (colS_zero hF _ c) (by simp [hF.zero]) hs
    (fun n => by
      have := h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp c hc (n + 1) (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using this)
  refine ⟨hmain.1, ?_⟩
  unfold I2
  refine hmain.2.trans (hle.trans (le_of_eq ?_))
  rw [div_div_eq_mul_div]
  ring

end HR

theorem norm_rowS_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ m : ℕ, 1 ≤ m → ¬ q ∣ m →
      ‖rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T m
          / |Real.sin (π * ((m : ℝ) * a₁ / q))| := by
  obtain ⟨Cw, T₀, hCw, h⟩ := HR.norm_rowS_le_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp m hm hqm => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hp.beta_mem
  have hs := sin_ne_zero_of_not_dvd hp.hq hp.cop hqm
  have e1 : (m : ℝ) * ((a₁ : ℝ) / q) = (m : ℝ) * a₁ / q := by ring
  have key := h T hT K F hF _ _ hb1 hb2 hb3 m hm (by rw [e1]; exact hs)
  rwa [e1] at key

theorem norm_colS_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q → ∀ j : ℕ, 1 ≤ j → ¬ q ∣ j →
      ‖colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T j
          / |Real.sin (π * ((j : ℝ) * a₁ / q))| := by
  obtain ⟨Cw, T₀, hCw, h⟩ := HR.norm_colS_le_gen
  refine ⟨Cw, T₀, hCw, fun T hT K F hF a₁ q hp j hj hqj => ?_⟩
  obtain ⟨hb1, hb2, hb3⟩ := hp.beta_mem
  have hs := sin_ne_zero_of_not_dvd hp.hq hp.cop hqj
  have e1 : (j : ℝ) * ((a₁ : ℝ) / q) = (j : ℝ) * a₁ / q := by ring
  have key := h T hT K F hF _ _ hb1 hb2 hb3 j hj (by rw [e1]; exact hs)
  rwa [e1] at key

theorem nonprincipal_bound {T W : ℝ} (hT : 3 ≤ T) (hW : 0 ≤ W) {a₁ q : ℕ}
    (hp : PairOK T a₁ q) :
    (1 + Real.log q) * (q * W + 2 * W * Real.sqrt (T / ((a₁ : ℝ) / q)))
      ≤ 4 * W * Real.log T * (q + Real.sqrt (T * q / a₁)) := by
  have hL := one_le_log hT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlq : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  rw [div_div_eq_mul_div]
  have hS : 0 ≤ Real.sqrt (T * q / a₁) := Real.sqrt_nonneg _
  have h1 : 1 + Real.log q ≤ 2 * Real.log T := by linarith
  have hqW : 0 ≤ (q : ℝ) * W := mul_nonneg (by linarith) hW
  have h2 : (q : ℝ) * W + 2 * W * Real.sqrt (T * q / a₁)
      ≤ 2 * W * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by
    have h3 : 2 * W * ((q : ℝ) + Real.sqrt (T * q / a₁))
        = 2 * ((q : ℝ) * W) + 2 * W * Real.sqrt (T * q / a₁) := by ring
    linarith
  have h4 : 0 ≤ (q : ℝ) * W + 2 * W * Real.sqrt (T * q / a₁) := by positivity
  calc (1 + Real.log q) * ((q : ℝ) * W + 2 * W * Real.sqrt (T * q / a₁))
      ≤ 2 * Real.log T * (2 * W * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
        mul_le_mul h1 h2 h4 (by linarith)
    _ = 4 * W * Real.log T * (q + Real.sqrt (T * q / a₁)) := by ring

namespace HR

theorem nonprincipal_sum_le {T W : ℝ} (hT : 3 ≤ T) (hW : 0 ≤ W) {a₁ q : ℕ}
    (hp : PairOK T a₁ q) :
    Summable (fun m : ℕ => if q ∣ m then 0
      else wfun W ((a₁ : ℝ) / q) T m / |Real.sin (π * ((m : ℝ) * a₁ / q))|) ∧
    ∑' m : ℕ, (if q ∣ m then 0
      else wfun W ((a₁ : ℝ) / q) T m / |Real.sin (π * ((m : ℝ) * a₁ / q))|)
      ≤ 4 * W * Real.log T * (q + Real.sqrt (T * q / a₁)) := by
  have hT0 : 0 < T := by linarith
  have hβ := hp.beta_pos
  obtain ⟨hi, hI⟩ := integral_wfun_le hW hβ hT0
  obtain ⟨hs, hle⟩ := tsum_nonprincipal_le hp.hq hp.cop (wfun_antitoneOn hW hβ.le hT0)
    (fun x _ => wfun_nonneg hW hβ.le hT0 x) hi
  refine ⟨hs, hle.trans (le_trans ?_ (nonprincipal_bound hT hW hp))⟩
  have h1 := wfun_one_le hW hβ.le hT0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ hI) (by linarith)
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

end HR

theorem rows_nonprincipal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖∑' m : ℕ, if q ∣ m then (0 : ℂ) else rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m‖
        ≤ C * K * Real.log T ^ 3 * (q + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := norm_rowS_le
  refine ⟨4 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hK : 0 ≤ K := hF.K_nonneg
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := HR.nonprincipal_sum_le hT3 hW hp
  have hmain := HR.nonprincipal_abstract
    (r := rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))) hs
    (fun m hm => h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp m
      (Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ dvd_zero q)) hm)
  refine hmain.trans (hle.trans (le_of_eq ?_))
  ring

theorem cols_nonprincipal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖∑' j : ℕ, if q ∣ j then (0 : ℂ) else colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j‖
        ≤ C * K * Real.log T ^ 3 * (q + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := norm_colS_le
  refine ⟨4 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hK : 0 ≤ K := hF.K_nonneg
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := HR.nonprincipal_sum_le hT3 hW hp
  have hmain := HR.nonprincipal_abstract
    (r := colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))) hs
    (fun j hj => h T (le_trans (le_max_left _ _) hT) K F hF a₁ q hp j
      (Nat.pos_of_ne_zero fun h0 => hj (h0 ▸ dvd_zero q)) hj)
  refine hmain.trans (hle.trans (le_of_eq ?_))
  ring

theorem rows_principal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖(∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m else 0)
          - (I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨C, T₀, h⟩ := HR.rows_principal_c
  exact ⟨C, T₀, fun T hT K F hF a₁ q hp => (h T hT K F hF a₁ q hp _ hp.beta_mem.2.2).2⟩

theorem cols_principal_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖(∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j else 0)
          - (I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ)‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨C, T₀, h⟩ := HR.cols_principal_c
  exact ⟨C, T₀, fun T hT K F hF a₁ q hp => (h T hT K F hF a₁ q hp _ hp.beta_mem.2.2).2⟩

theorem diagS_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖diagS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))‖
        ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
  obtain ⟨Cw, T₀, hCw, h⟩ := diag_term_le
  refine ⟨2 * Cw, max T₀ 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hβ := hp.beta_pos
  obtain ⟨hb1, hb2, hb3⟩ := hp.beta_mem
  have hW : 0 ≤ Cw * K * Real.log T ^ 2 := by positivity
  obtain ⟨hs, hle⟩ := HR.multiples_bound hT0 hW hβ (le_refl 1)
  have hsd := (summable_diag hF hT0 hβ (Real.log ((a₁ : ℝ) / q))).norm
  have hterm : ∀ n : ℕ,
      ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) (n + 1) (n + 1)‖
        ≤ wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T (((1 : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
    intro n
    have := h T (le_trans (le_max_left _ _) hT) K F hF _ _ hb1 hb2 hb3 (n + 1) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using this
  unfold diagS
  calc ‖∑' m : ℕ, vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m m‖
      ≤ ∑' m : ℕ, ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m m‖ :=
        norm_tsum_le_tsum_norm hsd
    _ = ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) 0 0‖
          + ∑' n : ℕ, ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) (n + 1) (n + 1)‖ :=
        hsd.tsum_eq_zero_add
    _ = ∑' n : ℕ, ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) (n + 1) (n + 1)‖ := by
        rw [vterm_zero_left, norm_zero, zero_add]
    _ ≤ ∑' n : ℕ, wfun (Cw * K * Real.log T ^ 2) ((a₁ : ℝ) / q) T
          (((1 : ℕ) : ℝ) * ((n : ℝ) + 1)) :=
        Summable.tsum_le_tsum hterm
          ((summable_nat_add_iff (f := fun m : ℕ =>
            ‖vterm F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m m‖) 1).mpr hsd) hs
    _ ≤ 2 * (Cw * K * Real.log T ^ 2) * (1 + Real.sqrt (T / ((a₁ : ℝ) / q))) := hle
    _ = 2 * Cw * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) := by
        rw [div_div_eq_mul_div]
        ring

theorem tsum_split_dvd {f : ℕ → ℂ} (hf : Summable f) (q : ℕ) :
    ∑' m : ℕ, f m = (∑' m : ℕ, if q ∣ m then (0 : ℂ) else f m)
      + ∑' m : ℕ, if q ∣ m then f m else 0 := by
  have h1 : Summable (fun m : ℕ => if q ∣ m then (0 : ℂ) else f m) := by
    refine Summable.of_norm_bounded (hf.norm) fun m => ?_
    by_cases h : q ∣ m <;> simp [h]
  have h2 : Summable (fun m : ℕ => if q ∣ m then f m else 0) := by
    refine Summable.of_norm_bounded (hf.norm) fun m => ?_
    by_cases h : q ∣ m <;> simp [h]
  rw [← h1.tsum_add h2]
  refine tsum_congr fun m => ?_
  by_cases h : q ∣ m <;> simp [h]

theorem Vp_sub_I_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℝ) : ℂ)‖
        ≤ C * K * Real.log T ^ 3 * (q + Real.sqrt (T * q / a₁)) := by
  obtain ⟨C₁, T₁, h₁⟩ := rows_nonprincipal_le
  obtain ⟨C₂, T₂, h₂⟩ := cols_nonprincipal_le
  obtain ⟨C₃, T₃, h₃⟩ := rows_principal_le
  obtain ⟨C₄, T₄, h₄⟩ := cols_principal_le
  obtain ⟨C₅, T₅, h₅⟩ := diagS_le
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄| + |C₅|, max (max (max T₁ T₂) (max T₃ T₄)) (max T₅ 3),
    fun T hT K F hF a₁ q hp => ?_⟩
  have hTa : max (max T₁ T₂) (max T₃ T₄) ≤ T := le_trans (le_max_left _ _) hT
  have hTb : max T₅ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTa
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTa
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTa
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTa
  have hT5 : T₅ ≤ T := le_trans (le_max_left _ _) hTb
  have hT6 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hTb
  have hT0 : 0 < T := by linarith
  have hK : 0 ≤ K := hF.K_nonneg
  have hL : 1 ≤ Real.log T := one_le_log hT6
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hβ := hp.beta_pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hS : 0 ≤ Real.sqrt (T * q / a₁) := Real.sqrt_nonneg _
  have r1 := tsum_split_dvd (summable_rowS hF hT0 hβ (Real.log ((a₁ : ℝ) / q))) q
  have r2 := tsum_split_dvd (summable_colS hF hT0 hβ (Real.log ((a₁ : ℝ) / q))) q
  have a1 := h₁ T hT1 K F hF a₁ q hp
  have a2 := h₂ T hT2 K F hF a₁ q hp
  have a3 := h₃ T hT3 K F hF a₁ q hp
  have a4 := h₄ T hT4 K F hF a₁ q hp
  have a5 := h₅ T hT5 K F hF a₁ q hp
  rw [Vp_split hF hT0 hβ, r1, r2]
  have e : (∑' m : ℕ, if q ∣ m then (0 : ℂ)
          else rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m)
        + (∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m else 0)
        + ((∑' j : ℕ, if q ∣ j then (0 : ℂ)
            else colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j)
          + ∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j else 0)
        + diagS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
        - ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℝ) : ℂ)
      = (∑' m : ℕ, if q ∣ m then (0 : ℂ)
          else rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m)
        + (∑' j : ℕ, if q ∣ j then (0 : ℂ)
            else colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j)
        + ((∑' m : ℕ, if q ∣ m then rowS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) m else 0)
          - (I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ))
        + ((∑' j : ℕ, if q ∣ j then colS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) j else 0)
          - (I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℂ))
        + diagS F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
  have hM : 0 ≤ K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by positivity
  have hsmall : K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))
      ≤ K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by
    have h23 : Real.log T ^ 2 ≤ Real.log T ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    have hA : K * Real.log T ^ 2 ≤ K * Real.log T ^ 3 := mul_le_mul_of_nonneg_left h23 hK
    have hB : 1 + Real.sqrt (T * q / a₁) ≤ (q : ℝ) + Real.sqrt (T * q / a₁) := by linarith
    exact mul_le_mul hA hB (by positivity) (by positivity)
  have big : ∀ (C x : ℝ), x ≤ C * K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) →
      x ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) := by
    intro C x hx
    refine hx.trans ?_
    calc C * K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))
        = C * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) := by ring
      _ ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hM
  have small : ∀ (C x : ℝ), x ≤ C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁)) →
      x ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) := by
    intro C x hx
    refine hx.trans ?_
    calc C * K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))
        = C * (K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))) := by ring
      _ ≤ |C| * (K * Real.log T ^ 2 * (1 + Real.sqrt (T * q / a₁))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
          mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)
  calc _ ≤ |C₁| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₂| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₄| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₅| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))) :=
        add_le_add (add_le_add (add_le_add (add_le_add (big _ _ a1) (big _ _ a2))
          (small _ _ a3)) (small _ _ a4)) (small _ _ a5)
    _ = (|C₁| + |C₂| + |C₃| + |C₄| + |C₅|) * K * Real.log T ^ 3
          * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by ring

end BHB.M2

end
end Src_BHB_MainT2_HypRows

section Src_BHB_MainT2_Stieltjes

open MeasureTheory Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

def flog (i : ℕ) (t : ℝ) : ℝ := Real.log t ^ i / t

def dflog (i : ℕ) (t : ℝ) : ℝ := ((i : ℝ) * Real.log t ^ (i - 1) - Real.log t ^ i) / t ^ 2

theorem hasDerivAt_flog (i : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (flog i) (dflog i t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').fun_pow i).fun_div (hasDerivAt_id t) ht.ne'
  have he : dflog i t
      = ((i : ℝ) * Real.log t ^ (i - 1) * t⁻¹ * id t - Real.log t ^ i * 1) / id t ^ 2 := by
    unfold dflog
    simp only [id]
    field_simp
  rw [he]
  exact h

theorem abs_dflog_le {i : ℕ} (hi : i ≤ 2) {t : ℝ} (ht : 1 ≤ t) :
    |dflog i t| ≤ (1 + Real.log t) ^ i / t ^ 2 := by
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  unfold dflog
  rw [abs_div, abs_of_pos ht2]
  refine div_le_div_of_nonneg_right ?_ ht2.le
  interval_cases i
  · simp
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, pow_one]
    rw [abs_le]
    constructor <;> linarith
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Real.log t)]

namespace ST

def Gad (c0 c1 c2 t : ℝ) : ℝ := -(c0 + c1 * Real.log t + c2 * Real.log t ^ 2) / t

theorem hasDerivAt_Gad (c0 c1 c2 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Gad c0 c1 c2)
      (((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h := ((((hasDerivAt_const t c0).fun_add (hl.const_mul c1)).fun_add
    ((hl.fun_pow 2).const_mul c2)).fun_neg).fun_div (hasDerivAt_id t) ht.ne'
  have he : ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2
      = (-(0 + c1 * t⁻¹ + c2 * (((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹)) * id t
          - -(c0 + c1 * Real.log t + c2 * Real.log t ^ 2) * 1) / id t ^ 2 := by
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  rw [he]
  exact h

theorem tendsto_Gad (c0 c1 c2 : ℝ) : Tendsto (Gad c0 c1 c2) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h := (((h0.const_mul c0).add (h1.const_mul c1)).add (h2.const_mul c2)).neg
  simp only [mul_zero, add_zero, neg_zero, one_mul, pow_zero, pow_one] at h
  refine h.congr (fun t => ?_)
  unfold Gad
  ring

theorem integral_Gad {c0 c1 c2 a : ℝ} (ha : 0 < a)
    (hnn : ∀ t ∈ Set.Ioi a,
      0 ≤ ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) :
    IntegrableOn
      (fun t : ℝ => ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2)
      (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2
      = (c0 + c1 * Real.log a + c2 * Real.log a ^ 2) / a := by
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt (Gad c0 c1 c2)
      (((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) t :=
    fun t ht => hasDerivAt_Gad c0 c1 c2 (lt_of_lt_of_le ha ht)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn (tendsto_Gad c0 c1 c2), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn (tendsto_Gad c0 c1 c2)]
  unfold Gad
  ring

end ST

theorem integral_one_add_log_pow_le {i : ℕ} (hi : i ≤ 2) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2) (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, (1 + Real.log t) ^ i / t ^ 2 ≤ 5 * (1 + Real.log a) ^ i / a := by
  have ha0 : 0 < a := by linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha

  obtain ⟨c0, c1, c2, hfun, hval⟩ : ∃ c0 c1 c2 : ℝ,
      (∀ t : ℝ, (1 + Real.log t) ^ i / t ^ 2
        = ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2) ∧
      c0 + c1 * Real.log a + c2 * Real.log a ^ 2 ≤ 5 * (1 + Real.log a) ^ i := by
    interval_cases i
    · exact ⟨1, 0, 0, fun t => by ring, by norm_num⟩
    · exact ⟨2, 1, 0, fun t => by ring, by linarith⟩
    · exact ⟨5, 4, 1, fun t => by ring, by nlinarith [sq_nonneg (Real.log a)]⟩
  have hnn : ∀ t ∈ Set.Ioi a,
      0 ≤ ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2 := by
    intro t ht
    rw [← hfun t]
    have hlt : 0 ≤ Real.log t := Real.log_nonneg (le_trans ha (le_of_lt ht))
    positivity
  obtain ⟨hint, heq⟩ := ST.integral_Gad ha0 hnn
  have hfun' : (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2)
      = fun t : ℝ => ((c0 - c1) + (c1 - 2 * c2) * Real.log t + c2 * Real.log t ^ 2) / t ^ 2 :=
    funext hfun
  rw [hfun']
  refine ⟨hint, ?_⟩
  rw [heq, div_le_div_iff_of_pos_right ha0]
  exact hval

namespace ST

theorem integral_flog_gen (i : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, flog i t = (Real.log b ^ (i + 1) - Real.log a ^ (i + 1)) / ((i : ℝ) + 1) := by
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.log t ^ (i + 1) / ((i : ℝ) + 1)) (flog i t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h := ((Real.hasDerivAt_log ht0.ne').fun_pow (i + 1)).div_const ((i : ℝ) + 1)
    have he : flog i t = ((i + 1 : ℕ) : ℝ) * Real.log t ^ (i + 1 - 1) * t⁻¹ / ((i : ℝ) + 1) := by
      unfold flog
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [he]
    exact h
  have hint : IntervalIntegrable (flog i) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hasDerivAt_flog i (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem continuousOn_dflog (i : ℕ) : ContinuousOn (fun t => dflog i t) (Set.Ioi (0 : ℝ)) := by
  unfold dflog
  have hl : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
  exact ((continuousOn_const.mul (hl.pow _)).sub (hl.pow _)).div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (ne_of_gt ht))

theorem continuousOn_gmaj (i : ℕ) :
    ContinuousOn (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hl : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)
  exact ((continuousOn_const.add hl).pow _).div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (ne_of_gt ht))

theorem abs_sub_integral_le {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Set.Icc a b)) :
    |f b * (b - a) - ∫ t in a..b, f t| ≤ (b - a) * ∫ t in a..b, |f' t| := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have habs : IntervalIntegrable (fun t => |f' t|) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hcont.abs
  have h1 : f b * (b - a) - ∫ t in a..b, f t = ∫ t in a..b, (f b - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfi,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1]
  have h2 : ∀ t ∈ Set.uIoc a b, ‖f b - f t‖ ≤ ∫ s in a..b, |f' s| := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have h3 : ∫ s in t..b, f' s = f b - f t := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro s hs
        rw [Set.uIcc_of_le ht.2] at hs
        exact hderiv s ⟨le_trans ht.1.le hs.1, hs.2⟩
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ht.2]
        exact hcont.mono (Set.Icc_subset_Icc ht.1.le le_rfl)
    rw [← h3, Real.norm_eq_abs]
    calc |∫ s in t..b, f' s| ≤ ∫ s in t..b, |f' s| :=
          intervalIntegral.abs_integral_le_integral_abs ht.2
      _ ≤ ∫ s in a..b, |f' s| :=
          intervalIntegral.integral_mono_interval ht.1.le ht.2 le_rfl
            (Eventually.of_forall (fun s => abs_nonneg (f' s))) habs
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h4
  linarith

def aseq (i : ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1)

theorem aseq_succ_sub (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    aseq i (N + 1) - aseq i N
      = flog i ((N : ℝ) + 1) * (((N : ℝ) + 1) - N) - ∫ t in (N : ℝ)..((N : ℝ) + 1), flog i t := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [integral_flog_gen i hN0 (by linarith)]
  unfold aseq flog
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

theorem abs_aseq_succ_sub_le {i : ℕ} (hi : i ≤ 2) {N : ℕ} (hN : 1 ≤ N) :
    |aseq i (N + 1) - aseq i N|
      ≤ ∫ t in (N : ℝ)..((N : ℝ) + 1), (1 + Real.log t) ^ i / t ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hsub : Set.Icc (N : ℝ) ((N : ℝ) + 1) ⊆ Set.Ioi (0 : ℝ) :=
    fun t ht => lt_of_lt_of_le (by linarith) ht.1
  rw [aseq_succ_sub i hN]
  have h := abs_sub_integral_le (f := flog i) (f' := fun t => dflog i t) hle
    (fun t ht => hasDerivAt_flog i (hsub ht)) ((continuousOn_dflog i).mono hsub)
  refine le_trans h ?_
  rw [show ((N : ℝ) + 1 - N) = 1 by ring, one_mul]
  apply intervalIntegral.integral_mono_on hle
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact ((continuousOn_dflog i).mono hsub).abs
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact (continuousOn_gmaj i).mono hsub
  · intro t ht
    exact abs_dflog_le hi (le_trans hN1 ht.1)

theorem abs_aseq_sub_le_integral {i : ℕ} (hi : i ≤ 2) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    |aseq i M - aseq i N| ≤ ∫ t in (N : ℝ)..(M : ℝ), (1 + Real.log t) ^ i / t ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hii : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun t : ℝ => (1 + Real.log t) ^ i / t ^ 2) volume a b := by
      intro a b ha hab
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_gmaj i).mono (fun t ht => lt_of_lt_of_le ha ht.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hii N M hN0 hNM') (hii M ((M : ℝ) + 1) (by linarith) (by linarith))
    have hstep := abs_aseq_succ_sub_le hi (le_trans hN hNM)
    have htri : |aseq i (M + 1) - aseq i N|
        ≤ |aseq i (M + 1) - aseq i M| + |aseq i M - aseq i N| := by
      have := abs_add_le (aseq i (M + 1) - aseq i M) (aseq i M - aseq i N)
      rwa [sub_add_sub_cancel] at this
    push_cast
    rw [← hadd]
    linarith

theorem abs_aseq_sub_le {i : ℕ} (hi : i ≤ 2) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    |aseq i M - aseq i N| ≤ 5 * (1 + Real.log N) ^ i / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  obtain ⟨hint, hval⟩ := integral_one_add_log_pow_le hi hN1
  refine le_trans (abs_aseq_sub_le_integral hi hN hNM) (le_trans ?_ hval)
  rw [intervalIntegral.integral_of_le hNM']
  refine setIntegral_mono_set hint ?_ (Set.Ioc_subset_Ioi_self).eventuallyLE
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun t ht => ?_)
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (le_trans hN1 (le_of_lt ht))
  simp only [Pi.zero_apply]
  positivity

theorem tendsto_majorant (i : ℕ) :
    Tendsto (fun N : ℕ => 5 * (1 + Real.log N) ^ i / (N : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 5 * (1 + Real.log x) ^ i / x) atTop (𝓝 0) := by
    have hsum : ∀ x : ℝ, 5 * (1 + Real.log x) ^ i / x
        = ∑ m ∈ Finset.range (i + 1), 5 * ((i.choose m : ℝ) * (Real.log x ^ m / (1 * x + 0))) := by
      intro x
      rw [add_comm 1 (Real.log x), add_pow, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [one_pow, mul_one, one_mul, add_zero]
      ring
    have hlim : Tendsto (fun x : ℝ =>
        ∑ m ∈ Finset.range (i + 1), 5 * ((i.choose m : ℝ) * (Real.log x ^ m / (1 * x + 0))))
        atTop (𝓝 (∑ m ∈ Finset.range (i + 1), 5 * ((i.choose m : ℝ) * 0))) := by
      refine tendsto_finsetSum _ (fun m _ => ?_)
      exact ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).const_mul _).const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at hlim
    exact hlim.congr (fun x => (hsum x).symm)
  exact h.comp tendsto_natCast_atTop_atTop

theorem cauchySeq_aseq {i : ℕ} (hi : i ≤ 2) : CauchySeq (aseq i) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hev := (tendsto_majorant i).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨N, fun M hM => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_aseq_sub_le hi hN.2 hM) hN.1

end ST

theorem tendsto_stj {i : ℕ} (hi : i ≤ 2) :
    Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1))
      atTop (𝓝 (stj i)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (ST.cauchySeq_aseq hi)
  have hl' : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n - Real.log N ^ (i + 1) / ((i : ℝ) + 1))
      atTop (𝓝 l) := hl
  have hst : stj i = l := hl'.limUnder_eq
  rw [hst]
  exact hl'

theorem sum_log_pow_div_nat {i : ℕ} (hi : i ≤ 2) {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
        - (Real.log N ^ (i + 1) / ((i : ℝ) + 1) + stj i)|
      ≤ 5 * (1 + Real.log N) ^ i / N := by
  have hlim : Tendsto (fun M : ℕ => |ST.aseq i M - ST.aseq i N|) atTop
      (𝓝 |stj i - ST.aseq i N|) :=
    (((tendsto_stj hi).sub_const (ST.aseq i N)).abs : _)
  have hle : |stj i - ST.aseq i N| ≤ 5 * (1 + Real.log N) ^ i / N :=
    le_of_tendsto hlim ((eventually_ge_atTop N).mono (fun M hM => ST.abs_aseq_sub_le hi hN hM))
  have he : ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
      - (Real.log N ^ (i + 1) / ((i : ℝ) + 1) + stj i) = -(stj i - ST.aseq i N) := by
    unfold ST.aseq
    ring
  rw [he, abs_neg]
  exact hle

theorem sum_log_pow_div {i : ℕ} (hi : i ≤ 2) {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ i / n
        - (Real.log x ^ (i + 1) / ((i : ℝ) + 1) + stj i)|
      ≤ 12 * (1 + Real.log x) ^ i / x := by
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNhalf : x ≤ 2 * (N : ℝ) := by linarith
  have hv : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hvu : Real.log N ≤ Real.log x := Real.log_le_log hN0 hNx
  have hu : 0 ≤ Real.log x := le_trans hv hvu
  have hnat := sum_log_pow_div_nat hi hN

  have hdiff : Real.log x - Real.log N ≤ 2 / x := by
    have h1 : Real.log x - Real.log N = Real.log (x / N) := (Real.log_div hx0.ne' hN0.ne').symm
    have h2 : Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hN0)
    have h3 : x / N - 1 ≤ 1 / N := by
      rw [div_sub_one hN0.ne', div_le_div_iff_of_pos_right hN0]
      linarith
    have h4 : 1 / (N : ℝ) ≤ 2 / x := by
      rw [div_le_div_iff₀ hN0 hx0]
      linarith
    linarith
  have hdiff0 : 0 ≤ Real.log x - Real.log N := by linarith

  have hmain : |Real.log x ^ (i + 1) / ((i : ℝ) + 1) - Real.log N ^ (i + 1) / ((i : ℝ) + 1)|
      ≤ Real.log x ^ i * (Real.log x - Real.log N) := by
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hge : 0 ≤ Real.log x ^ (i + 1) - Real.log N ^ (i + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _)
    rw [abs_of_nonneg hge]
    interval_cases i
    · simp
    · norm_num
      nlinarith [mul_nonneg hdiff0 hv]
    · norm_num
      nlinarith [mul_nonneg hdiff0 hv, mul_nonneg hdiff0 (mul_nonneg hv hv),
        mul_nonneg hdiff0 (mul_nonneg hu hv), mul_nonneg hdiff0 (mul_nonneg hu hu),
        mul_nonneg (mul_nonneg hdiff0 hdiff0) hu, mul_nonneg (mul_nonneg hdiff0 hdiff0) hv]

  have hpow : (1 + Real.log N) ^ i ≤ (1 + Real.log x) ^ i :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpow' : Real.log x ^ i ≤ (1 + Real.log x) ^ i := pow_le_pow_left₀ hu (by linarith) _
  have hP : 0 ≤ (1 + Real.log x) ^ i := by positivity
  have hA : 5 * (1 + Real.log N) ^ i / N ≤ 10 * (1 + Real.log x) ^ i / x := by
    rw [div_le_div_iff₀ hN0 hx0]
    nlinarith [mul_nonneg hP (sub_nonneg.mpr hNhalf), mul_le_mul_of_nonneg_right hpow hx0.le]
  have hB : Real.log x ^ i * (Real.log x - Real.log N) ≤ 2 * (1 + Real.log x) ^ i / x := by
    calc Real.log x ^ i * (Real.log x - Real.log N)
        ≤ (1 + Real.log x) ^ i * (2 / x) := mul_le_mul hpow' hdiff hdiff0 hP
      _ = 2 * (1 + Real.log x) ^ i / x := by ring
  have hsplit : ∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
        - (Real.log x ^ (i + 1) / ((i : ℝ) + 1) + stj i)
      = (∑ n ∈ Finset.Icc 1 N, Real.log n ^ i / n
          - (Real.log N ^ (i + 1) / ((i : ℝ) + 1) + stj i))
        - (Real.log x ^ (i + 1) / ((i : ℝ) + 1) - Real.log N ^ (i + 1) / ((i : ℝ) + 1)) := by
    ring
  rw [hsplit]
  refine le_trans (abs_sub _ _) ?_
  have hfin : 10 * (1 + Real.log x) ^ i / x + 2 * (1 + Real.log x) ^ i / x
      = 12 * (1 + Real.log x) ^ i / x := by ring
  linarith

end BHB.M2
end
end Src_BHB_MainT2_Stieltjes

section Src_BHB_MainT2_HypMainAux

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2.HM

theorem two_add_abs_log_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    2 + |Real.log s| ≤ 2 / Real.sqrt s := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : Real.log (Real.sqrt s) = Real.log s / 2 := Real.log_sqrt hs.le
  have h2 : Real.log ((Real.sqrt s)⁻¹) ≤ (Real.sqrt s)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv, h1] at h2
  have h3 : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
  rw [abs_of_nonpos h3, div_eq_mul_inv]
  linarith

theorem two_add_abs_log_le' {s : ℝ} (hs : 1 ≤ s) : 2 + |Real.log s| ≤ 1 + s := by
  have h0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hs)
  rw [abs_of_nonneg h0]
  linarith

theorem log_two_pi_nonneg : 0 ≤ Real.log (2 * π) :=
  Real.log_nonneg (by linarith [Real.pi_gt_three])

theorem log_two_pi_le : Real.log (2 * π) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.pi_lt_d2
  rw [h2]
  nlinarith

theorem abs_log_div_two_pi_le {t : ℝ} (ht : 0 < t) :
    |Real.log (t / (2 * π))| ≤ |Real.log t| + 2 := by
  rw [Real.log_div ht.ne' (by positivity)]
  calc |Real.log t - Real.log (2 * π)| ≤ |Real.log t| + |Real.log (2 * π)| := abs_sub _ _
    _ ≤ |Real.log t| + 2 := by
        rw [abs_of_nonneg log_two_pi_nonneg]
        linarith [log_two_pi_le]

theorem abs_al_le_real (c : ℝ) {x : ℝ} (hx : 1 ≤ x) : |al c x| ≤ (1 + |c|) * x ^ 2 := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hx)]
  unfold al
  rw [abs_mul, abs_of_nonneg h0]
  have h2 : |Real.log x + c| ≤ x + |c| := by
    calc |Real.log x + c| ≤ |Real.log x| + |c| := abs_add_le _ _
      _ ≤ x + |c| := by rw [abs_of_nonneg h0]; linarith
  have h3 : x + |c| ≤ (1 + |c|) * x := by nlinarith [abs_nonneg c]
  calc Real.log x * |Real.log x + c| ≤ x * ((1 + |c|) * x) :=
        mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by linarith)
    _ = (1 + |c|) * x ^ 2 := by ring

theorem sq_mul_log_cube_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s ^ 2 * (2 + |Real.log s|) ^ 3 ≤ 8 := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hr1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hsr : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs.le).symm
  have h := two_add_abs_log_le hs hs1
  have h0 : 0 ≤ 2 + |Real.log s| := by positivity
  calc s ^ 2 * (2 + |Real.log s|) ^ 3 ≤ s ^ 2 * (2 / Real.sqrt s) ^ 3 := by gcongr
    _ = (Real.sqrt s ^ 2) ^ 2 * (2 / Real.sqrt s) ^ 3 := by rw [← hsr]
    _ = 8 * Real.sqrt s := by field_simp; ring
    _ ≤ 8 := by linarith

theorem sq_mul_log_sq_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s ^ 2 * (2 + |Real.log s|) ^ 2 / Real.sqrt s ≤ 4 := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hr1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have hsr : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs.le).symm
  have h := two_add_abs_log_le hs hs1
  have h0 : 0 ≤ 2 + |Real.log s| := by positivity
  calc s ^ 2 * (2 + |Real.log s|) ^ 2 / Real.sqrt s
      ≤ s ^ 2 * (2 / Real.sqrt s) ^ 2 / Real.sqrt s := by gcongr
    _ = (Real.sqrt s ^ 2) ^ 2 * (2 / Real.sqrt s) ^ 2 / Real.sqrt s := by rw [← hsr]
    _ = 4 * Real.sqrt s := by field_simp; ring
    _ ≤ 4 := by linarith

theorem log_sq_div_le {s : ℝ} (hs : 1 ≤ s) :
    (2 + |Real.log s|) ^ 2 / (1 + s) ^ 5 / Real.sqrt s ≤ (1 + s ^ 2)⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  have h := two_add_abs_log_le' hs
  have h0 : 0 ≤ 2 + |Real.log s| := by positivity
  calc (2 + |Real.log s|) ^ 2 / (1 + s) ^ 5 / Real.sqrt s
      ≤ (1 + s) ^ 2 / (1 + s) ^ 5 / 1 := by gcongr
    _ = ((1 + s) ^ 3)⁻¹ := by field_simp
    _ ≤ (1 + s ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith [pow_pos hs0 3]

theorem integrableOn_of_le_inv {g : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hb : ∀ t : ℝ, 0 < t → |g t| ≤ M * (1 + (t / T) ^ 2)⁻¹) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), |g t| ≤ M * T * (π / 2) := by
  have hmaj : Integrable (fun t : ℝ => M * (1 + (t / T) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hT.ne').const_mul M
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖g t‖ ≤ M * (1 + (t / T) ^ 2)⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht)
  have hint : IntegrableOn g (Set.Ioi 0) := Integrable.mono' hmaj.integrableOn hg hae
  refine ⟨hint, ?_⟩
  have h1 : ∫ t in Set.Ioi (0 : ℝ), |g t| ≤ ∫ t in Set.Ioi (0 : ℝ), M * (1 + (t / T) ^ 2)⁻¹ :=
    setIntegral_mono_on hint.abs hmaj.integrableOn measurableSet_Ioi (fun t ht => hb t ht)
  have h2 : ∫ t in Set.Ioi (0 : ℝ), M * (1 + (t / T) ^ 2)⁻¹ = M * T * (π / 2) := by
    rw [integral_const_mul]
    have h3 := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0
      (inv_pos.mpr hT)
    simp only [mul_zero, inv_inv, smul_eq_mul] at h3
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at h3
    have h4 : (fun t : ℝ => (1 + (t / T) ^ 2)⁻¹) = fun t : ℝ => (1 + (T⁻¹ * t) ^ 2)⁻¹ := by
      funext t
      rw [div_eq_inv_mul]
    rw [h4, h3]
    ring
  linarith

theorem cube_mul_le {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {t : ℝ} (ht : 0 < t) :
    t ^ 3 * |F t| ≤ K * T ^ 3 * (1 + (t / T) ^ 2)⁻¹ := by
  have hK := h.K_nonneg
  have hb := h.bound t ht.le
  have hs0 : 0 < t / T := div_pos ht hT
  have hts : t = T * (t / T) := by field_simp
  set s := t / T with hs
  have h5 : s ^ 3 / (1 + s) ^ 5 ≤ (1 + s ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : (1 + s) ^ 5 = s ^ 3 * (1 + s ^ 2) + (1 + 5 * s + 10 * s ^ 2 + 9 * s ^ 3 + 5 * s ^ 4) := by
      ring
    rw [this]
    have : 0 ≤ 1 + 5 * s + 10 * s ^ 2 + 9 * s ^ 3 + 5 * s ^ 4 := by positivity
    linarith
  calc t ^ 3 * |F t| ≤ t ^ 3 * (K / (1 + s) ^ 5) := by gcongr
    _ = K * T ^ 3 * (s ^ 3 / (1 + s) ^ 5) := by rw [hts]; ring
    _ ≤ K * T ^ 3 * (1 + s ^ 2)⁻¹ := by gcongr

theorem integrableOn_cube_mul {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => t ^ 3 * |F t|) (Set.Ioi 0) := by
  refine (integrableOn_of_le_inv hT (M := K * T ^ 3) ?_ ?_).1
  · exact ((continuous_id.pow 3).mul h.contDiff.continuous.abs).aestronglyMeasurable
  · intro t ht
    rw [abs_mul, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < t ^ 3)]
    exact cube_mul_le h hT ht

theorem sqrt_pointwise {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 3 ≤ T) {t : ℝ} (ht : 0 < t) :
    |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * (1 + (t / T) ^ 2)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hK := h.K_nonneg
  have hs0 : 0 < t / T := div_pos ht hT0
  have hts : t = T * (t / T) := by field_simp
  have hF1 := h.bound_sq t ht.le
  have hF2 := h.bound t ht.le
  set s := t / T with hs
  have hlog : Real.log t = Real.log T + Real.log s := by
    rw [hts, Real.log_mul hT0.ne' hs0.ne']
  have hsqrt : Real.sqrt t = Real.sqrt T * Real.sqrt s := by
    rw [hts, Real.sqrt_mul hT0.le]
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have h1 : Real.log T + |Real.log t| ≤ Real.log T * (2 + |Real.log s|) := by
    have : |Real.log t| ≤ Real.log T + |Real.log s| := by
      rw [hlog]
      calc |Real.log T + Real.log s| ≤ |Real.log T| + |Real.log s| := abs_add_le _ _
        _ = Real.log T + |Real.log s| := by rw [abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (Real.log s)]
  have h2 : (Real.log T + |Real.log t|) ^ 2 ≤ Real.log T ^ 2 * (2 + |Real.log s|) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hKL : 0 ≤ K * Real.log T ^ 2 / Real.sqrt T := by positivity
  rw [hsqrt]
  rcases le_total s 1 with hs1 | hs1
  · have hstar := sq_mul_log_sq_le hs0 hs1
    have hone : (1 : ℝ) ≤ 2 * (1 + s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    calc |F t| * (Real.log T + |Real.log t|) ^ 2 / (Real.sqrt T * Real.sqrt s)
        ≤ (K * s ^ 2) * (Real.log T ^ 2 * (2 + |Real.log s|) ^ 2)
            / (Real.sqrt T * Real.sqrt s) := by gcongr
      _ = K * Real.log T ^ 2 / Real.sqrt T * (s ^ 2 * (2 + |Real.log s|) ^ 2 / Real.sqrt s) := by
          field_simp
      _ ≤ K * Real.log T ^ 2 / Real.sqrt T * (4 * (2 * (1 + s ^ 2)⁻¹)) := by
          gcongr
          linarith
      _ = 8 * K * Real.log T ^ 2 / Real.sqrt T * (1 + s ^ 2)⁻¹ := by ring
  · have hstar := log_sq_div_le hs1
    have hinv : 0 ≤ (1 + s ^ 2)⁻¹ := by positivity
    calc |F t| * (Real.log T + |Real.log t|) ^ 2 / (Real.sqrt T * Real.sqrt s)
        ≤ (K / (1 + s) ^ 5) * (Real.log T ^ 2 * (2 + |Real.log s|) ^ 2)
            / (Real.sqrt T * Real.sqrt s) := by gcongr
      _ = K * Real.log T ^ 2 / Real.sqrt T
            * ((2 + |Real.log s|) ^ 2 / (1 + s) ^ 5 / Real.sqrt s) := by
          field_simp
      _ ≤ K * Real.log T ^ 2 / Real.sqrt T * (1 + s ^ 2)⁻¹ := by gcongr
      _ ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * (1 + s ^ 2)⁻¹ := by
          have : K * Real.log T ^ 2 / Real.sqrt T ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T := by
            have e : 8 * K * Real.log T ^ 2 / Real.sqrt T
                = 8 * (K * Real.log T ^ 2 / Real.sqrt T) := by ring
            rw [e]
            linarith
          exact mul_le_mul_of_nonneg_right this hinv

theorem low_pointwise {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 7 ≤ T) {τ : ℝ} (hτ1 : 1 ≤ τ)
    (hτ2 : τ ≤ 7 * T ^ 2) {t : ℝ} (ht0 : 0 < t) (htτ : t ≤ τ) :
    |F t| * (Real.log T + |Real.log t|) ^ 3 ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hK := h.K_nonneg
  have hF : |F t| ≤ K * (t / T) ^ 2 := h.bound_sq t ht0.le
  rcases le_total t 1 with ht1 | ht1
  · have h1 : Real.log T + |Real.log t| ≤ Real.log T * (2 + |Real.log t|) := by
      nlinarith [abs_nonneg (Real.log t)]
    have hstar := sq_mul_log_cube_le ht0 ht1
    have hKL : 0 ≤ K * Real.log T ^ 3 / T ^ 2 := by positivity
    calc |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ (K * (t / T) ^ 2) * (Real.log T * (2 + |Real.log t|)) ^ 3 := by gcongr
      _ = K * Real.log T ^ 3 / T ^ 2 * (t ^ 2 * (2 + |Real.log t|) ^ 3) := by
          field_simp
      _ ≤ K * Real.log T ^ 3 / T ^ 2 * 8 := by gcongr
      _ ≤ K * Real.log T ^ 3 / T ^ 2 * (64 * τ ^ 2) := by
          gcongr
          nlinarith
      _ = 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by ring
  · have hlt : |Real.log t| ≤ 3 * Real.log T := by
      rw [abs_of_nonneg (Real.log_nonneg ht1)]
      calc Real.log t ≤ Real.log (T ^ 3) := Real.log_le_log ht0 (by nlinarith)
        _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
    have h4 : Real.log T + |Real.log t| ≤ 4 * Real.log T := by linarith
    calc |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ (K * (t / T) ^ 2) * (4 * Real.log T) ^ 3 := by gcongr
      _ ≤ (K * (τ / T) ^ 2) * (4 * Real.log T) ^ 3 := by gcongr
      _ = 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by ring

theorem log_cube_pointwise {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {t : ℝ}
    (ht : 0 < t) :
    |F t| * (1 + |Real.log t|) ^ 3
      ≤ K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹ := by
  have hK := h.K_nonneg
  have hinv : 0 < (1 + (t / T) ^ 2)⁻¹ := by positivity
  rcases le_total t 1 with ht1 | ht1
  · have hF : |F t| ≤ K * (t / T) ^ 2 := h.bound_sq t ht.le
    have hstar := sq_mul_log_cube_le ht ht1
    have hle : 1 + |Real.log t| ≤ 2 + |Real.log t| := by linarith
    have hone : (1 : ℝ) ≤ (1 + 1 / T ^ 2) * (1 + (t / T) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), div_pow]
      have : t ^ 2 / T ^ 2 ≤ 1 / T ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      linarith
    have hKT : 0 ≤ K / T ^ 2 := by positivity
    calc |F t| * (1 + |Real.log t|) ^ 3
        ≤ (K * (t / T) ^ 2) * (2 + |Real.log t|) ^ 3 := by gcongr
      _ = K / T ^ 2 * (t ^ 2 * (2 + |Real.log t|) ^ 3) := by field_simp
      _ ≤ K / T ^ 2 * 8 := by gcongr
      _ ≤ K / T ^ 2 * (8 * ((1 + 1 / T ^ 2) * (1 + (t / T) ^ 2)⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ hKT
          linarith
      _ = K * (8 / T ^ 2 * (1 + 1 / T ^ 2)) * (1 + (t / T) ^ 2)⁻¹ := by ring
      _ ≤ K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹ := by
          gcongr
          have : 0 ≤ T ^ 3 := by positivity
          linarith
  · have hF : |F t| ≤ K / (1 + t / T) ^ 5 := h.bound t ht.le
    have hs0 : 0 < t / T := div_pos ht hT
    have hts : t = T * (t / T) := by field_simp
    have hlog : 1 + |Real.log t| ≤ T * (1 + t / T) := by
      have := two_add_abs_log_le' ht1
      have e : T * (1 + t / T) = T + t := by field_simp
      rw [e]
      linarith
    set s := t / T with hs
    have h5 : (1 + s) ^ 3 / (1 + s) ^ 5 ≤ (1 + s ^ 2)⁻¹ := by
      have e : (1 + s) ^ 3 / (1 + s) ^ 5 = ((1 + s) ^ 2)⁻¹ := by field_simp
      rw [e]
      apply inv_anti₀ (by positivity)
      nlinarith
    calc |F t| * (1 + |Real.log t|) ^ 3
        ≤ (K / (1 + s) ^ 5) * (T * (1 + s)) ^ 3 := by gcongr
      _ = K * T ^ 3 * ((1 + s) ^ 3 / (1 + s) ^ 5) := by ring
      _ ≤ K * T ^ 3 * (1 + s ^ 2)⁻¹ := by gcongr
      _ ≤ K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + s ^ 2)⁻¹ := by
          gcongr
          have : 0 ≤ 8 / T ^ 2 * (1 + 1 / T ^ 2) := by positivity
          nlinarith

theorem tonelli {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (φ : ℕ → ℝ → ℝ) (hφm : ∀ n, Measurable (φ n)) {A : ℝ} (hA : 0 ≤ A)
    (hφ : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 2 * π * a₁ * q * (n : ℝ) ^ 2 ≤ t → |φ n t| ≤ A * t ^ 2) :
    Summable (fun n : ℕ => (2 * π * a₁ * n)⁻¹
      * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), φ n t * F t) ∧
    ∑' n : ℕ, (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), φ n t * F t
      = ∫ t in Set.Ioi (0 : ℝ), F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * φ n t ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * φ n t) (Set.Ioi 0) := by
  classical
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h12 : (1 : ℝ) ≤ a₁ * q := one_le_mul_of_one_le_of_one_le h1 h2
  have hτ1 : 1 ≤ 2 * π * a₁ * q := by
    have e : 2 * π * a₁ * q = 2 * π * ((a₁ : ℝ) * q) := by ring
    rw [e]
    nlinarith
  let G : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Ici (2 * π * a₁ * q * (n : ℝ) ^ 2))
    (fun t => (2 * π * a₁ * n)⁻¹ * (φ n t * F t))
  have hG0 : ∀ t : ℝ, G 0 t = 0 := by
    intro t
    simp [G]
  have hGin : ∀ (n : ℕ) (t : ℝ), 2 * π * a₁ * q * (n : ℝ) ^ 2 ≤ t →
      G n t = (2 * π * a₁ * n)⁻¹ * (φ n t * F t) := fun n t ht =>
    Set.indicator_of_mem (Set.mem_Ici.mpr ht) _
  have hGout : ∀ (n : ℕ) (t : ℝ), t < 2 * π * a₁ * q * (n : ℝ) ^ 2 → G n t = 0 := fun n t ht =>
    Set.indicator_of_notMem (by simpa using ht) _
  have hHint := integrableOn_cube_mul h hT

  have hGb : ∀ n : ℕ, ∀ t : ℝ, 0 < t → |G n t| ≤ A / (n : ℝ) ^ 2 * (t ^ 3 * |F t|) := by
    intro n t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hG0]
      simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt (2 * π * a₁ * q * (n : ℝ) ^ 2) t with hmem | hmem
    · rw [hGin n t hmem]
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hφ' := hφ n hn t hmem
      have hn2 : (n : ℝ) ^ 2 ≤ t := by nlinarith [sq_nonneg (n : ℝ)]
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * π * a₁ * n)]
      have hF0 := abs_nonneg (F t)
      calc (2 * π * a₁ * n)⁻¹ * (|φ n t| * |F t|) ≤ 1 * ((A * t ^ 2) * |F t|) := by
            gcongr
            exact inv_le_one_of_one_le₀ hb1
        _ = A / (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (t ^ 2 * |F t|)) := by field_simp
        _ ≤ A / (n : ℝ) ^ 2 * (t * (t ^ 2 * |F t|)) := by gcongr
        _ = A / (n : ℝ) ^ 2 * (t ^ 3 * |F t|) := by ring
    · rw [hGout n t hmem, abs_zero]
      positivity
  set μ := (volume : Measure ℝ).restrict (Set.Ioi 0) with hμ
  have hGm : ∀ n, AEStronglyMeasurable (G n) μ := fun n =>
    ((measurable_const.mul ((hφm n).mul h.contDiff.continuous.measurable)).indicator
      measurableSet_Ici).aestronglyMeasurable
  have hGint : ∀ n, Integrable (G n) μ := fun n =>
    Integrable.mono' (hHint.const_mul (A / (n : ℝ) ^ 2)) (hGm n)
      (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => by rw [Real.norm_eq_abs]; exact hGb n t ht))
  have hS : Summable (fun n : ℕ => A / (n : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    simpa [div_eq_mul_inv] using this.mul_left A
  have hsum : Summable (fun n : ℕ => ∫ t, ‖G n t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      (hS.mul_right (∫ t, t ^ 3 * |F t| ∂μ))
    calc ∫ t, ‖G n t‖ ∂μ ≤ ∫ t, A / (n : ℝ) ^ 2 * (t ^ 3 * |F t|) ∂μ := by
          refine integral_mono_ae (hGint n).norm (hHint.const_mul _) ?_
          exact ae_restrict_of_forall_mem measurableSet_Ioi
            (fun t ht => (Real.norm_eq_abs _).le.trans (hGb n t ht))
      _ = A / (n : ℝ) ^ 2 * ∫ t, t ^ 3 * |F t| ∂μ := by rw [integral_const_mul]
  have hHS := hasSum_integral_of_summable_integral_norm hGint hsum

  have hterm : ∀ n : ℕ, ∫ t, G n t ∂μ
      = (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), φ n t * F t := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hG0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < 2 * π * a₁ * q * (n : ℝ) ^ 2 := by positivity
      have hset : Set.Ioi (0 : ℝ) ∩ Set.Ici (2 * π * a₁ * q * (n : ℝ) ^ 2)
          = Set.Ici (2 * π * a₁ * q * (n : ℝ) ^ 2) :=
        Set.inter_eq_right.mpr (fun t ht => lt_of_lt_of_le hpos ht)
      rw [hμ, setIntegral_indicator measurableSet_Ici, hset, integral_Ici_eq_integral_Ioi,
        integral_const_mul]

  have hpt : ∀ t : ℝ, 0 < t → HasSum (fun n => G n t)
      (F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, (2 * π * a₁ * n)⁻¹ * φ n t) := by
    intro t ht
    have hτpos : 0 < 2 * π * (q : ℝ) * a₁ := by positivity
    have hval : F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * φ n t
        = ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, G n t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hle : (n : ℝ) ≤ Real.sqrt (t / (2 * π * q * a₁)) :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hn2
      have hsq : (n : ℝ) ^ 2 ≤ t / (2 * π * q * a₁) := (Real.le_sqrt' hn0).mp hle
      have hmem : 2 * π * a₁ * q * (n : ℝ) ^ 2 ≤ t := by
        rw [le_div_iff₀ hτpos] at hsq
        linarith
      rw [hGin n t hmem]
      ring
    rw [hval]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hG0 t
    · have hlt : ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊ < n := by
        by_contra hcon
        exact hn (Finset.mem_Icc.mpr ⟨hn0, not_lt.mp hcon⟩)
      have h3 : Real.sqrt (t / (2 * π * q * a₁)) < n := Nat.lt_of_floor_lt hlt
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have h4 : t / (2 * π * q * a₁) < (n : ℝ) ^ 2 := (Real.sqrt_lt' hn0').mp h3
      have h5 : t < 2 * π * a₁ * q * (n : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hτpos] at h4
        linarith
      exact hGout n t h5
  have hint_eq : ∫ t, ∑' n, G n t ∂μ
      = ∫ t in Set.Ioi (0 : ℝ), F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * φ n t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hpt t ht).tsum_eq)
  refine ⟨?_, ?_, ?_⟩
  · have := hHS.summable
    simpa only [hterm] using this
  · rw [← hint_eq, ← hHS.tsum_eq]
    exact tsum_congr fun n => (hterm n).symm
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => F t
        * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, (2 * π * a₁ * n)⁻¹ * φ n t) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.range N, G n t)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ (fun n _ => hGm n))
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hpt t ht).tendsto_sum_nat))
    refine Integrable.mono' (hHint.const_mul (∑' n : ℕ, A / (n : ℝ) ^ 2)) hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    refine (hpt t ht).norm_le_of_bounded (hS.hasSum.mul_right (t ^ 3 * |F t|)) (fun n => ?_)
    rw [Real.norm_eq_abs]
    exact hGb n t ht

end BHB.M2.HM
end
end Src_BHB_MainT2_HypMainAux

section Src_BHB_MainT2_HypMain

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem integral_row_subst {F : ℝ → ℝ} {a₁ q n : ℕ} (ha : 1 ≤ a₁) (hn : 1 ≤ n) :
    ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)
      = (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), F t := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 2 * π * a₁ * n := by positivity
  have h := MeasureTheory.integral_comp_mul_left_Ioi F ((q : ℝ) * n) hb
  have e : 2 * π * a₁ * n * ((q : ℝ) * n) = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
  rw [h, smul_eq_mul, e]

theorem integral_col_subst {F : ℝ → ℝ} {a₁ q n : ℕ} (ha : 1 ≤ a₁) (hn : 1 ≤ n) (c : ℝ) :
    ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)
      = (2 * π * a₁ * n)⁻¹
        * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), al c (t / (2 * π * a₁ * n)) * F t := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 2 * π * a₁ * n := by positivity
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => al c (t / (2 * π * a₁ * n)) * F t) ((q : ℝ) * n) hb
  have e : 2 * π * a₁ * n * ((q : ℝ) * n) = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
  have e2 : ∀ x : ℝ, 2 * π * a₁ * n * x / (2 * π * a₁ * n) = x := fun x => by field_simp
  simp only [e2] at h
  rw [h, smul_eq_mul, e]

theorem Qsum_eq_zero {a₁ q : ℕ} (c : ℝ) {t : ℝ} (ht : t < 2 * π * q * a₁) :
    Qsum a₁ q c t = 0 := by
  unfold Qsum
  have hfl : ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    have hnn : (0 : ℝ) ≤ 2 * π * q * a₁ := by positivity
    rcases hnn.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, Real.sqrt_zero]
      norm_num
    · have h1 : t / (2 * π * q * a₁) < 1 := by
        rw [div_lt_one h0]
        exact ht
      exact (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
  rw [hfl]
  simp

namespace HM

theorem I1_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I1 F a₁ q c = ∫ t in Set.Ioi (0 : ℝ),
        F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n) ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)) (Set.Ioi 0) := by
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hton := tonelli h hT ha hq (fun n _ => al c ((q : ℝ) * n)) (fun n => measurable_const)
    (A := 1 + |c|) (by positivity) (by
      intro n hn t ht
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn : (1 : ℝ) ≤ q * n := one_le_mul_of_one_le_of_one_le h2 hn1
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hle : (q : ℝ) * n ≤ t := by
        calc (q : ℝ) * n ≤ (q * n) * (2 * π * a₁ * n) := le_mul_of_one_le_right (by linarith) hb1
          _ = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
          _ ≤ t := ht
      calc |al c ((q : ℝ) * n)| ≤ (1 + |c|) * ((q : ℝ) * n) ^ 2 := abs_al_le_real c hqn
        _ ≤ (1 + |c|) * t ^ 2 := by gcongr)
  obtain ⟨-, htsum, hint⟩ := hton
  refine ⟨?_, hint⟩
  rw [← htsum]
  unfold I1
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [al]
  · rw [integral_row_subst ha hn, integral_const_mul]
    ring

theorem I2_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I2 F a₁ q c = ∫ t in Set.Ioi (0 : ℝ),
        F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n)) ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) (Set.Ioi 0) := by
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hmeas : ∀ n : ℕ, Measurable (fun t : ℝ => al c (t / (2 * π * a₁ * n))) := by
    intro n
    have hal : Measurable (al c) := by
      unfold al
      exact Real.measurable_log.mul (Real.measurable_log.add_const c)
    exact hal.comp (measurable_id.div_const _)
  have hton := tonelli h hT ha hq (fun n t => al c (t / (2 * π * a₁ * n))) hmeas
    (A := 1 + |c|) (by positivity) (by
      intro n hn t ht
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn : (1 : ℝ) ≤ q * n := one_le_mul_of_one_le_of_one_le h2 hn1
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hb0 : 0 < 2 * π * a₁ * n := by linarith
      have ht0 : 0 ≤ t := le_trans (by positivity) ht
      have hx1 : 1 ≤ t / (2 * π * a₁ * n) := by
        rw [le_div_iff₀ hb0]
        calc 1 * (2 * π * a₁ * n) ≤ (q * n) * (2 * π * a₁ * n) :=
              mul_le_mul_of_nonneg_right hqn hb0.le
          _ = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
          _ ≤ t := ht
      have hxt : t / (2 * π * a₁ * n) ≤ t := div_le_self ht0 hb1
      calc |al c (t / (2 * π * a₁ * n))| ≤ (1 + |c|) * (t / (2 * π * a₁ * n)) ^ 2 :=
            abs_al_le_real c hx1
        _ ≤ (1 + |c|) * t ^ 2 := by gcongr)
  obtain ⟨-, htsum, hint⟩ := hton
  refine ⟨?_, hint⟩
  rw [← htsum]
  unfold I2
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h.zero]
  · rw [integral_col_subst ha hn c]

theorem Qsum_split {a₁ q : ℕ} (ha : 1 ≤ a₁) (c t : ℝ) :
    Qsum a₁ q c t = 2 * π * a₁
      * (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
            (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)
        + ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
            (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have hpi := Real.pi_pos
  unfold Qsum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  field_simp

end HM

theorem integrableOn_mul_Qsum {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    IntegrableOn (fun t : ℝ => F t * Qsum a₁ q c t) (Set.Ioi 0) := by
  have hi1 := (HM.I1_eq h hT ha hq c).2
  have hi2 := (HM.I2_eq h hT ha hq c).2
  have e : (fun t : ℝ => F t * Qsum a₁ q c t)
      = fun t : ℝ => 2 * π * a₁
        * (F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
              (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)
          + F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
              (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) := by
    funext t
    rw [HM.Qsum_split ha c t]
    ring
  rw [e]
  exact (hi1.add hi2).const_mul _

theorem I1_add_I2_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I1 F a₁ q c + I2 F a₁ q c
      = 1 / (2 * π * a₁) * ∫ t in Set.Ioi (0 : ℝ), F t * Qsum a₁ q c t := by
  obtain ⟨he1, hi1⟩ := HM.I1_eq h hT ha hq c
  obtain ⟨he2, hi2⟩ := HM.I2_eq h hT ha hq c
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have hpi := Real.pi_pos
  rw [he1, he2, ← integral_add hi1 hi2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [HM.Qsum_split ha c t]
  field_simp

theorem Qsum_eq {a₁ q : ℕ} (ha : 1 ≤ a₁) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
      = (Real.log q * Real.log a₁
          + (Real.log (t / (2 * π)) - Real.log a₁) * (Real.log (t / (2 * π)) - Real.log q))
          * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 0 / n
        - 2 * (Real.log (t / (2 * π)) - Real.log q - Real.log a₁)
          * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 1 / n
        + 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 2 / n := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  unfold Qsum
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have e1 : Real.log ((q : ℝ) * n) = Real.log q + Real.log n := Real.log_mul h2.ne' hn0.ne'
  have e2 : Real.log (t / (2 * π * a₁ * n))
      = Real.log (t / (2 * π)) - Real.log a₁ - Real.log n := by
    have e : t / (2 * π * a₁ * n) = t / (2 * π) / a₁ / n := by field_simp
    rw [e, Real.log_div (by positivity) hn0.ne', Real.log_div (by positivity) h1.ne']
  have e3 : Real.log ((a₁ : ℝ) / q) = Real.log a₁ - Real.log q := Real.log_div h1.ne' h2.ne'
  unfold al
  rw [e1, e2, e3]
  field_simp
  ring

theorem log_sqrt_xt {a₁ q : ℕ} (ha : 1 ≤ a₁) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Real.log (Real.sqrt (t / (2 * π * q * a₁)))
      = (Real.log (t / (2 * π)) - Real.log q - Real.log a₁) / 2 := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  rw [Real.log_sqrt (by positivity)]
  have e : t / (2 * π * q * a₁) = t / (2 * π) / q / a₁ := by field_simp
  rw [e, Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h2.ne']

namespace HM

theorem E4_zero {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 0 / n - (Real.log x + stj 0)| ≤ 12 / x := by
  have h := sum_log_pow_div (i := 0) (by norm_num) hx
  have e1 : Real.log x ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) = Real.log x := by norm_num
  have e2 : 12 * (1 + Real.log x) ^ 0 / x = 12 / x := by norm_num
  rw [e1, e2] at h
  exact h

theorem E4_one {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 1 / n - (Real.log x ^ 2 / 2 + stj 1)|
      ≤ 12 * (1 + Real.log x) / x := by
  have h := sum_log_pow_div (i := 1) (by norm_num) hx
  have e1 : Real.log x ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) = Real.log x ^ 2 / 2 := by norm_num
  have e2 : 12 * (1 + Real.log x) ^ 1 / x = 12 * (1 + Real.log x) / x := by rw [pow_one]
  rw [e1, e2] at h
  exact h

theorem E4_two {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 2 / n - (Real.log x ^ 3 / 3 + stj 2)|
      ≤ 12 * (1 + Real.log x) ^ 2 / x := by
  have h := sum_log_pow_div (i := 2) (by norm_num) hx
  have e1 : Real.log x ^ (2 + 1) / (((2 : ℕ) : ℝ) + 1) = Real.log x ^ 3 / 3 := by norm_num
  rw [e1] at h
  exact h

theorem bracket_identity (l a b y S0 S1 S2 : ℝ) (hy : y = (l - a - b) / 2) :
    (a * b + (l - b) * (l - a)) * S0 - 2 * (l - a - b) * S1 + 2 * S2 - Br l a b
      = (a * b + (l - b) * (l - a)) * (S0 - (y + stj 0))
        - 2 * (l - a - b) * (S1 - (y ^ 2 / 2 + stj 1)) + 2 * (S2 - (y ^ 3 / 3 + stj 2)) := by
  unfold Br
  rw [hy]
  ring

theorem bracket_bound {L lt l a b y v R0 R1 R2 : ℝ} (hL : 1 ≤ L) (hlt : 0 ≤ lt)
    (hl : |l| ≤ lt + 2) (ha0 : 0 ≤ a) (haL : a ≤ L) (hb0 : 0 ≤ b) (hbL : b ≤ L)
    (hy : y = (l - a - b) / 2) (hy0 : 0 ≤ y) (hv : 0 ≤ v)
    (h0 : |R0| ≤ 12 * v) (h1 : |R1| ≤ 12 * (1 + y) * v) (h2 : |R2| ≤ 12 * (1 + y) ^ 2 * v) :
    |(a * b + (l - b) * (l - a)) * R0 - 2 * (l - a - b) * R1 + 2 * R2|
      ≤ 312 * (L + lt) ^ 2 * v := by
  set U := L + lt with hU
  have hU1 : 1 ≤ U := by linarith
  have hlU : |l| ≤ 2 * U := by linarith
  obtain ⟨hl1, hl2⟩ := abs_le.mp hlU
  have hΛ0 : 0 ≤ l - a - b := by linarith
  have hΛU : l - a - b ≤ 2 * U := by linarith
  have hyU : 1 + y ≤ 2 * U := by linarith
  have hlb : |l - b| ≤ 3 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hla : |l - a| ≤ 3 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |a * b| ≤ U ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    calc a * b ≤ U * U := mul_le_mul (by linarith) (by linarith) hb0 (by linarith)
      _ = U ^ 2 := by ring
  have hX : |a * b + (l - b) * (l - a)| ≤ 10 * U ^ 2 := by
    calc |a * b + (l - b) * (l - a)| ≤ |a * b| + |(l - b) * (l - a)| := abs_add_le _ _
      _ ≤ U ^ 2 + (3 * U) * (3 * U) := by
          rw [abs_mul (l - b)]
          exact add_le_add hab (mul_le_mul hlb hla (abs_nonneg _) (by linarith))
      _ = 10 * U ^ 2 := by ring
  have hp1 : |(a * b + (l - b) * (l - a)) * R0| ≤ 120 * U ^ 2 * v := by
    rw [abs_mul]
    calc |a * b + (l - b) * (l - a)| * |R0| ≤ (10 * U ^ 2) * (12 * v) :=
          mul_le_mul hX h0 (abs_nonneg _) (by positivity)
      _ = 120 * U ^ 2 * v := by ring
  have hR1 : |R1| ≤ 24 * U * v := by
    calc |R1| ≤ 12 * (1 + y) * v := h1
      _ ≤ 12 * (2 * U) * v := by gcongr
      _ = 24 * U * v := by ring
  have hR2 : |R2| ≤ 48 * U ^ 2 * v := by
    calc |R2| ≤ 12 * (1 + y) ^ 2 * v := h2
      _ ≤ 12 * (2 * U) ^ 2 * v := by gcongr
      _ = 48 * U ^ 2 * v := by ring
  have hp2 : |2 * (l - a - b) * R1| ≤ 96 * U ^ 2 * v := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hΛ0]
    calc 2 * (l - a - b) * |R1| ≤ 2 * (2 * U) * (24 * U * v) := by gcongr
      _ = 96 * U ^ 2 * v := by ring
  have hp3 : |2 * R2| ≤ 96 * U ^ 2 * v := by
    rw [abs_mul, abs_two]
    linarith
  have htri : ∀ p1 p2 p3 : ℝ, |p1 - p2 + p3| ≤ |p1| + |p2| + |p3| := by
    intro p1 p2 p3
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le p1, le_abs_self p1, neg_abs_le p2, le_abs_self p2, neg_abs_le p3,
        le_abs_self p3]
  calc |(a * b + (l - b) * (l - a)) * R0 - 2 * (l - a - b) * R1 + 2 * R2|
      ≤ |(a * b + (l - b) * (l - a)) * R0| + |2 * (l - a - b) * R1| + |2 * R2| := htri _ _ _
    _ ≤ 120 * U ^ 2 * v + 96 * U ^ 2 * v + 96 * U ^ 2 * v := by linarith
    _ = 312 * U ^ 2 * v := by ring

theorem abs_Br_le_gen : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ l a b : ℝ, |a| ≤ L → |b| ≤ L →
    |Br l a b| ≤ C * (L + |l|) ^ 3 := by
  refine ⟨2 * (1 + |stj 0|) + 2 + 4 * |stj 1| + 2 * |stj 2|, by positivity,
    fun L hL l a b ha hb => ?_⟩
  have hl0 := abs_nonneg l
  set U := L + |l| with hU
  have hU1 : 1 ≤ U := by linarith
  have hU3 : U ≤ U ^ 3 := le_self_pow₀ hU1 (by norm_num)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hl1 := neg_abs_le l
  have hl2 := le_abs_self l
  have hlb : |l - b| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hla : |l - a| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |a * b| ≤ U ^ 2 := by
    rw [abs_mul]
    calc |a| * |b| ≤ U * U := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by linarith)
      _ = U ^ 2 := by ring
  have hX : |a * b + (l - b) * (l - a)| ≤ 2 * U ^ 2 := by
    calc |a * b + (l - b) * (l - a)| ≤ |a * b| + |(l - b) * (l - a)| := abs_add_le _ _
      _ ≤ U ^ 2 + U * U := by
          rw [abs_mul (l - b)]
          exact add_le_add hab (mul_le_mul hlb hla (abs_nonneg _) (by linarith))
      _ = 2 * U ^ 2 := by ring
  have hZ : |l - a - b| ≤ 2 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hY : |(l - a - b) / 2 + stj 0| ≤ (1 + |stj 0|) * U := by
    calc |(l - a - b) / 2 + stj 0| ≤ |(l - a - b) / 2| + |stj 0| := abs_add_le _ _
      _ ≤ U + |stj 0| * U := by
          rw [abs_div, abs_two]
          have : |stj 0| ≤ |stj 0| * U := le_mul_of_one_le_right (abs_nonneg _) hU1
          linarith
      _ = (1 + |stj 0|) * U := by ring
  have hp1 : |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0)|
      ≤ 2 * (1 + |stj 0|) * U ^ 3 := by
    rw [abs_mul]
    calc |a * b + (l - b) * (l - a)| * |(l - a - b) / 2 + stj 0|
        ≤ (2 * U ^ 2) * ((1 + |stj 0|) * U) := mul_le_mul hX hY (abs_nonneg _) (by positivity)
      _ = 2 * (1 + |stj 0|) * U ^ 3 := by ring
  have hp2 : |(l - a - b) ^ 3 / 6| ≤ 2 * U ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h3 : |l - a - b| ^ 3 ≤ (2 * U) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hZ 3
    have h4 : (2 * U) ^ 3 = 8 * U ^ 3 := by ring
    have h5 : 0 ≤ U ^ 3 := by positivity
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hp3 : |2 * stj 1 * (l - a - b)| ≤ 4 * |stj 1| * U ^ 3 := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |stj 1| * |l - a - b| ≤ 2 * |stj 1| * (2 * U ^ 3) := by
          gcongr
          linarith
      _ = 4 * |stj 1| * U ^ 3 := by ring
  have hp4 : |2 * stj 2| ≤ 2 * |stj 2| * U ^ 3 := by
    rw [abs_mul, abs_two]
    have h1 : 1 ≤ U ^ 3 := one_le_pow₀ hU1
    nlinarith [abs_nonneg (stj 2)]
  have htri : ∀ p1 p2 p3 p4 : ℝ, |p1 - p2 - p3 + p4| ≤ |p1| + |p2| + |p3| + |p4| := by
    intro p1 p2 p3 p4
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le p1, le_abs_self p1, neg_abs_le p2, le_abs_self p2, neg_abs_le p3,
        le_abs_self p3, neg_abs_le p4, le_abs_self p4]
  unfold Br
  calc |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0) - (l - a - b) ^ 3 / 6
          - 2 * stj 1 * (l - a - b) + 2 * stj 2|
      ≤ |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0)| + |(l - a - b) ^ 3 / 6|
          + |2 * stj 1 * (l - a - b)| + |2 * stj 2| := htri _ _ _ _
    _ ≤ 2 * (1 + |stj 0|) * U ^ 3 + 2 * U ^ 3 + 4 * |stj 1| * U ^ 3 + 2 * |stj 2| * U ^ 3 := by
        linarith
    _ = (2 * (1 + |stj 0|) + 2 + 4 * |stj 1| + 2 * |stj 2|) * U ^ 3 := by ring

end HM

theorem Qsum_sub_Br_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ a₁ q : ℕ, PairOK T a₁ q →
    ∀ t : ℝ, 2 * π * q * a₁ ≤ t →
      |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
          - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
        ≤ C * (Real.log T + |Real.log t|) ^ 2 * Real.sqrt ((q : ℝ) * a₁ / t) := by
  refine ⟨936, 3, fun T hT a₁ q hp t ht => ?_⟩
  have hL : 1 ≤ Real.log T := one_le_log hT
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hτ : 0 < 2 * π * q * a₁ := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le hτ ht
  have hx1 : 1 ≤ Real.sqrt (t / (2 * π * q * a₁)) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hτ]
    linarith
  have hx0 : 0 < Real.sqrt (t / (2 * π * q * a₁)) := by linarith
  have hlx := log_sqrt_xt hp.ha hp.hq ht0
  have hE0 := HM.E4_zero hx1
  have hE1 := HM.E4_one hx1
  have hE2 := HM.E4_two hx1
  have hy0 : 0 ≤ Real.log (Real.sqrt (t / (2 * π * q * a₁))) := Real.log_nonneg hx1

  have hv : 1 / Real.sqrt (t / (2 * π * q * a₁)) ≤ 3 * Real.sqrt ((q : ℝ) * a₁ / t) := by
    rw [div_le_iff₀ hx0, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have e : (q : ℝ) * a₁ / t * (t / (2 * π * q * a₁)) = 1 / (2 * π) := by field_simp
    rw [e]
    have h3 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / (2 * π)) := by
      rw [Real.le_sqrt' (by norm_num)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have ha0 : 0 ≤ Real.log q := Real.log_nonneg h2
  have haL : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  have hb0 : 0 ≤ Real.log a₁ := Real.log_nonneg h1
  have hbL : Real.log a₁ ≤ Real.log T := Real.log_le_log (by linarith) hp.haT
  have hl := HM.abs_log_div_two_pi_le ht0
  rw [Qsum_eq hp.ha hp.hq ht0,
    HM.bracket_identity _ _ _ (Real.log (Real.sqrt (t / (2 * π * q * a₁)))) _ _ _ hlx]
  have hb := HM.bracket_bound (v := 1 / Real.sqrt (t / (2 * π * q * a₁))) hL
    (abs_nonneg (Real.log t)) hl ha0 haL hb0 hbL hlx hy0 (by positivity)
    (by rw [mul_one_div]; exact hE0) (by rw [mul_one_div]; exact hE1)
    (by rw [mul_one_div]; exact hE2)
  calc _ ≤ 312 * (Real.log T + |Real.log t|) ^ 2 * (1 / Real.sqrt (t / (2 * π * q * a₁))) := hb
    _ ≤ 312 * (Real.log T + |Real.log t|) ^ 2 * (3 * Real.sqrt ((q : ℝ) * a₁ / t)) := by gcongr
    _ = 936 * (Real.log T + |Real.log t|) ^ 2 * Real.sqrt ((q : ℝ) * a₁ / t) := by ring

theorem abs_Br_le : ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ l a b : ℝ, 0 ≤ a → a ≤ L → 0 ≤ b → b ≤ L →
    |Br l a b| ≤ C * (L + |l|) ^ 3 := by
  obtain ⟨C, -, hC⟩ := HM.abs_Br_le_gen
  exact ⟨C, fun L hL l a b ha haL hb hbL =>
    hC L hL l a b (by rw [abs_of_nonneg ha]; exact haL) (by rw [abs_of_nonneg hb]; exact hbL)⟩

theorem integral_HypW_sqrt_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K →
      IntegrableOn (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
        ≤ C * K * Real.log T ^ 2 * Real.sqrt T := by
  refine ⟨4 * π, 3, fun T hT K F h => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hmeas : Measurable
      (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    fun_prop
  have hnn : ∀ t : ℝ, 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t := fun t => by
    positivity
  obtain ⟨hi, hI⟩ := HM.integrableOn_of_le_inv hT0 hmeas.aestronglyMeasurable
    (M := 8 * K * Real.log T ^ 2 / Real.sqrt T)
    (fun t ht => by rw [abs_of_nonneg (hnn t)]; exact HM.sqrt_pointwise h hT ht)
  refine ⟨hi, ?_⟩
  have e : ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      = ∫ t in Set.Ioi (0 : ℝ), |(|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)| :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => (abs_of_nonneg (hnn t)).symm
  rw [e]
  calc _ ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * T * (π / 2) := hI
    _ = 4 * π * K * Real.log T ^ 2 * (T / Real.sqrt T) := by ring
    _ = 4 * π * K * Real.log T ^ 2 * Real.sqrt T := by rw [Real.div_sqrt]

theorem integral_HypW_low_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ τ : ℝ, 1 ≤ τ → τ ≤ 7 * T ^ 2 →
      IntegrableOn (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 3) (Set.Ioc 0 τ) ∧
      ∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ C * K * Real.log T ^ 3 * τ ^ 3 / T ^ 2 := by
  refine ⟨64, 7, fun T hT K F h τ hτ1 hτ2 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hmeas : Measurable (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 3) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    fun_prop
  have hnn : ∀ t : ℝ, 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 3 := fun t => by positivity
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) τ, ‖|F t| * (Real.log T + |Real.log t|) ^ 3‖
      ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact HM.low_pointwise h hT hτ1 hτ2 ht.1 ht.2
  have hfin : volume (Set.Ioc (0 : ℝ) τ) < ⊤ := measure_Ioc_lt_top
  refine ⟨Measure.integrableOn_of_bounded hfin.ne hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt), ?_⟩
  have h5 := norm_setIntegral_le_of_norm_le_const hfin hpt
  rw [Real.volume_real_Ioc_of_le (by linarith), sub_zero] at h5
  calc ∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3
      ≤ ‖∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3‖ :=
        Real.le_norm_self _
    _ ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 * τ := h5
    _ = 64 * K * Real.log T ^ 3 * τ ^ 3 / T ^ 2 := by ring

theorem integrableOn_mul_Br {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) (a b : ℝ) :
    IntegrableOn (fun t : ℝ => F t * Br (Real.log (t / (2 * π))) a b) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := HM.abs_Br_le_gen
  have hK := h.K_nonneg
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  have hL1 : 1 ≤ 1 + |a| + |b| := by linarith
  have hmeas : Measurable (fun t : ℝ => F t * Br (Real.log (t / (2 * π))) a b) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    unfold Br
    fun_prop
  refine (HM.integrableOn_of_le_inv hT hmeas.aestronglyMeasurable
    (M := C * (3 + |a| + |b|) ^ 3 * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3))) ?_).1
  intro t ht
  have hBr := hC (1 + |a| + |b|) hL1 (Real.log (t / (2 * π))) a b (by linarith) (by linarith)
  have hl := HM.abs_log_div_two_pi_le ht
  have hpt := HM.log_cube_pointwise h hT ht
  have hlt := abs_nonneg (Real.log t)
  have h3 : 1 + |a| + |b| + |Real.log (t / (2 * π))| ≤ (3 + |a| + |b|) * (1 + |Real.log t|) := by
    nlinarith
  have h4 : |Br (Real.log (t / (2 * π))) a b|
      ≤ C * ((3 + |a| + |b|) * (1 + |Real.log t|)) ^ 3 := by
    refine hBr.trans ?_
    gcongr
  rw [abs_mul]
  calc |F t| * |Br (Real.log (t / (2 * π))) a b|
      ≤ |F t| * (C * ((3 + |a| + |b|) * (1 + |Real.log t|)) ^ 3) := by gcongr
    _ = C * (3 + |a| + |b|) ^ 3 * (|F t| * (1 + |Real.log t|) ^ 3) := by ring
    _ ≤ C * (3 + |a| + |b|) ^ 3
          * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹) := by gcongr
    _ = C * (3 + |a| + |b|) ^ 3 * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3))
          * (1 + (t / T) ^ 2)⁻¹ := by ring

theorem I_sub_main_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      |I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
          - 1 / (2 * π * a₁) * Jp F a₁ q|
        ≤ C * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Qsum_sub_Br_le
  obtain ⟨C₂, h₂⟩ := abs_Br_le
  obtain ⟨C₃, T₃, h₃⟩ := integral_HypW_sqrt_le
  obtain ⟨C₄, T₄, h₄⟩ := integral_HypW_low_le
  refine ⟨|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2, max (max T₁ T₃) (max T₄ 3),
    fun T hT K F h a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT5 : 3 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT5
  have hK := h.K_nonneg
  have ha1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hqa1 : (1 : ℝ) ≤ q * a₁ := one_le_mul_of_one_le_of_one_le hq1 ha1
  have hqaT : (q : ℝ) * a₁ ≤ T ^ 2 := by
    calc (q : ℝ) * a₁ ≤ T * T := mul_le_mul hp.hqT hp.haT (by linarith) hT0.le
      _ = T ^ 2 := by ring
  have hτe : 2 * π * q * a₁ = 2 * π * ((q : ℝ) * a₁) := by ring
  have hτ1 : 1 ≤ 2 * π * q * a₁ := by
    rw [hτe]
    nlinarith
  have hτ2 : 2 * π * q * a₁ ≤ 7 * T ^ 2 := by
    rw [hτe]
    nlinarith
  have ha0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have haL : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  have hb0 : 0 ≤ Real.log a₁ := Real.log_nonneg ha1
  have hbL : Real.log a₁ ≤ Real.log T := Real.log_le_log (by linarith) hp.haT
  obtain ⟨hi3, hI3⟩ := h₃ T hT3 K F h
  obtain ⟨hi4, hI4⟩ := h₄ T hT4 K F h (2 * π * q * a₁) hτ1 hτ2
  have hiQ := integrableOn_mul_Qsum h hT0 hp.ha hp.hq (Real.log ((a₁ : ℝ) / q))
  have hiB := integrableOn_mul_Br h hT0 (Real.log q) (Real.log a₁)

  have hdiff : I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
        - 1 / (2 * π * a₁) * Jp F a₁ q
      = 1 / (2 * π * a₁) * ∫ t in Set.Ioi (0 : ℝ),
          (F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)) := by
    rw [I1_add_I2_eq h hT0 hp.ha hp.hq, integral_sub hiQ hiB]
    unfold Jp
    ring

  have hmaj : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
          - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)‖
        ≤ 27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
              (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t
          + |C₁| * Real.sqrt ((q : ℝ) * a₁)
              * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hlt := abs_nonneg (Real.log t)
    have hg1 : 0 ≤ Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
        (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t :=
      Set.indicator_nonneg (fun t _ => by positivity) t
    have hg2 : 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t := by positivity
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    rcases lt_or_ge t (2 * π * q * a₁) with hlt' | hge
    · rw [Qsum_eq_zero _ hlt', zero_sub, abs_neg,
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0, hlt'.le⟩)]
      have hB := h₂ (Real.log T) hL (Real.log (t / (2 * π))) _ _ ha0 haL hb0 hbL
      have hl := HM.abs_log_div_two_pi_le ht0
      have h3 : Real.log T + |Real.log (t / (2 * π))| ≤ 3 * (Real.log T + |Real.log t|) := by
        linarith
      have hB' : |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ 27 * |C₂| * (Real.log T + |Real.log t|) ^ 3 := by
        have h0 : 0 ≤ (Real.log T + |Real.log (t / (2 * π))|) ^ 3 := by positivity
        calc |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
            ≤ C₂ * (Real.log T + |Real.log (t / (2 * π))|) ^ 3 := hB
          _ ≤ |C₂| * (Real.log T + |Real.log (t / (2 * π))|) ^ 3 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ ≤ |C₂| * (3 * (Real.log T + |Real.log t|)) ^ 3 := by gcongr
          _ = 27 * |C₂| * (Real.log T + |Real.log t|) ^ 3 := by ring
      have h5 : |F t| * |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ 27 * |C₂| * (|F t| * (Real.log T + |Real.log t|) ^ 3) := by
        calc |F t| * |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
            ≤ |F t| * (27 * |C₂| * (Real.log T + |Real.log t|) ^ 3) := by gcongr
          _ = 27 * |C₂| * (|F t| * (Real.log T + |Real.log t|) ^ 3) := by ring
      have h6 : 0 ≤ |C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by positivity
      linarith
    · have hQ := h₁ T hT1 a₁ q hp t hge
      rw [Real.sqrt_div (by positivity)] at hQ
      have h0 : 0 ≤ (Real.log T + |Real.log t|) ^ 2
          * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t) := by positivity
      have hQ' : |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ |C₁| * ((Real.log T + |Real.log t|) ^ 2
            * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) := by
        calc _ ≤ C₁ * (Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t) := hQ
          _ = C₁ * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) := by ring
          _ ≤ |C₁| * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
      have h5 : |F t| * |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ |C₁| * Real.sqrt ((q : ℝ) * a₁)
            * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
        calc _ ≤ |F t| * (|C₁| * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t))) := by gcongr
          _ = |C₁| * Real.sqrt ((q : ℝ) * a₁)
              * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by ring
      have h6 : 0 ≤ 27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
          (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t := by positivity
      linarith
  have hi4' : IntegrableOn (Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
      (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3)) (Set.Ioi 0) :=
    (hi4.integrable_indicator measurableSet_Ioc).integrableOn
  have hgint : IntegrableOn (fun t : ℝ =>
      27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
          (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t
        + |C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)) (Set.Ioi 0) :=
    (hi4'.const_mul _).add (hi3.const_mul _)
  have hnorm := norm_integral_le_of_norm_le hgint (ae_restrict_of_forall_mem measurableSet_Ioi hmaj)
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 (2 * π * q * a₁) = Set.Ioc 0 (2 * π * q * a₁) :=
    Set.inter_eq_right.mpr (fun t ht => ht.1)
  rw [integral_add (hi4'.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioc, hset, Real.norm_eq_abs] at hnorm

  have hI4' : ∫ t in Set.Ioc (0 : ℝ) (2 * π * q * a₁), |F t| * (Real.log T + |Real.log t|) ^ 3
      ≤ |C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) := by
    have h0 : 0 ≤ K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2 := by positivity
    calc _ ≤ C₄ * K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2 := hI4
      _ = C₄ * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) := by ring
      _ ≤ |C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
  have hI3' : ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      ≤ |C₃| * (K * Real.log T ^ 3 * Real.sqrt T) := by
    have h0 : 0 ≤ K * Real.log T ^ 2 * Real.sqrt T := by positivity
    have hL23 : Real.log T ^ 2 ≤ Real.log T ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    calc _ ≤ C₃ * K * Real.log T ^ 2 * Real.sqrt T := hI3
      _ = C₃ * (K * Real.log T ^ 2 * Real.sqrt T) := by ring
      _ ≤ |C₃| * (K * Real.log T ^ 2 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |C₃| * (K * Real.log T ^ 3 * Real.sqrt T) := by gcongr

  have hW : Real.sqrt ((q : ℝ) * a₁) * Real.sqrt T = a₁ * Real.sqrt (T * q / a₁) := by
    have e : T * q / a₁ = ((q : ℝ) * a₁ * T) / (a₁ : ℝ) ^ 2 := by field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      ← Real.sqrt_mul (by positivity)]
    field_simp
  have ha0' : (0 : ℝ) < a₁ := by linarith
  have e3 : 1 / (2 * π * a₁) * (|C₁| * Real.sqrt ((q : ℝ) * a₁)
        * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T)))
      = 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))) := by
    have e : 1 / (2 * π * a₁) * (|C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T)))
        = 1 / (2 * π * a₁) * (|C₁| * |C₃| * (K * Real.log T ^ 3
          * (Real.sqrt ((q : ℝ) * a₁) * Real.sqrt T))) := by ring
    rw [e, hW]
    field_simp
  have e4 : 1 / (2 * π * a₁) * (27 * |C₂|
        * (|C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2)))
      = 27 * |C₂| * |C₄| * (2 * π) ^ 2
        * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by
    field_simp
  have hP1 : 0 ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by positivity
  have hP2 : 0 ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by
    positivity
  have hP3 : 0 ≤ 27 * |C₂| * |C₄| * (2 * π) ^ 2
      * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by positivity
  have h2π : 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)))
      ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by
    have : 1 / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact mul_le_of_le_one_left hP1 this
  have hpos : (0 : ℝ) < 1 / (2 * π * a₁) := by positivity
  rw [hdiff, abs_mul, abs_of_pos hpos]
  calc 1 / (2 * π * a₁) * |∫ t in Set.Ioi (0 : ℝ),
          (F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁))|
      ≤ 1 / (2 * π * a₁) * (27 * |C₂|
            * (|C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2))
          + |C₁| * Real.sqrt ((q : ℝ) * a₁) * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T))) := by
        gcongr
        refine hnorm.trans ?_
        gcongr
    _ = 27 * |C₂| * |C₄| * (2 * π) ^ 2
          * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
        + 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))) := by
        rw [mul_add, e3, e4]
    _ ≤ (|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2) * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
        have e5 : (|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2) * K * Real.log T ^ 3
              * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
            = |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))
              + |C₁| * |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
              + 27 * |C₂| * |C₄| * (2 * π) ^ 2
                * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))
              + 27 * |C₂| * |C₄| * (2 * π) ^ 2
                * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
        rw [e5]
        linarith

end BHB.M2
end
end Src_BHB_MainT2_HypMain
