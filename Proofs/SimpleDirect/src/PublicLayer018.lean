/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer017
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainT2_PoissonLin

open MeasureTheory Complex Filter
open scoped BigOperators Real FourierTransform

noncomputable section

namespace BHB.M2

open BHB.Red

def phiP (w : Weight) (T A : ℝ) (x : ℝ) : ℂ :=
  ((2 * π * A : ℝ) : ℂ) * (e (-(x * A)) * (H0 w T (2 * π * A * x) : ℂ))

theorem continuous_phiP (w : Weight) (T A : ℝ) : Continuous (phiP w T A) := by
  unfold phiP
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · unfold e
    fun_prop
  · exact Complex.continuous_ofReal.comp ((continuous_H0 w T).comp (by fun_prop))

set_option linter.unusedVariables false in

theorem fourier_phiP (w : Weight) {T A : ℝ} (hT : 0 < T) (hA : 0 < A) (ξ : ℝ) :
    𝓕 (phiP w T A) ξ = G0 w T ((A + ξ) / A) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hc : 0 < 2 * π * A := by positivity
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  set g : ℝ → ℂ := fun t => ((2 * π * A : ℝ) : ℂ)
    * ((H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (((A + ξ) / A : ℝ) : ℂ)))) with hg
  have h1 : ∀ x : ℝ, cexp (((-2 * π * x * ξ : ℝ) : ℂ) * I) • phiP w T A x
      = g (2 * π * A * x) := by
    intro x
    have h2 : cexp (((-2 * π * x * ξ : ℝ) : ℂ) * I) * cexp (2 * π * I * ((-(x * A) : ℝ) : ℂ))
        = cexp (-(I * ((2 * π * A * x : ℝ) : ℂ) * (((A + ξ) / A : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hg]
    simp only
    rw [← h2]
    unfold phiP e
    rw [smul_eq_mul]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    MeasureTheory.Measure.integral_comp_mul_left g (2 * π * A), hg, integral_const_mul,
    abs_of_pos (inv_pos.mpr hc), Complex.real_smul]
  unfold G0
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

theorem isBigO_phiP (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    (phiP w T A) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) ∧
    (𝓕 (phiP w T A)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_decay w 2
  obtain ⟨C₂, T₂, h₂⟩ := norm_G0_le w
  refine ⟨max (max T₁ T₂) 3, fun T hT A hA => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hpow : ∀ x : ℝ, ‖|x| ^ (-(2 : ℝ))‖ = (|x| ^ 2)⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      Real.rpow_neg (abs_nonneg x), Real.rpow_two]
  constructor
  · refine Asymptotics.IsBigO.of_bound (C₁ * Real.log T * T ^ 2 / (2 * π * A))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hpow]
    have hn : ‖phiP w T A x‖ = 2 * π * A * |H0 w T (2 * π * A * x)| := by
      unfold phiP
      rw [norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hn]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [mul_zero, H0_zero, abs_zero, mul_zero]
      positivity
    · have hx' : 0 < |x| := abs_pos.mpr hx
      have h := h₁ T hT1 (2 * π * A * x)
      have habs : |2 * π * A * x| = 2 * π * A * |x| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habs] at h
      have hu : (2 * π * A * |x| / T) ^ 2 ≤ (1 + 2 * π * A * |x| / T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : C₁ * Real.log T / (1 + 2 * π * A * |x| / T) ^ 2
          ≤ C₁ * Real.log T / (2 * π * A * |x| / T) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      calc 2 * π * A * |H0 w T (2 * π * A * x)|
          ≤ 2 * π * A * (C₁ * Real.log T / (2 * π * A * |x| / T) ^ 2) :=
            mul_le_mul_of_nonneg_left (h.trans h3) (by positivity)
        _ = C₁ * Real.log T * T ^ 2 / (2 * π * A) * (|x| ^ 2)⁻¹ := by
            field_simp
  · have hF : 𝓕 (phiP w T A) = fun ξ => G0 w T ((A + ξ) / A) :=
      funext fun ξ => fourier_phiP w hT0 hA ξ
    rw [hF]
    refine Asymptotics.IsBigO.of_bound (|C₂| * Real.log T * (4 * A ^ 2) / T) ?_
    have key : ∀ ξ : ℝ, 2 * A ≤ |ξ| → ‖G0 w T ((A + ξ) / A)‖
        ≤ |C₂| * Real.log T * (4 * A ^ 2) / T * ‖|ξ| ^ (-(2 : ℝ))‖ := by
      intro ξ hξ
      rw [hpow]
      have hξ0 : 0 < |ξ| := by linarith
      have h := h₂ T hT2 ((A + ξ) / A)
      have hlam : |ξ| / (2 * A) ≤ |(A + ξ) / A| := by
        rw [abs_div, abs_of_pos hA, div_le_div_iff₀ (by positivity) hA]
        have h4 := abs_add_le (A + ξ) (-A)
        rw [show A + ξ + -A = ξ by ring, abs_neg, abs_of_pos hA] at h4
        nlinarith
      have hu : (T * (|ξ| / (2 * A))) ^ 2 ≤ (1 + T * |(A + ξ) / A|) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have := mul_le_mul_of_nonneg_left hlam hT0.le
        linarith
      have h5 : C₂ * Real.log T * T ≤ |C₂| * Real.log T * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hL.le) hT0.le
      calc ‖G0 w T ((A + ξ) / A)‖ ≤ C₂ * Real.log T * T / (1 + T * |(A + ξ) / A|) ^ 2 := h
        _ ≤ |C₂| * Real.log T * T / (1 + T * |(A + ξ) / A|) ^ 2 :=
            div_le_div_of_nonneg_right h5 (by positivity)
        _ ≤ |C₂| * Real.log T * T / (T * (|ξ| / (2 * A))) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hu
        _ = |C₂| * Real.log T * (4 * A ^ 2) / T * (|ξ| ^ 2)⁻¹ := by
            field_simp
            ring
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_le_atBot (-(2 * A))] with ξ hξ
      apply key
      rw [abs_of_nonpos (by linarith)]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (2 * A)] with ξ hξ
      apply key
      rw [abs_of_nonneg (by linarith)]
      exact hξ

theorem poisson_G0 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    Summable (fun n : ℤ => G0 w T ((A - (n : ℝ)) / A)) ∧
    Summable (fun j : ℤ => e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ)) ∧
    ∑' n : ℤ, G0 w T ((A - (n : ℝ)) / A)
      = ((2 * π * A : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ) := by
  obtain ⟨T₀, h₀⟩ := isBigO_phiP w
  refine ⟨max T₀ 1, fun T hT A hA => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  obtain ⟨hO1, hO2⟩ := h₀ T ((le_max_left _ _).trans hT) A hA
  have hb : (1 : ℝ) < 2 := by norm_num
  have hc : (((2 * π * A : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs1 : Summable (fun n : ℤ => phiP w T A (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hO1.comp_tendsto Int.tendsto_coe_cofinite)
  have hs2 : Summable (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hO2.comp_tendsto Int.tendsto_coe_cofinite)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_phiP w T A) hb hO1 hO2 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hP
  have hF : ∀ n : ℤ, 𝓕 (phiP w T A) (n : ℝ) = G0 w T ((A + (n : ℝ)) / A) :=
    fun n => fourier_phiP w hT0 hA n
  have hneg : ∀ n : ℤ, G0 w T ((A - (n : ℝ)) / A)
      = (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)) (Equiv.neg ℤ n) := by
    intro n
    simp only [Equiv.neg_apply]
    rw [hF, Int.cast_neg, ← sub_eq_add_neg]
  have hsG : Summable (fun n : ℤ => G0 w T ((A - (n : ℝ)) / A)) := by
    rw [funext hneg]
    exact (Equiv.neg ℤ).summable_iff.mpr hs2
  have hsH : Summable (fun j : ℤ => e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ)) := by
    have := hs1.mul_left (((2 * π * A : ℝ) : ℂ))⁻¹
    refine this.congr fun j => ?_
    unfold phiP
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hsG, hsH, ?_⟩
  rw [funext hneg, (Equiv.neg ℤ).tsum_eq (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)), ← hP,
    ← tsum_mul_left]
  rfl

theorem Ut_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    Ut w T k₁ k₂ = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * ∑ m ∈ Mrange (Xtr T),
      ((dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T) : ℝ) : ℂ)
        * ∑' j : ℤ, e (-((j : ℝ) * Am k₁ k₂ m)) * (H0 w T (2 * π * Am k₁ k₂ m * j) : ℂ) := by
  obtain ⟨T₀, h₀⟩ := poisson_G0 w
  refine ⟨T₀, fun T hT k₁ k₂ h1 h2 => ?_⟩
  unfold Ut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := by
    unfold Mrange at hm
    exact (Finset.mem_Icc.mp hm).1
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA : 0 < Am k₁ k₂ m := by unfold Am; positivity
  obtain ⟨_, _, hP⟩ := h₀ T hT (Am k₁ k₂ m) hA
  unfold T2
  rw [tsum_mul_left, hP]
  have hk2c : (k₂ : ℂ) ≠ 0 := by exact_mod_cast hk2.ne'
  have hAc : (Am k₁ k₂ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  generalize ∑' j : ℤ, e (-((j : ℝ) * Am k₁ k₂ m)) * (H0 w T (2 * π * Am k₁ k₂ m * j) : ℂ) = S
  push_cast
  field_simp

namespace PL

theorem abs_al_le {c B : ℝ} {m : ℕ} (hm : 1 ≤ m) (hc : |c| ≤ B) :
    |al c m| ≤ (1 + B) * (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hl1 : Real.log (m : ℝ) ≤ m := Real.log_le_self (by linarith)
  have hB : 0 ≤ B := (abs_nonneg c).trans hc
  have h2 : |Real.log (m : ℝ) + c| ≤ (1 + B) * m := by
    calc |Real.log (m : ℝ) + c| ≤ |Real.log (m : ℝ)| + |c| := abs_add_le _ _
      _ ≤ m + B := by rw [abs_of_nonneg hl0]; linarith
      _ ≤ (1 + B) * m := by nlinarith
  unfold al
  rw [abs_mul, abs_of_nonneg hl0]
  calc Real.log (m : ℝ) * |Real.log (m : ℝ) + c| ≤ (m : ℝ) * ((1 + B) * m) :=
        mul_le_mul hl1 h2 (abs_nonneg _) (by linarith)
    _ = (1 + B) * (m : ℝ) ^ 2 := by ring

theorem al_zero (c : ℝ) : al c ((0 : ℕ) : ℝ) = 0 := by
  unfold al
  simp

theorem tsum_H0_aux (w : Weight) (N : ℕ) (hN : 2 ≤ N) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ x : ℝ, 0 < x → Summable (fun j : ℤ => |H0 w T (2 * π * x * j)|) ∧
      ∑' j : ℤ, |H0 w T (2 * π * x * j)| ≤ C * Real.log T * (T / x) ^ N := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_decay w N
  have hS : Summable (fun j : ℤ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hS0 : 0 ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := tsum_nonneg fun j => by positivity
  refine ⟨C₁ * ∑' j : ℤ, 1 / (j : ℝ) ^ 2, max T₁ 3, mul_nonneg hC₁ hS0, fun T hT x hx => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hterm : ∀ j : ℤ, |H0 w T (2 * π * x * j)|
      ≤ C₁ * Real.log T * (T / x) ^ N * (1 / (j : ℝ) ^ 2) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Int.cast_zero, mul_zero, H0_zero, abs_zero]
      positivity
    · have ha : 1 ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hj
      have h := h₁ T hT1 (2 * π * x * j)
      have habs : |2 * π * x * (j : ℝ)| = 2 * π * x * |(j : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habs] at h
      have hj2 : (j : ℝ) ^ 2 = |(j : ℝ)| ^ 2 := (sq_abs _).symm
      rw [hj2]
      generalize |(j : ℝ)| = a at ha h ⊢
      have ha0 : 0 < a := by linarith
      have hu : (x * a / T) ^ N ≤ (1 + 2 * π * x * a / T) ^ N := by
        apply pow_le_pow_left₀ (by positivity)
        have : x * a / T ≤ 2 * π * x * a / T := by
          apply div_le_div_of_nonneg_right _ hT0.le
          nlinarith [Real.pi_gt_three, mul_pos hx ha0]
        linarith
      have h3 : C₁ * Real.log T / (1 + 2 * π * x * a / T) ^ N
          ≤ C₁ * Real.log T / (x * a / T) ^ N :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      have h4 : a ^ 2 ≤ a ^ N := pow_le_pow_right₀ ha hN
      calc |H0 w T (2 * π * x * j)| ≤ C₁ * Real.log T / (x * a / T) ^ N := h.trans h3
        _ = C₁ * Real.log T * (T / x) ^ N * (1 / a ^ N) := by
            rw [div_pow, div_pow, mul_pow]
            field_simp
        _ ≤ C₁ * Real.log T * (T / x) ^ N * (1 / a ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_div_le_one_div_of_le (by positivity) h4
  have hsum : Summable (fun j : ℤ => |H0 w T (2 * π * x * j)|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) hterm (hS.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℤ, |H0 w T (2 * π * x * j)|
      ≤ ∑' j : ℤ, C₁ * Real.log T * (T / x) ^ N * (1 / (j : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hterm hsum (hS.mul_left _)
    _ = C₁ * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) * Real.log T * (T / x) ^ N := by
        rw [tsum_mul_left]
        ring

end PL

theorem summable_Vsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    (∀ m : ℕ, Summable (fun j : ℤ => (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ))) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
  obtain ⟨C, T₀, hC, h⟩ := PL.tsum_H0_aux w 4 (by norm_num)
  refine ⟨max T₀ 3, fun T hT β hβ => ?_⟩
  have hT1 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  generalize Real.log β = c
  have hnorm : ∀ (m : ℕ) (j : ℤ), ‖(al c m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)‖ = |al c m| * |H0 w T (2 * π * (β * m) * j)| := by
    intro m j
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
  have hin : ∀ m : ℕ, 1 ≤ m →
      Summable (fun j : ℤ => |al c m| * |H0 w T (2 * π * (β * m) * j)|) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact ((h T hT1 (β * m) (by positivity)).1).mul_left _
  have hinner : ∀ m : ℕ, Summable (fun j : ℤ => (al c m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [PL.al_zero, Complex.ofReal_zero, zero_mul]
      exact summable_zero
    · exact Summable.of_norm ((hin m hm).congr fun j => (hnorm m j).symm)
  refine ⟨hinner, ?_⟩
  have hS : Summable (fun m : ℕ => (1 + |c|) * (C * Real.log T * (T / β) ^ 4)
      * (1 / (m : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hS fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [PL.al_zero, Complex.ofReal_zero, zero_mul, tsum_zero, norm_zero]
    positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := norm_tsum_le_tsum_norm ((hin m hm).congr fun j => (hnorm m j).symm)
    rw [tsum_congr (hnorm m), tsum_mul_left] at h1
    have h2 := (h T hT1 (β * m) (by positivity)).2
    have hal : |al c m| ≤ (1 + |c|) * (m : ℝ) ^ 2 := PL.abs_al_le hm le_rfl
    calc ‖∑' j : ℤ, (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)‖
        ≤ |al c m| * ∑' j : ℤ, |H0 w T (2 * π * (β * m) * j)| := h1
      _ ≤ (1 + |c|) * (m : ℝ) ^ 2 * (C * Real.log T * (T / (β * m)) ^ 4) :=
          mul_le_mul hal h2 (tsum_nonneg fun j => abs_nonneg _) (by positivity)
      _ = (1 + |c|) * (C * Real.log T * (T / β) ^ 4) * (1 / (m : ℝ) ^ 2) := by
          field_simp

theorem coeff_eq {T : ℝ} {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m) :
    dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      = al (Real.log ((k₁ : ℝ) / k₂)) m
        * (vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * ((k₁ : ℝ) / k₂) / Xtr T)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : Am k₁ k₂ m = (m : ℝ) * ((k₁ : ℝ) / k₂) := by unfold Am; ring
  rw [e1, Real.log_mul hm0.ne' (div_pos hk1 hk2).ne']
  unfold dco al
  ring

namespace PL

theorem rpow_facts {θ T : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hT : 1 ≤ T) {n : ℕ}
    (hdn : 10 ≤ (1 / 2 - θ) * n) :
    1 ≤ ymol θ T ∧ ymol θ T ^ 2 ≤ T ∧ 1 ≤ T ^ (1 / 2 - θ)
      ∧ Xtr T = ymol θ T * (T * T ^ (1 / 2 - θ)) ∧ T ^ 10 ≤ (T ^ (1 / 2 - θ)) ^ n := by
  have hT0 : 0 < T := by linarith
  have hd0 : 0 < 1 / 2 - θ := by linarith
  refine ⟨Real.one_le_rpow hT hθ.le, ?_, Real.one_le_rpow hT hd0.le, ?_, ?_⟩
  · unfold ymol
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    calc T ^ (θ * ((2 : ℕ) : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
      _ = T := Real.rpow_one T
  · have h1 : T ^ (θ + 1 + (1 / 2 - θ)) = T ^ θ * T ^ (1 : ℝ) * T ^ (1 / 2 - θ) := by
      rw [Real.rpow_add hT0, Real.rpow_add hT0]
    rw [Real.rpow_one] at h1
    unfold Xtr ymol
    rw [← mul_assoc, ← h1]
    congr 1
    ring
  · rw [← Real.rpow_natCast (T ^ (1 / 2 - θ)) n, ← Real.rpow_mul hT0.le]
    calc T ^ 10 = T ^ ((10 : ℕ) : ℝ) := (Real.rpow_natCast T 10).symm
      _ ≤ T ^ ((1 / 2 - θ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)

theorem mem_Krange {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) :
    (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ ymol θ T := by
  unfold Krange at hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  refine ⟨by exact_mod_cast h1, ?_⟩
  have h0 : 0 ≤ ymol θ T := by
    by_contra h
    rw [Nat.floor_of_nonpos (not_le.mp h).le] at h2
    omega
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)

theorem beta_facts {y a b : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) (hb : 1 ≤ b) (hby : b ≤ y) :
    0 < a / b ∧ a / b ≤ y ∧ 1 / (a / b) ≤ y := by
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    calc a ≤ y * 1 := by linarith
      _ ≤ y * b := mul_le_mul_of_nonneg_left hb hy0
  · rw [one_div_div, div_le_iff₀ (by linarith)]
    calc b ≤ y * 1 := by linarith
      _ ≤ y * a := mul_le_mul_of_nonneg_left ha hy0

theorem abs_log_beta_le {y β T : ℝ} (hβ0 : 0 < β) (hβy : β ≤ y) (hinv : 1 / β ≤ y)
    (hyT : y ≤ T) : |Real.log β| ≤ T := by
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_self (show (0 : ℝ) ≤ 1 / β by positivity)
    rw [one_div, Real.log_inv] at h1
    rw [one_div] at hinv
    linarith
  · have h1 := Real.log_le_self hβ0.le
    linarith

theorem TD_le {X y T D β μ : ℝ} (hX : X = y * (T * D)) (hy1 : 1 ≤ y) (hTD0 : 0 ≤ T * D)
    (hβ0 : 0 < β) (hinv : 1 / β ≤ y) (hμ : 0 ≤ μ) (hcond : ¬(μ ≤ X ∧ μ * β ≤ X)) :
    T * D ≤ β * μ := by
  have hyβ : 1 ≤ y * β := (div_le_iff₀ hβ0).mp hinv
  rw [not_and_or, not_le, not_le, hX] at hcond
  rcases hcond with h | h
  · have h2 : μ ≤ y * (β * μ) := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ (y * β) * μ := mul_le_mul_of_nonneg_right hyβ hμ
        _ = y * (β * μ) := by ring
    have h3 : y * (T * D) ≤ y * (β * μ) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  · have h2 : 1 * (T * D) ≤ y * (T * D) := mul_le_mul_of_nonneg_right hy1 hTD0
    linarith

theorem tail_term_le {T y D β μ C₁ Lg A S : ℝ} {n : ℕ} (hT : 1 ≤ T) (hy2 : y ^ 2 ≤ T)
    (hD0 : 0 < D) (hDn : T ^ 10 ≤ D ^ n) (hβ0 : 0 < β) (hinv : 1 / β ≤ y) (hμ : 1 ≤ μ)
    (hTD : T * D ≤ β * μ) (hC₁ : 0 ≤ C₁) (hLT : Lg ≤ T)
    (hA : A ≤ 2 * T * μ ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ C₁ * Lg * (T / (β * μ)) ^ (n + 4)) :
    A * S ≤ 2 * C₁ / T ^ 2 * (1 / μ ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hμ0 : 0 < μ := by linarith
  have hx0 : 0 < β * μ := by positivity
  have hr0 : 0 < T / (β * μ) := by positivity
  have hr1 : T / (β * μ) ≤ 1 / D := by
    rw [div_le_div_iff₀ hx0 hD0]
    linarith
  have hrn : (T / (β * μ)) ^ n ≤ 1 / T ^ 10 := by
    calc (T / (β * μ)) ^ n ≤ (1 / D) ^ n := pow_le_pow_left₀ hr0.le hr1 n
      _ = 1 / D ^ n := by rw [one_div_pow]
      _ ≤ 1 / T ^ 10 := one_div_le_one_div_of_le (by positivity) hDn
  have hr2 : T / (β * μ) ≤ T * y / μ := by
    have h1 : T / (β * μ) = T * (1 / β) / μ := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hT0.le) hμ0.le
  have hy4 : y ^ 4 ≤ T ^ 2 := by
    have h0 : 0 ≤ y ^ 2 := by positivity
    calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
      _ ≤ T * T := mul_le_mul hy2 hy2 h0 hT0.le
      _ = T ^ 2 := by ring
  have hr4 : (T / (β * μ)) ^ 4 ≤ T ^ 6 / μ ^ 4 := by
    calc (T / (β * μ)) ^ 4 ≤ (T * y / μ) ^ 4 := pow_le_pow_left₀ hr0.le hr2 4
      _ = T ^ 4 * y ^ 4 / μ ^ 4 := by rw [div_pow, mul_pow]
      _ ≤ T ^ 4 * T ^ 2 / μ ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy4 (by positivity)) (by positivity)
      _ = T ^ 6 / μ ^ 4 := by ring
  have hpn : 0 ≤ (T / (β * μ)) ^ n * (T / (β * μ)) ^ 4 := by positivity
  have hB : S ≤ C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4)) := by
    calc S ≤ C₁ * Lg * (T / (β * μ)) ^ (n + 4) := hS
      _ = C₁ * Lg * ((T / (β * μ)) ^ n * (T / (β * μ)) ^ 4) := by rw [pow_add]
      _ ≤ C₁ * T * ((T / (β * μ)) ^ n * (T / (β * μ)) ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLT hC₁) hpn
      _ ≤ C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrn hr4 (by positivity) (by positivity)) (by positivity)
  calc A * S ≤ 2 * T * μ ^ 2 * (C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4))) :=
        mul_le_mul hA hB hS0 (by positivity)
    _ = 2 * C₁ / T ^ 2 * (1 / μ ^ 2) := by
        field_simp

end PL

theorem PL.tail_V_aux (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      Summable (fun m : ℕ => if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * ((k₁ : ℝ) / k₂) ≤ Xtr T then 0
        else |al (Real.log ((k₁ : ℝ) / k₂)) m|
          * ∑' j : ℤ, |H0 w T (2 * π * ((k₁ : ℝ) / k₂) * m * j)|) ∧
      ∑' m : ℕ, (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * ((k₁ : ℝ) / k₂) ≤ Xtr T then 0
        else |al (Real.log ((k₁ : ℝ) / k₂)) m|
          * ∑' j : ℤ, |H0 w T (2 * π * ((k₁ : ℝ) / k₂) * m * j)|) ≤ C / T ^ 2 := by
  have hd0 : 0 < 1 / 2 - θ := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈10 / (1 / 2 - θ)⌉₊ := ⟨_, rfl⟩
  have hdn : 10 ≤ (1 / 2 - θ) * n := by
    have h1 := Nat.le_ceil (10 / (1 / 2 - θ))
    rw [← hn, div_le_iff₀ hd0] at h1
    linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PL.tsum_H0_aux w (n + 4) (by omega)
  have hS : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ⟨2 * C₁ * ∑' m : ℕ, 1 / (m : ℝ) ^ 2, max T₁ 3, fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTone : 1 ≤ T := by linarith
  have hLT : Real.log T ≤ T := Real.log_le_self hT0.le
  obtain ⟨hy1, hy2, hD1, hX, hDn⟩ := PL.rpow_facts hθ hθ' hTone hdn
  obtain ⟨hk1, hk1y⟩ := PL.mem_Krange hk₁
  obtain ⟨hk2, hk2y⟩ := PL.mem_Krange hk₂
  obtain ⟨hβ0, hβy, hinv⟩ := PL.beta_facts hk1 hk1y hk2 hk2y
  generalize ymol θ T = y at hy1 hy2 hX hβy hinv
  generalize T ^ (1 / 2 - θ) = D at hD1 hX hDn
  generalize (k₁ : ℝ) / k₂ = β at hβ0 hβy hinv ⊢
  have hyT : y ≤ T := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y := mul_le_mul_of_nonneg_left hy1 (by linarith)
      _ = y ^ 2 := by ring
      _ ≤ T := hy2
  have hc : |Real.log β| ≤ T := PL.abs_log_beta_le hβ0 hβy hinv hyT
  generalize Real.log β = c at hc ⊢
  have hD0 : 0 < D := by linarith
  have hTD0 : 0 ≤ T * D := by positivity

  have hterm : ∀ m : ℕ,
      0 ≤ (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|) ∧
      (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|)
        ≤ 2 * C₁ / T ^ 2 * (1 / (m : ℝ) ^ 2) := by
    intro m
    split_ifs with hcond
    · exact ⟨le_rfl, by positivity⟩
    · have hS0 : 0 ≤ ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| :=
        tsum_nonneg fun j => abs_nonneg _
      refine ⟨mul_nonneg (abs_nonneg _) hS0, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [PL.al_zero, abs_zero, zero_mul]
        positivity
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hx0 : 0 < β * m := by positivity
        have hTD : T * D ≤ β * m := PL.TD_le hX hy1 hTD0 hβ0 hinv (by linarith) hcond
        have hSle : ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|
            ≤ C₁ * Real.log T * (T / (β * m)) ^ (n + 4) := by
          have h2 := (h₁ T hT1 (β * m) hx0).2
          refine le_trans (le_of_eq (tsum_congr fun j => ?_)) h2
          rw [show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
        have hA : |al c m| ≤ 2 * T * (m : ℝ) ^ 2 := by
          refine (PL.abs_al_le hm hc).trans ?_
          have h0 : 0 ≤ (m : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) h0
        exact PL.tail_term_le hTone hy2 hD0 hDn hβ0 hinv hm1 hTD hC₁ hLT hA hS0 hSle
  have hsum := Summable.of_nonneg_of_le (fun m => (hterm m).1) (fun m => (hterm m).2)
    (hS.mul_left (2 * C₁ / T ^ 2))
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℕ, (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|)
      ≤ ∑' m : ℕ, 2 * C₁ / T ^ 2 * (1 / (m : ℝ) ^ 2) :=
        Summable.tsum_le_tsum (fun m => (hterm m).2) hsum (hS.mul_left (2 * C₁ / T ^ 2))
    _ = 2 * C₁ * (∑' m : ℕ, 1 / (m : ℝ) ^ 2) / T ^ 2 := by
        rw [tsum_mul_left]
        ring

namespace PL

def Sin (w : Weight) (T β : ℝ) (m : ℕ) : ℂ :=
  ∑' j : ℤ, e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)

def vv (T β : ℝ) (m : ℕ) : ℝ := vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T)

theorem inner_eq (w : Weight) (T β c : ℝ) (m : ℕ) :
    ∑' j : ℤ, (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)
      = (al c m : ℂ) * Sin w T β m := by
  unfold Sin
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

theorem norm_Sin_le (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β → ∀ m : ℕ, 1 ≤ m →
    ‖Sin w T β m‖ ≤ ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| := by
  obtain ⟨C, T₀, _, h⟩ := tsum_H0_aux w 2 le_rfl
  refine ⟨T₀, fun T hT β hβ m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : ∀ j : ℤ, ‖e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)‖
      = |H0 w T (2 * π * β * m * j)| := by
    intro j
    rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hs : Summable (fun j : ℤ => ‖e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)‖) := by
    refine ((h T hT (β * m) (by positivity)).1).congr fun j => ?_
    rw [hn, show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
  unfold Sin
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr hn))

theorem coeff_zero {T : ℝ} (hT : 0 < T) (β c : ℝ) {m : ℕ} (hm : m ∉ Mrange (Xtr T)) :
    al c m * vv T β m = 0 := by
  have h0 := dco_eq_zero_of_notMem (Xtr_pos hT) hm
  unfold dco at h0
  unfold al vv
  calc Real.log (m : ℝ) * (Real.log (m : ℝ) + c)
        * (vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T))
      = (Real.log (m : ℝ) * vcut ((m : ℝ) / Xtr T))
        * ((Real.log (m : ℝ) + c) * vcut ((m : ℝ) * β / Xtr T)) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem Ut_eq_tsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    Ut w T k₁ k₂ = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * ∑' m : ℕ,
      ((al (Real.log ((k₁ : ℝ) / k₂)) m * vv T ((k₁ : ℝ) / k₂) m : ℝ) : ℂ)
        * Sin w T ((k₁ : ℝ) / k₂) m := by
  obtain ⟨T₀, hUt⟩ := Ut_eq w
  refine ⟨max T₀ 1, fun T hT k₁ k₂ hk1 hk2 => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  rw [hUt T ((le_max_left _ _).trans hT) k₁ k₂ hk1 hk2]
  congr 1
  rw [tsum_eq_sum (s := Mrange (Xtr T))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by
      unfold Mrange at hm
      exact (Finset.mem_Icc.mp hm).1
    have hAm : Am k₁ k₂ m = (m : ℝ) * ((k₁ : ℝ) / k₂) := by unfold Am; ring
    rw [coeff_eq hk1 hk2 hm1]
    congr 1
    unfold Sin
    refine tsum_congr fun j => ?_
    rw [hAm, show (j : ℝ) * ((m : ℝ) * ((k₁ : ℝ) / k₂)) = (j : ℝ) * m * ((k₁ : ℝ) / k₂) by ring,
      show 2 * π * ((m : ℝ) * ((k₁ : ℝ) / k₂)) * (j : ℝ)
        = 2 * π * ((k₁ : ℝ) / k₂) * m * j by ring]
  · intro m hm
    rw [coeff_zero hT0 _ _ hm, Complex.ofReal_zero, zero_mul]

theorem term_le {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (c : ℝ) {m : ℕ} {S : ℂ} {B : ℝ}
    (hS : 1 ≤ m → ‖S‖ ≤ B) :
    ‖((al c m * vv T β m : ℝ) : ℂ) * S - (al c m : ℂ) * S‖
      ≤ if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0 else |al c m| * B := by
  have hX0 : 0 < Xtr T := Xtr_pos hT
  have hfac : ((al c m * vv T β m : ℝ) : ℂ) * S - (al c m : ℂ) * S
      = ((al c m * (vv T β m - 1) : ℝ) : ℂ) * S := by
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  split_ifs with hcond
  · have h1 : vcut ((m : ℝ) / Xtr T) = 1 :=
      vcut_of_abs_le_one (by
        rw [abs_of_nonneg (by positivity), div_le_one hX0]
        exact hcond.1)
    have h2 : vcut ((m : ℝ) * β / Xtr T) = 1 :=
      vcut_of_abs_le_one (by
        rw [abs_of_nonneg (by positivity), div_le_one hX0]
        exact hcond.2)
    unfold vv
    rw [h1, h2]
    simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [al_zero, abs_zero, zero_mul, zero_mul, zero_mul]
    · have h1 := vcut_nonneg ((m : ℝ) / Xtr T)
      have h1' := vcut_le_one ((m : ℝ) / Xtr T)
      have h2 := vcut_nonneg ((m : ℝ) * β / Xtr T)
      have h2' := vcut_le_one ((m : ℝ) * β / Xtr T)
      have hv01 : |vv T β m - 1| ≤ 1 := by
        unfold vv
        have h3 : 0 ≤ vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T) := mul_nonneg h1 h2
        have h4 : vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T) ≤ 1 * 1 :=
          mul_le_mul h1' h2' h2 zero_le_one
        rw [abs_le]
        constructor <;> linarith
      have hB := hS hm
      calc |al c m| * |vv T β m - 1| * ‖S‖ ≤ |al c m| * 1 * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv01 (abs_nonneg _)) hB (norm_nonneg _)
              (by positivity)
        _ = |al c m| * B := by ring

end PL

theorem Ut_sub_V_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖Ut w T k₁ k₂ - ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)‖ ≤ C / T ^ 2 := by
  obtain ⟨T₁, hUt⟩ := PL.Ut_eq_tsum w
  obtain ⟨T₂, hV⟩ := summable_Vsum w
  obtain ⟨C₃, T₃, htail⟩ := PL.tail_V_aux w hθ hθ'
  obtain ⟨T₄, hSin⟩ := PL.norm_Sin_le w
  refine ⟨2 * π * C₃, max (max T₁ T₂) (max (max T₃ T₄) 3), fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : T₃ ≤ T :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hT4 : T₄ ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hT5 : (3 : ℝ) ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hT0 : 0 < T := by linarith
  have hk1 : 1 ≤ k₁ := by
    unfold Krange at hk₁
    exact (Finset.mem_Icc.mp hk₁).1
  have hk2 : 1 ≤ k₂ := by
    unfold Krange at hk₂
    exact (Finset.mem_Icc.mp hk₂).1
  have hk1r : (0 : ℝ) < k₁ := by exact_mod_cast hk1
  have hk2r : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2
  have hβ0 : 0 < (k₁ : ℝ) / k₂ := by positivity
  obtain ⟨htS, htB⟩ := htail T hT3 k₁ hk₁ k₂ hk₂
  obtain ⟨-, hVout⟩ := hV T hT2 ((k₁ : ℝ) / k₂) hβ0
  have hUteq := hUt T hT1 k₁ k₂ hk1 hk2
  have hSle := hSin T hT4 ((k₁ : ℝ) / k₂) hβ0
  have hVeq : Vsum w T ((k₁ : ℝ) / k₂) = ∑' m : ℕ, (al (Real.log ((k₁ : ℝ) / k₂)) m : ℂ)
      * PL.Sin w T ((k₁ : ℝ) / k₂) m := by
    unfold Vsum
    exact tsum_congr fun m => PL.inner_eq w T _ _ m
  generalize (k₁ : ℝ) / k₂ = β at hβ0 htS htB hVout hUteq hSle hVeq ⊢
  generalize Real.log β = c at htS htB hVout hUteq hVeq ⊢
  have hVs : Summable (fun m : ℕ => (al c m : ℂ) * PL.Sin w T β m) :=
    hVout.congr fun m => PL.inner_eq w T β c m
  have hfs : Summable (fun m : ℕ => ((al c m * PL.vv T β m : ℝ) : ℂ) * PL.Sin w T β m) :=
    summable_of_ne_finset_zero (s := Mrange (Xtr T)) fun m hm => by
      rw [PL.coeff_zero hT0 _ _ hm, Complex.ofReal_zero, zero_mul]
  have hbound : ∀ m : ℕ, ‖((al c m * PL.vv T β m : ℝ) : ℂ) * PL.Sin w T β m
      - (al c m : ℂ) * PL.Sin w T β m‖
      ≤ if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| :=
    fun m => PL.term_le hT0 hβ0 c (hSle m)
  have h5 := tsum_of_norm_bounded htS.hasSum hbound
  have h6 : ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ)‖ ≤ 2 * π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_iff₀ (by linarith)]
    have : 0 < 2 * π := by positivity
    nlinarith
  rw [hUteq, hVeq, ← mul_sub, ← Summable.tsum_sub hfs hVs, norm_mul]
  calc ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ)‖ * ‖∑' m : ℕ, (((al c m * PL.vv T β m : ℝ) : ℂ)
          * PL.Sin w T β m - (al c m : ℂ) * PL.Sin w T β m)‖
      ≤ 2 * π * (C₃ / T ^ 2) :=
        mul_le_mul h6 (h5.trans htB) (norm_nonneg _) (by positivity)
    _ = 2 * π * C₃ / T ^ 2 := by ring

end BHB.M2
end
end Src_BHB_MainT2_PoissonLin

section Src_BHB_MainT2_Elem

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

namespace EL

theorem inj_upper : Function.Injective (fun p : ℕ × ℕ => (p.1, p.1 + 1 + p.2)) := by
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  have : i = i' := by omega
  rw [this]

theorem inj_lower : Function.Injective (fun p : ℕ × ℕ => (p.1 + 1 + p.2, p.1)) := by
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  have : i = i' := by omega
  rw [this]

theorem inj_diag : Function.Injective (fun m : ℕ => (m, m)) := fun a b h => by
  simpa using congrArg Prod.fst h

end EL

theorem summable_hyperbola_pieces {f : ℕ → ℕ → ℂ} (hf : Summable (Function.uncurry f)) :
    Summable (fun m : ℕ => ∑' i : ℕ, f m (m + 1 + i)) ∧
    Summable (fun j : ℕ => ∑' i : ℕ, f (j + 1 + i) j) ∧
    Summable (fun m : ℕ => f m m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hf.comp_injective EL.inj_upper).prod
  · exact (hf.comp_injective EL.inj_lower).prod
  · exact hf.comp_injective EL.inj_diag

theorem tsum_hyperbola_split {f : ℕ → ℕ → ℂ} (hf : Summable (Function.uncurry f)) :
    ∑' m : ℕ, ∑' j : ℕ, f m j
      = ∑' m : ℕ, ∑' i : ℕ, f m (m + 1 + i) + ∑' j : ℕ, ∑' i : ℕ, f (j + 1 + i) j
        + ∑' m : ℕ, f m m := by
  set F : ℕ × ℕ → ℂ := Function.uncurry f with hF
  set A : Set (ℕ × ℕ) := {p | p.1 < p.2} with hA
  set B : Set (ℕ × ℕ) := {p | p.2 < p.1} with hB
  set D : Set (ℕ × ℕ) := {p | p.1 = p.2} with hD
  have hsplit : ∀ p, F p = A.indicator F p + B.indicator F p + D.indicator F p := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have ha : p ∈ A := h
      have hb : p ∉ B := by simp only [hB, Set.mem_ofPred_eq]; omega
      have hd : p ∉ D := by simp only [hD, Set.mem_ofPred_eq]; omega
      rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, Set.indicator_of_notMem hd]
      simp
    · have ha : p ∉ A := by simp only [hA, Set.mem_ofPred_eq]; omega
      have hb : p ∉ B := by simp only [hB, Set.mem_ofPred_eq]; omega
      have hd : p ∈ D := h
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb, Set.indicator_of_mem hd]
      simp
    · have ha : p ∉ A := by simp only [hA, Set.mem_ofPred_eq]; omega
      have hb : p ∈ B := h
      have hd : p ∉ D := by simp only [hD, Set.mem_ofPred_eq]; omega
      rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, Set.indicator_of_notMem hd]
      simp
  have h1 : ∑' p, A.indicator F p = ∑' m : ℕ, ∑' i : ℕ, f m (m + 1 + i) := by
    rw [← EL.inj_upper.tsum_eq (f := A.indicator F)]
    · have : (fun c : ℕ × ℕ => A.indicator F (c.1, c.1 + 1 + c.2))
          = fun c : ℕ × ℕ => F (c.1, c.1 + 1 + c.2) := by
        funext c
        exact Set.indicator_of_mem (show (c.1, c.1 + 1 + c.2) ∈ A by
          simp only [hA, Set.mem_ofPred_eq]; omega) _
      rw [this]
      exact (hf.comp_injective EL.inj_upper).tsum_prod
    · intro p hp
      have hpA : p ∈ A := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      have hlt : p.1 < p.2 := hpA
      refine ⟨(p.1, p.2 - p.1 - 1), ?_⟩
      ext
      · rfl
      · simp only; omega
  have h2 : ∑' p, B.indicator F p = ∑' j : ℕ, ∑' i : ℕ, f (j + 1 + i) j := by
    rw [← EL.inj_lower.tsum_eq (f := B.indicator F)]
    · have : (fun c : ℕ × ℕ => B.indicator F (c.1 + 1 + c.2, c.1))
          = fun c : ℕ × ℕ => F (c.1 + 1 + c.2, c.1) := by
        funext c
        exact Set.indicator_of_mem (show (c.1 + 1 + c.2, c.1) ∈ B by
          simp only [hB, Set.mem_ofPred_eq]; omega) _
      rw [this]
      exact (hf.comp_injective EL.inj_lower).tsum_prod
    · intro p hp
      have hpB : p ∈ B := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      have hlt : p.2 < p.1 := hpB
      refine ⟨(p.2, p.1 - p.2 - 1), ?_⟩
      ext
      · simp only; omega
      · rfl
  have h3 : ∑' p, D.indicator F p = ∑' m : ℕ, f m m := by
    rw [← EL.inj_diag.tsum_eq (f := D.indicator F)]
    · refine tsum_congr fun m => ?_
      exact Set.indicator_of_mem (show (m, m) ∈ D from rfl) _
    · intro p hp
      have hpD : p ∈ D := by
        by_contra h
        exact hp (Set.indicator_of_notMem h _)
      have heq : p.1 = p.2 := hpD
      exact ⟨p.1, Prod.ext rfl heq⟩
  calc ∑' m : ℕ, ∑' j : ℕ, f m j = ∑' p, F p := (hf.tsum_prod).symm
    _ = ∑' p, (A.indicator F p + B.indicator F p + D.indicator F p) := tsum_congr hsplit
    _ = _ := by
        rw [Summable.tsum_add ((hf.indicator A).add (hf.indicator B)) (hf.indicator D),
          Summable.tsum_add (hf.indicator A) (hf.indicator B), h1, h2, h3]

theorem norm_one_sub_e (α : ℝ) : ‖1 - e α‖ = 2 * |Real.sin (π * α)| := by
  have h1 : (1 : ℂ) - e α
      = cexp (((π * α : ℝ) : ℂ) * I) * (-2 * I * ((Real.sin (π * α) : ℝ) : ℂ)) := by
    unfold BHB.e
    rw [Complex.ofReal_sin, Complex.sin]
    have h2 : cexp (2 * π * I * α)
        = cexp (((π * α : ℝ) : ℂ) * I) * cexp (((π * α : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : cexp (((π * α : ℝ) : ℂ) * I) * cexp (-((π * α : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [h2]
    linear_combination (-1 : ℂ) * h3
      + (cexp (((π * α : ℝ) : ℂ) * I) * cexp (-((π * α : ℝ) : ℂ) * I)
          - cexp (((π * α : ℝ) : ℂ) * I) * cexp (((π * α : ℝ) : ℂ) * I)) * Complex.I_mul_I
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs]
  norm_num

theorem norm_sum_e_le {α : ℝ} (hα : Real.sin (π * α) ≠ 0) (a : ℝ) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, e ((a + i) * α)‖ ≤ 1 / |Real.sin (π * α)| := by
  have hpos : 0 < |Real.sin (π * α)| := abs_pos.mpr hα
  have hne : e α ≠ 1 := by
    intro h
    have := norm_one_sub_e α
    rw [h, sub_self, norm_zero] at this
    linarith
  have hpow : ∀ i : ℕ, e ((a + i) * α) = e (a * α) * e α ^ i := by
    intro i
    rw [add_mul, BHB.e_add]
    congr 1
    unfold BHB.e
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  rw [← Finset.mul_sum, geom_sum_eq hne, norm_mul, BHB.norm_e, one_mul, norm_div]
  have h1 : ‖e α ^ N - 1‖ ≤ 2 := by
    calc ‖e α ^ N - 1‖ ≤ ‖e α ^ N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, BHB.norm_e]; norm_num
  have h2 : ‖e α - 1‖ = 2 * |Real.sin (π * α)| := by rw [← norm_neg, neg_sub, norm_one_sub_e]
  rw [h2, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

namespace EL

theorem intervalIntegrable_of_Ioi {g : ℝ → ℝ} {a x y : ℝ} (hg : IntegrableOn g (Set.Ioi a))
    (hax : a ≤ x) (hxy : x ≤ y) : IntervalIntegrable g volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  exact hg.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hax))

theorem integral_le_Ioi {g : ℝ → ℝ} {a x y : ℝ} (hg : IntegrableOn g (Set.Ioi a))
    (hg0 : ∀ t, a < t → 0 ≤ g t) (hax : a ≤ x) (hxy : x ≤ y) :
    ∫ t in x..y, g t ≤ ∫ t in Set.Ioi a, g t := by
  rw [intervalIntegral.integral_of_le hxy]
  refine setIntegral_mono_set hg ?_ ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => hg0 t ht)
  · exact LE.le.eventuallyLE (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hax))

theorem abs_sub_le_integral {f f' : ℝ → ℝ} {a x y : ℝ}
    (hf : ∀ t : ℝ, a ≤ t → HasDerivAt f (f' t) t) (hf' : IntegrableOn f' (Set.Ioi a))
    (hax : a ≤ x) (hxy : x ≤ y) : |f y - f x| ≤ ∫ t in x..y, |f' t| := by
  have hii : IntervalIntegrable f' volume x y := intervalIntegrable_of_Ioi hf' hax hxy
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f') (a := x) (b := y)
    (fun t ht => hf t (by rw [Set.uIcc_of_le hxy] at ht; linarith [ht.1])) hii
  rw [← h]
  have h2 := intervalIntegral.norm_integral_le_integral_norm (f := f') (μ := volume) hxy
  simpa only [Real.norm_eq_abs] using h2

end EL

theorem abel_tsum_le {f f' : ℝ → ℝ} {J : ℕ} {α : ℝ} (hα : Real.sin (π * α) ≠ 0)
    (hf : ∀ x : ℝ, (J : ℝ) + 1 ≤ x → HasDerivAt f (f' x) x)
    (hf' : IntegrableOn f' (Set.Ioi ((J : ℝ) + 1)))
    (hs : Summable (fun i : ℕ => f ((J : ℝ) + 1 + i))) :
    ‖∑' i : ℕ, (f ((J : ℝ) + 1 + i) : ℂ) * e (((J : ℝ) + 1 + i) * α)‖
      ≤ 1 / |Real.sin (π * α)| * ∫ x in Set.Ioi ((J : ℝ) + 1), |f' x| := by
  set S : ℝ := 1 / |Real.sin (π * α)| with hS
  have hSpos : 0 ≤ S := by positivity
  set g : ℕ → ℝ := fun i => f ((J : ℝ) + 1 + i) with hg
  set c : ℕ → ℂ := fun i => e (((J : ℝ) + 1 + i) * α) with hc
  set I0 : ℝ := ∫ x in Set.Ioi ((J : ℝ) + 1), |f' x| with hI0
  set a : ℕ → ℝ := fun i => (J : ℝ) + 1 + i with ha
  have ha_mono : ∀ i : ℕ, a i ≤ a (i + 1) := by intro i; simp only [ha]; push_cast; linarith
  have ha_ge : ∀ i : ℕ, (J : ℝ) + 1 ≤ a i := by
    intro i; simp only [ha]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hE : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, c i‖ ≤ S := fun n => norm_sum_e_le hα ((J:ℝ)+1) n
  have hsum : Summable (fun i : ℕ => (g i : ℂ) * c i) := by
    refine Summable.of_norm_bounded hs.abs (fun i => ?_)
    rw [norm_mul, BHB.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hV : ∀ i : ℕ, |g (i + 1) - g i| ≤ ∫ t in (a i)..(a (i + 1)), |f' t| := fun i =>
    EL.abs_sub_le_integral hf hf' (ha_ge i) (ha_mono i)
  have hpart : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, (g i : ℂ) * c i‖ ≤ S * (|g (n - 1)| + I0) := by
    intro n
    have h1 : ∑ i ∈ Finset.range n, (g i : ℂ) * c i = ∑ i ∈ Finset.range n, g i • c i :=
      Finset.sum_congr rfl fun i _ => (Complex.real_smul).symm
    rw [h1, Finset.sum_range_by_parts]
    have hint : ∑ i ∈ Finset.range (n - 1), |g (i + 1) - g i| ≤ I0 := by
      calc ∑ i ∈ Finset.range (n - 1), |g (i + 1) - g i|
          ≤ ∑ i ∈ Finset.range (n - 1), ∫ t in (a i)..(a (i + 1)), |f' t| :=
            Finset.sum_le_sum fun i _ => hV i
        _ = ∫ t in (a 0)..(a (n - 1)), |f' t| :=
            intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
              EL.intervalIntegrable_of_Ioi hf'.abs (ha_ge k) (ha_mono k)
        _ ≤ I0 := EL.integral_le_Ioi hf'.abs (fun t _ => abs_nonneg _) (ha_ge 0)
            (by simp only [ha]; push_cast; have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    calc ‖g (n - 1) • ∑ i ∈ Finset.range n, c i
          - ∑ i ∈ Finset.range (n - 1), (g (i + 1) - g i) • ∑ j ∈ Finset.range (i + 1), c j‖
        ≤ ‖g (n - 1) • ∑ i ∈ Finset.range n, c i‖
          + ‖∑ i ∈ Finset.range (n - 1), (g (i + 1) - g i) • ∑ j ∈ Finset.range (i + 1), c j‖ :=
          norm_sub_le _ _
      _ ≤ |g (n - 1)| * S + ∑ i ∈ Finset.range (n - 1), |g (i + 1) - g i| * S := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hE n) (abs_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hE _) (abs_nonneg _)
      _ ≤ |g (n - 1)| * S + I0 * S := by
          rw [← Finset.sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hint hSpos)
      _ = S * (|g (n - 1)| + I0) := by ring
  have hlim1 := (hsum.hasSum.tendsto_sum_nat).norm
  have hlim2 : Tendsto (fun n : ℕ => S * (|g (n - 1)| + I0)) atTop (nhds (S * (|(0:ℝ)| + I0))) := by
    have h0 : Tendsto (fun n : ℕ => g (n - 1)) atTop (nhds 0) :=
      hs.tendsto_atTop_zero.comp (tendsto_sub_atTop_nat 1)
    exact ((h0.abs).add_const I0).const_mul S
  have hfin := le_of_tendsto_of_tendsto' hlim1 hlim2 hpart
  rw [abs_zero, zero_add] at hfin
  exact hfin

namespace EL

theorem step_sub_integral_le {f f' : ℝ → ℝ} {a₀ a b : ℝ}
    (hf : ∀ t : ℝ, a₀ ≤ t → HasDerivAt f (f' t) t)
    (hfi : IntegrableOn f (Set.Ioi a₀)) (hf' : IntegrableOn f' (Set.Ioi a₀))
    (ha : a₀ ≤ a) (hb : b = a + 1) :
    |f b - ∫ x in a..b, f x| ≤ ∫ t in a..b, |f' t| := by
  have hab : a ≤ b := by linarith
  have hfii : IntervalIntegrable f volume a b := intervalIntegrable_of_Ioi hfi ha hab
  have hf'ii : IntervalIntegrable (fun t => |f' t|) volume a b :=
    intervalIntegrable_of_Ioi hf'.abs ha hab
  have h1 : f b - ∫ x in a..b, f x = ∫ x in a..b, (f b - f x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfii,
      intervalIntegral.integral_const, hb]
    simp
  rw [h1]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ∫ t in a..b, |f' t|) (f := fun x => f b - f x) (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs]
      refine (abs_sub_le_integral hf hf' (ha.trans hx.1.le) hx.2).trans ?_
      refine intervalIntegral.integral_mono_interval hx.1.le hx.2 le_rfl ?_ hf'ii
      exact Filter.Eventually.of_forall fun t => abs_nonneg _)
  rw [Real.norm_eq_abs] at h2
  refine h2.trans (le_of_eq ?_)
  rw [hb]; simp

end EL

theorem sum_sub_integral_le {f f' : ℝ → ℝ} {J : ℕ}
    (hf : ∀ x : ℝ, (J : ℝ) ≤ x → HasDerivAt f (f' x) x)
    (hfi : IntegrableOn f (Set.Ioi (J : ℝ))) (hf' : IntegrableOn f' (Set.Ioi (J : ℝ))) :
    Summable (fun i : ℕ => f ((J : ℝ) + 1 + i)) ∧
    |∑' i : ℕ, f ((J : ℝ) + 1 + i) - ∫ x in Set.Ioi (J : ℝ), f x|
      ≤ ∫ x in Set.Ioi (J : ℝ), |f' x| := by
  set a : ℕ → ℝ := fun i => (J : ℝ) + i with ha
  have ha0 : a 0 = (J : ℝ) := by simp [ha]
  have ha_succ : ∀ i : ℕ, a (i + 1) = a i + 1 := by intro i; simp only [ha]; push_cast; ring
  have ha_mono : ∀ i : ℕ, a i ≤ a (i + 1) := by intro i; rw [ha_succ]; linarith
  have ha_ge : ∀ i : ℕ, (J : ℝ) ≤ a i := by
    intro i; simp only [ha]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hga : ∀ i : ℕ, f ((J : ℝ) + 1 + i) = f (a (i + 1)) := by
    intro i; simp only [ha]; congr 1; push_cast; ring
  set I0 : ℝ := ∫ x in Set.Ioi (J : ℝ), |f' x| with hI0
  have hd : ∀ i : ℕ, |f (a (i + 1)) - ∫ x in (a i)..(a (i + 1)), f x|
      ≤ ∫ t in (a i)..(a (i + 1)), |f' t| := fun i =>
    EL.step_sub_integral_le hf hfi hf' (ha_ge i) (ha_succ i)
  have hsumV : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∫ t in (a i)..(a (i + 1)), |f' t| ≤ I0 := by
    intro n
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      EL.intervalIntegrable_of_Ioi hf'.abs (ha_ge k) (ha_mono k)]
    exact EL.integral_le_Ioi hf'.abs (fun t _ => abs_nonneg _) (ha_ge 0)
      (by rw [ha0]; exact ha_ge n)
  have hsumU : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∫ t in (a i)..(a (i + 1)), |f t|
      ≤ ∫ x in Set.Ioi (J : ℝ), |f x| := by
    intro n
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      EL.intervalIntegrable_of_Ioi hfi.abs (ha_ge k) (ha_mono k)]
    exact EL.integral_le_Ioi hfi.abs (fun t _ => abs_nonneg _) (ha_ge 0)
      (by rw [ha0]; exact ha_ge n)
  have hsummable : Summable (fun i : ℕ => f ((J : ℝ) + 1 + i)) := by
    refine Summable.of_abs ?_
    refine summable_of_sum_range_le (c := (∫ x in Set.Ioi (J : ℝ), |f x|) + I0)
      (fun i => abs_nonneg _) (fun n => ?_)
    calc ∑ i ∈ Finset.range n, |f ((J : ℝ) + 1 + i)|
        ≤ ∑ i ∈ Finset.range n, ((∫ t in (a i)..(a (i + 1)), |f t|)
            + ∫ t in (a i)..(a (i + 1)), |f' t|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hga i]
          have h1 := hd i
          have h2 : |∫ x in (a i)..(a (i + 1)), f x| ≤ ∫ t in (a i)..(a (i + 1)), |f t| := by
            have := intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume)
              (ha_mono i)
            simpa only [Real.norm_eq_abs] using this
          have h3 : |f (a (i + 1))| ≤ |f (a (i + 1)) - ∫ x in (a i)..(a (i + 1)), f x|
              + |∫ x in (a i)..(a (i + 1)), f x| := by
            have := abs_add_le (f (a (i + 1)) - ∫ x in (a i)..(a (i + 1)), f x)
              (∫ x in (a i)..(a (i + 1)), f x)
            simpa using this
          linarith
      _ ≤ (∫ x in Set.Ioi (J : ℝ), |f x|) + I0 := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hsumU n) (hsumV n)
  refine ⟨hsummable, ?_⟩
  have hpart : ∀ n : ℕ, |∑ i ∈ Finset.range n, f ((J : ℝ) + 1 + i) - ∫ x in (a 0)..(a n), f x|
      ≤ I0 := by
    intro n
    rw [← intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := a) fun k _ =>
      EL.intervalIntegrable_of_Ioi hfi (ha_ge k) (ha_mono k), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsumV n)
    rw [hga i]
    exact hd i
  have hlim1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f ((J : ℝ) + 1 + i)) atTop
      (nhds (∑' i : ℕ, f ((J : ℝ) + 1 + i))) := hsummable.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (a 0)..(a n), f x) atTop
      (nhds (∫ x in Set.Ioi (J : ℝ), f x)) := by
    rw [ha0]
    refine intervalIntegral_tendsto_integral_Ioi (J : ℝ) hfi ?_
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact le_of_tendsto' ((hlim1.sub hlim2).abs) hpart

theorem sin_ne_zero_of_not_dvd {a₁ q m : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime a₁ q) (hm : ¬ q ∣ m) :
    Real.sin (π * ((m : ℝ) * a₁ / q)) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) * q = (m : ℝ) * a₁ := by
    have hpi := Real.pi_ne_zero
    have h2 : π * ((n : ℝ) * q) = π * ((m : ℝ) * a₁) := by
      have : π * ((m : ℝ) * a₁) = π * ((m : ℝ) * a₁ / q) * q := by field_simp
      rw [this, ← hn]; ring
    exact mul_left_cancel₀ hpi h2
  have h2 : (n * q : ℤ) = ((m * a₁ : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : (q : ℤ) ∣ ((m * a₁ : ℕ) : ℤ) := ⟨n, by rw [← h2]; ring⟩
  have h4 : q ∣ m * a₁ := Int.natCast_dvd_natCast.mp h3
  exact hm (hc.symm.dvd_of_dvd_mul_right h4)

namespace EL

theorem inv_sin_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / |Real.sin (π * x)| ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
  have hpi := Real.pi_pos
  rcases le_total x (1 / 2) with h | h
  · have h1 : 2 * x ≤ Real.sin (π * x) := by
      have := Real.mul_le_sin (x := π * x) (by positivity) (by nlinarith)
      have h2 : 2 / π * (π * x) = 2 * x := by field_simp
      linarith
    have hpos : 0 < Real.sin (π * x) := by linarith
    rw [abs_of_pos hpos]
    have h3 : 1 / Real.sin (π * x) ≤ 1 / (2 * x) :=
      one_div_le_one_div_of_le (by linarith) h1
    have h4 : 0 ≤ 1 / (2 * (1 - x)) := by
      have : 0 < 2 * (1 - x) := by linarith
      positivity
    linarith
  · have h1 : 2 * (1 - x) ≤ Real.sin (π * x) := by
      have := Real.mul_le_sin (x := π * (1 - x)) (by nlinarith) (by nlinarith)
      have h2 : 2 / π * (π * (1 - x)) = 2 * (1 - x) := by field_simp
      have h3 : Real.sin (π * (1 - x)) = Real.sin (π * x) := by
        rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
      linarith
    have hpos : 0 < Real.sin (π * x) := by linarith
    rw [abs_of_pos hpos]
    have h3 : 1 / Real.sin (π * x) ≤ 1 / (2 * (1 - x)) :=
      one_div_le_one_div_of_le (by linarith) h1
    have h4 : 0 ≤ 1 / (2 * x) := by positivity
    linarith

theorem abs_sin_mod (n q : ℕ) (hq : 1 ≤ q) :
    |Real.sin (π * ((n : ℝ) / q))| = |Real.sin (π * (((n % q : ℕ) : ℝ) / q))| := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have h2 : π * ((n : ℝ) / q) = π * (((n % q : ℕ) : ℝ) / q) + ((n / q : ℕ) : ℝ) * π := by
    rw [h1]
    field_simp
  rw [h2, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end EL

theorem sum_inv_sin_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))| ≤ q * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hterm : ∀ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))|
      ≤ (q : ℝ) / 2 * (1 / (r : ℝ)) + (q : ℝ) / 2 * (1 / ((q : ℝ) - r)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
    have hrq : (r : ℝ) < q := by exact_mod_cast (by omega : r < q)
    have h := EL.inv_sin_le (x := (r : ℝ) / q) (by positivity) (by rw [div_lt_one hq0]; exact hrq)
    refine h.trans (le_of_eq ?_)
    have h1 : (q : ℝ) - r ≠ 0 := by linarith
    field_simp
  have hrefl : ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / ((q : ℝ) - r)
      = ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / r := by
    refine Finset.sum_nbij' (fun r => q - r) (fun r => q - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; rw [Nat.cast_sub (by omega)]
  have hharm : ∑ r ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / r = ((harmonic (q - 1) : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_congr rfl fun r _ => one_div _
  have hH : ((harmonic (q - 1) : ℚ) : ℝ) ≤ 1 + Real.log q := by
    refine (harmonic_le_one_add_log (q - 1)).trans ?_
    rcases Nat.eq_or_lt_of_le hq with h | h
    · subst h; simp
    · have h1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have h2 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      have := Real.log_le_log h1 h2
      linarith
  calc ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))|
      ≤ ∑ r ∈ Finset.Icc 1 (q - 1),
          ((q : ℝ) / 2 * (1 / (r : ℝ)) + (q : ℝ) / 2 * (1 / ((q : ℝ) - r))) :=
        Finset.sum_le_sum hterm
    _ = (q : ℝ) * ((harmonic (q - 1) : ℚ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrefl, hharm]; ring
    _ ≤ q * (1 + Real.log q) := mul_le_mul_of_nonneg_left hH hq0.le

theorem sum_block_inv_sin {a₁ q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime a₁ q) (i : ℕ) :
    ∑ m ∈ Finset.Ioo (i * q) ((i + 1) * q), 1 / |Real.sin (π * ((m : ℝ) * a₁ / q))|
      = ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))| := by
  have hmaps : ∀ m ∈ Finset.Ioo (i * q) ((i + 1) * q), (m * a₁) % q ∈ Finset.Icc 1 (q - 1) := by
    intro m hm
    rw [Finset.mem_Ioo] at hm
    rw [Finset.mem_Icc]
    have hlt : (m * a₁) % q < q := Nat.mod_lt _ (by omega)
    have hne : (m * a₁) % q ≠ 0 := by
      intro h0
      have hdvd : q ∣ m * a₁ := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨t, ht⟩ := hc.symm.dvd_of_dvd_mul_right hdvd
      rw [ht, mul_comm q t] at hm
      have h1 : i < t := lt_of_mul_lt_mul_right hm.1 (Nat.zero_le _)
      have h2 : t < i + 1 := lt_of_mul_lt_mul_right hm.2 (Nat.zero_le _)
      omega
    omega
  have hinj : Set.InjOn (fun m => (m * a₁) % q) (Finset.Ioo (i * q) ((i + 1) * q) : Set ℕ) := by
    intro m hm m' hm' h
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hm hm'
    simp only at h
    have hmod : m ≡ m' [MOD q] :=
      Nat.ModEq.cancel_right_of_coprime (c := a₁) (Nat.coprime_comm.mp hc) h
    have hd : m / q = i := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hd' : m' / q = i := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e1 := Nat.mod_add_div m q
    have e2 := Nat.mod_add_div m' q
    rw [hd] at e1
    rw [hd'] at e2
    have hmm : m % q = m' % q := hmod
    omega
  have hsurj : Set.SurjOn (fun m => (m * a₁) % q) (Finset.Ioo (i * q) ((i + 1) * q) : Set ℕ)
      (Finset.Icc 1 (q - 1) : Set ℕ) := by
    refine Finset.surjOn_of_injOn_of_card_le _ hmaps hinj ?_
    rw [Nat.card_Icc, Nat.card_Ioo, add_mul]
    omega
  refine Finset.sum_nbij (fun m => (m * a₁) % q) hmaps hinj hsurj ?_
  intro m _
  have := EL.abs_sin_mod (m * a₁) q hq
  push_cast at this
  rw [this]

namespace EL

theorem sum_step_le {w : ℝ → ℝ} (hw : AntitoneOn w (Set.Ici 1)) (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x)
    (hwi : IntegrableOn w (Set.Ioi 1)) {a d : ℝ} (ha : 1 ≤ a) (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ Finset.range N, d * w (a + ((i : ℝ) + 1) * d) ≤ ∫ x in Set.Ioi (1 : ℝ), w x := by
  set p : ℕ → ℝ := fun k => a + (k : ℝ) * d with hp
  have hp_succ : ∀ k : ℕ, p (k + 1) = p k + d := by intro k; simp only [hp]; push_cast; ring
  have hp_mono : ∀ k : ℕ, p k ≤ p (k + 1) := by intro k; rw [hp_succ]; linarith
  have hp_ge : ∀ k : ℕ, 1 ≤ p k := by
    intro k
    simp only [hp]
    have : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
    linarith
  have hii : ∀ k : ℕ, IntervalIntegrable w volume (p k) (p (k + 1)) := fun k =>
    intervalIntegrable_of_Ioi hwi (hp_ge k) (hp_mono k)
  have hterm : ∀ i : ℕ, d * w (a + ((i : ℝ) + 1) * d) ≤ ∫ x in (p i)..(p (i + 1)), w x := by
    intro i
    have h1 : a + ((i : ℝ) + 1) * d = p (i + 1) := by simp only [hp]; push_cast; ring
    rw [h1]
    have h2 : d * w (p (i + 1)) = ∫ _x in (p i)..(p (i + 1)), w (p (i + 1)) := by
      rw [intervalIntegral.integral_const, hp_succ]; simp
    rw [h2]
    refine intervalIntegral.integral_mono_on (hp_mono i) intervalIntegrable_const (hii i) ?_
    intro x hx
    exact hw (Set.mem_Ici.mpr ((hp_ge i).trans hx.1)) (Set.mem_Ici.mpr (hp_ge (i + 1))) hx.2
  have hp0N : p 0 ≤ p N := by
    simp only [hp]
    have : (0 : ℝ) ≤ (N : ℝ) * d := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  calc ∑ i ∈ Finset.range N, d * w (a + ((i : ℝ) + 1) * d)
      ≤ ∑ i ∈ Finset.range N, ∫ x in (p i)..(p (i + 1)), w x :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∫ x in (p 0)..(p N), w x :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ => hii k
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), w x :=
        integral_le_Ioi hwi (fun t ht => hw0 t ht.le) (hp_ge 0) hp0N

theorem sum_progression_le {w : ℝ → ℝ} (hw : AntitoneOn w (Set.Ici 1))
    (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x) (hwi : IntegrableOn w (Set.Ioi 1)) {a d : ℝ} (ha : 1 ≤ a)
    (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ Finset.range N, w (a + (i : ℝ) * d) ≤ w 1 + 1 / d * ∫ x in Set.Ioi (1 : ℝ), w x := by
  have hI0nn : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), w x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => hw0 x (le_of_lt hx)
  have hw1 : 0 ≤ w 1 := hw0 1 le_rfl
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h0 : w a ≤ w 1 := hw (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
    have h1 := sum_step_le hw hw0 hwi ha hd M
    have h2 : ∑ n ∈ Finset.range M, w (a + ((n + 1 : ℕ) : ℝ) * d)
        = 1 / d * ∑ i ∈ Finset.range M, d * w (a + ((i : ℝ) + 1) * d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      field_simp
    rw [h2]
    have h3 : 1 / d * ∑ i ∈ Finset.range M, d * w (a + ((i : ℝ) + 1) * d)
        ≤ 1 / d * ∫ x in Set.Ioi (1 : ℝ), w x := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

end EL

theorem tsum_nonprincipal_le {a₁ q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime a₁ q) {w : ℝ → ℝ}
    (hw : AntitoneOn w (Set.Ici 1)) (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x)
    (hwi : IntegrableOn w (Set.Ioi 1)) :
    Summable (fun m : ℕ =>
      if q ∣ m then 0 else w m / |Real.sin (π * ((m : ℝ) * a₁ / q))|) ∧
    ∑' m : ℕ, (if q ∣ m then 0 else w m / |Real.sin (π * ((m : ℝ) * a₁ / q))|)
      ≤ (1 + Real.log q) * (q * w 1 + ∫ x in Set.Ioi (1 : ℝ), w x) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set I0 := ∫ x in Set.Ioi (1 : ℝ), w x with hI0
  have hI0nn : 0 ≤ I0 :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => hw0 x (le_of_lt hx)
  have hw1 : 0 ≤ w 1 := hw0 1 le_rfl
  set t : ℕ → ℝ := fun m =>
    if q ∣ m then 0 else w m / |Real.sin (π * ((m : ℝ) * a₁ / q))| with ht
  have htnn : ∀ m, 0 ≤ t m := by
    intro m
    simp only [ht]
    split_ifs with h
    · exact le_rfl
    · have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exact absurd (h0 ▸ dvd_zero q) h
        · exact h0
      exact div_nonneg (hw0 _ (by exact_mod_cast hm)) (abs_nonneg _)
  set S0 := ∑ r ∈ Finset.Icc 1 (q - 1), 1 / |Real.sin (π * ((r : ℝ) / q))| with hS0
  have hS0nn : 0 ≤ S0 := Finset.sum_nonneg fun r _ => by positivity
  have hS0le : S0 ≤ q * (1 + Real.log q) := sum_inv_sin_le hq
  have hblock : ∀ i : ℕ, ∑ m ∈ Finset.Ico (i * q) ((i + 1) * q), t m
      ≤ w ((1 : ℝ) + (i : ℝ) * q) * S0 := by
    intro i
    have hlt : i * q < (i + 1) * q := by rw [add_mul]; omega
    rw [← Finset.Ioo_insert_left hlt, Finset.sum_insert Finset.left_notMem_Ioo]
    have h0 : t (i * q) = 0 := by
      simp only [ht]
      rw [if_pos (Dvd.intro_left i rfl)]
    rw [h0, zero_add, hS0, ← sum_block_inv_sin hq hc i, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Ioo] at hm
    have hnd : ¬ q ∣ m := by
      rintro ⟨s, hs⟩
      rw [hs, mul_comm q s] at hm
      have h1 : i < s := lt_of_mul_lt_mul_right hm.1 (Nat.zero_le _)
      have h2 : s < i + 1 := lt_of_mul_lt_mul_right hm.2 (Nat.zero_le _)
      omega
    simp only [ht]
    rw [if_neg hnd, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (1 : ℝ) + (i : ℝ) * q ≤ m := by exact_mod_cast (by omega : 1 + i * q ≤ m)
    have h2 : (1 : ℝ) ≤ (1 : ℝ) + (i : ℝ) * q := by
      have : (0 : ℝ) ≤ (i : ℝ) * q := by positivity
      linarith
    exact hw (Set.mem_Ici.mpr h2) (Set.mem_Ici.mpr (h2.trans h1)) h1
  have hdecomp : ∀ N : ℕ, ∑ m ∈ Finset.range (N * q), t m
      = ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i * q) ((i + 1) * q), t m := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_range_add_sum_Ico _ (by rw [add_mul]; omega : N * q ≤ (N + 1) * q)]
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, t m ≤ (1 + Real.log q) * (q * w 1 + I0) := by
    intro N
    calc ∑ m ∈ Finset.range N, t m ≤ ∑ m ∈ Finset.range (N * q), t m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_mul_of_pos_right N hq)) fun m _ _ => htnn m
      _ = ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico (i * q) ((i + 1) * q), t m := hdecomp N
      _ ≤ ∑ i ∈ Finset.range N, w ((1 : ℝ) + (i : ℝ) * q) * S0 :=
          Finset.sum_le_sum fun i _ => hblock i
      _ = (∑ i ∈ Finset.range N, w ((1 : ℝ) + (i : ℝ) * q)) * S0 := by rw [Finset.sum_mul]
      _ ≤ (w 1 + 1 / (q : ℝ) * I0) * (q * (1 + Real.log q)) := by
          refine mul_le_mul (EL.sum_progression_le hw hw0 hwi le_rfl hq0 N) hS0le hS0nn ?_
          positivity
      _ = (1 + Real.log q) * (q * w 1 + I0) := by field_simp
  exact ⟨summable_of_sum_range_le htnn hpart, Real.tsum_le_of_sum_range_le htnn hpart⟩

theorem tsum_multiples_le {q : ℕ} (hq : 1 ≤ q) {w : ℝ → ℝ}
    (hw : AntitoneOn w (Set.Ici 1)) (hw0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ w x)
    (hwi : IntegrableOn w (Set.Ioi 1)) :
    Summable (fun n : ℕ => w ((q : ℝ) * ((n : ℝ) + 1))) ∧
    ∑' n : ℕ, w ((q : ℝ) * ((n : ℝ) + 1)) ≤ w 1 + 1 / (q : ℝ) * ∫ x in Set.Ioi (1 : ℝ), w x := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hnn : ∀ n : ℕ, 0 ≤ w ((q : ℝ) * ((n : ℝ) + 1)) := fun n =>
    hw0 _ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, w ((q : ℝ) * ((n : ℝ) + 1))
      ≤ w 1 + 1 / (q : ℝ) * ∫ x in Set.Ioi (1 : ℝ), w x := by
    intro N
    have h := EL.sum_progression_le hw hw0 hwi hq1 hq0 N
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    ring
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

end BHB.M2
end
end Src_BHB_MainT2_Elem

section Src_BHB_MainT2_HypVar

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

namespace HV

theorem dom_deriv {f g G : ℝ → ℝ} {a l : ℝ} (hf : ContinuousOn f (Set.Ioi a))
    (hderiv : ∀ x ∈ Set.Ici a, HasDerivAt G (g x) x) (hdom : ∀ x ∈ Set.Ioi a, |f x| ≤ g x)
    (hG : Tendsto G atTop (nhds l)) :
    IntegrableOn f (Set.Ioi a) ∧ ∫ x in Set.Ioi a, |f x| ≤ l - G a := by
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ g x := fun x hx => le_trans (abs_nonneg _) (hdom x hx)
  have hgi : IntegrableOn g (Set.Ioi a) := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hG
  have hfi : IntegrableOn f (Set.Ioi a) := by
    refine Integrable.mono' hgi (hf.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact hdom x hx)
  refine ⟨hfi, ?_⟩
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hG]
  exact setIntegral_mono_on hfi.abs hgi measurableSet_Ioi hdom

theorem hasDerivAt_invpow {b : ℝ} (hb : 0 < b) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1)))
      (1 / (1 + b * t) ^ (n + 2)) t := by
  have hpos : 0 < 1 + b * t := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + b * t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add 1
  have h2 := ((h1.fun_pow (n + 1)).fun_inv (pow_pos hpos _).ne').const_mul
    (-(1 / (b * ((n : ℝ) + 1))))
  have h3 : (fun t : ℝ => -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1)))
      = fun t : ℝ => -(1 / (b * ((n : ℝ) + 1))) * ((1 + b * t) ^ (n + 1))⁻¹ := by
    funext t
    rw [div_eq_mul_inv, neg_mul]
  rw [h3]
  refine h2.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem tendsto_invpow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun t : ℝ => -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1))) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + b * t) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hb)
  have h2 : Tendsto (fun t : ℝ => (1 + b * t) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero n)).comp h1
  have h3 := (tendsto_inv_atTop_zero.comp h2).const_mul (-(1 / (b * ((n : ℝ) + 1))))
  rw [mul_zero] at h3
  refine h3.congr fun t => ?_
  show -(1 / (b * ((n : ℝ) + 1))) * ((1 + b * t) ^ (n + 1))⁻¹ = _
  rw [div_eq_mul_inv (1 / (b * ((n : ℝ) + 1))), neg_mul]

theorem dom_invpow {f : ℝ → ℝ} {A b τ : ℝ} (hb : 0 < b) (n : ℕ) (hτ : 0 ≤ τ)
    (hf : ContinuousOn f (Set.Ioi τ))
    (hdom : ∀ t ∈ Set.Ioi τ, |f t| ≤ A / (1 + b * t) ^ (n + 2)) :
    IntegrableOn f (Set.Ioi τ) ∧
    ∫ t in Set.Ioi τ, |f t| ≤ A / (b * ((n : ℝ) + 1)) / (1 + b * τ) ^ (n + 1) := by
  have h := dom_deriv (f := f) (g := fun t : ℝ => A * (1 / (1 + b * t) ^ (n + 2)))
    (G := fun t : ℝ => A * -(1 / (b * ((n : ℝ) + 1)) / (1 + b * t) ^ (n + 1))) (a := τ) (l := A * 0)
    hf (fun x hx => (hasDerivAt_invpow hb n (le_trans hτ hx)).const_mul A)
    (fun x hx => by rw [mul_one_div]; exact hdom x hx) ((tendsto_invpow hb n).const_mul A)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

theorem dom_two {f g₁ G₁ g₂ G₂ : ℝ → ℝ} {a₀ a b l : ℝ} (ha : a₀ ≤ a) (hab : a₀ ≤ b)
    (hf : ContinuousOn f (Set.Ioi a))
    (h₁ : ∀ x ∈ Set.Icc a₀ b, HasDerivAt G₁ (g₁ x) x) (hg₁ : ∀ x ∈ Set.Ioc a₀ b, 0 ≤ g₁ x)
    (h₂ : ∀ x ∈ Set.Ici b, HasDerivAt G₂ (g₂ x) x) (hg₂ : ∀ x ∈ Set.Ioi b, 0 ≤ g₂ x)
    (hG₂ : Tendsto G₂ atTop (nhds l))
    (hd₁ : ∀ x ∈ Set.Ioi a, x ≤ b → |f x| ≤ g₁ x)
    (hd₂ : ∀ x ∈ Set.Ioi a, b < x → |f x| ≤ g₂ x) :
    IntegrableOn f (Set.Ioi a) ∧ ∫ x in Set.Ioi a, |f x| ≤ (G₁ b - G₁ a₀) + (l - G₂ b) := by
  classical
  have hc₁ : ContinuousOn G₁ (Set.Icc a₀ b) :=
    fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
  have hi₁ : IntegrableOn g₁ (Set.Ioc a₀ b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc₁ (fun x hx => h₁ x ⟨hx.1.le, hx.2.le⟩)
      (fun x hx => hg₁ x ⟨hx.1, hx.2.le⟩)
  have hI₁ : ∫ x in Set.Ioc a₀ b, g₁ x = G₁ b - G₁ a₀ := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc₁
      (fun x hx => h₁ x ⟨hx.1.le, hx.2.le⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi₁)
  have hi₂ : IntegrableOn g₂ (Set.Ioi b) := integrableOn_Ioi_deriv_of_nonneg' h₂ hg₂ hG₂
  have hI₂ : ∫ x in Set.Ioi b, g₂ x = l - G₂ b :=
    integral_Ioi_of_hasDerivAt_of_nonneg' h₂ hg₂ hG₂
  have hm₁ : Set.EqOn g₁ (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioc a₀ b) :=
    fun x hx => by simp only [if_pos hx.2]
  have hm₂ : Set.EqOn g₂ (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioi b) :=
    fun x hx => by simp only [if_neg (not_le.mpr (Set.mem_Ioi.mp hx))]
  have him₁ : IntegrableOn (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioc a₀ b) :=
    hi₁.congr_fun hm₁ measurableSet_Ioc
  have him₂ : IntegrableOn (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioi b) :=
    hi₂.congr_fun hm₂ measurableSet_Ioi
  have him : IntegrableOn (fun x => if x ≤ b then g₁ x else g₂ x) (Set.Ioi a₀) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab]
    exact him₁.union him₂
  have hIm : ∫ x in Set.Ioi a₀, (if x ≤ b then g₁ x else g₂ x)
      = (G₁ b - G₁ a₀) + (l - G₂ b) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi him₁ him₂,
      ← setIntegral_congr_fun measurableSet_Ioc hm₁, ← setIntegral_congr_fun measurableSet_Ioi hm₂,
      hI₁, hI₂]
  have hm0 : ∀ x ∈ Set.Ioi a₀, 0 ≤ (if x ≤ b then g₁ x else g₂ x) := by
    intro x hx
    by_cases hxb : x ≤ b
    · rw [if_pos hxb]
      exact hg₁ x ⟨hx, hxb⟩
    · rw [if_neg hxb]
      exact hg₂ x (not_le.mp hxb)
  have hdm : ∀ x ∈ Set.Ioi a, |f x| ≤ (if x ≤ b then g₁ x else g₂ x) := by
    intro x hx
    by_cases hxb : x ≤ b
    · rw [if_pos hxb]
      exact hd₁ x hx hxb
    · rw [if_neg hxb]
      exact hd₂ x hx (not_le.mp hxb)
  have hsub : Set.Ioi a ⊆ Set.Ioi a₀ := Set.Ioi_subset_Ioi ha
  have hfi : IntegrableOn f (Set.Ioi a) := by
    refine Integrable.mono' (him.mono_set hsub) (hf.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact hdm x hx)
  refine ⟨hfi, ?_⟩
  calc ∫ x in Set.Ioi a, |f x|
      ≤ ∫ x in Set.Ioi a, (if x ≤ b then g₁ x else g₂ x) :=
        setIntegral_mono_on hfi.abs (him.mono_set hsub) measurableSet_Ioi hdm
    _ ≤ ∫ x in Set.Ioi a₀, (if x ≤ b then g₁ x else g₂ x) :=
        setIntegral_mono_set him ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hm0))
          hsub.eventuallyLE
    _ = (G₁ b - G₁ a₀) + (l - G₂ b) := hIm

theorem one_add_log_sq_le {y : ℝ} (hy : 1 ≤ y) : (1 + Real.log y) ^ 2 ≤ 4 * y := by
  have hy0 : 0 ≤ y := by linarith
  have hs1 : 1 ≤ Real.sqrt y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy0]
    ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have h3 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h4 : 1 + Real.log y ≤ 2 * Real.sqrt y := by linarith
  calc (1 + Real.log y) ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    _ = 4 * y := by rw [mul_pow, Real.sq_sqrt hy0]; norm_num

theorem abs_al_le_log {T : ℝ} (hT : 8 ≤ T) {β c : ℝ} (hβ : 1 / T ≤ β)
    (hc : |c| ≤ Real.log T) {j x : ℝ} (hj : 1 ≤ j) (hx : j ≤ x) :
    |al c x| ≤ 48 * Real.log T ^ 2 * (1 + 2 * π * β * j * x / T) := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hx1 : 1 ≤ x := le_trans hj hx
  have hx0 : 0 < x := by linarith
  have hj0 : 0 < j := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 0 < 2 * π * β * j * x / T := by positivity
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hβT : 1 ≤ β * T := by rwa [div_le_iff₀ hT0] at hβ

  have h1 : x ≤ 2 * π * β * j * x / T * T ^ 2 := by
    have h3 : (1 : ℝ) * 1 * 1 ≤ 2 * π * (β * T) * j :=
      mul_le_mul (mul_le_mul h2pi hβT (by norm_num) (by linarith)) hj (by norm_num)
        (by positivity)
    have h4 : 2 * π * β * j * x / T * T ^ 2 = (2 * π * (β * T) * j) * x := by
      field_simp
    rw [h4]
    nlinarith
  have h5 : Real.log x ≤ Real.log (2 + 2 * π * β * j * x / T) + 2 * Real.log T := by
    calc Real.log x ≤ Real.log (2 * π * β * j * x / T * T ^ 2) := Real.log_le_log hx0 h1
      _ = Real.log (2 * π * β * j * x / T) + 2 * Real.log T := by
          rw [Real.log_mul hs.ne' (by positivity), Real.log_pow]
          norm_num
      _ ≤ Real.log (2 + 2 * π * β * j * x / T) + 2 * Real.log T := by
          have := Real.log_le_log hs (by linarith : 2 * π * β * j * x / T
            ≤ 2 + 2 * π * β * j * x / T)
          linarith
  have h6 : 0 ≤ Real.log (2 + 2 * π * β * j * x / T) := Real.log_nonneg (by linarith)
  have h7 := one_add_log_sq_le (by linarith : (1 : ℝ) ≤ 2 + 2 * π * β * j * x / T)
  have hal : |al c x| ≤ Real.log x * (Real.log x + Real.log T) := by
    unfold al
    rw [abs_mul, abs_of_nonneg hlx]
    refine mul_le_mul_of_nonneg_left ?_ hlx
    calc |Real.log x + c| ≤ |Real.log x| + |c| := abs_add_le _ _
      _ ≤ Real.log x + Real.log T := by rw [abs_of_nonneg hlx]; linarith

  have h8 : Real.log x ≤ 2 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log T - 1) h6]
  have h9 : Real.log x + Real.log T
      ≤ 3 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log T - 1) h6]
  calc |al c x| ≤ Real.log x * (Real.log x + Real.log T) := hal
    _ ≤ (2 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T)))
        * (3 * Real.log T * (1 + Real.log (2 + 2 * π * β * j * x / T))) :=
        mul_le_mul h8 h9 (by linarith) (by positivity)
    _ = 6 * Real.log T ^ 2 * (1 + Real.log (2 + 2 * π * β * j * x / T)) ^ 2 := by ring
    _ ≤ 6 * Real.log T ^ 2 * (4 * (2 + 2 * π * β * j * x / T)) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ 48 * Real.log T ^ 2 * (1 + 2 * π * β * j * x / T) := by
        have : 0 ≤ Real.log T ^ 2 * (2 * π * β * j * x / T) := by positivity
        nlinarith

theorem abs_al_le_real (c : ℝ) {x : ℝ} (hx : 1 ≤ x) : |al c x| ≤ (1 + |c|) * x ^ 2 := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    linarith
  have h2 : |Real.log x + c| ≤ x + |c| := by
    calc |Real.log x + c| ≤ |Real.log x| + |c| := abs_add_le _ _
      _ ≤ x + |c| := by rw [abs_of_nonneg h0]; linarith
  have h3 : 0 ≤ |c| * (x * (x - 1)) :=
    mul_nonneg (abs_nonneg c) (mul_nonneg (by linarith) (by linarith))
  unfold al
  rw [abs_mul, abs_of_nonneg h0]
  calc Real.log x * |Real.log x + c| ≤ x * (x + |c|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    _ ≤ (1 + |c|) * x ^ 2 := by nlinarith

theorem continuousAt_al (c : ℝ) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (al c) x := by
  unfold al
  exact (Real.continuousAt_log hx).mul ((Real.continuousAt_log hx).add continuousAt_const)

theorem norm_vterm (F : ℝ → ℝ) (β c : ℝ) (m j : ℕ) :
    ‖vterm F β c m j‖ = |al c m| * |F (2 * π * β * m * j)| := by
  unfold vterm
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

theorem div_pow_le {K v w : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) (hvw : v ≤ w) {p q : ℕ} (hpq : p ≤ q) :
    K / (1 + w) ^ q ≤ K / (1 + v) ^ p := by
  refine div_le_div_of_nonneg_left hK (by positivity) ?_
  calc (1 + v) ^ p ≤ (1 + w) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    _ ≤ (1 + w) ^ q := pow_le_pow_right₀ (by linarith) hpq

theorem v_le {β T m x : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hm : 0 ≤ m) (hx : m ≤ x) :
    β * m ^ 2 / T ≤ 2 * π * β * m * x / T := by
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have h1 : β * m ^ 2 ≤ β * m * x := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg hβ hm)
  have h2 : β * m * x ≤ 2 * π * β * m * x := by
    have h3 : 0 ≤ β * m * x := mul_nonneg (mul_nonneg hβ hm) (le_trans hm hx)
    calc β * m * x = 1 * (β * m * x) := by ring
      _ ≤ 2 * π * (β * m * x) := mul_le_mul_of_nonneg_right h2pi h3
      _ = 2 * π * β * m * x := by ring
  exact div_le_div_of_nonneg_right (h1.trans h2) hT.le

end HV

theorem HypW.zero {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) : F 0 = 0 := by
  have h0 := h.bound_sq 0 le_rfl
  have h1 : K * (0 / T) ^ 2 = 0 := by simp
  rw [h1] at h0
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

theorem HypW.K_nonneg {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) : 0 ≤ K := by
  have h0 := h.bound 0 le_rfl
  have h1 : K / (1 + 0 / T) ^ 5 = K := by simp
  rw [h1] at h0
  exact le_trans (abs_nonneg _) h0

theorem HypW.hasDerivAt {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (t : ℝ) :
    HasDerivAt F (deriv F t) t :=
  (h.contDiff.differentiable (by norm_num) t).hasDerivAt

theorem HypW.continuous_deriv {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) : Continuous (deriv F) :=
  h.contDiff.continuous_deriv (by norm_num)

theorem HypW.integrableOn {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) :
    IntegrableOn F (Set.Ioi 0) := by
  have hb : (0 : ℝ) < 1 / T := by positivity
  refine (HV.dom_invpow (f := F) (A := K) hb 3 le_rfl h.contDiff.continuous.continuousOn ?_).1
  intro t ht
  have h1 := h.bound t (le_of_lt ht)
  rwa [show 1 / T * t = t / T by ring]

theorem hasDerivAt_row {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => F (2 * π * β * m * x))
      (2 * π * β * m * deriv F (2 * π * β * m * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * π * β * m * x) (2 * π * β * m) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π * β * (m : ℝ))
  exact ((h.hasDerivAt (2 * π * β * m * x)).comp x h1).congr_deriv (by ring)

def dcol (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (2 * Real.log x + c) / x * F (2 * π * β * j * x)
    + al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))

theorem hasDerivAt_col {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β c : ℝ) (j : ℕ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => al c x * F (2 * π * β * j * x)) (dcol F β c j x) x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 := (h1.fun_mul (h1.add_const c)).fun_mul (hasDerivAt_row h β j x)
  unfold dcol al
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem integrableOn_row {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ}
    (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun x : ℝ => F (2 * π * β * m * x)) (Set.Ioi (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (HV.dom_invpow (f := fun x : ℝ => F (2 * π * β * m * x)) (A := K)
    (b := 2 * π * β * m / T) (by positivity) 3 hm'.le ?_ ?_).1
  · exact (h.contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  · intro x hx
    have hx0 : 0 ≤ x := le_trans hm'.le (le_of_lt hx)
    have h1 := h.bound (2 * π * β * m * x) (by positivity)
    rwa [show 2 * π * β * m / T * x = 2 * π * β * m * x / T by ring]

theorem integrableOn_col {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ}
    (hβ : 0 < β) (c : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    IntegrableOn (fun x : ℝ => al c x * F (2 * π * β * j * x)) (Set.Ioi (j : ℝ)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hK := h.K_nonneg
  have ha : 0 < 2 * π * β * j := by positivity
  have hb : 0 < 2 * π * β * j / T := by positivity
  refine (HV.dom_invpow (f := fun x : ℝ => al c x * F (2 * π * β * j * x))
    (A := (1 + |c|) * (T / (2 * π * β * j)) ^ 2 * K)
    (b := 2 * π * β * j / T) hb 1 (by linarith) ?_ ?_).1
  · intro x hx
    have hx0 : x ≠ 0 := by
      have : (j : ℝ) < x := hx
      linarith
    exact ((HV.continuousAt_al c hx0).mul
      (h.contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  · intro x hx
    have hx1 : 1 ≤ x := le_trans hj' (le_of_lt hx)
    have hD : 0 < 1 + 2 * π * β * j / T * x := by positivity
    have h1 := h.bound (2 * π * β * j * x) (by positivity)
    rw [show 2 * π * β * j * x / T = 2 * π * β * j / T * x by ring] at h1
    have h2 := HV.abs_al_le_real c hx1
    have h3 : x ^ 2 ≤ (T / (2 * π * β * j)) ^ 2 * (1 + 2 * π * β * j / T * x) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      have h4 : T / (2 * π * β * j) * (1 + 2 * π * β * j / T * x) = T / (2 * π * β * j) + x := by
        field_simp
      rw [h4]
      have : 0 ≤ T / (2 * π * β * j) := by positivity
      linarith
    rw [abs_mul]
    calc |al c x| * |F (2 * π * β * j * x)|
        ≤ ((1 + |c|) * ((T / (2 * π * β * j)) ^ 2 * (1 + 2 * π * β * j / T * x) ^ 2))
          * (K / (1 + 2 * π * β * j / T * x) ^ 5) :=
          mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) h1 (abs_nonneg _)
            (by positivity)
      _ = (1 + |c|) * (T / (2 * π * β * j)) ^ 2 * K / (1 + 2 * π * β * j / T * x) ^ 3 := by
          field_simp

theorem abs_al_le (c : ℝ) (m : ℕ) : |al c m| ≤ (1 + |c|) * (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [al]
  · exact HV.abs_al_le_real c (by exact_mod_cast hm)

theorem vterm_zero_left (F : ℝ → ℝ) (β c : ℝ) (j : ℕ) : vterm F β c 0 j = 0 := by
  simp [vterm, al]

theorem vterm_zero_right {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (β c : ℝ) (m : ℕ) :
    vterm F β c m 0 = 0 := by
  simp [vterm, h.zero]

theorem summable_vterm {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (Function.uncurry (vterm F β c)) := by
  have hK := h.K_nonneg
  have hA0 : 0 ≤ (1 + |c|) * K * (T / (2 * π * β)) ^ 5 := by positivity
  have hs : Summable (fun p : ℕ × ℕ => (1 + |c|) * K * (T / (2 * π * β)) ^ 5
      * (1 / (p.1 : ℝ) ^ 3 * (1 / (p.2 : ℝ) ^ 5))) :=
    (Summable.mul_of_nonneg (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5))
      (fun n => by positivity) (fun n => by positivity)).mul_left _
  refine Summable.of_norm_bounded hs ?_
  rintro ⟨m, j⟩
  show ‖vterm F β c m j‖ ≤ (1 + |c|) * K * (T / (2 * π * β)) ^ 5
      * (1 / (m : ℝ) ^ 3 * (1 / (j : ℝ) ^ 5))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [vterm_zero_left, norm_zero]
    positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [vterm_zero_right h, norm_zero]
    positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [HV.norm_vterm]
  have ht : 0 < 2 * π * β * m * j := by positivity
  have h1 := h.bound _ ht.le
  have h2 := abs_al_le c m
  have h3 : K / (1 + 2 * π * β * m * j / T) ^ 5 ≤ K / (2 * π * β * m * j / T) ^ 5 := by
    refine div_le_div_of_nonneg_left hK (by positivity) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    linarith
  calc |al c m| * |F (2 * π * β * m * j)|
      ≤ ((1 + |c|) * (m : ℝ) ^ 2) * (K / (2 * π * β * m * j / T) ^ 5) :=
        mul_le_mul h2 (h1.trans h3) (abs_nonneg _) (by positivity)
    _ = (1 + |c|) * K * (T / (2 * π * β)) ^ 5 * (1 / (m : ℝ) ^ 3 * (1 / (j : ℝ) ^ 5)) := by
        field_simp

theorem summable_rowS {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (rowS F β c) :=
  (summable_hyperbola_pieces (summable_vterm h hT hβ c)).1

theorem summable_colS {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (colS F β c) :=
  (summable_hyperbola_pieces (summable_vterm h hT hβ c)).2.1

theorem summable_diag {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) : Summable (fun m : ℕ => vterm F β c m m) :=
  (summable_hyperbola_pieces (summable_vterm h hT hβ c)).2.2

theorem Vp_split {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) :
    Vp F β c = ∑' m : ℕ, rowS F β c m + ∑' j : ℕ, colS F β c j + diagS F β c :=
  tsum_hyperbola_split (summable_vterm h hT hβ c)

theorem wfun_nonneg {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hT : 0 < T) (x : ℝ) :
    0 ≤ wfun W β T x := by
  unfold wfun
  have : 0 ≤ β * x ^ 2 / T := by positivity
  positivity

theorem wfun_one_le {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hT : 0 < T) : wfun W β T 1 ≤ W := by
  unfold wfun
  have h1 : (1 : ℝ) ≤ 1 + β * 1 ^ 2 / T := by
    have : 0 ≤ β * 1 ^ 2 / T := by positivity
    linarith
  exact div_le_self hW h1

theorem wfun_antitoneOn {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 ≤ β) (hT : 0 < T) :
    AntitoneOn (wfun W β T) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have h1 : β * x ^ 2 / T ≤ β * y ^ 2 / T := by
    have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hxy 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hβ) hT.le
  have h2 : 0 ≤ β * x ^ 2 / T := by positivity
  unfold wfun
  exact div_le_div_of_nonneg_left hW (by linarith) (by linarith)

theorem integral_wfun_le {W β T : ℝ} (hW : 0 ≤ W) (hβ : 0 < β) (hT : 0 < T) :
    IntegrableOn (wfun W β T) (Set.Ioi 1) ∧
    ∫ x in Set.Ioi (1 : ℝ), wfun W β T x ≤ 2 * W * Real.sqrt (T / β) := by
  have hs0 : 0 < Real.sqrt (β / T) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (β / T) ^ 2 = β / T := Real.sq_sqrt (by positivity)
  have hfun : wfun W β T
      = fun x : ℝ => W * (fun y : ℝ => (1 + y ^ 2)⁻¹) (Real.sqrt (β / T) * x) := by
    funext x
    unfold wfun
    simp only
    rw [mul_pow, hsq, div_eq_mul_inv W]
    congr 2
    ring
  have hi0 : IntegrableOn (fun x : ℝ => (fun y : ℝ => (1 + y ^ 2)⁻¹) (Real.sqrt (β / T) * x))
      (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => (1 + y ^ 2)⁻¹) 0 hs0).mpr
      integrable_inv_one_add_sq.integrableOn
  have hi : IntegrableOn (wfun W β T) (Set.Ioi 0) := by
    rw [hfun]
    exact hi0.const_mul W
  have hint : ∫ x in Set.Ioi (0 : ℝ), wfun W β T x = W * ((Real.sqrt (β / T))⁻¹ * (π / 2)) := by
    rw [hfun, integral_const_mul,
      integral_comp_mul_left_Ioi (fun y : ℝ => (1 + y ^ 2)⁻¹) 0 hs0, mul_zero,
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
  refine ⟨hi.mono_set (Set.Ioi_subset_Ioi zero_le_one), ?_⟩
  have hinv : (Real.sqrt (β / T))⁻¹ = Real.sqrt (T / β) := by
    rw [← Real.sqrt_inv, inv_div]
  calc ∫ x in Set.Ioi (1 : ℝ), wfun W β T x
      ≤ ∫ x in Set.Ioi (0 : ℝ), wfun W β T x :=
        setIntegral_mono_set hi (ae_of_all _ fun x => wfun_nonneg hW hβ.le hT x)
          (Set.Ioi_subset_Ioi zero_le_one).eventuallyLE
    _ = W * ((Real.sqrt (β / T))⁻¹ * (π / 2)) := hint
    _ ≤ 2 * W * Real.sqrt (T / β) := by
        rw [hinv]
        have h4 : 0 ≤ W * Real.sqrt (T / β) := mul_nonneg hW (Real.sqrt_nonneg _)
        nlinarith [Real.pi_le_four]

theorem abs_al_mul_le {T : ℝ} (hT : 8 ≤ T) {β c : ℝ} (hβ : 1 / T ≤ β)
    (hc : |c| ≤ Real.log T) {m : ℕ} (hm : 1 ≤ m) :
    |al c m| / (1 + β * (m : ℝ) ^ 2 / T) ^ 3 ≤ 6 * Real.log T ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : 0 ≤ Real.log m := Real.log_nonneg hm'
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hD : 1 ≤ 1 + β * (m : ℝ) ^ 2 / T := by linarith
  have hal : |al c m| ≤ Real.log m * (Real.log m + Real.log T) := by
    unfold al
    rw [abs_mul, abs_of_nonneg hl0]
    refine mul_le_mul_of_nonneg_left ?_ hl0
    calc |Real.log m + c| ≤ |Real.log m| + |c| := abs_add_le _ _
      _ ≤ Real.log m + Real.log T := by rw [abs_of_nonneg hl0]; linarith
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt (m : ℝ) (T ^ 2) with h1 | h1
  · have h2 : Real.log m ≤ 2 * Real.log T := by
      calc Real.log m ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) h1
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ (1 + β * (m : ℝ) ^ 2 / T) ^ 3 := one_le_pow₀ hD
    calc |al c m| ≤ Real.log m * (Real.log m + Real.log T) := hal
      _ ≤ (2 * Real.log T) * (2 * Real.log T + Real.log T) :=
          mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      _ = 6 * Real.log T ^ 2 := by ring
      _ ≤ 6 * Real.log T ^ 2 * (1 + β * (m : ℝ) ^ 2 / T) ^ 3 :=
          le_mul_of_one_le_right (by positivity) h3
  · have hTT : T ≤ T ^ 2 := by nlinarith
    have h2 : Real.log T ≤ Real.log m := Real.log_le_log hT0 (by linarith)
    have h3 : Real.log m ≤ m := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)
      linarith
    have h4 : (m : ℝ) ≤ 1 + β * (m : ℝ) ^ 2 / T := by
      have h5 : (m : ℝ) ^ 2 / T ^ 2 ≤ β * (m : ℝ) ^ 2 / T := by
        have h6 : 1 ≤ β * T := by rwa [div_le_iff₀ hT0] at hβ
        rw [div_le_div_iff₀ (by positivity) hT0]
        have h7 : (m : ℝ) ^ 2 * T * 1 ≤ (m : ℝ) ^ 2 * T * (β * T) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
        nlinarith
      have h8 : (m : ℝ) ≤ (m : ℝ) ^ 2 / T ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have h5 : (m : ℝ) ^ 3 ≤ (1 + β * (m : ℝ) ^ 2 / T) ^ 3 := pow_le_pow_left₀ (by linarith) h4 3
    have h6 : Real.log m * (Real.log m + Real.log T) ≤ (m : ℝ) * ((m : ℝ) + m) :=
      mul_le_mul h3 (by linarith) (by linarith) (by linarith)
    have h7 : (m : ℝ) * ((m : ℝ) + m) ≤ 2 * (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
    have h8 : (1 : ℝ) ≤ Real.log T ^ 2 := one_le_pow₀ hL
    have h9 : 0 ≤ (m : ℝ) ^ 3 := by positivity
    calc |al c m| ≤ Real.log m * (Real.log m + Real.log T) := hal
      _ ≤ 2 * (m : ℝ) ^ 3 := h6.trans h7
      _ ≤ 6 * Real.log T ^ 2 * (1 + β * (m : ℝ) ^ 2 / T) ^ 3 := by nlinarith

theorem HV.al_mul_wfun {T : ℝ} (hT : 8 ≤ T) {β c : ℝ} (hβ : 1 / T ≤ β)
    (hc : |c| ≤ Real.log T) {m : ℕ} (hm : 1 ≤ m) {K Y : ℝ} (hK : 0 ≤ K)
    (hY : Y ≤ K / (1 + β * (m : ℝ) ^ 2 / T) ^ 4) :
    |al c m| * Y ≤ wfun (6 * K * Real.log T ^ 2) β T m := by
  have hT0 : 0 < T := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hD : 0 < 1 + β * (m : ℝ) ^ 2 / T := by linarith
  unfold wfun
  calc |al c m| * Y ≤ |al c m| * (K / (1 + β * (m : ℝ) ^ 2 / T) ^ 4) :=
        mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    _ = (|al c m| / (1 + β * (m : ℝ) ^ 2 / T) ^ 3) * (K / (1 + β * (m : ℝ) ^ 2 / T)) := by
        field_simp
    _ ≤ (6 * Real.log T ^ 2) * (K / (1 + β * (m : ℝ) ^ 2 / T)) :=
        mul_le_mul_of_nonneg_right (abs_al_mul_le hT hβ hc hm) (by positivity)
    _ = 6 * K * Real.log T ^ 2 / (1 + β * (m : ℝ) ^ 2 / T) := by ring

theorem variation_row_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      IntegrableOn (fun x : ℝ => 2 * π * β * m * deriv F (2 * π * β * m * x)) (Set.Ioi (m : ℝ)) ∧
      |al c m| * ∫ x in Set.Ioi (m : ℝ), |2 * π * β * m * deriv F (2 * π * β * m * x)|
        ≤ wfun (Cw * K * Real.log T ^ 2) β T m := by
  refine ⟨6, 8, by norm_num, ?_⟩
  intro T hT K F h β c hβ1 _ hc m hm
  have hT0 : 0 < T := by linarith
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : 0 < 2 * π * β * m := by positivity
  have h0 := HV.dom_invpow (f := fun x : ℝ => 2 * π * β * m * deriv F (2 * π * β * m * x))
    (A := 2 * π * β * m * (K / T)) (b := 2 * π * β * m / T) (by positivity) 3 hm'.le
    (continuous_const.mul (h.continuous_deriv.comp (continuous_const.mul continuous_id))).continuousOn
    (fun x hx => by
      have hx0 : 0 ≤ x := le_trans hm'.le (le_of_lt hx)
      have h1 := h.dbound (2 * π * β * m * x) (by positivity)
      rw [abs_mul, abs_of_pos ha, show 2 * π * β * m / T * x = 2 * π * β * m * x / T by ring,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 ha.le)
  refine ⟨h0.1, ?_⟩
  refine HV.al_mul_wfun hT hβ1 hc hm hK (h0.2.trans ?_)
  rw [show 2 * π * β * m * (K / T) / (2 * π * β * m / T * (((3 : ℕ) : ℝ) + 1)) = K / 4 by
      push_cast
      field_simp
      ring,
    show 2 * π * β * m / T * m = 2 * π * β * m * m / T by ring]
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hw := HV.v_le hβ0.le hT0 hm'.le (le_refl (m : ℝ))
  calc K / 4 / (1 + 2 * π * β * m * m / T) ^ (3 + 1)
      ≤ K / (1 + 2 * π * β * m * m / T) ^ (3 + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ K / (1 + β * (m : ℝ) ^ 2 / T) ^ 4 := HV.div_pow_le hK hv hw (le_refl 4)

theorem variation_col_first_le : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      IntegrableOn (fun x : ℝ => (2 * Real.log x + c) / x * F (2 * π * β * j * x))
        (Set.Ioi (j : ℝ)) ∧
      ∫ x in Set.Ioi (j : ℝ), |(2 * Real.log x + c) / x * F (2 * π * β * j * x)|
        ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2 := by
  refine ⟨max 8 (Real.exp 3), ?_⟩
  intro T hT K F h β c hβ1 _ hc j hj
  have hT8 : 8 ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 3 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 3) (le_trans (le_max_right _ _) hT)
    rwa [Real.log_exp] at this
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hv : 0 ≤ β * (j : ℝ) ^ 2 / T := by positivity
  have hβT : 1 ≤ β * T := by rwa [div_le_iff₀ hT0] at hβ1

  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (T / (β * j)) 1 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ le_max_right _ _
  have hx₀X : T / (β * j) ≤ X := hX ▸ le_max_left _ _
  have hX0 : 0 < X := by linarith
  have hXT : X ≤ T ^ 2 := by
    rw [hX]
    refine max_le ?_ (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    have h6 : (1 : ℝ) * 1 ≤ β * T * j := mul_le_mul hβT hj' (by norm_num) (by positivity)
    nlinarith
  have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlX : Real.log X ≤ 2 * Real.log T := by
    calc Real.log X ≤ Real.log (T ^ 2) := Real.log_le_log hX0 hXT
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = K / (1 + β * (j : ℝ) ^ 2 / T) ^ 2 := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hFc : Continuous F := h.contDiff.continuous

  have hbase : ∀ x : ℝ, (j : ℝ) < x →
      |(2 * Real.log x + c) / x * F (2 * π * β * j * x)|
        ≤ Cst * ((2 * Real.log x + Real.log T) / x) / (1 + β * j * x / T) ^ 3 := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hu : 0 ≤ β * j * x / T := by positivity
    have hvu : β * (j : ℝ) ^ 2 / T ≤ β * j * x / T := by
      refine div_le_div_of_nonneg_right ?_ hT0.le
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hx.le (by positivity)
    have hu2 : β * j * x / T ≤ 2 * π * β * j * x / T := by
      have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have h3 : 0 ≤ β * j * x := by positivity
      refine div_le_div_of_nonneg_right ?_ hT0.le
      calc β * j * x = 1 * (β * j * x) := by ring
        _ ≤ 2 * π * (β * j * x) := mul_le_mul_of_nonneg_right h2pi h3
        _ = 2 * π * β * j * x := by ring
    have h1 := h.bound (2 * π * β * j * x) (by positivity)
    have h2 : |2 * Real.log x + c| ≤ 2 * Real.log x + Real.log T := by
      calc |2 * Real.log x + c| ≤ |2 * Real.log x| + |c| := abs_add_le _ _
        _ ≤ 2 * Real.log x + Real.log T := by
            rw [abs_of_nonneg (by linarith)]
            linarith
    have h3 : K / (1 + 2 * π * β * j * x / T) ^ 5 ≤ Cst / (1 + β * j * x / T) ^ 3 := by
      rw [hCst, div_div]
      refine div_le_div_of_nonneg_left hK (by positivity) ?_
      calc (1 + β * (j : ℝ) ^ 2 / T) ^ 2 * (1 + β * j * x / T) ^ 3
          ≤ (1 + β * j * x / T) ^ 2 * (1 + β * j * x / T) ^ 3 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
              (by positivity)
        _ = (1 + β * j * x / T) ^ 5 := by ring
        _ ≤ (1 + 2 * π * β * j * x / T) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    rw [abs_mul, abs_div, abs_of_pos hx0]
    calc |2 * Real.log x + c| / x * |F (2 * π * β * j * x)|
        ≤ (2 * Real.log x + Real.log T) / x * (Cst / (1 + β * j * x / T) ^ 3) :=
          mul_le_mul (div_le_div_of_nonneg_right h2 hx0.le) (h1.trans h3) (abs_nonneg _)
            (div_nonneg (by linarith) hx0.le)
      _ = Cst * ((2 * Real.log x + Real.log T) / x) / (1 + β * j * x / T) ^ 3 := by ring
  have h0 := HV.dom_two (f := fun x : ℝ => (2 * Real.log x + c) / x * F (2 * π * β * j * x))
    (g₁ := fun x : ℝ => Cst * ((2 * Real.log x + Real.log T) / x))
    (G₁ := fun x : ℝ => Cst * (Real.log x ^ 2 + Real.log T * Real.log x))
    (g₂ := fun x : ℝ => Cst * ((5 * Real.log T + 2) * X ^ 2 / x ^ 3))
    (G₂ := fun x : ℝ => Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * (x ^ 2)⁻¹))
    (a₀ := 1) (a := j) (b := X) (l := Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * 0))
    hj' hX1 ?cont ?d1 ?p1 ?d2 ?p2 ?lim ?dom1 ?dom2
  case cont =>
    intro x hx
    have hx0 : x ≠ 0 := by
      have : (j : ℝ) < x := hx
      linarith
    exact (((((continuousAt_const.mul (Real.continuousAt_log hx0)).add continuousAt_const).div
      continuousAt_id hx0)).mul
      (hFc.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  case d1 =>
    intro x hx
    have hx0 : x ≠ 0 := by
      have : 1 ≤ x := hx.1
      linarith
    have hl := Real.hasDerivAt_log hx0
    refine (((hl.fun_pow 2).fun_add (hl.const_mul (Real.log T))).const_mul Cst).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  case p1 =>
    intro x hx
    have hx1 : 1 < x := hx.1
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    exact mul_nonneg hCst0 (div_nonneg (by linarith) (by linarith))
  case d2 =>
    intro x hx
    have hx1 : X ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    refine ((((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx0)).const_mul
      (-((5 * Real.log T + 2) * X ^ 2 / 2))).const_mul Cst).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  case p2 =>
    intro x hx
    have hx1 : X < x := hx
    exact mul_nonneg hCst0 (div_nonneg (mul_nonneg (by linarith) (sq_nonneg X))
      (pow_nonneg (by linarith) 3))
  case lim =>
    exact (((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul
      (-((5 * Real.log T + 2) * X ^ 2 / 2))).const_mul Cst)
  case dom1 =>
    intro x hx _
    have hx' : (j : ℝ) < x := hx
    have hx1 : 1 ≤ x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hu : 0 ≤ β * j * x / T := by positivity
    refine (hbase x hx').trans ?_
    exact div_le_self (mul_nonneg hCst0 (div_nonneg (by linarith) (by linarith)))
      (one_le_pow₀ (by linarith))
  case dom2 =>
    intro x hx hXx
    have hx' : (j : ℝ) < x := hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hu : 0 ≤ β * j * x / T := by positivity
    refine (hbase x hx').trans ?_
    have hr : 1 ≤ x / X := by
      rw [le_div_iff₀ hX0]
      linarith
    have hlog : 2 * Real.log x + Real.log T ≤ (5 * Real.log T + 2) * (x / X) := by
      have h1 : Real.log x = Real.log X + Real.log (x / X) := by
        rw [Real.log_div hx0.ne' hX0.ne']
        ring
      have h2 : Real.log (x / X) ≤ x / X - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h3 : 5 * Real.log T * 1 ≤ 5 * Real.log T * (x / X) :=
        mul_le_mul_of_nonneg_left hr (by linarith)
      linarith
    have hxX : x / X ≤ β * j * x / T := by
      rw [div_le_div_iff₀ hX0 hT0]
      have h4 : T ≤ X * (β * j) := by rwa [div_le_iff₀ (by positivity)] at hx₀X
      nlinarith
    have hpow : (x / X) ^ 3 ≤ (1 + β * j * x / T) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc Cst * ((2 * Real.log x + Real.log T) / x) / (1 + β * j * x / T) ^ 3
        ≤ Cst * ((5 * Real.log T + 2) * (x / X) / x) / (x / X) ^ 3 :=
          div_le_div₀ (mul_nonneg hCst0 (div_nonneg (mul_nonneg (by linarith) (by linarith))
            hx0.le)) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hx0.le) hCst0)
            (by positivity) hpow
      _ = Cst * ((5 * Real.log T + 2) * X ^ 2 / x ^ 3) := by
          field_simp
  refine ⟨h0.1, h0.2.trans ?_⟩
  show Cst * (Real.log X ^ 2 + Real.log T * Real.log X)
      - Cst * (Real.log 1 ^ 2 + Real.log T * Real.log 1)
      + (Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * 0)
        - Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * (X ^ 2)⁻¹))
      ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2
  have e1 : Cst * (Real.log X ^ 2 + Real.log T * Real.log X)
      - Cst * (Real.log 1 ^ 2 + Real.log T * Real.log 1)
      + (Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * 0)
        - Cst * (-((5 * Real.log T + 2) * X ^ 2 / 2) * (X ^ 2)⁻¹))
      = Cst * (Real.log X ^ 2 + Real.log T * Real.log X + (5 * Real.log T + 2) / 2) := by
    rw [Real.log_one]
    field_simp
    ring
  have hin : Real.log X ^ 2 + Real.log T * Real.log X + (5 * Real.log T + 2) / 2
      ≤ 7 * Real.log T ^ 2 := by
    have h1 : Real.log X ^ 2 ≤ (2 * Real.log T) ^ 2 := pow_le_pow_left₀ hlX0 hlX 2
    have h2 : Real.log T * Real.log X ≤ Real.log T * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlX (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log T - 3)
      (by linarith : (0 : ℝ) ≤ Real.log T)]
  rw [e1]
  calc Cst * (Real.log X ^ 2 + Real.log T * Real.log X + (5 * Real.log T + 2) / 2)
      ≤ Cst * (7 * Real.log T ^ 2) := mul_le_mul_of_nonneg_left hin hCst0
    _ = 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2 := by rw [hCst]; ring

theorem variation_col_second_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      IntegrableOn (fun x : ℝ => al c x * (2 * π * β * j * deriv F (2 * π * β * j * x)))
        (Set.Ioi (j : ℝ)) ∧
      ∫ x in Set.Ioi (j : ℝ), |al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))|
        ≤ C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3 := by
  refine ⟨16, 8, ?_⟩
  intro T hT K F h β c hβ1 _ hc j hj
  have hT0 : 0 < T := by linarith
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have ha : 0 < 2 * π * β * j := by positivity
  have hb : 0 < 2 * π * β * j / T := by positivity
  have h0 := HV.dom_invpow
    (f := fun x : ℝ => al c x * (2 * π * β * j * deriv F (2 * π * β * j * x)))
    (A := 48 * K * Real.log T ^ 2 * (2 * π * β * j / T)) (b := 2 * π * β * j / T) hb 2 hj0.le
    ?cont ?dom
  case cont =>
    intro x hx
    have hx0 : x ≠ 0 := by
      have : (j : ℝ) < x := hx
      linarith
    exact ((HV.continuousAt_al c hx0).mul (continuous_const.mul
      (h.continuous_deriv.comp (continuous_const.mul continuous_id))).continuousAt).continuousWithinAt
  case dom =>
    intro x hx
    have hjx : (j : ℝ) ≤ x := le_of_lt hx
    have hx0 : 0 < x := by linarith
    have h1 := h.dbound (2 * π * β * j * x) (by positivity)
    have h2 := HV.abs_al_le_log hT hβ1 hc hj' hjx
    have hs : 0 < 1 + 2 * π * β * j * x / T := by positivity
    rw [abs_mul, abs_mul, abs_of_pos ha,
      show 2 * π * β * j / T * x = 2 * π * β * j * x / T by ring]
    calc |al c x| * (2 * π * β * j * |deriv F (2 * π * β * j * x)|)
        ≤ (48 * Real.log T ^ 2 * (1 + 2 * π * β * j * x / T))
          * (2 * π * β * j * (K / T / (1 + 2 * π * β * j * x / T) ^ 5)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 ha.le) (by positivity) (by positivity)
      _ = 48 * K * Real.log T ^ 2 * (2 * π * β * j / T) / (1 + 2 * π * β * j * x / T) ^ 4 := by
          field_simp
  refine ⟨h0.1, h0.2.trans ?_⟩
  rw [show 48 * K * Real.log T ^ 2 * (2 * π * β * j / T) / (2 * π * β * j / T * (((2 : ℕ) : ℝ) + 1))
      = 16 * K * Real.log T ^ 2 by
      push_cast
      field_simp
      ring,
    show 2 * π * β * j / T * j = 2 * π * β * j * j / T by ring]
  have hv : 0 ≤ β * (j : ℝ) ^ 2 / T := by positivity
  have hw := HV.v_le hβ0.le hT0 hj0.le (le_refl (j : ℝ))
  exact HV.div_pow_le (by positivity) hv hw (le_refl 3)

theorem variation_col_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ j : ℕ, 1 ≤ j →
      IntegrableOn (dcol F β c j) (Set.Ioi (j : ℝ)) ∧
      ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x| ≤ wfun (Cw * K * Real.log T ^ 2) β T j := by
  obtain ⟨T₁, h1⟩ := variation_col_first_le
  obtain ⟨C, T₂, h2⟩ := variation_col_second_le
  refine ⟨7 + |C|, max (max T₁ T₂) 1, by positivity, ?_⟩
  intro T hT K F h β c hβ1 hβ2 hc j hj
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hi1, hb1⟩ := h1 T hT1 K F h β c hβ1 hβ2 hc j hj
  obtain ⟨hi2, hb2⟩ := h2 T hT2 K F h β c hβ1 hβ2 hc j hj
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hv : 0 ≤ β * (j : ℝ) ^ 2 / T := by positivity
  have hD : 1 ≤ 1 + β * (j : ℝ) ^ 2 / T := by linarith
  have hKL : 0 ≤ K * Real.log T ^ 2 := by positivity
  have hsum : IntegrableOn (dcol F β c j) (Set.Ioi (j : ℝ)) := hi1.add hi2
  refine ⟨hsum, ?_⟩
  have e1 : 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2
      ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) :=
    div_le_div_of_nonneg_left (by nlinarith) (by linarith) (le_self_pow₀ hD (by norm_num))
  have e2 : C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3
      ≤ |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) := by
    calc C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3
        ≤ |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) hKL
      _ ≤ |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith)
            (le_self_pow₀ hD (by norm_num))
  calc ∫ x in Set.Ioi (j : ℝ), |dcol F β c j x|
      ≤ ∫ x in Set.Ioi (j : ℝ), (|(2 * Real.log x + c) / x * F (2 * π * β * j * x)|
          + |al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))|) :=
        setIntegral_mono_on hsum.abs (hi1.abs.add hi2.abs) measurableSet_Ioi
          (fun x _ => abs_add_le _ _)
    _ = (∫ x in Set.Ioi (j : ℝ), |(2 * Real.log x + c) / x * F (2 * π * β * j * x)|)
        + ∫ x in Set.Ioi (j : ℝ), |al c x * (2 * π * β * j * deriv F (2 * π * β * j * x))| :=
        integral_add hi1.abs hi2.abs
    _ ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 2
        + C * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) ^ 3 := add_le_add hb1 hb2
    _ ≤ 7 * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T)
        + |C| * K * Real.log T ^ 2 / (1 + β * (j : ℝ) ^ 2 / T) := add_le_add e1 e2
    _ = wfun ((7 + |C|) * K * Real.log T ^ 2) β T j := by
        unfold wfun
        ring

theorem diag_term_le : ∃ Cw T₀ : ℝ, 0 ≤ Cw ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ β c : ℝ, 1 / T ≤ β → β ≤ T → |c| ≤ Real.log T → ∀ m : ℕ, 1 ≤ m →
      ‖vterm F β c m m‖ ≤ wfun (Cw * K * Real.log T ^ 2) β T m := by
  refine ⟨6, 8, by norm_num, ?_⟩
  intro T hT K F h β c hβ1 _ hc m hm
  have hT0 : 0 < T := by linarith
  have hK := h.K_nonneg
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [HV.norm_vterm]
  have h1 := h.bound (2 * π * β * m * m) (by positivity)
  have hv : 0 ≤ β * (m : ℝ) ^ 2 / T := by positivity
  have hw := HV.v_le hβ0.le hT0 hm'.le (le_refl (m : ℝ))
  exact HV.al_mul_wfun hT hβ1 hc hm hK
    (h1.trans (HV.div_pow_le hK hv hw (by norm_num : 4 ≤ 5)))

theorem PairOK.beta_pos {T : ℝ} {a₁ q : ℕ} (hp : PairOK T a₁ q) : 0 < (a₁ : ℝ) / q := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast hp.ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hp.hq
  positivity

theorem PairOK.beta_mem {T : ℝ} {a₁ q : ℕ} (hp : PairOK T a₁ q) :
    1 / T ≤ (a₁ : ℝ) / q ∧ (a₁ : ℝ) / q ≤ T ∧ |Real.log ((a₁ : ℝ) / q)| ≤ Real.log T := by
  have ha : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have haT := hp.haT
  have hqT := hp.hqT
  have hT : 0 < T := by linarith
  have h1 : 1 / T ≤ (a₁ : ℝ) / q := by
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  have h2 : (a₁ : ℝ) / q ≤ T := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨h1, h2, ?_⟩
  rw [abs_le]
  constructor
  · have h3 := Real.log_le_log (by positivity) h1
    rwa [one_div, Real.log_inv] at h3
  · exact Real.log_le_log hp.beta_pos h2

end BHB.M2
end
end Src_BHB_MainT2_HypVar
