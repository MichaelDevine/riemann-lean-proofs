/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer016
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainT2_Transform

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

def KT (w : Weight) (T u : ℝ) : ℂ := ∫ s : ℝ, (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))

def dKT (w : Weight) (T u : ℝ) : ℂ :=
  ∫ s : ℝ, (-(I * (s : ℂ))) * (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))

namespace TR

theorem norm_cexp (s u : ℝ) : ‖cexp (-(I * (s : ℂ) * (u : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem continuous_cexp (u : ℝ) : Continuous (fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ)))) := by
  fun_prop

theorem hasDerivAt_cexp (u s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ))))
      (-(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))) s := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * z * (u : ℂ))) (-(I * (u : ℂ))) (s : ℂ) := by
    have h := (((hasDerivAt_id (s : ℂ)).const_mul I).mul_const (u : ℂ)).neg
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun z : ℂ => cexp (-(I * z * (u : ℂ))))
      (cexp (-(I * (s : ℂ) * (u : ℂ))) * (-(I * (u : ℂ)))) (s : ℂ) := h1.cexp
  exact h2.comp_ofReal.congr_deriv (by ring)

theorem hasDerivAt_cexp_right (s u : ℝ) :
    HasDerivAt (fun u : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ))))
      (-(I * (s : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))) u := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * (s : ℂ) * z)) (-(I * (s : ℂ))) (u : ℂ) := by
    have h := ((hasDerivAt_id (u : ℂ)).const_mul (I * (s : ℂ))).neg
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun z : ℂ => cexp (-(I * (s : ℂ) * z)))
      (cexp (-(I * (s : ℂ) * (u : ℂ))) * (-(I * (s : ℂ)))) (u : ℂ) := h1.cexp
  exact h2.comp_ofReal.congr_deriv (by ring)

theorem integrable_mul_cexp {f : ℝ → ℂ} (h0 : Integrable f) (u : ℝ) :
    Integrable (fun s : ℝ => f s * cexp (-(I * (s : ℂ) * (u : ℂ)))) := by
  refine Integrable.mono' h0.norm
    (h0.aestronglyMeasurable.mul (continuous_cexp u).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_cexp, mul_one]

theorem norm_integral_mul_cexp_le {f : ℝ → ℂ} {g : ℝ → ℝ} (hg : Integrable g)
    (hfg : ∀ s, ‖f s‖ ≤ g s) (u : ℝ) :
    ‖∫ s : ℝ, f s * cexp (-(I * (s : ℂ) * (u : ℂ)))‖ ≤ ∫ s : ℝ, g s := by
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_cexp, mul_one]
  exact hfg s

theorem integral_deriv_mul_cexp {f f' : ℝ → ℂ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (h0 : Integrable f) (h1 : Integrable f') (u : ℝ) :
    ∫ s : ℝ, f' s * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * ∫ s : ℝ, f s * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ) (u := f)
    (v := fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ)))) (u' := f')
    (v' := fun s : ℝ => -(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))))
    (fun s _ => hf s) (fun s _ => hasDerivAt_cexp u s)
    (by
      have h := (integrable_mul_cexp h0 u).const_mul (-(I * (u : ℂ)))
      refine h.congr (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.mul_apply]
      ring)
    (integrable_mul_cexp h1 u) (integrable_mul_cexp h0 u)
  have e1 : ∀ s : ℝ, f s * (-(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))))
      = -(I * (u : ℂ)) * (f s * cexp (-(I * (s : ℂ) * (u : ℂ)))) := fun s => by ring
  simp only [e1] at key
  rw [integral_const_mul] at key
  linear_combination key

theorem continuous_Om0 : Continuous Om0 := by
  unfold Om0
  have h : Continuous fun t : ℝ => Real.log (t ^ 2 + 1) :=
    Continuous.log (by fun_prop) (fun t => by positivity)
  exact (continuous_const.mul h).sub continuous_const

theorem continuous_H0 (w : Weight) (T : ℝ) : Continuous (H0 w T) := by
  unfold H0
  exact ((w.h_cont.comp (continuous_id.div_const T)).mul continuous_Om0).div_const _

theorem abs_Om0_le (t : ℝ) : |Om0 t| ≤ (1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2 := by
  unfold Om0
  have h1 : 0 ≤ Real.log (t ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg t])
  have h2 : Real.log (t ^ 2 + 1) ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t ^ 2 + 1 by positivity)
    linarith
  have h3 : t ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h4 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have h5 := abs_nonneg (Real.log (2 * π))
  have h6 : |Real.log (2 * π)| ≤ |Real.log (2 * π)| * (1 + |t|) ^ 2 := by nlinarith
  have h7 : (1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2
      = (1 + |t|) ^ 2 + |Real.log (2 * π)| * (1 + |t|) ^ 2 := by ring
  rw [h7, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (2 * π)), le_abs_self (Real.log (2 * π))]
  · linarith [neg_abs_le (Real.log (2 * π)), le_abs_self (Real.log (2 * π))]

theorem continuous_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Continuous (iteratedDeriv n (Phi w T)) :=
  (contDiff_Phi w hT n).continuous_iteratedDeriv' n

theorem hasDerivAt_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv n (Phi w T)) (iteratedDeriv (n + 1) (Phi w T) s) s := by
  have hd : Differentiable ℝ (iteratedDeriv n (Phi w T)) :=
    (contDiff_Phi w hT (n + 1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
  rw [iteratedDeriv_succ]
  exact (hd s).hasDerivAt

theorem integrable_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : Integrable (fun s : ℝ => |s| ^ 0 * |iteratedDeriv n (Phi w T) s|)) :
    Integrable (iteratedDeriv n (Phi w T)) := by
  refine Integrable.mono' h (continuous_iteratedDeriv_Phi w hT n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, pow_zero, one_mul]

theorem integrable_mul_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : Integrable (fun s : ℝ => |s| ^ 1 * |iteratedDeriv n (Phi w T) s|)) :
    Integrable (fun s : ℝ => s * iteratedDeriv n (Phi w T) s) := by
  refine Integrable.mono' h
    (continuous_id.mul (continuous_iteratedDeriv_Phi w hT n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_one]

def qf (w : Weight) (T c : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  c * iteratedDeriv n (Phi w T) s + s * iteratedDeriv (n + 1) (Phi w T) s

theorem hasDerivAt_qf (w : Weight) {T : ℝ} (hT : 0 < T) (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (qf w T c n) (qf w T (c + 1) (n + 1) s) s := by
  have h := ((hasDerivAt_iteratedDeriv_Phi w hT n s).const_mul c).add
    ((hasDerivAt_id s).mul (hasDerivAt_iteratedDeriv_Phi w hT (n + 1) s))
  refine h.congr_deriv ?_
  unfold qf
  simp only [id]
  ring

theorem hasDerivAt_mul_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => s * iteratedDeriv 0 (Phi w T) s) (qf w T 1 0 s) s := by
  have h := (hasDerivAt_id s).mul (hasDerivAt_iteratedDeriv_Phi w hT 0 s)
  refine h.congr_deriv ?_
  unfold qf
  simp only [id]

theorem integrable_qf (w : Weight) {T : ℝ} (c : ℝ) {n : ℕ}
    (h0 : Integrable (iteratedDeriv n (Phi w T)))
    (h1 : Integrable (fun s : ℝ => s * iteratedDeriv (n + 1) (Phi w T) s)) :
    Integrable (qf w T c n) :=
  (h0.const_mul c).add h1

theorem integral_qf_step (w : Weight) {T : ℝ} (hT : 0 < T) (c c' : ℝ) (hc : c' = c + 1)
    (n n' : ℕ) (hn : n' = n + 1)
    (h0 : Integrable (qf w T c n)) (h1 : Integrable (qf w T c' n')) (u : ℝ) :
    ∫ s : ℝ, (-I * ((qf w T c' n' s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * ∫ s : ℝ, (-I * ((qf w T c n s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  subst hc hn
  exact integral_deriv_mul_cexp
    (f := fun s : ℝ => -I * ((qf w T c n s : ℝ) : ℂ))
    (f' := fun s : ℝ => -I * ((qf w T (c + 1) (n + 1) s : ℝ) : ℂ))
    (fun s => ((hasDerivAt_qf w hT c n s).ofReal_comp).const_mul (-I))
    (h0.ofReal.const_mul (-I)) (h1.ofReal.const_mul (-I)) u

theorem le_div_sq {x B a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h0 : x ≤ B) (h2 : a ^ 2 * x ≤ B) :
    x ≤ 4 * B / (1 + a) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sq_nonneg (1 - a))]

theorem le_div_cube {x B B' a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h0 : x ≤ B) (h3 : a ^ 3 * x ≤ B') :
    x ≤ (4 * B + 4 * B') / (1 + a) ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (mul_nonneg (sq_nonneg (1 - a)) (add_nonneg zero_le_one ha))]

end TR

theorem G0_eq_KT (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    G0 w T lam = (T : ℂ) * KT w T (T * lam) := by
  have h := MeasureTheory.Measure.integral_comp_div
    (fun s : ℝ => (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * ((T * lam : ℝ) : ℂ)))) T
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold G0 KT
  rw [abs_of_pos hT, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only []
  rw [H0_eq_Phi w hT t]
  congr 2
  push_cast
  field_simp

theorem dG0_eq_dKT (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    dG0 w T lam = (T : ℂ) ^ 2 * dKT w T (T * lam) := by
  have h := MeasureTheory.Measure.integral_comp_div
    (fun s : ℝ => (-(I * (s : ℂ))) * (Phi w T s : ℂ)
      * cexp (-(I * (s : ℂ) * ((T * lam : ℝ) : ℂ)))) T
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold dG0 dKT
  rw [abs_of_pos hT, Complex.real_smul] at h
  rw [sq, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only []
  rw [H0_eq_Phi w hT t]
  have e1 : -(I * ((t / T : ℝ) : ℂ)) * ((T * lam : ℝ) : ℂ) = -(I * (t : ℂ) * (lam : ℂ)) := by
    push_cast
    field_simp
  have e2 : -(I * ((t / T : ℝ) : ℂ) * ((T * lam : ℝ) : ℂ)) = -(I * (t : ℂ) * (lam : ℂ)) := by
    rw [← e1]
    ring
  rw [e2]
  have e3 : (T : ℂ) * (-(I * ((t / T : ℝ) : ℂ))) = -(I * (t : ℂ)) := by
    push_cast
    field_simp
  rw [← e3]
  ring

theorem integrable_H0_mul_pow (w : Weight) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * H0 w T t) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (k + 4)
  have hM1 : (1 : ℝ) ≤ max 1 T := le_max_left _ _
  have hMT : T ≤ max 1 T := le_max_right _ _
  have hM0 : (0 : ℝ) < max 1 T := lt_of_lt_of_le one_pos hM1
  have hcont : Continuous (fun t : ℝ => t ^ k * H0 w T t) :=
    (continuous_id.pow k).mul (TR.continuous_H0 w T)
  refine Integrable.mono'
    (g := fun t : ℝ => (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π))
      * (1 + t ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hx : 0 ≤ |t| := abs_nonneg t
  have h1 : |w.h (t / T)| ≤ C * max 1 T ^ (k + 4) / (1 + |t|) ^ (k + 4) := by
    refine (hC (t / T)).trans ?_
    rw [abs_div, abs_of_pos hT]
    have h : 1 + |t| ≤ max 1 T * (1 + |t| / T) := by
      have h' : |t| ≤ max 1 T * (|t| / T) := by
        rw [mul_div_assoc', le_div_iff₀ hT]
        nlinarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * (1 + |t|) ^ (k + 4) ≤ C * (max 1 T * (1 + |t| / T)) ^ (k + 4) := by gcongr
      _ = C * max 1 T ^ (k + 4) * (1 + |t| / T) ^ (k + 4) := by rw [mul_pow, mul_assoc]
  have h2 := TR.abs_Om0_le t
  have h3 : |t| ^ k ≤ (1 + |t|) ^ k := by gcongr; linarith
  have h4 : (1 + |t|) ^ 2 ≥ 1 + t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  have hpi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hA : 0 ≤ 1 + |Real.log (2 * π)| := by positivity
  rw [Real.norm_eq_abs]
  unfold H0
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hpi]
  calc |t| ^ k * (|w.h (t / T)| * |Om0 t| / (2 * π))
      ≤ (1 + |t|) ^ k * (C * max 1 T ^ (k + 4) / (1 + |t|) ^ (k + 4)
          * ((1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2) / (2 * π)) := by gcongr
    _ = (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π))
          * ((1 + |t|) ^ 2)⁻¹ := by
        field_simp
        ring
    _ ≤ (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π)) * (1 + t ^ 2)⁻¹ := by
        gcongr

theorem hasDerivAt_G0 (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    HasDerivAt (G0 w T) (dG0 w T lam) lam := by
  have hH0 : Integrable (fun t : ℝ => (H0 w T t : ℂ)) := by
    have h := integrable_H0_mul_pow w hT 0
    simp only [pow_zero, one_mul] at h
    exact h.ofReal
  have hH1 : Integrable (fun t : ℝ => t * H0 w T t) := by
    have h := integrable_H0_mul_pow w hT 1
    simpa only [pow_one] using h
  have hc0 : Continuous (fun t : ℝ => (H0 w T t : ℂ)) :=
    Complex.continuous_ofReal.comp (TR.continuous_H0 w T)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun (l : ℝ) (t : ℝ) => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (l : ℂ))))
    (F' := fun (l : ℝ) (t : ℝ) =>
      (-(I * (t : ℂ))) * (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (l : ℂ))))
    (x₀ := lam) (s := Set.univ) (bound := fun t : ℝ => |t * H0 w T t|)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun l =>
      (hc0.mul (TR.continuous_cexp l)).aestronglyMeasurable)
    (TR.integrable_mul_cexp hH0 lam)
    (((continuous_const.mul Complex.continuous_ofReal).neg.mul hc0).mul
      (TR.continuous_cexp lam)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t l _ => by
      rw [norm_mul, TR.norm_cexp, mul_one, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
    hH1.abs
    (Filter.Eventually.of_forall fun t l _ => by
      have h := (TR.hasDerivAt_cexp_right t l).const_mul (H0 w T t : ℂ)
      refine h.congr_deriv ?_
      ring)
  exact key.2

theorem pow_mul_KT (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ n : ℕ, n ≤ 2 → ∀ u : ℝ,
    ((u : ℂ) ^ n) * KT w T u
      = (-I) ^ n * ∫ s : ℝ, ((iteratedDeriv n (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  refine ⟨max T₀ 1, fun T hT n hn u => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hI : ∀ m : ℕ, m ≤ 3 →
      Integrable (fun s : ℝ => ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ)) := fun m hm =>
    (TR.integrable_iteratedDeriv_Phi w hT0 (hC T hTT 0 m (by norm_num) hm).1).ofReal
  have step : ∀ m : ℕ, m ≤ 2 →
      ∫ s : ℝ, ((iteratedDeriv (m + 1) (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
        = I * (u : ℂ) * ∫ s : ℝ, ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ)
            * cexp (-(I * (s : ℂ) * (u : ℂ))) := fun m hm =>
    TR.integral_deriv_mul_cexp
      (f := fun s : ℝ => ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ))
      (f' := fun s : ℝ => ((iteratedDeriv (m + 1) (Phi w T) s : ℝ) : ℂ))
      (fun s => (TR.hasDerivAt_iteratedDeriv_Phi w hT0 m s).ofReal_comp)
      (hI m (by omega)) (hI (m + 1) (by omega)) u
  have h0 : ∫ s : ℝ, ((iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = KT w T u := by
    simp only [iteratedDeriv_zero]
    rfl
  have s1 : ∫ s : ℝ, ((iteratedDeriv 1 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * KT w T u := by
    rw [← h0]
    exact step 0 (by norm_num)
  have s2 : ∫ s : ℝ, ((iteratedDeriv 2 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * KT w T u) := by
    rw [← s1]
    exact step 1 (by norm_num)
  interval_cases n
  · rw [h0]
    simp
  · rw [s1]
    linear_combination ((u : ℂ) * KT w T u) * I_mul_I
  · rw [s2]
    linear_combination ((u : ℂ) ^ 2 * KT w T u * (1 - I * I)) * I_mul_I

theorem pow_mul_dKT (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ((u : ℂ) ^ 3) * dKT w T u
      = (-I) ^ 3 * ∫ s : ℝ, (-(I : ℂ)) * ((3 * iteratedDeriv 2 (Phi w T) s
          + s * iteratedDeriv 3 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  refine ⟨max T₀ 1, fun T hT u => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hI0 : ∀ m : ℕ, m ≤ 3 → Integrable (iteratedDeriv m (Phi w T)) := fun m hm =>
    TR.integrable_iteratedDeriv_Phi w hT0 (hC T hTT 0 m (by norm_num) hm).1
  have hI1 : ∀ m : ℕ, m ≤ 3 → Integrable (fun s : ℝ => s * iteratedDeriv m (Phi w T) s) :=
    fun m hm => TR.integrable_mul_iteratedDeriv_Phi w hT0 (hC T hTT 1 m le_rfl hm).1
  have hq : ∀ (c : ℝ) (m : ℕ), m ≤ 2 → Integrable (TR.qf w T c m) := fun c m hm =>
    TR.integrable_qf w c (hI0 m (by omega)) (hI1 (m + 1) (by omega))

  have h0 : ∫ s : ℝ, (-I * ((s * iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ))
        * cexp (-(I * (s : ℂ) * (u : ℂ))) = dKT w T u := by
    unfold dKT
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [iteratedDeriv_zero]
    push_cast
    ring
  have s1 : ∫ s : ℝ, (-I * ((TR.qf w T 1 0 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * dKT w T u := by
    rw [← h0]
    exact TR.integral_deriv_mul_cexp
      (f := fun s : ℝ => -I * ((s * iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ))
      (f' := fun s : ℝ => -I * ((TR.qf w T 1 0 s : ℝ) : ℂ))
      (fun s => ((TR.hasDerivAt_mul_Phi w hT0 s).ofReal_comp).const_mul (-I))
      ((hI1 0 (by norm_num)).ofReal.const_mul (-I))
      ((hq 1 0 (by norm_num)).ofReal.const_mul (-I)) u
  have s2 : ∫ s : ℝ, (-I * ((TR.qf w T 2 1 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * dKT w T u) := by
    rw [← s1]
    exact TR.integral_qf_step w hT0 1 2 (by norm_num) 0 1 rfl (hq 1 0 (by norm_num))
      (hq 2 1 (by norm_num)) u
  have s3 : ∫ s : ℝ, (-I * ((TR.qf w T 3 2 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * (I * (u : ℂ) * dKT w T u)) := by
    rw [← s2]
    exact TR.integral_qf_step w hT0 2 3 (by norm_num) 1 2 rfl (hq 2 1 (by norm_num))
      (hq 3 2 (by norm_num)) u
  have e3 : ∫ s : ℝ, (-(I : ℂ)) * ((3 * iteratedDeriv 2 (Phi w T) s
        + s * iteratedDeriv 3 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = ∫ s : ℝ, (-I * ((TR.qf w T 3 2 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))) := rfl
  rw [e3, s3]
  linear_combination ((u : ℂ) ^ 3 * dKT w T u * (1 - I * I + I * I * I * I)) * I_mul_I

theorem norm_KT_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ‖KT w T u‖ ≤ C * Real.log T / (1 + |u|) ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  obtain ⟨T₁, hib⟩ := pow_mul_KT w
  refine ⟨4 * C, max T₀ T₁, fun T hT u => ?_⟩
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hi0, hb0⟩ := hC T hTT 0 0 (by norm_num) (by norm_num)
  obtain ⟨hi2, hb2⟩ := hC T hTT 0 2 (by norm_num) (by norm_num)
  have b0 : ‖KT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb0
    unfold KT
    refine TR.norm_integral_mul_cexp_le hi0 (fun s => ?_) u
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul, iteratedDeriv_zero]
  have b2 : |u| ^ 2 * ‖KT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb2
    have h := hib T hT1 2 le_rfl u
    have hn : |u| ^ 2 * ‖KT w T u‖ = ‖((u : ℂ) ^ 2) * KT w T u‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    refine TR.norm_integral_mul_cexp_le hi2 (fun s => ?_) u
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
  have h := TR.le_div_sq (abs_nonneg u) (norm_nonneg _) b0 b2
  calc ‖KT w T u‖ ≤ 4 * (C * Real.log T) / (1 + |u|) ^ 2 := h
    _ = 4 * C * Real.log T / (1 + |u|) ^ 2 := by ring

theorem norm_dKT_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ‖dKT w T u‖ ≤ C * Real.log T / (1 + |u|) ^ 3 := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  obtain ⟨T₁, hib⟩ := pow_mul_dKT w
  refine ⟨20 * C, max T₀ T₁, fun T hT u => ?_⟩
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hi0, hb0⟩ := hC T hTT 1 0 le_rfl (by norm_num)
  obtain ⟨hi2, hb2⟩ := hC T hTT 0 2 (by norm_num) (by norm_num)
  obtain ⟨hi3, hb3⟩ := hC T hTT 1 3 le_rfl le_rfl
  have b0 : ‖dKT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb0
    unfold dKT
    refine TR.norm_integral_mul_cexp_le hi0 (fun s => ?_) u
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_one, iteratedDeriv_zero]
  have b3 : |u| ^ 3 * ‖dKT w T u‖ ≤ 4 * (C * Real.log T) := by
    have h := hib T hT1 u
    have hn : |u| ^ 3 * ‖dKT w T u‖ = ‖((u : ℂ) ^ 3) * dKT w T u‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    have hg : Integrable (fun s : ℝ => 3 * (|s| ^ 0 * |iteratedDeriv 2 (Phi w T) s|)
        + |s| ^ 1 * |iteratedDeriv 3 (Phi w T) s|) := (hi2.const_mul 3).add hi3
    refine le_trans (TR.norm_integral_mul_cexp_le hg (fun s => ?_) u) ?_
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        pow_zero, one_mul, pow_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · rw [integral_add (hi2.const_mul 3) hi3, integral_const_mul]
      linarith
  have h := TR.le_div_cube (abs_nonneg u) (norm_nonneg _) b0 b3
  calc ‖dKT w T u‖ ≤ (4 * (C * Real.log T) + 4 * (4 * (C * Real.log T))) / (1 + |u|) ^ 3 := h
    _ = 20 * C * Real.log T / (1 + |u|) ^ 3 := by ring

theorem norm_G0_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ lam : ℝ,
    ‖G0 w T lam‖ ≤ C * Real.log T * T / (1 + T * |lam|) ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := norm_KT_le w
  refine ⟨C, max T₀ 1, fun T hT lam => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have h := hC T hTT (T * lam)
  rw [abs_mul, abs_of_pos hT0] at h
  rw [G0_eq_KT w hT0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  calc T * ‖KT w T (T * lam)‖ ≤ T * (C * Real.log T / (1 + T * |lam|) ^ 2) := by gcongr
    _ = C * Real.log T * T / (1 + T * |lam|) ^ 2 := by ring

theorem norm_dG0_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ lam : ℝ,
    ‖dG0 w T lam‖ ≤ C * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 := by
  obtain ⟨C, T₀, hC⟩ := norm_dKT_le w
  refine ⟨C, max T₀ 1, fun T hT lam => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have h := hC T hTT (T * lam)
  rw [abs_mul, abs_of_pos hT0] at h
  rw [dG0_eq_dKT w hT0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  calc T ^ 2 * ‖dKT w T (T * lam)‖ ≤ T ^ 2 * (C * Real.log T / (1 + T * |lam|) ^ 3) := by gcongr
    _ = C * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 := by ring

end BHB.M2
end
end Src_BHB_MainT2_Transform

section Src_BHB_MainT2_LinearAux1

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.Red

def psiL (u : ℝ) : ℝ := |u| / (1 + |u|) ^ 2

def nearSet (A : ℝ) : Finset ℕ := Finset.Icc ⌈A / 2⌉₊ ⌊3 * A / 2⌋₊

namespace LI

theorem log_one_add_bounds {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    ε / (1 + ε) ≤ Real.log (1 + ε) ∧ Real.log (1 + ε) ≤ ε := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  constructor
  · have h2 : 1 - (1 + ε)⁻¹ ≤ Real.log (1 + ε) := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

theorem abs_log_one_add_le {ε : ℝ} (hε : |ε| ≤ 1 / 2) : |Real.log (1 + ε)| ≤ 2 * |ε| := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  obtain ⟨h1, h2⟩ := log_one_add_bounds hε
  have h3 : -(2 * |ε|) ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ hpos]
    rcases abs_cases ε with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self ε, abs_nonneg ε]

theorem two_thirds_le_log_one_add {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    2 / 3 * ε ≤ Real.log (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  have h1 := (log_one_add_bounds (ε := ε) (by rw [abs_of_nonneg h0]; exact hε)).1
  have h3 : 2 / 3 * ε ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

theorem sub_log_one_add {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    0 ≤ ε - Real.log (1 + ε) ∧ ε - Real.log (1 + ε) ≤ 2 * ε ^ 2 := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  obtain ⟨h1, h2⟩ := log_one_add_bounds hε
  refine ⟨by linarith, ?_⟩
  have h3 : ε - ε / (1 + ε) ≤ 2 * ε ^ 2 := by
    have h4 : ε - ε / (1 + ε) = ε ^ 2 / (1 + ε) := by field_simp; ring
    rw [h4, div_le_iff₀ hpos]
    nlinarith [sq_nonneg ε]
  linarith

theorem inv_sqrt_one_add {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    |1 / Real.sqrt (1 + ε) - 1| ≤ 2 * |ε| ∧ 1 / Real.sqrt (1 + ε) ≤ 2 ∧
      0 ≤ 1 / Real.sqrt (1 + ε) := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  set s := Real.sqrt (1 + ε) with hs
  have hs2 : s ^ 2 = 1 + ε := Real.sq_sqrt hpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 / 2 ≤ s := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hspos : 0 < s := by linarith
  refine ⟨?_, ?_, by positivity⟩
  · have e1 : 1 / s - 1 = (1 - s) / s := by field_simp
    rw [e1, abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
    have e2 : |1 - s| * (1 + s) = |ε| := by
      rw [← abs_of_pos (show 0 < 1 + s by linarith), ← abs_mul,
        show (1 - s) * (1 + s) = -ε by nlinarith, abs_neg]
    have e3 : |1 - s| ≤ |1 - s| * (1 + s) := by
      nlinarith [abs_nonneg (1 - s)]
    nlinarith [abs_nonneg ε, abs_nonneg (1 - s)]
  · rw [div_le_iff₀ hspos]
    linarith

theorem psiL_le_quarter (u : ℝ) : psiL u ≤ 1 / 4 := by
  unfold psiL
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - |u|)]

theorem psiL_nonneg (u : ℝ) : 0 ≤ psiL u := by
  unfold psiL
  positivity

theorem psiL_le_inv {u : ℝ} (hu : u ≠ 0) : psiL u ≤ 1 / |u| := by
  unfold psiL
  have h0 : 0 < |u| := abs_pos.mpr hu
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith

theorem psi_ineq_one {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + 2 / 3 * u) ^ 2 ≤ 9 / 4 * (u / (1 + u) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + u) ^ 2 ≤ 9 / 4 * (1 + 2 / 3 * u) ^ 2 := by nlinarith
  nlinarith

theorem psi_ineq_two {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (1 + 2 / 3 * u) ^ 3 ≤ 27 / 8 * (u / (1 + u) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : u * (1 + u) ^ 2 ≤ (1 + u) ^ 3 := by nlinarith [sq_nonneg (1 + u)]
  have h2 : (1 + u) ^ 3 ≤ 27 / 8 * (1 + 2 / 3 * u) ^ 3 := by
    have : 27 / 8 * (1 + 2 / 3 * u) ^ 3 = (3 / 2 + u) ^ 3 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc u ^ 2 * (1 + u) ^ 2 = u * (u * (1 + u) ^ 2) := by ring
    _ ≤ u * (27 / 8 * (1 + 2 / 3 * u) ^ 3) := by
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hu
    _ = 27 / 8 * u * (1 + 2 / 3 * u) ^ 3 := by ring

theorem mem_nearSet {A : ℝ} (hA : 0 < A) {n : ℕ} :
    n ∈ nearSet A ↔ |(n : ℝ) - A| ≤ A / 2 := by
  unfold nearSet
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

theorem sum_comp_injOn_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (hinj : Set.InjOn d S)
    {φ : ℕ → ℝ} (hφ : ∀ j, 0 ≤ φ j) {c : ℝ} (hc : ∀ N, ∑ j ∈ Finset.range N, φ j ≤ c) :
    ∑ n ∈ S, φ (d n) ≤ c := by
  classical
  rw [← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ _)
    (fun j _ _ => hφ j)).trans (hc _)

theorem sum_le_quarter_add {S : Finset ℕ} {g : ℕ → ℝ} {d : ℕ → ℕ} {B : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hinj : Set.InjOn d S) (hB : ∀ n ∈ S, d n ≤ B) (h0 : ∀ n ∈ S, g n ≤ 1 / 4)
    (h1 : ∀ n ∈ S, 1 ≤ d n → g n ≤ c / (d n : ℝ)) :
    ∑ n ∈ S, g n ≤ 1 / 4 + c * (1 + Real.log (1 + B)) := by
  classical
  set h : ℕ → ℝ := fun i => if i = 0 then 1 / 4 else c / (i : ℝ) with hh
  have hh0 : ∀ i, 0 ≤ h i := by
    intro i
    rw [hh]
    simp only
    split_ifs
    · norm_num
    · positivity
  have step1 : ∑ n ∈ S, g n ≤ ∑ n ∈ S, h (d n) := by
    apply Finset.sum_le_sum
    intro n hn
    rw [hh]
    simp only
    split_ifs with hd
    · exact h0 n hn
    · exact h1 n hn (Nat.one_le_iff_ne_zero.mpr hd)
  have step2 : ∑ n ∈ S, h (d n) = ∑ i ∈ S.image d, h i := (Finset.sum_image hinj).symm
  have step3 : ∑ i ∈ S.image d, h i ≤ ∑ i ∈ Finset.range (B + 1), h i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn))
    · exact fun j _ _ => hh0 j
  have step4 : ∑ i ∈ Finset.range (B + 1), h i = 1 / 4 + c * (harmonic B : ℝ) := by
    rw [Finset.sum_range_succ', hh]
    simp only [if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    rw [add_comm, harmonic]
    push_cast
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  have step5 : (harmonic B : ℝ) ≤ 1 + Real.log (1 + B) := by
    refine (harmonic_le_one_add_log B).trans ?_
    have : Real.log (B : ℝ) ≤ Real.log (1 + B) := by
      rcases Nat.eq_zero_or_pos B with hB0 | hB0
      · subst hB0
        simp
      · exact Real.log_le_log (by exact_mod_cast hB0) (by linarith)
    linarith
  calc ∑ n ∈ S, g n ≤ ∑ i ∈ Finset.range (B + 1), h i := step1.trans (step2.le.trans step3)
    _ = 1 / 4 + c * (harmonic B : ℝ) := step4
    _ ≤ 1 / 4 + c * (1 + Real.log (1 + B)) := by
        have := mul_le_mul_of_nonneg_left step5 hc
        linarith

theorem sum_psiL_le {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A))
      ≤ 1 / 2 + 2 * A / T * (1 + Real.log (1 + A)) := by
  set g : ℕ → ℝ := fun n => psiL (T * (((n : ℝ) - A) / A)) with hg
  have hc : 0 ≤ A / T := by positivity
  have hAf : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA.le
  have hAf' : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A

  have hinv : ∀ n : ℕ, ∀ x : ℝ, 0 < x → x ≤ |(n : ℝ) - A| → g n ≤ A / T / x := by
    intro n x hx hxn
    have hne : (n : ℝ) - A ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hxn
      linarith
    have hu : T * (((n : ℝ) - A) / A) ≠ 0 :=
      mul_ne_zero hT.ne' (div_ne_zero hne hA.ne')
    refine (psiL_le_inv hu).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hT, abs_of_pos hA]
    have hpos : 0 < |(n : ℝ) - A| := abs_pos.mpr hne
    rw [div_le_div_iff₀ (by positivity) hx]
    have : A * x ≤ A * |(n : ℝ) - A| := mul_le_mul_of_nonneg_left hxn hA.le
    calc 1 * x = x * T * A / (T * A) := by field_simp
      _ ≤ A / T * (T * (|(n : ℝ) - A| / A)) := by
          rw [div_le_iff₀ (by positivity)]
          have e : A / T * (T * (|(n : ℝ) - A| / A)) * (T * A) = A * |(n : ℝ) - A| * T := by
            field_simp
          rw [e]
          nlinarith
  have hlogB : Real.log (1 + (⌊A / 2⌋₊ : ℝ)) ≤ Real.log (1 + A) := by
    apply Real.log_le_log (by positivity)
    have := Nat.floor_le (show 0 ≤ A / 2 by positivity)
    linarith

  have hlow : ∑ n ∈ (nearSet A).filter (fun n => n ≤ ⌊A⌋₊), g n
      ≤ 1 / 4 + A / T * (1 + Real.log (1 + (⌊A / 2⌋₊ : ℝ))) := by
    refine sum_le_quarter_add (d := fun n => ⌊A⌋₊ - n) hc ?_ ?_ ?_ ?_
    · intro n hn n' hn' hnn
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h3 := (abs_le.mp ((mem_nearSet hA).mp hn1)).1
      apply Nat.le_floor
      rw [Nat.cast_sub hn2]
      linarith
    · intro n _
      exact psiL_le_quarter _
    · intro n hn hd
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      apply hinv n
      · exact_mod_cast hd
      · rw [Nat.cast_sub hn2, abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
  have hhigh : ∑ n ∈ (nearSet A).filter (fun n => ¬ n ≤ ⌊A⌋₊), g n
      ≤ 1 / 4 + A / T * (1 + Real.log (1 + (⌊A / 2⌋₊ : ℝ))) := by
    refine sum_le_quarter_add (d := fun n => n - (⌊A⌋₊ + 1)) hc ?_ ?_ ?_ ?_
    · intro n hn n' hn' hnn
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h3 := (abs_le.mp ((mem_nearSet hA).mp hn1)).2
      have h4 : ⌊A⌋₊ + 1 ≤ n := by omega
      apply Nat.le_floor
      rw [Nat.cast_sub h4]
      push_cast
      linarith
    · intro n _
      exact psiL_le_quarter _
    · intro n hn hd
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h4 : ⌊A⌋₊ + 1 ≤ n := by omega
      apply hinv n
      · exact_mod_cast hd
      · rw [Nat.cast_sub h4]
        push_cast
        refine le_trans ?_ (le_abs_self _)
        linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (nearSet A) (fun n => n ≤ ⌊A⌋₊) g
  have hmul := mul_le_mul_of_nonneg_left hlogB hc
  have e : 2 * A / T * (1 + Real.log (1 + A)) = 2 * (A / T * (1 + Real.log (1 + A))) := by ring
  rw [← hsplit, e]
  nlinarith

theorem sum_inv_sq_shift_le {x₀ : ℝ} (hx : 0 < x₀) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (x₀ + j) ^ 2 ≤ 1 / x₀ ^ 2 + 1 / x₀ := by
  have key : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), 1 / (x₀ + j) ^ 2
      ≤ 1 / x₀ ^ 2 + 1 / x₀ - 1 / (x₀ + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 < x₀ + N := by positivity
      have h2 : 0 < x₀ + ((N + 1 : ℕ) : ℝ) := by positivity
      have h3 : 1 / (x₀ + ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ 1 / (x₀ + N) - 1 / (x₀ + ((N + 1 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        push_cast at h2
        nlinarith
      linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    have h1 := key N
    have h2 : 0 < 1 / (x₀ + N) := by positivity
    linarith

theorem sum_far_inv_sq_le {A : ℝ} (hA : 0 < A) (s : Finset ℤ) :
    ∑ n ∈ s, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A := by
  classical
  set Np : ℤ := ⌊3 * A / 2⌋ + 1 with hNp
  set Nm : ℤ := ⌈A / 2⌉ - 1 with hNm
  have hNp' : 3 * A / 2 < (Np : ℝ) := by
    rw [hNp]
    push_cast
    exact Int.lt_floor_add_one _
  have hNm' : (Nm : ℝ) < A / 2 := by
    rw [hNm]
    push_cast
    linarith [Int.ceil_lt_add_one (A / 2)]
  have hpt : ∀ n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
    intro n
    have hnn : 0 ≤ 1 / ((n : ℝ) - A) ^ 2 := by positivity
    have ha : 0 ≤ (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
      split_ifs
      · exact hnn
      · exact le_rfl
    have hb : 0 ≤ (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
      split_ifs
      · exact hnn
      · exact le_rfl
    by_cases hn : |(n : ℝ) - A| ≤ A / 2
    · rw [if_pos hn]
      linarith
    · rw [if_neg hn]
      rw [abs_le, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have h1 : (n : ℝ) < A / 2 := by linarith
        have h2 : n < ⌈A / 2⌉ := Int.lt_ceil.mpr h1
        have h3 : n ≤ Nm := by rw [hNm]; omega
        rw [if_pos h3]
        linarith
      · have h1 : 3 * A / 2 < (n : ℝ) := by linarith
        have h2 : ⌊3 * A / 2⌋ < n := Int.floor_lt.mpr h1
        have h3 : Np ≤ n := by rw [hNp]; omega
        rw [if_pos h3]
        linarith

  have hup : ∑ n ∈ s, (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0) ≤ 4 / A ^ 2 + 2 / A := by
    rw [← Finset.sum_filter]
    set x₀ : ℝ := (Np : ℝ) - A with hx₀
    have hx₀A : A / 2 < x₀ := by rw [hx₀]; linarith
    have hx₀pos : 0 < x₀ := by linarith
    have e : ∀ n ∈ s.filter (fun n => Np ≤ n),
        1 / ((n : ℝ) - A) ^ 2 = (fun j : ℕ => 1 / (x₀ + j) ^ 2) ((n - Np).toNat) := by
      intro n hn
      have h1 : Np ≤ n := (Finset.mem_filter.mp hn).2
      have h2 : (((n - Np).toNat : ℤ) : ℝ) = (n : ℝ) - Np := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only
      rw [show (((n - Np).toNat : ℕ) : ℝ) = (((n - Np).toNat : ℤ) : ℝ) by norm_cast, h2, hx₀]
      ring_nf
    rw [Finset.sum_congr rfl e]
    have hsum := sum_comp_injOn_le (s.filter (fun n => Np ≤ n)) (fun n => (n - Np).toNat)
      (φ := fun j : ℕ => 1 / (x₀ + j) ^ 2) (c := 1 / x₀ ^ 2 + 1 / x₀) ?_ (fun j => by positivity)
      (sum_inv_sq_shift_le hx₀pos)
    · refine hsum.trans ?_
      have h1 : 1 / x₀ ≤ 2 / A := by
        rw [div_le_div_iff₀ hx₀pos hA]
        linarith
      have h2 : 1 / x₀ ^ 2 ≤ 4 / A ^ 2 := by
        have : 1 / x₀ ^ 2 = (1 / x₀) ^ 2 := by rw [one_div, one_div, inv_pow]
        rw [this]
        have h3 : (1 / x₀) ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : (2 / A) ^ 2 = 4 / A ^ 2 := by rw [div_pow]; norm_num
        linarith
      linarith
    · intro n hn n' hn' hnn
      have h1 : Np ≤ n := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 : Np ≤ n' := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega

  have hlo : ∑ n ∈ s, (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) ≤ 4 / A ^ 2 + 2 / A := by
    rw [← Finset.sum_filter]
    set x₀ : ℝ := A - (Nm : ℝ) with hx₀
    have hx₀A : A / 2 < x₀ := by rw [hx₀]; linarith
    have hx₀pos : 0 < x₀ := by linarith
    have e : ∀ n ∈ s.filter (fun n => n ≤ Nm),
        1 / ((n : ℝ) - A) ^ 2 = (fun j : ℕ => 1 / (x₀ + j) ^ 2) ((Nm - n).toNat) := by
      intro n hn
      have h1 : n ≤ Nm := (Finset.mem_filter.mp hn).2
      have h2 : (((Nm - n).toNat : ℤ) : ℝ) = (Nm : ℝ) - n := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only
      rw [show (((Nm - n).toNat : ℕ) : ℝ) = (((Nm - n).toNat : ℤ) : ℝ) by norm_cast, h2, hx₀]
      ring_nf
    rw [Finset.sum_congr rfl e]
    have hsum := sum_comp_injOn_le (s.filter (fun n => n ≤ Nm)) (fun n => (Nm - n).toNat)
      (φ := fun j : ℕ => 1 / (x₀ + j) ^ 2) (c := 1 / x₀ ^ 2 + 1 / x₀) ?_ (fun j => by positivity)
      (sum_inv_sq_shift_le hx₀pos)
    · refine hsum.trans ?_
      have h1 : 1 / x₀ ≤ 2 / A := by
        rw [div_le_div_iff₀ hx₀pos hA]
        linarith
      have h2 : 1 / x₀ ^ 2 ≤ 4 / A ^ 2 := by
        have : 1 / x₀ ^ 2 = (1 / x₀) ^ 2 := by rw [one_div, one_div, inv_pow]
        rw [this]
        have h3 : (1 / x₀) ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : (2 / A) ^ 2 = 4 / A ^ 2 := by rw [div_pow]; norm_num
        linarith
      linarith
    · intro n hn n' hn' hnn
      have h1 : n ≤ Nm := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 : n' ≤ Nm := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
  calc ∑ n ∈ s, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ ∑ n ∈ s, ((if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0)) := Finset.sum_le_sum fun n _ => hpt n
    _ = ∑ n ∈ s, (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + ∑ n ∈ s, (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := Finset.sum_add_distrib
    _ ≤ (4 / A ^ 2 + 2 / A) + (4 / A ^ 2 + 2 / A) := add_le_add hup hlo
    _ ≤ 8 / A ^ 2 + 8 / A := by
        have : 0 ≤ 1 / A := by positivity
        have e1 : 2 / A = 2 * (1 / A) := by ring
        have e2 : 8 / A = 8 * (1 / A) := by ring
        have e3 : 4 / A ^ 2 = 4 * (1 / A ^ 2) := by ring
        have e4 : 8 / A ^ 2 = 8 * (1 / A ^ 2) := by ring
        rw [e1, e2, e3, e4]
        linarith

theorem far_nonneg (A : ℝ) (n : ℤ) :
    0 ≤ (if |(n : ℝ) - A| ≤ A / 2 then (0 : ℝ) else 1 / ((n : ℝ) - A) ^ 2) := by
  split_ifs
  · exact le_rfl
  · positivity

theorem tsum_far_inv_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) ∧
    ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A :=
  ⟨summable_of_sum_le (fun n => far_nonneg A n) (sum_far_inv_sq_le hA),
    Real.tsum_le_of_sum_le (fun n => far_nonneg A n) (sum_far_inv_sq_le hA)⟩

end LI

end BHB.M2
end
end Src_BHB_MainT2_LinearAux1

section Src_BHB_MainT2_LinearAux2

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2.LI

open BHB.Red

theorem log_two_le_log {T : ℝ} (hT : 3 ≤ T) : Real.log 2 ≤ Real.log T :=
  Real.log_le_log (by norm_num) (by linarith)

theorem log_two_Xtr_le {T : ℝ} (hT : 3 ≤ T) : Real.log (2 * Xtr T) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  rw [Real.log_mul (by norm_num) (Xtr_pos hT0).ne', log_Xtr hT0]
  have h1 := log_two_le_log hT
  have h2 := one_le_log hT
  linarith

theorem dco_le_three_log {T : ℝ} (hT : 3 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    dco (Xtr T) m ≤ 3 * Real.log T :=
  (dco_le_log_two_mul (Xtr_pos (by linarith)).le hm).trans (log_two_Xtr_le hT)

theorem Am_pos {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m) : 0 < Am k₁ k₂ m := by
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Am
  positivity

theorem k2_mul_Am {k₁ k₂ m : ℕ} (h2 : 1 ≤ k₂) : (k₂ : ℝ) * Am k₁ k₂ m = (m : ℝ) * k₁ := by
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  unfold Am
  field_simp

theorem Am_mem {T : ℝ} (hT : 3 ≤ T) {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h1T : (k₁ : ℝ) ≤ T)
    (h2 : 1 ≤ k₂) (h2T : (k₂ : ℝ) ≤ T) (hm : m ∈ Mrange (Xtr T)) :
    0 < Am k₁ k₂ m ∧ |Real.log (Am k₁ k₂ m)| ≤ 4 * Real.log T ∧
    Real.log (1 + Am k₁ k₂ m) ≤ 4 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hX := Xtr_pos hT0
  have hmX : (m : ℝ) ≤ 2 * Xtr T := mem_Mrange_le hX.le hm
  have a1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
  have a2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
  have a3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hL := one_le_log hT
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hmk : 1 ≤ (m : ℝ) * k₁ := by nlinarith
  have hmk' : (m : ℝ) * k₁ ≤ 2 * Xtr T * T :=
    mul_le_mul hmX h1T (by linarith) (by positivity)
  have hlow : 1 / T ≤ Am k₁ k₂ m := by
    unfold Am
    rw [div_le_div_iff₀ hT0 (by linarith)]
    nlinarith
  have hupp : Am k₁ k₂ m ≤ 2 * Xtr T * T := by
    unfold Am
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 2 * Xtr T * T := by positivity
    nlinarith
  have hl2 : Real.log (2 * Xtr T * T) = Real.log 2 + 5 / 2 * Real.log T := by
    rw [Real.log_mul (by positivity) hT0.ne', Real.log_mul (by norm_num) hX.ne', log_Xtr hT0]
    ring
  have h2L := log_two_le_log hT
  refine ⟨hA, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have h3 := Real.log_le_log (by positivity) hlow
      rw [one_div, Real.log_inv] at h3
      linarith
    · have h3 := Real.log_le_log hA hupp
      rw [hl2] at h3
      linarith
  · have hXT : 1 ≤ Xtr T * T := by nlinarith
    have h3 : 1 + Am k₁ k₂ m ≤ 3 * (Xtr T * T) := by nlinarith
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hX.ne' hT0.ne', log_Xtr hT0]
      at h4
    have h5 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith

theorem sum_Mrange_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) ≤ 3 * Real.log T ∧
    ((Mrange (Xtr T)).card : ℝ) ≤ 2 * Xtr T ∧
    ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 3 * Real.sqrt (Xtr T) := by
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hfl : (⌊2 * Xtr T⌋₊ : ℝ) ≤ 2 * Xtr T := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := harmonic_le_one_add_log ⌊2 * Xtr T⌋₊
    rw [harmonic_eq_sum_Icc] at h1
    push_cast at h1
    have e : ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 ⌊2 * Xtr T⌋₊, ((m : ℝ))⁻¹ := by
      unfold Mrange
      simp only [one_div]
    rw [e]
    refine h1.trans ?_
    have hN : 1 ≤ ⌊2 * Xtr T⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h2 : Real.log (⌊2 * Xtr T⌋₊ : ℝ) ≤ Real.log (2 * Xtr T) :=
      Real.log_le_log (by exact_mod_cast hN) hfl
    rw [Real.log_mul (by norm_num) hX.ne', log_Xtr hT0] at h2
    have h3 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h5 := Real.log_two_gt_d9
    linarith
  · unfold Mrange
    rw [Nat.card_Icc]
    simpa using hfl
  · have h1 := sum_Icc_inv_sqrt_le ⌊2 * Xtr T⌋₊
    unfold Mrange
    refine h1.trans ?_
    have h2 : Real.sqrt (⌊2 * Xtr T⌋₊ : ℝ) ≤ Real.sqrt (2 * Xtr T) := Real.sqrt_le_sqrt hfl
    have h3 : Real.sqrt (2 * Xtr T) = Real.sqrt 2 * Real.sqrt (Xtr T) :=
      Real.sqrt_mul (by norm_num) _
    have h4 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 := Real.sqrt_nonneg (Xtr T)
    nlinarith

theorem T1_eq {w : Weight} {T : ℝ} {k₁ k₂ m n : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    T1 w T k₁ k₂ m n
      = ((dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
          * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) : ℝ) : ℂ)
        * G0 w T (-Real.log ((n : ℝ) / Am k₁ k₂ m)) := by
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm
  have a4 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hlog : Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))
      = -Real.log ((n : ℝ) / Am k₁ k₂ m) := by
    rw [← Real.log_inv]
    congr 1
    unfold Am
    field_simp
  have hsqrt : Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂))
      = (k₂ : ℝ) * Am k₁ k₂ m * Real.sqrt ((n : ℝ) / Am k₁ k₂ m) := by
    have e : ((m : ℝ) * k₁) * ((n : ℝ) * k₂)
        = ((k₂ : ℝ) * Am k₁ k₂ m) ^ 2 * ((n : ℝ) / Am k₁ k₂ m) := by
      rw [hkA]
      unfold Am
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hc : dco (Xtr T) m * dco (Xtr T) n
        / ((k₂ : ℝ) * Am k₁ k₂ m * Real.sqrt ((n : ℝ) / Am k₁ k₂ m))
      = dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
        * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) := by
    have hd : dco (Xtr T) n = Real.log n * vcut ((n : ℝ) / Xtr T) := rfl
    rw [hd, div_mul_div_comm]
  unfold T1
  rw [hlog, hsqrt, hc]

theorem phi_lipschitz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    |Real.log A| ≤ 4 * Real.log T → ∀ n : ℕ, |(n : ℝ) - A| ≤ A / 2 →
      |Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / A)
          - Real.log A * vcut (A / Xtr T)| ≤ C * Real.log T * (|(n : ℝ) - A| / A) := by
  obtain ⟨Cw, hCw0, hCw⟩ := wcut_lipschitz
  refine ⟨12 + 16 * Cw, 3, fun T hT A hA hlA n hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hL0 : 0 ≤ Real.log T := by linarith
  have hX : 0 < Xtr T := Xtr_pos hT0
  set ε : ℝ := ((n : ℝ) - A) / A with hε
  have hεabs : |ε| = |(n : ℝ) - A| / A := by rw [hε, abs_div, abs_of_pos hA]
  have hε2 : |ε| ≤ 1 / 2 := by
    rw [hεabs, div_le_iff₀ hA]
    linarith
  have hnA : (n : ℝ) / A = 1 + ε := by
    rw [hε]
    field_simp
    ring
  have hn0 : (0 : ℝ) < n := by
    have := (abs_le.mp hn).1
    linarith
  have hlogn : Real.log n = Real.log A + Real.log (1 + ε) := by
    rw [← hnA, Real.log_div hn0.ne' hA.ne']
    ring
  have hl1 : |Real.log (1 + ε)| ≤ 2 * |ε| := abs_log_one_add_le hε2
  obtain ⟨hs1, hs2, hs0⟩ := inv_sqrt_one_add hε2
  have hv : |vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)| ≤ Cw * (2 * |ε|) := by
    unfold vcut
    refine (hCw _ _).trans ?_
    have e : Real.log ((n : ℝ) / Xtr T) - Real.log (A / Xtr T) = Real.log (1 + ε) := by
      rw [Real.log_div hn0.ne' hX.ne', Real.log_div hA.ne' hX.ne', hlogn]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hl1 hCw0
  have hv1a : |vcut ((n : ℝ) / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  have hv0a : |vcut (A / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  rw [← hεabs, hnA, hlogn]
  have e : (Real.log A + Real.log (1 + ε)) * vcut ((n : ℝ) / Xtr T) / Real.sqrt (1 + ε)
        - Real.log A * vcut (A / Xtr T)
      = Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε))
        + Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)) * (1 / Real.sqrt (1 + ε))
        + Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1) := by
    ring
  rw [e]
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have b1 : |Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε))|
      ≤ 2 * |ε| * 1 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul hl1 hv1a (abs_nonneg _) (by positivity)) hs2 hs0
      (by positivity)
  have b2 : |Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T))
      * (1 / Real.sqrt (1 + ε))| ≤ 4 * Real.log T * (Cw * (2 * |ε|)) * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul hlA hv (abs_nonneg _) (by positivity)) hs2 hs0
      (by positivity)
  have b3 : |Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1)|
      ≤ 4 * Real.log T * 1 * (2 * |ε|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hlA hv0a (abs_nonneg _) (by positivity)) hs1 (abs_nonneg _)
      (by positivity)
  have b0 := abs_add_three
    (Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε)))
    (Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)) * (1 / Real.sqrt (1 + ε)))
    (Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1))
  have h4 : |ε| ≤ Real.log T * |ε| := by nlinarith
  have h5 : 0 ≤ Cw * (Real.log T * |ε|) := by positivity
  nlinarith

theorem G0_log_sub_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ C * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 ∧
    ‖G0 w T (-Real.log (1 + ε))‖ ≤ C * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  obtain ⟨C₂, T₂, h₂⟩ := norm_dG0_le w
  refine ⟨|C₁| + 2 * |C₂|, max (max T₁ T₂) 3, fun T hT ε hε => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hεb := abs_le.mp hε
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hden : 0 < 1 + 2 / 3 * T * |ε| := by positivity
  have hfar : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| → 1 + 2 / 3 * T * |ε| ≤ 1 + T * |lam| := by
    intro lam h
    have := mul_le_mul_of_nonneg_left h hT0.le
    linarith
  have hG : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| →
      ‖G0 w T lam‖ ≤ |C₁| * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 := by
    intro lam h
    refine (h₁ T hT1 lam).trans ?_
    have hnum : C₁ * Real.log T * T ≤ |C₁| * Real.log T * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le
    have hnum0 : 0 ≤ |C₁| * Real.log T * T := by positivity
    calc C₁ * Real.log T * T / (1 + T * |lam|) ^ 2
        ≤ |C₁| * Real.log T * T / (1 + T * |lam|) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |C₁| * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hden.le (hfar lam h) 2)
  have hdG : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| →
      ‖dG0 w T lam‖ ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by
    intro lam h
    refine (h₂ T hT2 lam).trans ?_
    have hnum : C₂ * Real.log T * T ^ 2 ≤ |C₂| * Real.log T * T ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hL0)
        (by positivity)
    have hnum0 : 0 ≤ |C₂| * Real.log T * T ^ 2 := by positivity
    calc C₂ * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hden.le (hfar lam h) 3)
  obtain ⟨hlb, hub⟩ := log_one_add_bounds hε
  obtain ⟨hs0, hs2⟩ := sub_log_one_add hε
  have hlogfar : 2 / 3 * |ε| ≤ |-Real.log (1 + ε)| := by
    rw [abs_neg]
    rcases le_total 0 ε with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (two_thirds_le_log_one_add h0 hεb.2).trans (le_abs_self _)
    · rw [abs_of_nonpos h0]
      have h1 : Real.log (1 + ε) ≤ 0 := by linarith
      rw [abs_of_nonpos h1]
      linarith
  constructor
  · have hmvt : ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3
          * ‖-Real.log (1 + ε) - (-ε)‖ := by
      rcases le_total 0 ε with h0 | h0
      · have hs : Convex ℝ (Set.Iic (-(2 / 3 * ε))) := convex_Iic _
        refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G0 w T) (f' := dG0 w T)
          (fun x _ => (hasDerivAt_G0 w hT0 x).hasDerivWithinAt) (fun x hx => hdG x ?_) ?_ ?_
        · have hx' : x ≤ -(2 / 3 * ε) := hx
          rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]
          linarith
        · show -ε ≤ -(2 / 3 * ε)
          linarith
        · show -Real.log (1 + ε) ≤ -(2 / 3 * ε)
          have := two_thirds_le_log_one_add h0 hεb.2
          linarith
      · have hs : Convex ℝ (Set.Ici (2 / 3 * (-ε))) := convex_Ici _
        refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G0 w T) (f' := dG0 w T)
          (fun x _ => (hasDerivAt_G0 w hT0 x).hasDerivWithinAt) (fun x hx => hdG x ?_) ?_ ?_
        · have hx' : 2 / 3 * (-ε) ≤ x := hx
          rw [abs_of_nonpos h0, abs_of_nonneg (by linarith)]
          linarith
        · show 2 / 3 * (-ε) ≤ -ε
          linarith
        · show 2 / 3 * (-ε) ≤ -Real.log (1 + ε)
          linarith
    refine hmvt.trans ?_
    have hnorm : ‖-Real.log (1 + ε) - (-ε)‖ ≤ 2 * ε ^ 2 := by
      rw [Real.norm_eq_abs, show -Real.log (1 + ε) - (-ε) = ε - Real.log (1 + ε) by ring,
        abs_of_nonneg hs0]
      exact hs2
    have hD3 : 0 < (1 + 2 / 3 * T * |ε|) ^ 3 := by positivity
    calc |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 * ‖-Real.log (1 + ε) - (-ε)‖
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 * (2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (2 * |C₂|) * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by ring
      _ ≤ (|C₁| + 2 * |C₂|) * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by
          apply div_le_div_of_nonneg_right _ hD3.le
          have h6 : 0 ≤ |C₁| * (Real.log T * T ^ 2 * ε ^ 2) := by positivity
          nlinarith
  · refine (hG _ hlogfar).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h6 : 0 ≤ |C₂| * (Real.log T * T) := by positivity
    nlinarith

end BHB.M2.LI
end
end Src_BHB_MainT2_LinearAux2

section Src_BHB_MainT2_LinearAux3

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2.LI

open BHB.Red

theorem T1_sub_T2_core {T L Cφ Cg d K φε la v ε : ℝ} {G1 G2 : ℂ} (hT : 0 < T) (hL : 1 ≤ L)
    (hd0 : 0 ≤ d) (hd : d ≤ 3 * L) (hK : 0 < K)
    (hφ : |φε - la * v| ≤ Cφ * L * |ε|) (hφ0 : |la * v| ≤ 4 * L)
    (hG1 : ‖G1 - G2‖ ≤ Cg * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3)
    (hG2 : ‖G1‖ ≤ Cg * L * T / (1 + 2 / 3 * T * |ε|) ^ 2) :
    ‖((d / K * φε : ℝ) : ℂ) * G1 - ((d * la * v / K : ℝ) : ℂ) * G2‖
      ≤ 3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)) * L ^ 3 / K * psiL (T * ε) := by
  have hL0 : 0 ≤ L := by linarith
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hu : 0 ≤ T * |ε| := by positivity
  have hψ : psiL (T * ε) = T * |ε| / (1 + T * |ε|) ^ 2 := by
    unfold psiL
    rw [abs_mul, abs_of_pos hT]
  have hψ0 : 0 ≤ psiL (T * ε) := psiL_nonneg _
  have i1 := psi_ineq_one hu
  have i2 := psi_ineq_two hu
  rw [← hψ, show 1 + 2 / 3 * (T * |ε|) = 1 + 2 / 3 * T * |ε| by ring] at i1 i2
  have hD : 0 < 1 + 2 / 3 * T * |ε| := by positivity
  have B1 : |φε - la * v| * ‖G1‖ ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε)) := by
    have s1 : |φε - la * v| ≤ |Cφ| * L * |ε| :=
      hφ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hε0)
    have s2 : ‖G1‖ ≤ |Cg| * L * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
      hG2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hT.le)
        (by positivity))
    calc |φε - la * v| * ‖G1‖
        ≤ (|Cφ| * L * |ε|) * (|Cg| * L * T / (1 + 2 / 3 * T * |ε|) ^ 2) :=
          mul_le_mul s1 s2 (norm_nonneg _) (by positivity)
      _ = |Cφ| * |Cg| * L ^ 2 * (T * |ε| / (1 + 2 / 3 * T * |ε|) ^ 2) := by ring
      _ ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε)) :=
          mul_le_mul_of_nonneg_left i1 (by positivity)
  have B2 : |la * v| * ‖G1 - G2‖ ≤ 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) := by
    have s2 : ‖G1 - G2‖ ≤ |Cg| * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 :=
      hG1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) (by positivity)) (by positivity))
        (by positivity))
    calc |la * v| * ‖G1 - G2‖
        ≤ (4 * L) * (|Cg| * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3) :=
          mul_le_mul hφ0 s2 (norm_nonneg _) (by positivity)
      _ = 4 * |Cg| * L ^ 2 * ((T * |ε|) ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3) := by
          rw [mul_pow, sq_abs]
          ring
      _ ≤ 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) :=
          mul_le_mul_of_nonneg_left i2 (by positivity)
  have hid : ((d / K * φε : ℝ) : ℂ) * G1 - ((d * la * v / K : ℝ) : ℂ) * G2
      = ((d / K : ℝ) : ℂ) * (((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)) := by
    push_cast
    ring
  have hdK : 0 ≤ d / K := by positivity
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdK]
  have hin : ‖((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)‖
      ≤ |φε - la * v| * ‖G1‖ + |la * v| * ‖G1 - G2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hdK' : d / K ≤ 3 * L / K := div_le_div_of_nonneg_right hd hK.le
  have hsum0 : 0 ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε))
      + 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) := by positivity
  calc d / K * ‖((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)‖
      ≤ 3 * L / K * (|Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε))
          + 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε))) :=
        mul_le_mul hdK' (hin.trans (add_le_add B1 B2)) (norm_nonneg _) (by positivity)
    _ = 3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)) * L ^ 3 / K * psiL (T * ε) := by
        ring

theorem T1_sub_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T), ∀ n ∈ nearSet (Am k₁ k₂ m),
      ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * Real.log T ^ 3 / ((k₂ : ℝ) * Am k₁ k₂ m)
          * psiL (T * (((n : ℝ) - Am k₁ k₂ m) / Am k₁ k₂ m)) := by
  obtain ⟨Cφ, Tφ, hφ⟩ := phi_lipschitz
  obtain ⟨Cg, Tg, hg⟩ := G0_log_sub_le w
  refine ⟨3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)), max (max Tφ Tg) 3, ?_⟩
  intro T hT k₁ k₂ h1 h1T h2 h2T m hm n hn
  have hTφ : Tφ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTg : Tg ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  obtain ⟨hA, hlA, -⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hnear := (mem_nearSet hA).mp hn
  have hn0 : (0 : ℝ) < n := by
    have := (abs_le.mp hnear).1
    linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  rw [T1_eq h1 h2 hm1 hn1]
  unfold T2

  generalize Am k₁ k₂ m = A at *
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((n : ℝ) - A) / A := ⟨_, rfl⟩
  have hεabs : |ε| = |(n : ℝ) - A| / A := by rw [hε, abs_div, abs_of_pos hA]
  have hε2 : |ε| ≤ 1 / 2 := by
    rw [hεabs, div_le_iff₀ hA]
    linarith
  have hnA : (n : ℝ) / A = 1 + ε := by
    rw [hε]
    field_simp
    ring
  have hAn : (A - ((n : ℤ) : ℝ)) / A = -ε := by
    rw [hε]
    push_cast
    field_simp
    ring
  obtain ⟨hg1, hg2⟩ := hg T hTg ε hε2
  have hφ' := hφ T hTφ A hA hlA n hnear
  rw [hnA, ← hεabs] at hφ'
  have hv0a : |vcut (A / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  have hφ0 : |Real.log A * vcut (A / Xtr T)| ≤ 4 * Real.log T := by
    rw [abs_mul]
    calc |Real.log A| * |vcut (A / Xtr T)| ≤ 4 * Real.log T * 1 :=
          mul_le_mul hlA hv0a (abs_nonneg _) (by linarith)
      _ = 4 * Real.log T := by ring
  rw [hnA, hAn, ← hε]
  exact T1_sub_T2_core hT0 hL (dco_nonneg _ _) (dco_le_three_log hT3 hm) (by positivity)
    hφ' hφ0 hg1 hg2

theorem sum_near_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ nearSet (Am k₁ k₂ m), ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
  obtain ⟨C, T₀, h⟩ := T1_sub_T2_le w
  refine ⟨10 * |C|, max T₀ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT0' : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hA, hlA, hlA1⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hpt := h T hT0' k₁ k₂ h1 h1T h2 h2T m hm
  have hsum := sum_psiL_le hT0 hA
  generalize Am k₁ k₂ m = A at *
  have hcoef : 0 ≤ |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A) := by positivity
  have hlog1 : 0 ≤ 1 + Real.log (1 + A) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + A by linarith)
    linarith
  calc ∑ n ∈ nearSet A, ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
      ≤ ∑ n ∈ nearSet A, |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * psiL (T * (((n : ℝ) - A) / A)) := by
        apply Finset.sum_le_sum
        intro n hn
        refine (hpt n hn).trans (mul_le_mul_of_nonneg_right ?_ (psiL_nonneg _))
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
    _ = |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A)) := by
        rw [Finset.mul_sum]
    _ ≤ |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * (1 / 2 + 2 * A / T * (1 + Real.log (1 + A))) :=
        mul_le_mul_of_nonneg_left hsum hcoef
    _ = |C| * Real.log T ^ 3 / ((m : ℝ) * k₁) * (1 / 2)
          + |C| * Real.log T ^ 3 * 2 / ((k₂ : ℝ) * T) * (1 + Real.log (1 + A)) := by
        rw [← hkA]
        field_simp
    _ ≤ |C| * Real.log T ^ 3 / ((m : ℝ) * k₁) * 10
          + |C| * Real.log T ^ 3 * 2 / ((k₂ : ℝ) * T) * (5 * Real.log T) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 10 * |C| * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
        ring

theorem sum_far_T1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
        ≤ C * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨324 * |C₁|, max T₁ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hX := Xtr_pos hT0
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hS : 0 < Real.sqrt ((m : ℝ) * k₁ * k₂) := Real.sqrt_pos.mpr (by positivity)
  have hdm0 := dco_nonneg (Xtr T) m
  have hdm := dco_le_three_log hT3 hm

  have hpt : ∀ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      ‖T1 w T k₁ k₂ m n‖ ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        * (dco (Xtr T) n / Real.sqrt n) := by
    intro n hn
    obtain ⟨hnM, hnfar⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnM).1
    have a4 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr a4
    have hdn0 := dco_nonneg (Xtr T) n
    rw [mem_nearSet hA, not_le] at hnfar
    have hlam : 1 / 3 ≤ |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))| := by
      have e : ((m : ℝ) * k₁) / ((n : ℝ) * k₂) = Am k₁ k₂ m / n := by
        unfold Am
        field_simp
      rw [e]
      rcases lt_abs.mp hnfar with h | h
      ·
        have h3 : Am k₁ k₂ m / n ≤ 2 / 3 := by
          rw [div_le_iff₀ a4]
          linarith
        have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < (n : ℝ) / Am k₁ k₂ m by positivity)
        rw [inv_div] at h4
        have h5 : Real.log (Am k₁ k₂ m / n) = -Real.log ((n : ℝ) / Am k₁ k₂ m) := by
          rw [← Real.log_inv, inv_div]
        have h6 := neg_le_abs (Real.log (Am k₁ k₂ m / n))
        rw [h5] at h6 ⊢
        rw [neg_neg] at h6
        linarith
      ·
        have h3 : (n : ℝ) / Am k₁ k₂ m ≤ 1 / 2 := by
          rw [div_le_iff₀ hA]
          linarith
        have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < Am k₁ k₂ m / (n : ℝ) by positivity)
        rw [inv_div] at h4
        have h6 := le_abs_self (Real.log (Am k₁ k₂ m / n))
        linarith
    have hG : ‖G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))‖
        ≤ 9 * |C₁| * Real.log T / T := by
      refine (h₁ T hT1 _).trans ?_
      have h7 : T / 3 ≤ 1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))| := by
        have := mul_le_mul_of_nonneg_left hlam hT0.le
        linarith
      have hnum : C₁ * Real.log T * T ≤ |C₁| * Real.log T * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le
      have hnum0 : 0 ≤ |C₁| * Real.log T * T := by positivity
      calc C₁ * Real.log T * T / (1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))|) ^ 2
          ≤ |C₁| * Real.log T * T
              / (1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))|) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ |C₁| * Real.log T * T / (T / 3) ^ 2 :=
            div_le_div_of_nonneg_left hnum0 (by positivity)
              (pow_le_pow_left₀ (by positivity) h7 2)
        _ = 9 * |C₁| * Real.log T / T := by
            field_simp
            ring
    have hs : Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂))
        = Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    unfold T1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs,
      abs_of_nonneg (by positivity)]
    calc dco (Xtr T) m * dco (Xtr T) n / (Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n)
          * ‖G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))‖
        ≤ 3 * Real.log T * dco (Xtr T) n / (Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n)
          * (9 * |C₁| * Real.log T / T) := by
          apply mul_le_mul _ hG (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdm hdn0) (by positivity)
      _ = 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * (dco (Xtr T) n / Real.sqrt n) := by
          field_simp
          ring
  have hc0 : 0 ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
    positivity
  have hsumd : ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      dco (Xtr T) n / Real.sqrt n ≤ 12 * Real.sqrt (Xtr T) * Real.log T := by
    have s1 : ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
        dco (Xtr T) n / Real.sqrt n ≤ ∑ n ∈ Mrange (Xtr T), dco (Xtr T) n / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => div_nonneg (dco_nonneg _ _) (Real.sqrt_nonneg _))
    have s2 := sum_dco_div_sqrt_le hX1
    have s3 := log_two_Xtr_le hT3
    have s4 : 4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)
        ≤ 4 * Real.sqrt (Xtr T) * (3 * Real.log T) :=
      mul_le_mul_of_nonneg_left s3 (by positivity)
    linarith
  calc ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
      ≤ ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
          27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
            * (dco (Xtr T) n / Real.sqrt n) := Finset.sum_le_sum hpt
    _ = 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
            dco (Xtr T) n / Real.sqrt n := by
        rw [Finset.mul_sum]
    _ ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * (12 * Real.sqrt (Xtr T) * Real.log T) := mul_le_mul_of_nonneg_left hsumd hc0
    _ = 324 * |C₁| * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
        ring

theorem finite_near (A : ℝ) : {n : ℤ | |(n : ℝ) - A| ≤ A / 2}.Finite := by
  refine (Set.finite_Icc ⌊A / 2⌋ ⌈3 * A / 2⌉).subset ?_
  intro n hn
  have h := abs_le.mp (show |(n : ℝ) - A| ≤ A / 2 from hn)
  constructor
  · have h1 : ((⌊A / 2⌋ : ℤ) : ℝ) ≤ n := (Int.floor_le _).trans (by linarith)
    exact_mod_cast h1
  · have h1 : (n : ℝ) ≤ ((⌈3 * A / 2⌉ : ℤ) : ℝ) := le_trans (by linarith) (Int.le_ceil _)
    exact_mod_cast h1

theorem norm_G0_far_le {w : Weight} {T K A : ℝ} (hT : 0 < T) (hK0 : 0 ≤ K)
    (hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ K / (1 + T * |lam|) ^ 2) (hA : 0 < A) {x : ℝ}
    (hx : x ≠ A) :
    ‖G0 w T ((A - x) / A)‖ ≤ K * A ^ 2 / T ^ 2 * (1 / (x - A) ^ 2) := by
  refine (hK _).trans ?_
  have hne : x - A ≠ 0 := sub_ne_zero.mpr hx
  have hxA : 0 < |x - A| := abs_pos.mpr hne
  have e : |(A - x) / A| = |x - A| / A := by rw [abs_div, abs_of_pos hA, abs_sub_comm]
  rw [e]
  have h1 : 0 < T * (|x - A| / A) := by positivity
  have h2 : K * A ^ 2 / T ^ 2 * (1 / (x - A) ^ 2) = K / (T * (|x - A| / A)) ^ 2 := by
    rw [mul_pow, div_pow, sq_abs]
    field_simp
  rw [h2]
  exact div_le_div_of_nonneg_left hK0 (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 2)

theorem T2_far_le {w : Weight} {T K : ℝ} (hT : 0 < T) (hK0 : 0 ≤ K)
    (hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ K / (1 + T * |lam|) ^ 2) {k₁ k₂ m : ℕ}
    (hA : 0 < Am k₁ k₂ m) (n : ℤ) :
    (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
      ≤ |dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
            / ((k₂ : ℝ) * Am k₁ k₂ m)| * (K * Am k₁ k₂ m ^ 2 / T ^ 2)
          * (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else 1 / ((n : ℝ) - Am k₁ k₂ m) ^ 2) := by
  by_cases hn : |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2
  · rw [if_pos hn, if_pos hn, mul_zero]
  · rw [if_neg hn, if_neg hn]
    have hne : (n : ℝ) ≠ Am k₁ k₂ m := by
      intro h0
      apply hn
      rw [h0, sub_self, abs_zero]
      linarith
    unfold T2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_G0_far_le hT hK0 hK hA hne) (abs_nonneg _)).trans
      (le_of_eq ?_)
    ring

theorem summable_T2 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    1 ≤ m → Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖) := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨max T₁ 1, fun T hT k₁ k₂ m h1 h2 hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm
  have hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ |C₁ * Real.log T * T| / (1 + T * |lam|) ^ 2 :=
    fun lam => (h₁ T hT1 lam).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  obtain ⟨hsum, -⟩ := tsum_far_inv_sq_le hA
  have hpt := T2_far_le (k₁ := k₁) (k₂ := k₂) (m := m) hT0 (abs_nonneg _) hK hA
  refine Summable.of_norm_bounded_eventually (hsum.mul_left
    (|dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
        / ((k₂ : ℝ) * Am k₁ k₂ m)| * (|C₁ * Real.log T * T| * Am k₁ k₂ m ^ 2 / T ^ 2))) ?_
  rw [Filter.eventually_cofinite]
  refine (finite_near (Am k₁ k₂ m)).subset ?_
  intro n hn
  by_contra hfar
  have hfar' : ¬ |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 := hfar
  apply hn
  have h := hpt n
  rw [if_neg hfar', if_neg hfar'] at h
  show ‖‖T2 w T k₁ k₂ m n‖‖ ≤ _ * (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
    else 1 / ((n : ℝ) - Am k₁ k₂ m) ^ 2)
  rw [norm_norm, if_neg hfar']
  exact h

theorem tsum_far_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
        ≤ C * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨96 * |C₁|, max T₁ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hA, hlA, -⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hK0 : 0 ≤ |C₁| * Real.log T * T := by positivity
  have hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ |C₁| * Real.log T * T / (1 + T * |lam|) ^ 2 :=
    fun lam => (h₁ T hT1 lam).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le)
      (by positivity))
  obtain ⟨hsum, htsum⟩ := tsum_far_inv_sq_le hA
  have hpt := T2_far_le (k₁ := k₁) (k₂ := k₂) (m := m) hT0 hK0 hK hA
  have hdm0 := dco_nonneg (Xtr T) m
  have hdm := dco_le_three_log hT3 hm
  have hv0 := vcut_nonneg (Am k₁ k₂ m / Xtr T)
  have hv1 := vcut_le_one (Am k₁ k₂ m / Xtr T)
  have hcoef : |dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      / ((k₂ : ℝ) * Am k₁ k₂ m)| ≤ 12 * Real.log T ^ 2 / ((k₂ : ℝ) * Am k₁ k₂ m) := by
    rw [abs_div, abs_of_pos (show 0 < (k₂ : ℝ) * Am k₁ k₂ m by positivity), abs_mul, abs_mul,
      abs_of_nonneg hdm0, abs_of_nonneg hv0]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc dco (Xtr T) m * |Real.log (Am k₁ k₂ m)| * vcut (Am k₁ k₂ m / Xtr T)
        ≤ 3 * Real.log T * (4 * Real.log T) * 1 :=
          mul_le_mul (mul_le_mul hdm hlA (abs_nonneg _) (by positivity)) hv1 hv0
            (by positivity)
      _ = 12 * Real.log T ^ 2 := by ring
  have hfar0 : ∀ n : ℤ, 0 ≤ (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then (0 : ℝ)
      else ‖T2 w T k₁ k₂ m n‖) := by
    intro n
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hfar_sum := far_nonneg (Am k₁ k₂ m)
  generalize Am k₁ k₂ m = A at *
  have htsum0 : 0 ≤ ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then (0 : ℝ)
      else 1 / ((n : ℝ) - A) ^ 2) := tsum_nonneg hfar_sum
  calc ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
      ≤ ∑' n : ℤ, |dco (Xtr T) m * Real.log A * vcut (A / Xtr T) / ((k₂ : ℝ) * A)|
          * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) :=
        Summable.tsum_le_tsum hpt
          (Summable.of_nonneg_of_le hfar0 hpt (hsum.mul_left _)) (hsum.mul_left _)
    _ = |dco (Xtr T) m * Real.log A * vcut (A / Xtr T) / ((k₂ : ℝ) * A)|
          * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) :=
        tsum_mul_left
    _ ≤ 12 * Real.log T ^ 2 / ((k₂ : ℝ) * A) * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * (8 / A ^ 2 + 8 / A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) htsum htsum0
          (by positivity)
    _ = 96 * |C₁| * Real.log T ^ 3 * (1 / ((k₂ : ℝ) * A) + 1 / (k₂ : ℝ)) / T := by
        field_simp
        ring
    _ = 96 * |C₁| * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by
        rw [hkA]

end BHB.M2.LI
end
end Src_BHB_MainT2_LinearAux3

section Src_BHB_MainT2_Linear

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.Red

theorem psiL_le_quarter (u : ℝ) : psiL u ≤ 1 / 4 := LI.psiL_le_quarter u

theorem psiL_le_inv {u : ℝ} (hu : u ≠ 0) : psiL u ≤ 1 / |u| := LI.psiL_le_inv hu

theorem mem_nearSet {A : ℝ} (hA : 0 < A) {n : ℕ} :
    n ∈ nearSet A ↔ |(n : ℝ) - A| ≤ A / 2 := LI.mem_nearSet hA

theorem Am_mem {T : ℝ} (hT : 3 ≤ T) {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h1T : (k₁ : ℝ) ≤ T)
    (h2 : 1 ≤ k₂) (h2T : (k₂ : ℝ) ≤ T) (hm : m ∈ Mrange (Xtr T)) :
    0 < Am k₁ k₂ m ∧ |Real.log (Am k₁ k₂ m)| ≤ 4 * Real.log T ∧
    Real.log (1 + Am k₁ k₂ m) ≤ 4 * Real.log T :=
  LI.Am_mem hT h1 h1T h2 h2T hm

theorem dco_le_three_log {T : ℝ} (hT : 3 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    dco (Xtr T) m ≤ 3 * Real.log T :=
  LI.dco_le_three_log hT hm

theorem T1_eq {w : Weight} {T : ℝ} {k₁ k₂ m n : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    T1 w T k₁ k₂ m n
      = ((dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
          * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) : ℝ) : ℂ)
        * G0 w T (-Real.log ((n : ℝ) / Am k₁ k₂ m)) :=
  LI.T1_eq h1 h2 hm hn

theorem phi_lipschitz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    |Real.log A| ≤ 4 * Real.log T → ∀ n : ℕ, |(n : ℝ) - A| ≤ A / 2 →
      |Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / A)
          - Real.log A * vcut (A / Xtr T)| ≤ C * Real.log T * (|(n : ℝ) - A| / A) :=
  LI.phi_lipschitz

theorem G0_log_sub_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ C * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 ∧
    ‖G0 w T (-Real.log (1 + ε))‖ ≤ C * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
  LI.G0_log_sub_le w

theorem T1_sub_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T), ∀ n ∈ nearSet (Am k₁ k₂ m),
      ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * Real.log T ^ 3 / ((k₂ : ℝ) * Am k₁ k₂ m)
          * psiL (T * (((n : ℝ) - Am k₁ k₂ m) / Am k₁ k₂ m)) :=
  LI.T1_sub_T2_le w

theorem sum_psiL_le {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A))
      ≤ 1 / 2 + 2 * A / T * (1 + Real.log (1 + A)) :=
  LI.sum_psiL_le hT hA

theorem sum_near_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ nearSet (Am k₁ k₂ m), ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) :=
  LI.sum_near_le w

theorem sum_far_T1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
        ≤ C * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) :=
  LI.sum_far_T1_le w

theorem tsum_far_inv_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) ∧
    ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A :=
  LI.tsum_far_inv_sq_le hA

theorem summable_T2 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    1 ≤ m → Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖) :=
  LI.summable_T2 w

theorem tsum_far_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
        ≤ C * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T :=
  LI.tsum_far_T2_le w

namespace LI

theorem T1_eq_zero_of_notMem (w : Weight) {T : ℝ} (hT : 0 < T) (k₁ k₂ m : ℕ) {n : ℕ}
    (hn : n ∉ Mrange (Xtr T)) : T1 w T k₁ k₂ m n = 0 := by
  unfold T1
  rw [dco_eq_zero_of_notMem (Xtr_pos hT) hn]
  simp

theorem sum_T1_split (w : Weight) {T : ℝ} (hT : 0 < T) (k₁ k₂ m : ℕ) (A : ℝ) :
    ∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n
      = ∑ n ∈ nearSet A, T1 w T k₁ k₂ m n
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet A), T1 w T k₁ k₂ m n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Mrange (Xtr T)) (fun n => n ∈ nearSet A)]
  congr 1
  apply Finset.sum_subset
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro n hn hn'
    apply T1_eq_zero_of_notMem w hT
    intro hM
    exact hn' (Finset.mem_filter.mpr ⟨hM, hn⟩)

theorem tsum_T2_split (w : Weight) {T : ℝ} {k₁ k₂ m : ℕ} (hA : 0 < Am k₁ k₂ m)
    (hs : Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖)) :
    ∑' n : ℤ, T2 w T k₁ k₂ m n
      = ∑ n ∈ nearSet (Am k₁ k₂ m), T2 w T k₁ k₂ m (n : ℤ)
        + ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else T2 w T k₁ k₂ m n) ∧
    ‖∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else T2 w T k₁ k₂ m n)‖
      ≤ ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
          else ‖T2 w T k₁ k₂ m n‖) := by
  generalize Am k₁ k₂ m = A at *
  set g : ℤ → ℂ := fun n => if |(n : ℝ) - A| ≤ A / 2 then T2 w T k₁ k₂ m n else 0 with hg
  set h : ℤ → ℂ := fun n => if |(n : ℝ) - A| ≤ A / 2 then 0 else T2 w T k₁ k₂ m n with hh
  have hgs : ∀ n : ℤ, n ∉ (nearSet A).map Nat.castEmbedding → g n = 0 := by
    intro n hn
    rw [hg]
    simp only
    rw [if_neg]
    intro hnear
    apply hn
    have h1 := (abs_le.mp hnear).1
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    rw [Finset.mem_map]
    refine ⟨n.toNat, ?_, ?_⟩
    · rw [LI.mem_nearSet hA]
      have e : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg hn0]
        exact_mod_cast this
      rw [e]
      exact hnear
    · show ((n.toNat : ℕ) : ℤ) = n
      exact Int.toNat_of_nonneg hn0
  have hgsum : Summable g := summable_of_ne_finset_zero hgs
  have hnh : ∀ n : ℤ, ‖h n‖ = if |(n : ℝ) - A| ≤ A / 2 then 0 else ‖T2 w T k₁ k₂ m n‖ := by
    intro n
    rw [hh]
    simp only
    split_ifs
    · exact norm_zero
    · rfl
  have hnle : ∀ n : ℤ, ‖h n‖ ≤ ‖T2 w T k₁ k₂ m n‖ := by
    intro n
    rw [hnh]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hhnorm : Summable (fun n : ℤ => ‖h n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnle hs
  have hhsum : Summable h := hhnorm.of_norm
  have hfun : (fun n : ℤ => T2 w T k₁ k₂ m n) = fun n => g n + h n := by
    funext n
    rw [hg, hh]
    simp only
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have hgt : ∑' n : ℤ, g n = ∑ n ∈ nearSet A, T2 w T k₁ k₂ m (n : ℤ) := by
    rw [tsum_eq_sum hgs, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hg]
    simp only
    rw [if_pos]
    · rfl
    · have := (LI.mem_nearSet hA).mp hn
      show |(((n : ℕ) : ℤ) : ℝ) - A| ≤ A / 2
      rw [Int.cast_natCast]
      exact this
  constructor
  · rw [hfun, hgsum.tsum_add hhsum, hgt]
  · refine (norm_tsum_le_tsum_norm hhnorm).trans (le_of_eq ?_)
    exact tsum_congr hnh

end LI

theorem row_diff_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ‖∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
  obtain ⟨Cn, Tn, hn⟩ := sum_near_le w
  obtain ⟨Cf, Tf, hf⟩ := sum_far_T1_le w
  obtain ⟨Ct, Tt, ht⟩ := tsum_far_T2_le w
  obtain ⟨Ts, hs⟩ := summable_T2 w
  refine ⟨|Cn| + |Cf| + |Ct|, max (max (max Tn Tf) (max Tt Ts)) 3, ?_⟩
  intro T hT k₁ k₂ h1 h1T h2 h2T m hm
  have hTn : Tn ≤ T :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hTf : Tf ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hTt : Tt ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have hTs : Ts ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA := LI.Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hX := Xtr_pos hT0
  obtain ⟨hsplit, hfarnorm⟩ := LI.tsum_T2_split w hA (hs T hTs k₁ k₂ m h1 h2 hm1)
  have hnear := hn T hTn k₁ k₂ h1 h1T h2 h2T m hm
  have hfar1 := hf T hTf k₁ k₂ h1 h1T h2 h2T m hm
  have hfar2 := ht T hTt k₁ k₂ h1 h1T h2 h2T m hm
  rw [LI.sum_T1_split w hT0 k₁ k₂ m (Am k₁ k₂ m), hsplit]
  set a : ℝ := Real.log T ^ 3 / ((m : ℝ) * k₁) with ha
  set b : ℝ := Real.log T ^ 4 / ((k₂ : ℝ) * T) with hb
  set c : ℝ := Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) with hc
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have e1 : ∑ n ∈ nearSet (Am k₁ k₂ m), T1 w T k₁ k₂ m n
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), T1 w T k₁ k₂ m n
        - (∑ n ∈ nearSet (Am k₁ k₂ m), T2 w T k₁ k₂ m (n : ℤ)
          + ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else T2 w T k₁ k₂ m n))
      = ∑ n ∈ nearSet (Am k₁ k₂ m), (T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ))
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), T1 w T k₁ k₂ m n
        - ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else T2 w T k₁ k₂ m n) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [e1]
  have n1 : ‖∑ n ∈ nearSet (Am k₁ k₂ m), (T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ))‖
      ≤ |Cn| * (a + b) :=
    (norm_sum_le _ _).trans (hnear.trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cn) (by positivity)))
  have n2 : ‖∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      T1 w T k₁ k₂ m n‖ ≤ |Cf| * c := by
    refine (norm_sum_le _ _).trans (hfar1.trans ?_)
    have e : Cf * Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        = Cf * c := by
      rw [hc]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_abs_self Cf) hc0
  have n3 : ‖∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
      else T2 w T k₁ k₂ m n)‖ ≤ |Ct| * (a + b) := by
    refine hfarnorm.trans (hfar2.trans ?_)
    have h3 : Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T ≤ a + b := by
      have h4 : Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T
          = a / T + Real.log T ^ 3 / ((k₂ : ℝ) * T) := by
        rw [ha]
        field_simp
      have h5 : a / T ≤ a := div_le_self ha0 (by linarith)
      have h6 : Real.log T ^ 3 / ((k₂ : ℝ) * T) ≤ b := by
        rw [hb]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
          _ ≤ Real.log T ^ 3 * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
          _ = Real.log T ^ 4 := by ring
      linarith
    have h7 : Ct * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T
        = Ct * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T) := by ring
    rw [h7]
    have h8 : 0 ≤ Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by positivity
    calc Ct * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T)
        ≤ |Ct| * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T) :=
          mul_le_mul_of_nonneg_right (le_abs_self Ct) h8
      _ ≤ |Ct| * (a + b) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_
  have p1 : 0 ≤ |Cn| * c := by positivity
  have p2 : 0 ≤ |Cf| * (a + b) := by positivity
  have p3 : 0 ≤ |Ct| * c := by positivity
  nlinarith

theorem sum_Mrange_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) ≤ 3 * Real.log T ∧
    ((Mrange (Xtr T)).card : ℝ) ≤ 2 * Xtr T ∧
    ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 3 * Real.sqrt (Xtr T) :=
  LI.sum_Mrange_le hT

theorem MM0_sub_Ut_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T →
      ‖MM0 w T k₁ k₂ - Ut w T k₁ k₂‖
        ≤ C * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
  obtain ⟨C, T₀, h⟩ := row_diff_le w
  refine ⟨3 * |C|, max T₀ 4, fun T hT k₁ k₂ h1 h1T h2 h2T => ?_⟩
  have hT0' : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT4 : 4 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hX := Xtr_pos hT0
  have hK : 0 < Real.sqrt ((k₁ : ℝ) * k₂) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hs1, hs2, hs3⟩ := sum_Mrange_le hT4
  have hsX : Real.sqrt (Xtr T) * Real.sqrt (Xtr T) = Xtr T := Real.mul_self_sqrt hX.le

  have S1 : ∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
      ≤ Real.log T ^ 3 / (k₁ : ℝ) * (3 * Real.log T) := by
    have e : ∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
        = Real.log T ^ 3 / (k₁ : ℝ) * ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [div_mul_div_comm, mul_one, mul_comm (k₁ : ℝ)]
    rw [e]
    exact mul_le_mul_of_nonneg_left hs1 (by positivity)
  have S2 : ∑ _m ∈ Mrange (Xtr T), Real.log T ^ 4 / ((k₂ : ℝ) * T)
      ≤ 2 * Xtr T * (Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs2 (by positivity)
  have S3 : ∑ m ∈ Mrange (Xtr T),
      Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
      ≤ Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
        * (3 * Real.sqrt (Xtr T)) := by
    have e : ∑ m ∈ Mrange (Xtr T),
        Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        = Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_assoc (m : ℝ), Real.sqrt_mul (Nat.cast_nonneg m), div_mul_div_comm, mul_one]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hs3 (by positivity)
  unfold MM0 Ut
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ m ∈ Mrange (Xtr T),
        (∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n)‖
      ≤ ∑ m ∈ Mrange (Xtr T),
          ‖∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Mrange (Xtr T), |C| * (Real.log T ^ 3 / ((m : ℝ) * k₁)
          + Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
        apply Finset.sum_le_sum
        intro m hm
        refine (h T hT0' k₁ k₂ h1 h1T h2 h2T m hm).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
        positivity
    _ = |C| * (∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
          + ∑ _m ∈ Mrange (Xtr T), Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + ∑ m ∈ Mrange (Xtr T),
            Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ |C| * (Real.log T ^ 3 / (k₁ : ℝ) * (3 * Real.log T)
          + 2 * Xtr T * (Real.log T ^ 4 / ((k₂ : ℝ) * T))
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
            * (3 * Real.sqrt (Xtr T))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add S1 S2) S3) (abs_nonneg _)
    _ = |C| * (3 * Real.log T ^ 4 * (1 / (k₁ : ℝ))
          + 2 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T))
          + 3 * Real.log T ^ 3 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))) := by
        have e3 : Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
            * (3 * Real.sqrt (Xtr T))
            = 3 * Real.log T ^ 3 * (Real.sqrt (Xtr T) * Real.sqrt (Xtr T)
              / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by ring
        rw [e3, hsX]
        ring
    _ ≤ 3 * |C| * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
        have q1 : 0 ≤ 1 / (k₁ : ℝ) := by positivity
        have q2 : 0 ≤ Xtr T / ((k₂ : ℝ) * T) := by positivity
        have q3 : 0 ≤ Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)) := by positivity
        have q4 : Real.log T ^ 3 ≤ Real.log T ^ 4 := by
          calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
            _ ≤ Real.log T ^ 3 * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
            _ = Real.log T ^ 4 := by ring
        have q5 : 0 ≤ Real.log T ^ 4 := by positivity
        have r2 : 2 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T))
            ≤ 3 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T)) :=
          mul_le_mul_of_nonneg_right (by linarith) q2
        have r3 : 3 * Real.log T ^ 3 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))
            ≤ 3 * Real.log T ^ 4 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) :=
          mul_le_mul_of_nonneg_right (by linarith) q3
        have r4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl
          (3 * Real.log T ^ 4 * (1 / (k₁ : ℝ)))) r2) r3) (abs_nonneg C)
        refine r4.trans (le_of_eq ?_)
        ring

end BHB.M2
end
end Src_BHB_MainT2_Linear
