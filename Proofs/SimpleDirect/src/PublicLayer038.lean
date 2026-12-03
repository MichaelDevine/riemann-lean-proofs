/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer037
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPA_Fourier

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

theorem norm_le_var_of {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) {R : ℝ}
    (hs : ∀ z, f z ≠ 0 → |z| ≤ R) (x : ℝ) : ‖f x‖ ≤ (eVariationOn f Set.univ).toReal := by
  have h0 : f (|R| + 1) = 0 := by
    by_contra h
    have := hs _ h
    rw [abs_of_pos (by positivity)] at this
    linarith [le_abs_self R]
  have := hf.dist_le (Set.mem_univ x) (Set.mem_univ (|R| + 1))
  rwa [h0, dist_zero_right] at this

theorem integrable_of_bv {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) (hm : Measurable f) {R : ℝ}
    (hs : ∀ z, f z ≠ 0 → |z| ≤ R) : Integrable f := by
  have hsub : Function.support f ⊆ Set.Icc (-R) R := fun z hz => abs_le.mp (hs z hz)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact Measure.integrableOn_of_bounded (by simp [Real.volume_Icc]) hm.aestronglyMeasurable
    (ae_of_all _ fun x => norm_le_var_of hf hs x)

theorem iint_of_bdd {G : ℝ → ℝ} (hG : Measurable G) {B : ℝ} (hb : ∀ z, |G z| ≤ B) (a b : ℝ) :
    IntervalIntegrable G volume a b :=
  (Measure.integrableOn_of_bounded (μ := volume) (s := Set.uIcc a b) (M := B)
    (by rw [Set.uIcc]; simp [Real.volume_Icc]) hG.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)).intervalIntegrable

theorem sum_norm_sub_le_var {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ) (t h : ℝ) (hh : 0 ≤ h)
    (n : ℕ) : ∑ i ∈ Finset.range n, ‖f (t + (i + 1 : ℕ) * h) - f (t + i * h)‖ ≤
      (eVariationOn f Set.univ).toReal := by
  have hmono : Monotone fun i : ℕ => t + i * h := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hle := eVariationOn.sum_le (f := f) (s := Set.univ) (n := n) hmono (fun _ => Set.mem_univ _)
  have hfin : ∑ i ∈ Finset.range n, edist (f (t + ((i + 1 : ℕ) : ℝ) * h)) (f (t + (i : ℝ) * h)) ≠ ⊤ :=
    ne_top_of_le_ne_top hf hle
  rw [← ENNReal.toReal_le_toReal hfin hf, ENNReal.toReal_sum (fun i _ => edist_ne_top _ _)] at hle
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
  rw [← dist_eq_norm, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

theorem integral_norm_sub_shift_le_of_nonneg {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ)
    (hm : Measurable f) {R : ℝ} (hs : ∀ z, f z ≠ 0 → |z| ≤ R) {h : ℝ} (hh : 0 ≤ h) :
    ∫ z, ‖f (z + h) - f z‖ ≤ h * (eVariationOn f Set.univ).toReal := by
  set V := (eVariationOn f Set.univ).toReal
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0; simp
  set F : ℝ → ℝ := fun z => ‖f (z + h) - f z‖ with hF
  have hFm : Measurable F := ((hm.comp (measurable_id.add_const h)).sub hm).norm
  have hFb : ∀ z, F z ≤ 2 * V := fun z => by
    have h1 := norm_le_var_of hf hs (z + h)
    have h2 := norm_le_var_of hf hs z
    exact (norm_sub_le _ _).trans (by linarith)
  have hFn : ∀ z, 0 ≤ F z := fun z => norm_nonneg _
  have hFi' : ∀ d a b : ℝ, IntervalIntegrable (fun t => F (t + d)) volume a b := fun d a b =>
    (Measure.integrableOn_of_bounded (μ := volume) (s := Set.uIcc a b) (M := 2 * V)
      (by rw [Set.uIcc]; simp [Real.volume_Icc]) (hFm.comp (measurable_id.add_const d)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        show |F (z + d)| ≤ 2 * V
        rw [abs_of_nonneg (hFn _)]; exact hFb _)).intervalIntegrable
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => by
    simpa using hFi' 0 a b
  obtain ⟨M, hM⟩ := exists_nat_gt ((|R| + h + 1) / h)
  have hMh : |R| + h + 1 < M * h := by rwa [div_lt_iff₀ hpos] at hM
  have hsupp : ∀ z, z ∉ Set.Ioc (-(M * h)) (M * h) → F z = 0 := by
    intro z hz
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hz
    have hR := le_abs_self R
    have hR' := neg_abs_le R
    have h1 : f (z + h) = 0 := by
      by_contra hne
      have := abs_le.mp ((hs _ hne).trans (le_abs_self R))
      rcases hz with hz | hz <;> linarith [this.1, this.2]
    have h2 : f z = 0 := by
      by_contra hne
      have := abs_le.mp ((hs _ hne).trans (le_abs_self R))
      rcases hz with hz | hz <;> linarith [this.1, this.2]
    simp [hF, h1, h2]

  have hfull : ∫ z, F z = ∫ z in (-(M * h))..(M * h), F z := by
    rw [intervalIntegral.integral_of_le (by nlinarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hsupp z hz)]

  set a : ℕ → ℝ := fun i => -(M * h) + i * h with ha
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F) (a := a)
    (n := 2 * M) (fun k _ => hFi _ _)
  have ha0 : a 0 = -(M * h) := by simp [ha]
  have ha2 : a (2 * M) = M * h := by simp only [ha]; push_cast; ring
  rw [ha0, ha2] at hsplit
  have hshift : ∀ k, ∫ x in a k..a (k + 1), F x = ∫ t in (0 : ℝ)..h, F (t + a k) := by
    intro k
    rw [intervalIntegral.integral_comp_add_right F (a k), zero_add]
    congr 1
    simp only [ha]; push_cast; ring
  simp only [hshift] at hsplit
  rw [← intervalIntegral.integral_finsetSum (fun k _ => hFi' (a k) 0 h)] at hsplit
  rw [hfull, ← hsplit]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) h, ∑ k ∈ Finset.range (2 * M), F (t + a k) ≤ V := by
    intro t _
    have := sum_norm_sub_le_var hf (t - M * h) h hpos.le (2 * M)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    simp only [hF, ha]
    congr 3 <;> push_cast <;> ring
  calc ∫ t in (0 : ℝ)..h, ∑ k ∈ Finset.range (2 * M), F (t + a k)
      ≤ ∫ t in (0 : ℝ)..h, V :=
        intervalIntegral.integral_mono_on hpos.le
          (iint_of_bdd (Finset.measurable_sum _ fun k _ => hFm.comp (measurable_id.add_const _))
            (B := ∑ k ∈ Finset.range (2 * M), 2 * V) (fun t => by
              show |∑ k ∈ Finset.range (2 * M), F (t + a k)| ≤ _
              rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => hFn _)]
              exact Finset.sum_le_sum fun k _ => hFb _) 0 h)
          intervalIntegrable_const hpt
    _ = h * V := by simp

theorem integral_norm_sub_shift_le_of {f : ℝ → ℂ} (hf : BoundedVariationOn f Set.univ)
    (hm : Measurable f) {R : ℝ} (hs : ∀ z, f z ≠ 0 → |z| ≤ R) (h : ℝ) :
    ∫ z, ‖f (z + h) - f z‖ ≤ |h| * (eVariationOn f Set.univ).toReal := by
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; exact integral_norm_sub_shift_le_of_nonneg hf hm hs hh
  · have := integral_norm_sub_shift_le_of_nonneg hf hm hs (neg_nonneg.mpr hh)
    rw [abs_of_nonpos hh]
    rw [← integral_add_right_eq_self (fun z => ‖f (z + h) - f z‖) (-h)] at *
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [norm_sub_rev]; congr 3; ring

end WPA

namespace Window

theorem norm_le_var (W : Window) (x : ℝ) : ‖W.g x‖ ≤ (eVariationOn W.g Set.univ).toReal :=
  WPA.norm_le_var_of W.bv W.supp x

theorem integrable (W : Window) : Integrable W.g := WPA.integrable_of_bv W.bv W.meas W.supp

theorem bvNorm_nonneg (W : Window) : 0 ≤ W.bvNorm :=
  le_max_of_le_left (integral_nonneg fun _ => norm_nonneg _)

theorem var_le_bvNorm (W : Window) : (eVariationOn W.g Set.univ).toReal ≤ 2 * π * W.bvNorm := by
  have h := le_max_right (∫ z, ‖W.g z‖) ((eVariationOn W.g Set.univ).toReal / (2 * π))
  have hπ : 0 < 2 * π := by positivity
  rw [div_le_iff₀' hπ] at h
  exact h

theorem l1_le_bvNorm (W : Window) : ∫ z, ‖W.g z‖ ≤ W.bvNorm := le_max_left _ _

theorem integral_norm_sub_shift_le (W : Window) (h : ℝ) :
    ∫ z, ‖W.g (z + h) - W.g z‖ ≤ |h| * (eVariationOn W.g Set.univ).toReal :=
  WPA.integral_norm_sub_shift_le_of W.bv W.meas W.supp h

theorem norm_cexp_check (z : ℝ) (y : ℂ) :
    ‖Complex.exp (2 * π * I * z * y)‖ = Real.exp (-(2 * π * z * y.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_cexp_check_le {z : ℝ} (hz : |z| ≤ 1 / 2) (y : ℂ) :
    ‖Complex.exp (2 * π * I * z * y)‖ ≤ Real.exp (π * |y.im|) := by
  rw [norm_cexp_check]
  apply Real.exp_le_exp.mpr
  have h1 : -(z * y.im) ≤ |z| * |y.im| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : |z| * |y.im| ≤ 1 / 2 * |y.im| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  nlinarith [Real.pi_pos]

theorem integrable_mul_cexp (W : Window) (y : ℂ) :
    Integrable fun z => W.g z * Complex.exp (2 * π * I * z * y) := by
  refine (W.integrable.norm.mul_const (Real.exp (π * |y.im|))).mono'
    (W.meas.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℝ =>
      Complex.exp (2 * π * I * z * y)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  by_cases hz : W.g z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (norm_cexp_check_le (W.supp z hz) y) (norm_nonneg _)

theorem norm_check_le (W : Window) (y : ℂ) : ‖W.check y‖ ≤ W.bvNorm * Real.exp (π * |y.im|) := by
  unfold check
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖W.g z * Complex.exp (2 * π * I * z * y)‖ ≤ ∫ z, ‖W.g z‖ * Real.exp (π * |y.im|) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (W.integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
        dsimp only
        rw [norm_mul]
        by_cases hz : W.g z = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (norm_cexp_check_le (W.supp z hz) y) (norm_nonneg _)
    _ = (∫ z, ‖W.g z‖) * Real.exp (π * |y.im|) := integral_mul_const _ _
    _ ≤ W.bvNorm * Real.exp (π * |y.im|) :=
        mul_le_mul_of_nonneg_right (l1_le_bvNorm W) (Real.exp_pos _).le

theorem integral_shift_mul_cexp (W : Window) (h : ℝ) (y : ℂ) :
    ∫ z, W.g (z + h) * Complex.exp (2 * π * I * z * y) =
      Complex.exp (2 * π * I * (-h) * y) * W.check y := by
  have := integral_add_right_eq_self (μ := volume)
    (fun z => W.g z * Complex.exp (2 * π * I * ((z - h : ℝ) : ℂ) * y)) h
  simp only [add_sub_cancel_right] at this
  rw [this, check, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_check_le_div (W : Window) {y : ℂ} (hy : y.re ≠ 0) :
    ‖W.check y‖ ≤ Real.exp (π * |y.im|) * (eVariationOn W.g Set.univ).toReal / (2 * |y.re|) := by
  set a := y.re
  set b := y.im
  set V := (eVariationOn W.g Set.univ).toReal
  have ha : 0 < |a| := abs_pos.mpr hy
  set h : ℝ := if 0 ≤ b then -(1 / (2 * |a|)) else 1 / (2 * |a|) with hh
  have habs : |h| = 1 / (2 * |a|) := by
    rw [hh]; split_ifs <;> simp [abs_of_pos ha]
  have hhb : h * b ≤ 0 := by
    rw [hh]; split_ifs with hb
    · have : 0 ≤ 1 / (2 * |a|) := by positivity
      nlinarith
    · have : 0 ≤ 1 / (2 * |a|) := by positivity
      nlinarith

  have hha : h * a = 1 / 2 ∨ h * a = -(1 / 2) := by
    rw [hh]
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · rw [abs_of_neg hneg]
      split_ifs
      · left; field_simp
      · right; field_simp
    · rw [abs_of_pos hpos]
      split_ifs
      · right; field_simp
      · left; field_simp
  have he : Complex.exp (2 * π * I * (-h) * y) = -(Real.exp (2 * π * h * b) : ℂ) := by
    have hy' : y = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im y).symm
    have : 2 * π * I * ((-h : ℝ) : ℂ) * y =
        ((2 * π * h * b : ℝ) : ℂ) + ((-(2 * π * (h * a)) : ℝ) : ℂ) * I := by
      rw [hy']; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [show ((-h : ℝ) : ℂ) = -(h : ℂ) by push_cast; ring] at this
    rw [this, Complex.exp_add, ← Complex.ofReal_exp]
    have hexp : Complex.exp (((-(2 * π * (h * a)) : ℝ) : ℂ) * I) = -1 := by
      rcases hha with h1 | h1
      · rw [h1, show (-(2 * π * (1 / 2)) : ℝ) = -π by ring]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      · rw [h1, show (-(2 * π * -(1 / 2)) : ℝ) = π by ring]
        exact Complex.exp_pi_mul_I
    rw [hexp]; ring

  have hint1 := W.integrable_mul_cexp y
  have hint2 : Integrable fun z => W.g (z + h) * Complex.exp (2 * π * I * z * y) := by
    have := (hint1.const_mul (Complex.exp (2 * π * I * (-h) * y))).comp_add_right h
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hid : ∫ z, (W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y) =
      (1 + (Real.exp (2 * π * h * b) : ℂ)) * W.check y := by
    simp only [sub_mul]
    rw [integral_sub hint1 hint2, integral_shift_mul_cexp, he, check]
    ring

  have hbound : ‖∫ z, (W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y)‖ ≤
      Real.exp (π * |b|) * (|h| * V) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z, ‖(W.g z - W.g (z + h)) * Complex.exp (2 * π * I * z * y)‖
        ≤ ∫ z, Real.exp (π * |b|) * ‖W.g (z + h) - W.g z‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((WPA.integrable_of_bv W.bv W.meas W.supp |>.comp_add_right h |>.sub W.integrable).norm.const_mul _)
            (ae_of_all _ fun z => ?_)
          dsimp only
          rw [norm_mul, norm_sub_rev, mul_comm]
          by_cases hz : W.g (z + h) - W.g z = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [norm_cexp_check]
            apply Real.exp_le_exp.mpr
            have hzb : -(z * b) ≤ |b| / 2 := by
              have hor : W.g (z + h) ≠ 0 ∨ W.g z ≠ 0 := by
                by_contra hc; push Not at hc; exact hz (by rw [hc.1, hc.2, sub_zero])
              have hh0 : 0 ≤ |h| := abs_nonneg h
              rcases le_or_gt 0 b with hb | hb
              · have hhn : h ≤ 0 := by
                  rw [hh, if_pos hb]
                  have : 0 ≤ 1 / (2 * |a|) := by positivity
                  linarith
                have hz' : -(1 / 2) ≤ z := by
                  rcases hor with h1 | h1
                  · have := abs_le.mp (W.supp _ h1); linarith
                  · have := abs_le.mp (W.supp _ h1); linarith
                rw [abs_of_nonneg hb]; nlinarith
              · have hhp : 0 ≤ h := by rw [hh, if_neg (not_le.mpr hb)]; positivity
                have hz' : z ≤ 1 / 2 := by
                  rcases hor with h1 | h1
                  · have := abs_le.mp (W.supp _ h1); linarith
                  · have := abs_le.mp (W.supp _ h1); linarith
                rw [abs_of_neg hb]; nlinarith
            nlinarith [Real.pi_pos]
      _ = Real.exp (π * |b|) * ∫ z, ‖W.g (z + h) - W.g z‖ := integral_const_mul _ _
      _ ≤ Real.exp (π * |b|) * (|h| * V) :=
          mul_le_mul_of_nonneg_left (W.integral_norm_sub_shift_le h) (Real.exp_pos _).le
  have hfac : ‖W.check y‖ ≤ ‖(1 + (Real.exp (2 * π * h * b) : ℂ)) * W.check y‖ := by
    rw [norm_mul]
    have : (1 : ℝ) ≤ ‖(1 + (Real.exp (2 * π * h * b) : ℂ))‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith [Real.exp_pos (2 * π * h * b)]
    nlinarith [norm_nonneg (W.check y)]
  rw [← hid] at hfac
  refine hfac.trans (hbound.trans (le_of_eq ?_))
  rw [habs]
  ring

theorem check_bound (W : Window) (y : ℂ) :
    ‖W.check y‖ * max 1 |y.re| ≤ π * W.bvNorm * Real.exp (π * |y.im|) := by
  have hBV := W.bvNorm_nonneg
  have hE := Real.exp_pos (π * |y.im|)
  rcases le_or_gt |y.re| 1 with h1 | h1
  · rw [max_eq_left h1, mul_one]
    refine (W.norm_check_le y).trans ?_
    have : W.bvNorm ≤ π * W.bvNorm := le_mul_of_one_le_left hBV (by linarith [Real.pi_gt_three])
    nlinarith
  · rw [max_eq_right h1.le]
    have hre : y.re ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
    have hd := W.norm_check_le_div hre
    have hV := W.var_le_bvNorm
    have ha : 0 < |y.re| := by linarith
    rw [le_div_iff₀ (by positivity)] at hd
    nlinarith

theorem check_zero (W : Window) : W.check 0 = ∫ z, W.g z := by
  simp [check]

end Window

variable {ν : ℕ}

namespace WPA

theorem integrable_g_mul_star (W W' : Window) (c : ℝ) :
    Integrable fun z => W.g z * star (W'.g (z - c)) := by
  refine (W.integrable.norm.mul_const (eVariationOn W'.g Set.univ).toReal).mono'
    (W.meas.aestronglyMeasurable.mul
      (continuous_star.measurable.comp (W'.meas.comp (measurable_id.sub_const c))).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (W'.norm_le_var _) (norm_nonneg _)

theorem phiW_sub_norm_le (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (u u' : ℝ) :
    ‖phiW W ψ j k u - phiW W ψ j k u'‖ ≤
      ψ⁻¹ * ((eVariationOn (W j).g Set.univ).toReal * (|u - u'| / ψ * (eVariationOn (W k).g Set.univ).toReal)) := by
  set Vj := (eVariationOn (W j).g Set.univ).toReal
  set Vk := (eVariationOn (W k).g Set.univ).toReal
  unfold phiW
  rw [← mul_sub, ← integral_sub (integrable_g_mul_star _ _ _) (integrable_g_mul_star _ _ _), norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hψ.le)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable fun z => ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := by
    have := (((W k).integrable.comp_sub_right (u / ψ)).sub ((W k).integrable.comp_sub_right (u' / ψ))).norm
    exact this
  calc ∫ z, ‖(W j).g z * star ((W k).g (z - u / ψ)) - (W j).g z * star ((W k).g (z - u' / ψ))‖
      ≤ ∫ z, Vj * ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hint.const_mul _)
          (ae_of_all _ fun z => ?_)
        dsimp only
        rw [← mul_sub, norm_mul, ← star_sub, norm_star]
        exact mul_le_mul_of_nonneg_right ((W j).norm_le_var z) (norm_nonneg _)
    _ = Vj * ∫ z, ‖(W k).g (z - u / ψ) - (W k).g (z - u' / ψ)‖ := integral_const_mul _ _
    _ ≤ Vj * (|u - u'| / ψ * Vk) := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := (W k).integral_norm_sub_shift_le ((u' - u) / ψ)
        rw [← integral_sub_right_eq_self (fun z => ‖(W k).g (z + (u' - u) / ψ) - (W k).g z‖) (u' / ψ)] at h
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          congr 3; ring
        · rw [abs_div, abs_of_pos hψ, abs_sub_comm]

end WPA

theorem phiW_continuous (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) :
    Continuous (phiW W ψ j k) := by
  set Vj := (eVariationOn (W j).g Set.univ).toReal
  set Vk := (eVariationOn (W k).g Set.univ).toReal
  have hK : 0 ≤ ψ⁻¹ * Vj * (Vk / ψ) := by
    have := (inv_nonneg.mpr hψ.le)
    positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ψ⁻¹ * Vj * (Vk / ψ))) fun u u' => ?_).continuous
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, Real.dist_eq]
  refine (WPA.phiW_sub_norm_le W hψ j k u u').trans (le_of_eq ?_)
  ring

theorem phiW_eq_zero (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) {u : ℝ} (hu : ψ < |u|) :
    phiW W ψ j k u = 0 := by
  unfold phiW
  have h0 : (fun z => (W j).g z * star ((W k).g (z - u / ψ))) = fun _ => 0 := by
    funext z
    by_cases h1 : (W j).g z = 0
    · simp [h1]
    by_cases h2 : (W k).g (z - u / ψ) = 0
    · simp [h2]
    exfalso
    have a1 := abs_le.mp ((W j).supp z h1)
    have a2 := abs_le.mp ((W k).supp _ h2)
    have : |u / ψ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hψ, div_le_one hψ] at this
    linarith
  rw [h0, integral_zero, mul_zero]

theorem phiW_neg (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) :
    phiW W ψ j k (-u) = star (phiW W ψ k j u) := by
  unfold phiW
  simp only [star_mul', Complex.star_def]
  rw [← integral_conj, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [← integral_add_right_eq_self
    (fun z => (starRingEnd ℂ) ((W k).g z * (starRingEnd ℂ) ((W j).g (z - u / ψ)))) (u / ψ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, add_sub_cancel_right, Complex.conj_conj]
  rw [mul_comm, neg_div, sub_neg_eq_add]

theorem phiW_norm_le (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (u : ℝ) :
    ‖phiW W ψ j k u‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by
  unfold phiW
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hψ]
  have h1 : ‖∫ z, (W j).g z * star ((W k).g (z - u / ψ))‖ ≤
      (∫ z, ‖(W j).g z‖) * (eVariationOn (W k).g Set.univ).toReal := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((W j).integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
    dsimp only
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left ((W k).norm_le_var _) (norm_nonneg _)
  have h2 := (W j).l1_le_bvNorm
  have h3 := (W k).var_le_bvNorm
  have h4 : 0 ≤ ∫ z, ‖(W j).g z‖ := integral_nonneg fun _ => norm_nonneg _
  have h5 : 0 ≤ (eVariationOn (W k).g Set.univ).toReal := ENNReal.toReal_nonneg
  have h6 := (W j).bvNorm_nonneg
  have hψi : 0 < ψ⁻¹ := inv_pos.mpr hψ
  calc ψ⁻¹ * ‖∫ z, (W j).g z * star ((W k).g (z - u / ψ))‖
      ≤ ψ⁻¹ * ((∫ z, ‖(W j).g z‖) * (eVariationOn (W k).g Set.univ).toReal) :=
        mul_le_mul_of_nonneg_left h1 hψi.le
    _ ≤ ψ⁻¹ * ((W j).bvNorm * (2 * π * (W k).bvNorm)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 h5 h6) hψi.le
    _ = 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by ring

theorem phiW_fourier (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) (j k : Fin ν) (w : ℂ) :
    ∫ u, phiW W ψ j k u * Complex.exp (2 * π * I * u * w) =
      (W j).check (ψ * w) * star ((W k).check (ψ * star w)) := by
  set gj := (W j).g
  set gk := (W k).g
  set Vk := (eVariationOn gk Set.univ).toReal
  set F : ℝ → ℝ → ℂ := fun u z => gj z * star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w) with hF

  set B := Real.exp (2 * π * ψ * |w.im|)
  have hbnd : ∀ u z, ‖F u z‖ ≤ (B * Set.indicator (Set.Icc (-ψ) ψ) (fun _ => (1 : ℝ)) u) * (Vk * ‖gj z‖) := by
    intro u z
    by_cases h1 : gj z = 0
    · simp [hF, h1]
    by_cases h2 : gk (z - u / ψ) = 0
    · simp only [hF, h2, star_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
        (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    have a1 := abs_le.mp ((W j).supp z h1)
    have a2 := abs_le.mp ((W k).supp _ h2)
    have hu : u ∈ Set.Icc (-ψ) ψ := by
      have : |u / ψ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_div, abs_of_pos hψ, div_le_one hψ] at this
      exact abs_le.mp this
    rw [Set.indicator_of_mem hu, mul_one]
    simp only [hF, norm_mul, norm_star]
    have he : ‖Complex.exp (2 * π * I * u * w)‖ ≤ B := by
      rw [Window.norm_cexp_check]
      apply Real.exp_le_exp.mpr
      have : -(u * w.im) ≤ ψ * |w.im| := by
        have := abs_le.mpr ⟨hu.1, hu.2⟩
        calc -(u * w.im) ≤ |u * w.im| := neg_le_abs _
          _ = |u| * |w.im| := abs_mul _ _
          _ ≤ ψ * |w.im| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      nlinarith [Real.pi_pos]
    have hk := (W k).norm_le_var (z - u / ψ)
    calc ‖gj z‖ * ‖gk (z - u / ψ)‖ * ‖Complex.exp (2 * π * I * u * w)‖ ≤ ‖gj z‖ * Vk * B := by
          gcongr
      _ = B * (Vk * ‖gj z‖) := by ring
  have hmeasF : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : ℝ × ℝ => gj p.2 := (W j).meas.comp measurable_snd
    have h2 : Measurable fun p : ℝ × ℝ => star (gk (p.2 - p.1 / ψ)) :=
      continuous_star.measurable.comp ((W k).meas.comp (measurable_snd.sub (measurable_fst.div_const ψ)))
    have h3 : Measurable fun p : ℝ × ℝ => Complex.exp (2 * π * I * p.1 * w) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (2 * π * I * p.1 * w)).measurable
    exact (h1.mul h2).mul h3
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hI1 : Integrable (fun u : ℝ => B * Set.indicator (Set.Icc (-ψ) ψ) (fun _ => (1 : ℝ)) u) :=
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))).const_mul B
    have hI2 : Integrable (fun z : ℝ => Vk * ‖gj z‖) := (W j).integrable.norm.const_mul Vk
    refine (hI1.mul_prod hI2).mono' hmeasF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact hbnd p.1 p.2

  have hL : ∫ u, phiW W ψ j k u * Complex.exp (2 * π * I * u * w) = (ψ⁻¹ : ℂ) * ∫ u, ∫ z, F u z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [phiW, hF]
    rw [mul_assoc, ← integral_mul_const]
  rw [hL, integral_integral_swap hFint]

  set C : ℂ := ∫ t, star (gk t) * Complex.exp (2 * π * I * t * (-(ψ * w))) with hC
  have hinner : ∀ z, ∫ u, F u z = gj z * ((ψ : ℂ) * (Complex.exp (2 * π * I * z * (ψ * w)) * C)) := by
    intro z
    simp only [hF, mul_assoc (gj z)]
    rw [integral_const_mul]
    congr 1
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w)) ψ
    rw [abs_inv, abs_of_pos hψ] at h1
    have h1' : ∫ u, star (gk (z - u / ψ)) * Complex.exp (2 * π * I * u * w) =
        (ψ : ℂ) * ∫ v, star (gk (z - ψ * v / ψ)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) := by
      rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hψ.ne',
        Complex.ofReal_one, one_mul]
    rw [h1']
    congr 1
    have h2 := integral_sub_left_eq_self
      (fun t : ℝ => star (gk t) * Complex.exp (2 * π * I * ((ψ * (z - t) : ℝ) : ℂ) * w)) volume z
    simp only [sub_sub_cancel] at h2
    have e1 : ∀ v : ℝ, star (gk (z - ψ * v / ψ)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) =
        star (gk (z - v)) * Complex.exp (2 * π * I * ((ψ * v : ℝ) : ℂ) * w) := by
      intro v; rw [mul_div_cancel_left₀ v hψ.ne']
    simp_rw [e1]
    rw [h2, hC, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hinner]
  have e2 : ∀ z : ℝ, gj z * ((ψ : ℂ) * (Complex.exp (2 * π * I * z * (ψ * w)) * C)) =
      (ψ : ℂ) * C * (gj z * Complex.exp (2 * π * I * z * (ψ * w))) := fun z => by ring
  simp_rw [e2]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hψ.ne'), one_mul,
    mul_comm, Window.check]
  congr 1
  rw [hC, Window.check, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_mul, Complex.star_def, ← Complex.exp_conj, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj]
  congr 2
  ring

open Matrix in
theorem Gmat_posSemidef (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) : (Gmat W ψ).PosSemidef := by
  have hG : ∀ j k, Gmat W ψ j k = (ψ⁻¹ : ℂ) * ∫ z, (W j).g z * star ((W k).g z) := by
    intro j k; simp [Gmat, phiW]
  have hint : ∀ j k, Integrable fun z => (W j).g z * star ((W k).g z) := fun j k => by
    simpa using WPA.integrable_g_mul_star (W j) (W k) 0
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext j k
    rw [Matrix.conjTranspose_apply, hG, hG]
    simp only [star_mul', Complex.star_def]
    rw [← integral_conj, map_inv₀, Complex.conj_ofReal]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  · set F : ℝ → ℂ := fun z => ∑ j, star (x j) * (W j).g z with hF
    have hq : star x ⬝ᵥ (Gmat W ψ *ᵥ x) = (ψ⁻¹ : ℂ) * ∫ z, F z * star (F z) := by
      have e : ∀ z, F z * star (F z) = ∑ j, ∑ k, star (x j) * x k * ((W j).g z * star ((W k).g z)) := by
        intro z
        simp only [hF, star_sum, star_mul', star_star]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      simp_rw [e]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
      simp_rw [integral_finsetSum _ fun k _ => (hint _ k).const_mul _, integral_const_mul]
      simp only [dotProduct, Matrix.mulVec, hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply]
      ring
    have hnn : ∫ z, F z * star (F z) = ((∫ z, ‖F z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hq, hnn, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.zero_le_real]
    exact mul_nonneg (inv_nonneg.mpr hψ.le) (integral_nonneg fun _ => by positivity)

end Distinct67
end
end Src_Distinct67_WPA_Fourier

section Src_Distinct67_WPA_EFCont

open MeasureTheory Filter Complex Topology
open scoped BigOperators Real

noncomputable section

namespace Distinct67

namespace WPA

theorem gammaBracket_eq (r : ℝ) : Zeta23.EF.gammaBracket r = 2 * π * Zeta23.mu r := by
  simp only [Zeta23.EF.gammaBracket, Zeta23.mu]
  field_simp

theorem mu_continuous : Continuous Zeta23.mu := Zeta23.gammaFacts.smooth.continuous

end WPA

theorem abs_mu_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |Zeta23.mu τ| ≤ C * (1 + Real.log (1 + |τ|)) := by
  obtain ⟨C₀, hC₀⟩ := Zeta23.gammaFacts.stirling
  set A := |Zeta23.mu 0| + |Zeta23.mu 1| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1)
  have hlog2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hA : 0 ≤ A := by positivity
  refine ⟨A, hA, fun τ => ?_⟩
  have hlog : 0 ≤ Real.log (1 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
  have hA1 : A ≤ A * (1 + Real.log (1 + |τ|)) := le_mul_of_one_le_right hA (by linarith)
  rcases le_or_gt |τ| 1 with h | h
  ·
    have h0 := Zeta23.gammaFacts.mu_zero_le τ
    have h1 : Zeta23.mu τ ≤ Zeta23.mu 1 := by
      have he : Zeta23.mu τ = Zeta23.mu |τ| := by
        rcases le_total 0 τ with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, Zeta23.gammaFacts.even]
      rw [he]
      exact Zeta23.gammaFacts.monotoneOn (Set.mem_Ici.mpr (abs_nonneg τ)) (Set.mem_Ici.mpr zero_le_one) h
    refine le_trans ?_ hA1
    rw [abs_le]
    constructor
    · have := neg_abs_le (Zeta23.mu 0)
      have : 0 ≤ |Zeta23.mu 1| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1) := by
        have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      linarith
    · have := le_abs_self (Zeta23.mu 1)
      have : 0 ≤ |Zeta23.mu 0| + |C₀| + 1 / (2 * π) * (Real.log (2 * π) + 1) := by
        have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      linarith
  · have hS := hC₀ τ h.le
    have hτ2 : 1 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
    have hCτ : C₀ / τ ^ 2 ≤ |C₀| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self C₀, abs_nonneg C₀]
    have hl1 : Real.log (|τ| / (2 * π)) ≤ Real.log (1 + |τ|) := by
      apply Real.log_le_log (by positivity)
      have : |τ| / (2 * π) ≤ |τ| := div_le_self (abs_nonneg τ) (by linarith [Real.pi_gt_three])
      linarith
    have hl2 : -Real.log (|τ| / (2 * π)) ≤ Real.log (2 * π) := by
      rw [Real.log_div (by positivity) (by positivity)]
      have := Real.log_nonneg h.le
      linarith
    have hpi : 0 < 1 / (2 * π) := by positivity
    have hlog2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hb : |1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ 1 / (2 * π) * (Real.log (2 * π) + Real.log (1 + |τ|)) := by
      rw [abs_mul, abs_of_pos hpi]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      rw [abs_le]; constructor <;> linarith
    have := abs_sub_abs_le_abs_sub (Zeta23.mu τ) (1 / (2 * π) * Real.log (|τ| / (2 * π)))
    have hfin : |Zeta23.mu τ| ≤ |C₀| + 1 / (2 * π) * (Real.log (2 * π) + Real.log (1 + |τ|)) := by
      linarith
    refine hfin.trans ?_
    have hpl : 1 / (2 * π) * Real.log (1 + |τ|) ≤ 1 / (2 * π) * (Real.log (2 * π) + 1) * Real.log (1 + |τ|) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      have : 1 / (2 * π) ≤ 1 / (2 * π) * (Real.log (2 * π) + 1) := le_mul_of_one_le_right hpi.le (by linarith)
      exact this
    have hxx : |C₀| + 1 / (2 * π) * Real.log (2 * π) ≤ A := by
      simp only [A]; nlinarith [abs_nonneg (Zeta23.mu 0), abs_nonneg (Zeta23.mu 1), hpi]
    nlinarith [abs_nonneg (Zeta23.mu 0), abs_nonneg (Zeta23.mu 1), abs_nonneg C₀]

namespace WPA

theorem continuous_paperFT {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (Zeta23.paperFT f) := by
  have h : Zeta23.paperFT f = fun z => ∫ u in tsupport f, f u * Complex.exp (I * z * u) := by
    funext z
    rw [Zeta23.paperFT, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
  rw [h]
  exact continuous_parametric_integral_of_continuous (by fun_prop) hfs.isCompact

def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 2))
  rOut := 1 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]
    linarith

def eta (n : ℕ) : ℝ → ℝ := (bump n).normed volume

theorem eta_nonneg (n : ℕ) (t : ℝ) : 0 ≤ eta n t := (bump n).nonneg_normed t

theorem eta_integral (n : ℕ) : ∫ t, eta n t = 1 := (bump n).integral_normed

theorem eta_supp (n : ℕ) {t : ℝ} (ht : eta n t ≠ 0) : |t| ≤ 1 := by
  have h : t ∈ Function.support (eta n) := ht
  rw [eta, (bump n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  have : (bump n).rOut ≤ 1 := by
    simp only [bump]
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  linarith

theorem rOut_tendsto : Tendsto (fun n : ℕ => (bump n).rOut) atTop (𝓝 0) := by
  simp only [bump]
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h := this.inv_tendsto_atTop
  refine h.congr fun n => ?_
  simp

def kmol (k : ℝ → ℂ) (n : ℕ) : ℝ → ℂ := convolution (eta n) k (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem kmol_apply (k : ℝ → ℂ) (n : ℕ) (x : ℝ) : kmol k n x = ∫ t, (eta n t : ℂ) * k (x - t) := by
  rw [kmol, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [ContinuousLinearMap.lsmul_apply, Complex.real_smul]

theorem kmol_contDiff {k : ℝ → ℂ} (hk : Continuous k) (n : ℕ) : ContDiff ℝ 2 (kmol k n) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (bump n).contDiff_normed hk.locallyIntegrable

theorem kmol_hasCompactSupport {k : ℝ → ℂ} (hks : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (kmol k n) :=
  (bump n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hks

theorem kmol_tendsto {k : ℝ → ℂ} (hk : Continuous k) (x : ℝ) :
    Tendsto (fun n => kmol k n x) atTop (𝓝 (k x)) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump) (g := fun _ => k)
    (k := fun _ => x) (x₀ := x) (z₀ := k x) rOut_tendsto
    (Eventually.of_forall fun _ => hk.aestronglyMeasurable)
    ((hk.tendsto x).comp tendsto_snd) tendsto_const_nhds
  exact this

def etaFT (n : ℕ) (z : ℂ) : ℂ := Zeta23.paperFT (fun t => (eta n t : ℂ)) z

theorem etaFT_tendsto (z : ℂ) : Tendsto (fun n => etaFT n z) atTop (𝓝 1) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := bump)
    (g := fun _ (s : ℝ) => Complex.exp (-(I * z * s))) (k := fun _ => (0 : ℝ)) (x₀ := 0) (z₀ := 1)
    rOut_tendsto (Eventually.of_forall fun _ => (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (-(I * z * s))).aestronglyMeasurable)
    (by
      have hc : Continuous fun s : ℝ => Complex.exp (-(I * z * s)) := by fun_prop
      have := (hc.tendsto 0).comp (tendsto_snd (f := (atTop : Filter ℕ)))
      simp only [mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero] at this
      exact this) tendsto_const_nhds
  refine this.congr fun n => ?_
  rw [convolution_def, etaFT, Zeta23.paperFT]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, zero_sub, Complex.ofReal_neg]
  rw [show -(I * z * -(t : ℂ)) = I * z * t by ring]
  rfl

theorem norm_etaFT_le (n : ℕ) (z : ℂ) : ‖etaFT n z‖ ≤ Real.exp |z.im| := by
  unfold etaFT Zeta23.paperFT
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t, ‖(eta n t : ℂ) * Complex.exp (I * z * t)‖ ≤ ∫ t, eta n t * Real.exp |z.im| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((bump n).integrable_normed.mul_const _) (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg n t)]
        by_cases ht : eta n t = 0
        · simp [ht]
        refine mul_le_mul_of_nonneg_left ?_ (eta_nonneg n t)
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 := eta_supp n ht
        have : (I * z * (t : ℂ)).re = -(z.im * t) := by simp [Complex.mul_re]
        rw [this]
        have := abs_mul z.im t
        have := neg_abs_le (z.im * t)
        have h2 : |z.im| * |t| ≤ |z.im| := mul_le_of_le_one_right (abs_nonneg _) h1
        linarith
    _ = Real.exp |z.im| := by rw [integral_mul_const, eta_integral, one_mul]

theorem norm_etaFT_real_le (n : ℕ) (r : ℝ) : ‖etaFT n r‖ ≤ 1 := by
  have := norm_etaFT_le n r
  simpa using this

theorem paperFT_kmol {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k) (n : ℕ) (z : ℂ) :
    Zeta23.paperFT (kmol k n) z = etaFT n z * Zeta23.paperFT k z := by
  have hη : Continuous fun t => (eta n t : ℂ) := Complex.continuous_ofReal.comp (bump n).continuous_normed
  have hηs : HasCompactSupport fun t => (eta n t : ℂ) :=
    (bump n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have e : kmol k n = Zeta23.EF.weilTest (fun t => (eta n t : ℂ)) (Zeta23.EF.tilde k) := by
    funext x
    rw [kmol_apply, Zeta23.EF.weilTest, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [Zeta23.EF.tilde]
  rw [e, Zeta23.EF.paperFT_weilTest hη (Zeta23.EF.continuous_tilde hk) hηs
    (Zeta23.EF.hasCompactSupport_tilde hks), Zeta23.EF.paperFT_tilde, Complex.conj_conj, Complex.conj_conj,
    etaFT]

theorem summable_mult_div_shift' (γ₀ : ℝ) :
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + ((z : ℂ).im - γ₀) ^ 2) := by
  have hs : Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (z : ℂ))) :=
    Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam
  refine (hs.mul_left ((5 / 2) * (1 + γ₀ ^ 2))).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have hz : Zeta23.IsNontrivialZero (z : ℂ) := z.2
  obtain ⟨-, hre0, hre1⟩ := hz
  set γ := (z : ℂ).im
  have hn : Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith
  have hpeetre : 1 + γ ^ 2 ≤ 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith [sq_nonneg (γ₀ * (γ - γ₀) - 1), sq_nonneg (γ - 2 * γ₀), sq_nonneg γ₀, sq_nonneg (γ - γ₀)]
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + (γ - γ₀) ^ 2 := by positivity
  have h2 : 0 < 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) := by
    have := Complex.normSq_nonneg (Zeta23.gammaOf (z : ℂ)); linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  have : 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ 5 / 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith
  nlinarith

theorem integrable_decay_log {M c C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    Integrable fun r : ℝ => M / (1 + (r - c) ^ 2) * (C * (1 + Real.log (1 + |r|))) := by
  refine ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul
    (12 * M * C * (1 + c ^ 2))).mono' (by fun_prop) (ae_of_all _ fun r => ?_)
  set s := 1 + |r| with hs
  have hs1 : 1 ≤ s := by linarith [abs_nonneg r]
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0

  have hlog : 1 + Real.log s ≤ 3 * Real.sqrt s := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hs0.le] at h1
    have : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs1
    linarith
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs1

  have hpe : s ^ 2 ≤ 4 * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
    have h1 : 1 + r ^ 2 ≤ 2 * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
      nlinarith [sq_nonneg (c * (r - c) - 1), sq_nonneg (r - 2 * c), sq_nonneg c, sq_nonneg (r - c)]
    have h2 : s ^ 2 ≤ 2 * (1 + r ^ 2) := by
      rw [hs]; nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
    linarith
  have hpow : (1 + ‖r‖) ^ (-(3 / 2 : ℝ)) = 1 / (s * Real.sqrt s) := by
    rw [Real.norm_eq_abs, ← hs, Real.rpow_neg hs0.le, Real.sqrt_eq_rpow, one_div,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs0, Real.rpow_one]
  rw [hpow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : 0 < 1 + (r - c) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have key : C * (1 + Real.log s) * (s * Real.sqrt s) ≤ 3 * C * s ^ 2 := by
    have hss2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    calc C * (1 + Real.log s) * (s * Real.sqrt s) = (C * (s * Real.sqrt s)) * (1 + Real.log s) := by ring
      _ ≤ (C * (s * Real.sqrt s)) * (3 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3 * C * s * (Real.sqrt s * Real.sqrt s) := by ring
      _ = 3 * C * s ^ 2 := by rw [hss2]; ring
  have hss : 0 < s * Real.sqrt s := by positivity
  rw [show 12 * M * C * (1 + c ^ 2) * (1 / (s * Real.sqrt s)) * (1 + (r - c) ^ 2) =
      12 * M * C * (1 + c ^ 2) * (1 + (r - c) ^ 2) / (s * Real.sqrt s) by ring, le_div_iff₀ hss]
  have h3 : M * (C * (1 + Real.log s)) * (s * Real.sqrt s) ≤ M * (3 * C * s ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key hM
  have h4 : M * (3 * C * s ^ 2) ≤ 12 * M * C * (1 + c ^ 2) * (1 + (r - c) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hpe (by positivity : 0 ≤ 3 * M * C)
    nlinarith
  linarith

end WPA

theorem EF_cont (hRH : RiemannHypothesis) {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k)
    {M c : ℝ} (hdec : ∀ r : ℝ, ‖Zeta23.paperFT k (r : ℂ)‖ ≤ M / (1 + (r - c) ^ 2)) :
    HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))
      (Zeta23.EF.literatureRHS k) := by
  classical
  have hmult : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zetaZeroConfig.mult (ρ : ℂ) : ℂ) = (Zeta23.zeroMult (ρ : ℂ) : ℂ) := fun ρ => by
    rw [Zeta23.zetaZeroConfig_mult]
  have hgam : ∀ ρ : Zeta23.zetaZeroConfig.carrier, Zeta23.gammaOf (ρ : ℂ) = (((ρ : ℂ).im : ℝ) : ℂ) :=
    fun ρ => TMA.Kernel.gammaOf_eq_im hRH ρ.2
  have hcont : ∀ n, Continuous (WPA.kmol k n) := fun n => (WPA.kmol_contDiff hk n).continuous

  have hEF : ∀ n : ℕ, ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (WPA.kmol k n) (((ρ : ℂ).im : ℝ) : ℂ) =
        Zeta23.EF.literatureRHS (WPA.kmol k n) := fun n => by
    have h := (Zeta23.WeilEF.EF_lit_zetaZeroConfig (WPA.kmol k n) (WPA.kmol_contDiff hk n)
      (WPA.kmol_hasCompactSupport hks n)).2
    rw [← h]
    exact tsum_congr fun ρ => by rw [hmult, hgam]

  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hdec c)
    simpa using this
  set bound : Zeta23.zetaZeroConfig.carrier → ℝ :=
    fun ρ => M * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) / (1 + ((ρ : ℂ).im - c) ^ 2)) with hbound
  have hbsum : Summable bound := (WPA.summable_mult_div_shift' c).mul_left M
  have hnorm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ)‖ ≤ bound ρ := by
    intro ρ
    rw [norm_mul, Complex.norm_natCast, hbound]
    calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ‖Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ)‖
        ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (M / (1 + ((ρ : ℂ).im - c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hdec _) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hzero : Tendsto (fun n : ℕ => ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (WPA.kmol k n) (((ρ : ℂ).im : ℝ) : ℂ)) atTop
      (𝓝 (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hbsum (fun ρ => ?_) (Eventually.of_forall fun n ρ => ?_)
    · simp_rw [WPA.paperFT_kmol hk hks]
      have := ((WPA.etaFT_tendsto (((ρ : ℂ).im : ℝ) : ℂ)).mul_const
        (Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))).const_mul (Zeta23.zeroMult (ρ : ℂ) : ℂ)
      simpa using this
    · rw [WPA.paperFT_kmol hk hks]
      refine le_trans ?_ (hnorm ρ)
      rw [norm_mul, norm_mul, norm_mul]
      have := WPA.norm_etaFT_real_le n (ρ : ℂ).im
      have h0 := norm_nonneg (Zeta23.paperFT k (((ρ : ℂ).im : ℝ) : ℂ))
      have h1 := norm_nonneg ((Zeta23.zeroMult (ρ : ℂ) : ℂ))
      nlinarith [mul_nonneg h1 h0]

  have hpole : ∀ z : ℂ, Tendsto (fun n => Zeta23.paperFT (WPA.kmol k n) z) atTop (𝓝 (Zeta23.paperFT k z)) := by
    intro z
    simp_rw [WPA.paperFT_kmol hk hks]
    simpa using (WPA.etaFT_tendsto z).mul_const (Zeta23.paperFT k z)

  obtain ⟨R, hR⟩ := hks.isCompact.isBounded.subset_closedBall 0
  have hR' : tsupport k ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro x hx
    have := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have := abs_le.mp (this.trans (le_abs_self R))
    exact ⟨by linarith, by linarith⟩
  have hRn : ∀ n, tsupport (WPA.kmol k n) ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    intro n
    refine closure_minimal ?_ isClosed_Icc
    refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    have h1 := WPA.eta_supp n ha
    have h2 := hR (subset_tsupport _ hb)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp (h2.trans (le_abs_self R))
    exact ⟨by linarith, by linarith⟩
  set S := Finset.Ioc 0 ⌊Real.exp (|R| + 1)⌋₊
  have hprime_eq : ∀ g : ℝ → ℂ, tsupport g ⊆ Set.Icc (-(|R| + 1)) (|R| + 1) →
      ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n)) =
        ∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n) + g (-Real.log n)) :=
    fun g hg => tsum_eq_sum fun n hn => Zeta23.EF.prime_summand_eq_zero hg hn
  have hprime : Tendsto (fun n => ∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
      (WPA.kmol k n (Real.log m) + WPA.kmol k n (-Real.log m))) atTop
      (𝓝 (∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        (k (Real.log m) + k (-Real.log m)))) := by
    simp_rw [hprime_eq _ (hRn _), hprime_eq _ hR']
    exact tendsto_finsetSum S fun m _ =>
      ((WPA.kmol_tendsto hk _).add (WPA.kmol_tendsto hk _)).const_mul _

  obtain ⟨C, hC, hμ⟩ := abs_mu_le
  have hgB : ∀ r : ℝ, ‖(Zeta23.EF.gammaBracket r : ℂ)‖ ≤ 2 * π * C * (1 + Real.log (1 + |r|)) := by
    intro r
    rw [Complex.norm_real, Real.norm_eq_abs, WPA.gammaBracket_eq, abs_mul, abs_of_pos (by positivity)]
    have := hμ r
    nlinarith [Real.pi_pos]
  have hgBc : Continuous fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ) := by
    have : (fun r : ℝ => (Zeta23.EF.gammaBracket r : ℂ)) = fun r => ((2 * π * Zeta23.mu r : ℝ) : ℂ) := by
      funext r; rw [WPA.gammaBracket_eq]
    rw [this]
    exact Complex.continuous_ofReal.comp (continuous_const.mul WPA.mu_continuous)
  have hgamma : Tendsto (fun n => ∫ r : ℝ, Zeta23.paperFT (WPA.kmol k n) r * (Zeta23.EF.gammaBracket r : ℂ))
      atTop (𝓝 (∫ r : ℝ, Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℝ => M / (1 + (r - c) ^ 2) * (2 * π * C * (1 + Real.log (1 + |r|)))) (fun n => ?_)
      (by
        have := WPA.integrable_decay_log (M := M) (c := c) (C := 2 * π * C) hM (by positivity)
        refine this.congr (ae_of_all _ fun r => ?_)
        ring)
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
    · exact (((WPA.continuous_paperFT (hcont n) (WPA.kmol_hasCompactSupport hks n)).comp
        Complex.continuous_ofReal).mul hgBc).aestronglyMeasurable
    · rw [WPA.paperFT_kmol hk hks, norm_mul, norm_mul]
      have h1 := WPA.norm_etaFT_real_le n r
      have h2 := hdec r
      have h3 := hgB r
      have h0 := norm_nonneg (Zeta23.paperFT k (r : ℂ))
      have h4 := norm_nonneg ((Zeta23.EF.gammaBracket r : ℂ))
      have h5 := norm_nonneg (WPA.etaFT n r)
      calc ‖WPA.etaFT n r‖ * ‖Zeta23.paperFT k (r : ℂ)‖ * ‖(Zeta23.EF.gammaBracket r : ℂ)‖
          ≤ 1 * (M / (1 + (r - c) ^ 2)) * (2 * π * C * (1 + Real.log (1 + |r|))) := by gcongr
        _ = _ := by ring
    · simp_rw [WPA.paperFT_kmol hk hks]
      simpa [mul_assoc] using ((WPA.etaFT_tendsto r).mul_const
        (Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ)))
  have hRHS : Tendsto (fun n => Zeta23.EF.literatureRHS (WPA.kmol k n)) atTop
      (𝓝 (Zeta23.EF.literatureRHS k)) := by
    unfold Zeta23.EF.literatureRHS
    exact (((hpole _).add (hpole _)).sub hprime).add (hgamma.const_mul _)
  have hlim := tendsto_nhds_unique (hzero.congr fun n => hEF n) hRHS
  rw [← hlim]
  exact (Summable.of_norm_bounded hbsum hnorm).hasSum

end Distinct67
end
end Src_Distinct67_WPA_EFCont

section Src_Distinct67_WPA_WindowEF

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder FourierTransform

noncomputable section

namespace Distinct67

namespace WPA

theorem summable_mult_div_shift (γ₀ : ℝ) :
    Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + ((z : ℂ).im - γ₀) ^ 2) := by
  have hs : Summable fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) / (1 + Complex.normSq (Zeta23.gammaOf (z : ℂ))) :=
    Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam
  refine (hs.mul_left ((5 / 2) * (1 + γ₀ ^ 2))).of_nonneg_of_le (fun z => by positivity) fun z => ?_
  have hz : Zeta23.IsNontrivialZero (z : ℂ) := z.2
  obtain ⟨-, hre0, hre1⟩ := hz
  set γ := (z : ℂ).im
  have hn : Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]
    nlinarith
  have hpeetre : 1 + γ ^ 2 ≤ 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith [sq_nonneg (γ₀ * (γ - γ₀) - 1), sq_nonneg (γ - 2 * γ₀), sq_nonneg γ₀, sq_nonneg (γ - γ₀)]
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + (γ - γ₀) ^ 2 := by positivity
  have h2 : 0 < 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) := by
    have := Complex.normSq_nonneg (Zeta23.gammaOf (z : ℂ)); linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  have : 1 + Complex.normSq (Zeta23.gammaOf (z : ℂ)) ≤ 5 / 2 * (1 + γ₀ ^ 2) * (1 + (γ - γ₀) ^ 2) := by
    nlinarith
  nlinarith

theorem inv_max_sq_le {c : ℝ} (hc : 0 < c) (d : ℝ) :
    1 / max 1 |c * d| ^ 2 ≤ 2 * max 1 (1 / c ^ 2) / (1 + d ^ 2) := by
  have hM : 1 ≤ max 1 |c * d| := le_max_left _ _
  have hM2 : 0 < max 1 |c * d| ^ 2 := by positivity
  rw [div_le_div_iff₀ hM2 (by positivity), one_mul]
  rcases le_total (d ^ 2) 1 with hd | hd
  · have : 1 + d ^ 2 ≤ 2 := by linarith
    have h1 : 1 ≤ max 1 |c * d| ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ max 1 (1 / c ^ 2) := le_max_left _ _
    nlinarith
  · have hcd : |c * d| ^ 2 ≤ max 1 |c * d| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    rw [sq_abs, mul_pow] at hcd
    have h2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
    have hc2 : 0 < c ^ 2 := by positivity
    have : 1 + d ^ 2 ≤ 2 * d ^ 2 := by linarith
    calc 1 + d ^ 2 ≤ 2 * d ^ 2 := this
      _ = 2 * (1 / c ^ 2) * (c ^ 2 * d ^ 2) := by field_simp
      _ ≤ 2 * max 1 (1 / c ^ 2) * max 1 |c * d| ^ 2 := by gcongr

theorem check_real_bound (W : Window) (y : ℝ) : ‖W.check y‖ * max 1 |y| ≤ π * W.bvNorm := by
  have := W.check_bound y
  simpa using this

variable {ν : ℕ}

theorem norm_Mterm_le (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) (j k : Fin ν)
    (z : Zeta23.zetaZeroConfig.carrier) :
    ‖Mterm W ψ T ρ j k z‖ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (π * (W j).bvNorm) * (π * (W k).bvNorm) /
      max 1 |ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π)| ^ 2 := by
  set y := ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π)
  have hM : 0 < max 1 |y| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hj := check_real_bound (W j) y
  have hk := check_real_bound (W k) y
  unfold Mterm
  rw [norm_mul, norm_mul, norm_star, Complex.norm_natCast]
  rw [← le_div_iff₀ hM] at hj hk
  have h0j : 0 ≤ π * (W j).bvNorm / max 1 |y| := by have := (W j).bvNorm_nonneg; positivity
  calc (Zeta23.zeroMult (z : ℂ) : ℝ) * (‖(W j).check (y : ℂ)‖ * ‖(W k).check (y : ℂ)‖)
      ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm / max 1 |y|) * (π * (W k).bvNorm / max 1 |y|)) := by
        gcongr
    _ = _ := by field_simp

theorem summable_norm_Mterm (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) {T : ℝ} (hT : 1 < T) (ρ : ℂ)
    (j k : Fin ν) : Summable fun z => ‖Mterm W ψ T ρ j k z‖ := by
  set c := ψ * Real.log T / (2 * π)
  have hc : 0 < c := div_pos (mul_pos hψ (Real.log_pos hT)) (by positivity)
  have hs := (summable_mult_div_shift ρ.im).mul_left
    ((π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / c ^ 2)))
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => (norm_Mterm_le W ψ T ρ j k z).trans ?_
  have hy : ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) = c * ((z : ℂ).im - ρ.im) := by
    simp only [c]; ring
  rw [hy]
  have h := inv_max_sq_le hc ((z : ℂ).im - ρ.im)
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
  calc (Zeta23.zeroMult (z : ℂ) : ℝ) * (π * (W j).bvNorm) * (π * (W k).bvNorm) /
        max 1 |c * ((z : ℂ).im - ρ.im)| ^ 2
      = (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm) * (π * (W k).bvNorm)) *
          (1 / max 1 |c * ((z : ℂ).im - ρ.im)| ^ 2) := by ring
    _ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * ((π * (W j).bvNorm) * (π * (W k).bvNorm)) *
          (2 * max 1 (1 / c ^ 2) / (1 + ((z : ℂ).im - ρ.im) ^ 2)) := by gcongr
    _ = _ := by ring

open Matrix in

theorem matrix_ineq_i_aux (W : Fin ν → Window) {ψ : ℝ} (hψ : 0 < ψ) {T : ℝ} (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (∀ j k, Summable fun z => ‖Mterm W ψ T ρ j k z‖) ∧
      (Mfull W ψ T ρ - ((Zeta23.zeroMult ρ : ℕ) : ℂ) • ccStar W).PosSemidef := by
  refine ⟨fun j k => summable_norm_Mterm W hψ hT ρ j k, ?_⟩
  set a : Zeta23.zetaZeroConfig.carrier → Fin ν → ℂ := fun z j =>
    (W j).check ((ψ * ((z : ℂ).im - (ρ : ℂ).im) * Real.log T / (2 * π) : ℝ) : ℂ) with ha
  have hterm : ∀ z j k, Mterm W ψ T ρ j k z = (Zeta23.zeroMult (z : ℂ) : ℂ) * (a z j * star (a z k)) :=
    fun z j k => rfl
  have hsum : ∀ j k, Summable fun z => Mterm W ψ T ρ j k z := fun j k =>
    (summable_norm_Mterm W hψ hT ρ j k).of_norm
  have haρ : a ρ = cvec W := by
    funext j
    simp only [ha, sub_self, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Window.check_zero, cvec]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ?_
    · ext j k
      simp only [Matrix.conjTranspose_apply, Mfull, Matrix.of_apply]
      rw [tsum_star]
      refine tsum_congr fun z => ?_
      rw [hterm, hterm, star_mul', star_mul', star_star, star_natCast]
      ring
    · exact (Matrix.posSemidef_vecMulVec_self_star (cvec W)).isHermitian.smul (by simp [IsSelfAdjoint])
  ·
    set S : Zeta23.zetaZeroConfig.carrier → ℂ := fun z => ∑ j, star (x j) * a z j
    set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖S z‖ ^ 2
    have hfz : ∀ z, ∑ j, ∑ k, star (x j) * x k * Mterm W ψ T ρ j k z = (f z : ℂ) := by
      intro z
      have e : (f z : ℂ) = (Zeta23.zeroMult (z : ℂ) : ℂ) * (S z * star (S z)) := by
        simp only [f]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [e]
      simp only [hterm, S, star_sum, star_mul', star_star]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hf0 : ∀ z, 0 ≤ f z := fun z => by positivity
    have hfs : Summable f := by
      have : Summable fun z => ∑ j, ∑ k, star (x j) * x k * Mterm W ψ T ρ j k z :=
        summable_sum fun j _ => summable_sum fun k _ => (hsum j k).mul_left _
      exact (Complex.summable_ofReal.mp (this.congr hfz))
    have hq : star x ⬝ᵥ (Mfull W ψ T ρ *ᵥ x) = ((∑' z, f z : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum, ← tsum_congr hfz,
        Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => (hsum j k).mul_left _]
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Summable.tsum_finsetSum fun k _ => (hsum j k).mul_left _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      simp only [Mfull, Matrix.of_apply]
      ring
    have hρ : star x ⬝ᵥ ((((Zeta23.zeroMult ρ : ℕ) : ℂ) • ccStar W) *ᵥ x) = ((f ρ : ℝ) : ℂ) := by
      rw [smul_mulVec, dotProduct_smul, ccStar, WPA.dotProduct_vecMulVec_mulVec]
      simp only [f, S, haρ, smul_eq_mul]
      have : ‖star (cvec W) ⬝ᵥ x‖ = ‖∑ j, star (x j) * cvec W j‖ := by
        rw [← norm_star, Matrix.star_dotProduct, star_star, dotProduct]
        rfl
      rw [this]
      push_cast; ring
    rw [sub_mulVec, dotProduct_sub, hq, hρ, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
    exact hfs.le_tsum ρ fun z _ => hf0 z

def kwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (γ : ℝ) (x : ℝ) : ℂ :=
  ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T)

variable (W : Fin ν → Window) {ψ T : ℝ} (j k : Fin ν) (γ : ℝ)

theorem kwin_continuous (hψ : 0 < ψ) : Continuous (kwin W ψ T j k γ) := by
  unfold kwin
  exact (by fun_prop : Continuous fun x : ℝ => ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x))).mul
    ((phiW_continuous W hψ j k).comp (continuous_id.div_const _))

theorem kwin_eq_zero (hψ : 0 < ψ) (hT : 1 < T) {x : ℝ} (hx : ψ * Real.log T < |x|) :
    kwin W ψ T j k γ x = 0 := by
  have hL := Real.log_pos hT
  unfold kwin
  rw [phiW_eq_zero W hψ j k, mul_zero]
  rw [abs_div, abs_of_pos hL, lt_div_iff₀ hL]
  exact hx

theorem kwin_hasCompactSupport (hψ : 0 < ψ) (hT : 1 < T) : HasCompactSupport (kwin W ψ T j k γ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(ψ * Real.log T)) (b := ψ * Real.log T)) fun x hx => ?_
  apply kwin_eq_zero W j k γ hψ hT
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by have := mul_pos hψ (Real.log_pos hT); linarith)]; linarith
  · rw [abs_of_pos (by have := mul_pos hψ (Real.log_pos hT); linarith)]; exact h

theorem paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) :
    Zeta23.paperFT (kwin W ψ T j k γ) z =
      (W j).check (ψ * ((z - γ) * Real.log T / (2 * π))) *
        star ((W k).check (ψ * star ((z - γ) * Real.log T / (2 * π)))) := by
  have hL := Real.log_pos hT
  rw [← phiW_fourier W hψ j k]
  unfold Zeta23.paperFT kwin
  have h := Measure.integral_comp_mul_left (fun x : ℝ => ((Real.log T)⁻¹ : ℂ) *
    Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T) * Complex.exp (I * z * x)) (Real.log T)
  rw [abs_inv, abs_of_pos hL] at h
  have h' : ∫ x : ℝ, ((Real.log T)⁻¹ : ℂ) * Complex.exp (-(I * γ * x)) * phiW W ψ j k (x / Real.log T) *
      Complex.exp (I * z * x) = (Real.log T : ℂ) * ∫ u : ℝ, ((Real.log T)⁻¹ : ℂ) *
        Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) * phiW W ψ j k (Real.log T * u / Real.log T) *
          Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne',
      Complex.ofReal_one, one_mul]
  rw [h', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [mul_div_cancel_left₀ u hL.ne']
  have hLc : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hinv : (Real.log T : ℂ) * ((Real.log T : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hLc
  calc (Real.log T : ℂ) * (((Real.log T : ℂ))⁻¹ * Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) *
        phiW W ψ j k u * Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)))
      = ((Real.log T : ℂ) * ((Real.log T : ℂ))⁻¹) * (phiW W ψ j k u *
          (Complex.exp (-(I * γ * ((Real.log T * u : ℝ) : ℂ))) * Complex.exp (I * z * ((Real.log T * u : ℝ) : ℂ)))) := by
        ring
    _ = phiW W ψ j k u * Complex.exp (2 * π * I * u * ((z - γ) * Real.log T / (2 * π))) := by
        rw [hinv, one_mul, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp
        ring

theorem paperFT_kwin_real (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    Zeta23.paperFT (kwin W ψ T j k γ) r =
      (W j).check ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) *
        star ((W k).check ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ)) := by
  rw [paperFT_kwin W j k γ hψ hT]
  have e : (ψ : ℂ) * (((r : ℂ) - γ) * Real.log T / (2 * π)) = ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
    push_cast; ring
  have e' : (ψ : ℂ) * star (((r : ℂ) - γ) * Real.log T / (2 * π)) =
      ((ψ * (r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
    have h0 : ((r : ℂ) - γ) * (Real.log T : ℂ) / (2 * π) = (((r - γ) * Real.log T / (2 * π) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h0, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [e, e']

theorem norm_paperFT_kwin_real_le (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) /
      max 1 |ψ * (r - γ) * Real.log T / (2 * π)| ^ 2 := by
  set y := ψ * (r - γ) * Real.log T / (2 * π)
  rw [paperFT_kwin_real W j k γ hψ hT, norm_mul, norm_star]
  have hM : 0 < max 1 |y| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hj := check_real_bound (W j) y
  have hk := check_real_bound (W k) y
  rw [← le_div_iff₀ hM] at hj hk
  have h0j : 0 ≤ π * (W j).bvNorm / max 1 |y| := by have := (W j).bvNorm_nonneg; positivity
  calc ‖(W j).check (y : ℂ)‖ * ‖(W k).check (y : ℂ)‖ ≤ (π * (W j).bvNorm / max 1 |y|) *
        (π * (W k).bvNorm / max 1 |y|) := mul_le_mul hj hk (norm_nonneg _) h0j
    _ = _ := by field_simp

theorem norm_paperFT_kwin_real_le' (hψ : 0 < ψ) (hT : 1 < T) (r : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2)) /
        (1 + (r - γ) ^ 2) := by
  set c := ψ * Real.log T / (2 * π)
  have hc : 0 < c := div_pos (mul_pos hψ (Real.log_pos hT)) (by positivity)
  refine (norm_paperFT_kwin_real_le W j k γ hψ hT r).trans ?_
  have hy : ψ * (r - γ) * Real.log T / (2 * π) = c * (r - γ) := by simp only [c]; ring
  rw [hy]
  have h := inv_max_sq_le hc (r - γ)
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  calc (π * (W j).bvNorm) * (π * (W k).bvNorm) / max 1 |c * (r - γ)| ^ 2
      = (π * (W j).bvNorm) * (π * (W k).bvNorm) * (1 / max 1 |c * (r - γ)| ^ 2) := by ring
    _ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / c ^ 2) / (1 + (r - γ) ^ 2)) := by gcongr
    _ = _ := by ring

theorem Mterm_eq_paperFT (hψ : 0 < ψ) (hT : 1 < T) (ρ : ℂ) (z : Zeta23.zetaZeroConfig.carrier) :
    Mterm W ψ T ρ j k z = (Zeta23.zeroMult (z : ℂ) : ℂ) * Zeta23.paperFT (kwin W ψ T j k ρ.im) ((z : ℂ).im : ℝ) := by
  rw [paperFT_kwin_real W j k ρ.im hψ hT]
  rfl

theorem Mfull_eq_literatureRHS (hRH : RiemannHypothesis) (hψ : 0 < ψ) (hT : 1 < T) (ρ : ℂ) :
    Mfull W ψ T ρ j k = Zeta23.EF.literatureRHS (kwin W ψ T j k ρ.im) := by
  have h := EF_cont hRH (kwin_continuous W j k ρ.im hψ) (kwin_hasCompactSupport W j k ρ.im hψ hT)
    (norm_paperFT_kwin_real_le' W j k ρ.im hψ hT)
  rw [← h.tsum_eq]
  simp only [Mfull, Matrix.of_apply]
  exact tsum_congr fun z => Mterm_eq_paperFT W j k hψ hT ρ z

theorem prime_sum_kwin (hψ : 0 < ψ) (hT : 1 < T) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (kwin W ψ T j k ρ.im (Real.log n) + kwin W ψ T j k ρ.im (-Real.log n)) =
      Jwin W ψ T j k ρ + star (Jwin W ψ T k j ρ) := by
  have hL := Real.log_pos hT
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊T ^ ψ⌋₊)]
  · unfold Jwin
    rw [star_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    have hpow := FejerMultiplicity.on_line_power hρ hn1
    have hφ := phiW_neg W ψ j k (Real.log n / Real.log T)
    rw [mul_add]
    congr 1
    · simp only [kwin, un]
      rw [hpow]
      push_cast
      ring
    · simp only [kwin, un]
      rw [neg_div, hφ, hpow]
      simp only [star_mul', Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_neg,
        Complex.conj_I]
      push_cast
      have e : ∀ a x : ℂ, -(I * a * -x) = - -I * a * x := fun a x => by ring
      simp only [e]
      ring
  · intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hlt := lt_un_of_not_mem hT hpos hn
      unfold un at hlt
      rw [lt_div_iff₀ hL] at hlt
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpos)
      rw [kwin_eq_zero W j k ρ.im hψ hT (by rw [abs_of_nonneg hlog]; linarith),
        kwin_eq_zero W j k ρ.im hψ hT (by rw [abs_neg, abs_of_nonneg hlog]; linarith)]
      simp

theorem integrable_paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    Integrable fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r := by
  refine ((integrable_inv_one_add_sq.comp_sub_right γ).const_mul
    ((π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2)))).mono'
    ((continuous_paperFT (kwin_continuous W j k γ hψ) (kwin_hasCompactSupport W j k γ hψ hT)).comp
      Complex.continuous_ofReal).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  refine (norm_paperFT_kwin_real_le' W j k γ hψ hT r).trans (le_of_eq ?_)
  simp only [Function.comp, div_eq_mul_inv]

theorem integral_paperFT_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r = 2 * π * (((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k := by
  have hc := kwin_continuous W j k γ (T := T) hψ
  have hcs := kwin_hasCompactSupport W j k γ hψ hT
  have hP := integrable_paperFT_kwin W j k γ hψ hT
  have hF : Integrable (𝓕 (kwin W ψ T j k γ)) := by
    have := hP.comp_mul_left' (show (-(2 * π) : ℝ) ≠ 0 by have := Real.pi_pos; linarith)
    refine this.congr (ae_of_all _ fun ξ => ?_)
    simp only [Function.comp]
    rw [Zeta23.EF.paperFT_ofReal_eq_fourier]
    congr 1
    field_simp
  have hinv := Zeta23.EF.paper_inversion hc (hc.integrable_of_hasCompactSupport hcs) hF 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hinv
  have h0 : kwin W ψ T j k γ 0 = (((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k := by
    simp [kwin, Gmat]
  rw [h0] at hinv
  have h2π : (2 * π : ℂ) ≠ 0 := by have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r
      = 2 * π * (1 / (2 * π) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r) := by field_simp
    _ = 2 * π * ((((Real.log T)⁻¹ : ℝ) : ℂ) * Gmat W ψ j k) := by rw [← hinv]
    _ = _ := by ring

theorem gamma_kwin (hψ : 0 < ψ) (hT : 1 < T) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * (Zeta23.EF.gammaBracket r : ℂ) =
      ((lambdaGamma T γ : ℝ) : ℂ) * Gmat W ψ j k +
        ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r *
          ((Zeta23.mu r - 1 / (2 * π) * Real.log (|γ| / (2 * π)) : ℝ) : ℂ) := by
  have hL := Real.log_pos hT
  rw [Zeta23.EF.gamma_term]
  have hP := integrable_paperFT_kwin W j k γ hψ hT
  set c₀ := 1 / (2 * π) * Real.log (|γ| / (2 * π))
  obtain ⟨C, hC, hμ⟩ := abs_mu_le
  set M := (π * (W j).bvNorm) * (π * (W k).bvNorm) * (2 * max 1 (1 / (ψ * Real.log T / (2 * π)) ^ 2))
  have hM : 0 ≤ M := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  have hcP : Continuous fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r :=
    (continuous_paperFT (kwin_continuous W j k γ hψ) (kwin_hasCompactSupport W j k γ hψ hT)).comp
      Complex.continuous_ofReal
  have hint1 : Integrable fun r : ℝ => Zeta23.paperFT (kwin W ψ T j k γ) r *
      ((Zeta23.mu r - c₀ : ℝ) : ℂ) := by
    have hb := (integrable_decay_log (M := M) (c := γ) (C := C) hM hC).add
      ((integrable_inv_one_add_sq.comp_sub_right γ).const_mul (M * |c₀|))
    refine hb.mono' (hcP.mul (Complex.continuous_ofReal.comp
      (mu_continuous.sub continuous_const))).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_paperFT_kwin_real_le' W j k γ hψ hT r
    have h2 : |Zeta23.mu r - c₀| ≤ C * (1 + Real.log (1 + |r|)) + |c₀| := (abs_sub _ _).trans (by linarith [hμ r])
    have hd : 0 < 1 + (r - γ) ^ 2 := by positivity
    calc ‖Zeta23.paperFT (kwin W ψ T j k γ) r‖ * |Zeta23.mu r - c₀|
        ≤ M / (1 + (r - γ) ^ 2) * (C * (1 + Real.log (1 + |r|)) + |c₀|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = M / (1 + (r - γ) ^ 2) * (C * (1 + Real.log (1 + |r|))) + M * |c₀| * (1 + (r - γ) ^ 2)⁻¹ := by
          field_simp
  have hsplit : ∫ τ : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) τ * (Zeta23.mu τ : ℂ) =
      (∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)) +
        (c₀ : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r := by
    rw [← integral_const_mul, ← integral_add hint1 (hP.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only
    push_cast; ring
  rw [hsplit, integral_paperFT_kwin W j k γ hψ hT, add_comm]
  congr 1
  have hlam : lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Real.log T := by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [hlam]
  simp only [c₀]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp

theorem Mfull_sub_eq (hRH : RiemannHypothesis) (hψ : 0 < ψ) (hT : 1 < T) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    Mfull W ψ T ρ j k - (((lambdaGamma T ρ.im : ℝ) : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ -
        star (Jwin W ψ T k j ρ)) =
      Zeta23.paperFT (kwin W ψ T j k ρ.im) (I / 2) + Zeta23.paperFT (kwin W ψ T j k ρ.im) (-I / 2) +
        ∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k ρ.im) r *
          ((Zeta23.mu r - 1 / (2 * π) * Real.log (|ρ.im| / (2 * π)) : ℝ) : ℂ) := by
  rw [Mfull_eq_literatureRHS W j k hRH hψ hT ρ, Zeta23.EF.literatureRHS, prime_sum_kwin W j k hψ hT hρ,
    gamma_kwin W j k ρ.im hψ hT]
  ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_WindowEF

section Src_Distinct67_WPA_EFBounds

open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

theorem integrable_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : Integrable fun v : ℝ => ϱ ^ 2 / (ϱ ^ 2 + v ^ 2) := by
  refine (integrable_inv_one_add_sq.comp_div hϱ.ne').congr (ae_of_all _ fun v => ?_)
  simp only
  field_simp

theorem integral_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : ∫ v : ℝ, ϱ ^ 2 / (ϱ ^ 2 + v ^ 2) = π * ϱ := by
  have h := Measure.integral_comp_div (fun v : ℝ => (1 + v ^ 2)⁻¹) ϱ
  rw [integral_univ_inv_one_add_sq, abs_of_pos hϱ, smul_eq_mul] at h
  rw [← mul_comm, ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  field_simp

theorem integral_near {ϱ X : ℝ} (hϱ : 0 < ϱ) (hX : 0 ≤ X) :
    ∫ t in Set.Ioi 0, Set.indicator (Set.Iic X) (fun t : ℝ => ϱ / (ϱ + t)) t = ϱ * Real.log (1 + X / ϱ) := by
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hX]
  have e : (fun t : ℝ => ϱ / (ϱ + t)) = fun t => ϱ * (ϱ + t)⁻¹ := by funext t; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left (fun x => x⁻¹),
    integral_inv]
  · congr 1
    rw [add_zero]
    congr 1
    field_simp
  · rw [Set.uIcc_of_le (by linarith)]
    intro h
    exact absurd h.1 (by linarith)

theorem integrableOn_near {ϱ X : ℝ} (hϱ : 0 < ϱ) :
    IntegrableOn (Set.indicator (Set.Iic X) (fun t : ℝ => ϱ / (ϱ + t))) (Set.Ioi 0) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic]
  refine (ContinuousOn.integrableOn_Icc (a := 0) (b := X) ?_).mono_set ?_
  · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht => ?_
    have := ht.1; positivity
  · rintro t ⟨h1, h2⟩; exact ⟨le_of_lt h2, h1⟩

theorem integral_Ioi_inv_sq {X : ℝ} (hX : 0 < X) : ∫ t in Set.Ioi X, t ^ (-2 : ℝ) = 1 / X := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hX]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

theorem integral_Ioi_rpow_three_halves {X : ℝ} (hX : 0 < X) :
    ∫ t in Set.Ioi X, t ^ (-(3 / 2) : ℝ) = 2 / Real.sqrt X := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hX]
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem mu_near {C : ℝ} (hS : ∀ τ : ℝ, 1 ≤ |τ| →
    |Zeta23.mu τ - 1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ C / τ ^ 2)
    {γ v : ℝ} (hγ : 2 ≤ |γ|) (hv : |v| ≤ |γ| / 2) :
    |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤ 4 * max C 0 / γ ^ 2 + |v| / (π * |γ|) := by
  have hγ0 : 0 < |γ| := by linarith
  have h1 : |γ| / 2 ≤ |v + γ| := by
    have := abs_sub_abs_le_abs_sub γ (-v)
    rw [sub_neg_eq_add, abs_neg, add_comm γ v] at this
    linarith
  have hτ : 1 ≤ |v + γ| := by linarith
  have hS' := hS _ hτ
  have hγ2 : 0 < γ ^ 2 := by nlinarith [sq_abs γ]
  have hsq : γ ^ 2 / 4 ≤ (v + γ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, sq_abs, sq_abs] at this
    norm_num at this
    linarith
  have hC1 : C / (v + γ) ^ 2 ≤ 4 * max C 0 / γ ^ 2 := by
    have hpos : 0 < (v + γ) ^ 2 := by linarith
    calc C / (v + γ) ^ 2 ≤ max C 0 / (v + γ) ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
      _ ≤ max C 0 / (γ ^ 2 / 4) := div_le_div_of_nonneg_left (le_max_right _ _) (div_pos hγ2 (by norm_num)) hsq
      _ = 4 * max C 0 / γ ^ 2 := by field_simp

  set x := |v + γ| / |γ| with hx
  have hx0 : 1 / 2 ≤ x := by rw [hx, le_div_iff₀ hγ0]; linarith
  have hxv : |x - 1| ≤ |v| / |γ| := by
    rw [hx, div_sub_one hγ0.ne', abs_div, abs_of_pos hγ0]
    exact div_le_div_of_nonneg_right (by
      have := abs_abs_sub_abs_le_abs_sub (v + γ) γ
      simpa using this) hγ0.le
  have hlog : |Real.log x| ≤ 2 * (|v| / |γ|) := by
    have hxpos : 0 < x := by linarith
    have u1 := Real.log_le_sub_one_of_pos hxpos
    have u2 := Real.one_sub_inv_le_log_of_pos hxpos
    have u3 : 1 - x⁻¹ = (x - 1) / x := by field_simp
    rw [abs_le] at hxv ⊢
    constructor
    · rw [u3] at u2
      have : -(2 * (|v| / |γ|)) ≤ (x - 1) / x := by
        rw [le_div_iff₀ hxpos]
        have : 0 ≤ |v| / |γ| := by positivity
        nlinarith
      linarith
    · linarith
  have hlog' : Real.log (|v + γ| / (2 * π)) - Real.log (|γ| / (2 * π)) = Real.log x := by
    rw [hx, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  have htri : |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤
      |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|v + γ| / (2 * π))| + 1 / (2 * π) * |Real.log x| := by
    have : Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π)) =
        (Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|v + γ| / (2 * π))) + 1 / (2 * π) * Real.log x := by
      rw [← hlog']; ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  refine htri.trans ?_
  have : 1 / (2 * π) * |Real.log x| ≤ |v| / (π * |γ|) := by
    calc 1 / (2 * π) * |Real.log x| ≤ 1 / (2 * π) * (2 * (|v| / |γ|)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = |v| / (π * |γ|) := by field_simp
  linarith

theorem mu_far {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ τ : ℝ, |Zeta23.mu τ| ≤ C * (1 + Real.log (1 + |τ|)))
    {γ v : ℝ} (hγ : 2 ≤ |γ|) (hv : |γ| / 2 < |v|) :
    |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))| ≤ 3 * (C + 1) * (1 + Real.log |v|) := by
  have hv1 : 1 < |v| := by linarith
  have hlv : 0 ≤ Real.log |v| := Real.log_nonneg hv1.le
  have h4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
    have he : 2.7 < Real.exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have : 4 / Real.exp 1 - 1 ≤ 1 := by rw [div_sub_one (Real.exp_pos 1).ne', div_le_one (Real.exp_pos 1)]; linarith
    linarith
  have hlogπ : Real.log (4 * π) ≤ 3 := by
    have hπ : π < 3.15 := Real.pi_lt_d2
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * π / Real.exp 2 by positivity)
    rw [Real.log_div (by positivity) (Real.exp_pos 2).ne', Real.log_exp] at this
    have he : 7.3 < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have : 4 * π / Real.exp 2 - 1 ≤ 1 := by
      rw [div_sub_one (Real.exp_pos 2).ne', div_le_one (Real.exp_pos 2)]; nlinarith
    linarith

  have hA : |Zeta23.mu (v + γ)| ≤ C * (3 + Real.log |v|) := by
    refine (hμ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hle : 1 + |v + γ| ≤ 4 * |v| := by
      have := abs_add_le v γ; linarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith

  have hB : |Real.log (|γ| / (2 * π))| ≤ 3 + Real.log |v| := by
    have hg : 0 < |γ| := by linarith
    rw [Real.log_div hg.ne' (by positivity)]
    have hlg : 0 ≤ Real.log |γ| := Real.log_nonneg (by linarith)
    have hl2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hlγ : Real.log |γ| ≤ Real.log 2 + Real.log |v| := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hg (by linarith)
    have : Real.log 2 + Real.log (2 * π) = Real.log (4 * π) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    rw [abs_le]; constructor <;> linarith
  have hpi : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  calc |Zeta23.mu (v + γ) - 1 / (2 * π) * Real.log (|γ| / (2 * π))|
      ≤ |Zeta23.mu (v + γ)| + 1 / (2 * π) * |Real.log (|γ| / (2 * π))| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    _ ≤ C * (3 + Real.log |v|) + 1 * (3 + Real.log |v|) := by
        gcongr
    _ ≤ 3 * (C + 1) * (1 + Real.log |v|) := by nlinarith

theorem inv_max_le_rho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) (v : ℝ) :
    1 / max 1 (|v| / ϱ) ^ 2 ≤ 2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2)) := by
  have hM : 0 < max 1 (|v| / ϱ) ^ 2 := by positivity
  rcases le_total |v| ϱ with h | h
  · rw [max_eq_left (by rw [div_le_one hϱ]; exact h), one_pow, div_one]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith [sq_abs v, abs_nonneg v]
  · rw [max_eq_right (by rw [le_div_iff₀ hϱ, one_mul]; exact h), div_pow, one_div_div, sq_abs,
      ← mul_div_assoc, div_le_div_iff₀ (by nlinarith [sq_abs v]) (by positivity)]
    have : ϱ ^ 2 ≤ v ^ 2 := by nlinarith [sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ϱ)]

theorem inv_max_mul_abs_le {ϱ : ℝ} (hϱ : 0 < ϱ) (v : ℝ) :
    1 / max 1 (|v| / ϱ) ^ 2 * |v| ≤ 2 * (ϱ * (ϱ / (ϱ + |v|))) := by
  have hv := abs_nonneg v
  rw [show 2 * (ϱ * (ϱ / (ϱ + |v|))) = 2 * ϱ ^ 2 / (ϱ + |v|) by ring, le_div_iff₀ (by positivity)]
  rcases le_total |v| ϱ with h | h
  · rw [max_eq_left (by rw [div_le_one hϱ]; exact h), one_pow, div_one, one_mul]
    nlinarith
  · rw [max_eq_right (by rw [le_div_iff₀ hϱ, one_mul]; exact h), div_pow, one_div_div]
    have hv0 : 0 < |v| := lt_of_lt_of_le hϱ h
    have e : ϱ ^ 2 / |v| ^ 2 * |v| * (ϱ + |v|) = ϱ ^ 2 * (ϱ + |v|) / |v| := by field_simp
    rw [e, div_le_iff₀ hv0]
    nlinarith

theorem inv_max_le_rho_div_sq {ϱ : ℝ} (hϱ : 0 < ϱ) {v : ℝ} (hv : v ≠ 0) :
    1 / max 1 (|v| / ϱ) ^ 2 ≤ ϱ ^ 2 * |v| ^ (-2 : ℝ) := by
  have hv0 : 0 < |v| := abs_pos.mpr hv
  have h1 : |v| / ϱ ≤ max 1 (|v| / ϱ) := le_max_right _ _
  have h2 : (|v| / ϱ) ^ 2 ≤ max 1 (|v| / ϱ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.rpow_neg hv0.le, Real.rpow_two, div_le_iff₀ (by positivity)]
  rw [div_pow] at h2
  calc 1 = (ϱ ^ 2 * (|v| ^ 2)⁻¹) * ((|v| ^ 2) / ϱ ^ 2) := by field_simp
    _ ≤ (ϱ ^ 2 * (|v| ^ 2)⁻¹) * max 1 (|v| / ϱ) ^ 2 := by gcongr

variable {ν : ℕ}

theorem norm_paperFT_kwin_shift (W : Fin ν → Window) (j k : Fin ν) {ψ T : ℝ} (γ : ℝ) (hψ : 0 < ψ)
    (hT : 1 < T) (v : ℝ) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) ((v + γ : ℝ) : ℂ)‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * (1 / max 1 (|v| / (2 * π / (ψ * Real.log T))) ^ 2) := by
  have h := norm_paperFT_kwin_real_le W j k γ hψ hT (v + γ)
  have hL := Real.log_pos hT
  have e : |ψ * (v + γ - γ) * Real.log T / (2 * π)| = |v| / (2 * π / (ψ * Real.log T)) := by
    rw [add_sub_cancel_right, abs_div, abs_mul, abs_mul, abs_of_pos hψ, abs_of_pos hL,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    field_simp
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in

theorem norm_R_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν : ℕ} (W : Fin ν → Window) (j k : Fin ν) {ψ T γ : ℝ},
    0 < ψ → 1 < T → 2 ≤ |γ| →
    ‖∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r *
        ((Zeta23.mu r - 1 / (2 * π) * Real.log (|γ| / (2 * π)) : ℝ) : ℂ)‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * K *
        ((2 * π / (ψ * Real.log T)) / γ ^ 2 + (2 * π / (ψ * Real.log T)) ^ 2 *
          (1 + Real.log (1 + |γ|) + Real.log (1 + ψ * Real.log T / (2 * π))) / |γ|) := by
  obtain ⟨CS, hCS⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨Cμ, hCμ0, hμ⟩ := abs_mu_le
  set K₀ := 3 * (Cμ + 1) with hK₀
  set CS' := max CS 0 with hCS'
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hCS'0 : 0 ≤ CS' := le_max_right _ _
  refine ⟨8 * π * CS' + 4 / π + 20 * K₀, by positivity, ?_⟩
  intro ν W j k ψ T γ hψ hT hγ
  have hL := Real.log_pos hT
  set ϱ := 2 * π / (ψ * Real.log T) with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hinvϱ : ψ * Real.log T / (2 * π) = 1 / ϱ := by rw [hϱdef]; field_simp
  rw [hinvϱ]
  set A := (π * (W j).bvNorm) * (π * (W k).bvNorm) with hA
  have hA0 : 0 ≤ A := by have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  set c₀ := 1 / (2 * π) * Real.log (|γ| / (2 * π))
  set X := |γ| / 2 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hX0 : 0 < X := by linarith
  have hγ0 : 0 < |γ| := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  set h₁ : ℝ → ℝ := fun t => ϱ / (ϱ + t)
  set h₂ : ℝ → ℝ := fun t => (1 + Real.log X) * t ^ (-2 : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ)
  set g : ℝ → ℝ := fun t => 1 / (π * |γ|) * (2 * ϱ * Set.indicator (Set.Iic X) h₁ t) +
    K₀ * ϱ ^ 2 * Set.indicator (Set.Ioi X) h₂ t with hg
  set G : ℝ → ℝ := fun v => A * (4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) + g |v|) with hG
  set F : ℝ → ℝ := fun v => ‖Zeta23.paperFT (kwin W ψ T j k γ) ((v + γ : ℝ) : ℂ)‖ * |Zeta23.mu (v + γ) - c₀|

  have hpt : ∀ v, F v ≤ G v := by
    intro v
    have hm := norm_paperFT_kwin_shift W j k γ hψ hT v
    rw [← hϱdef] at hm
    set q := 1 / max 1 (|v| / ϱ) ^ 2
    have hq0 : 0 ≤ q := by positivity
    have hf0 : ∀ t, 0 ≤ Set.indicator (Set.Ioi X) h₂ t := fun t =>
      Set.indicator_nonneg (fun t ht => by
        have : 0 < t := lt_trans hX0 ht
        positivity) _
    have hfirst : 0 ≤ 4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) := by positivity
    rcases le_or_gt |v| X with hv | hv
    ·
      have hB := mu_near hCS hγ hv
      have hind : Set.indicator (Set.Iic X) h₁ |v| = ϱ / (ϱ + |v|) := Set.indicator_of_mem (Set.mem_Iic.mpr hv) h₁
      have hind2 : Set.indicator (Set.Ioi X) h₂ |v| = 0 :=
        Set.indicator_of_notMem (fun h => absurd h (not_lt.mpr hv)) _
      have hq1 := inv_max_le_rho_sq hϱ v
      have hq2 := inv_max_mul_abs_le hϱ v
      calc F v ≤ A * q * (4 * CS' / γ ^ 2 + |v| / (π * |γ|)) :=
            mul_le_mul hm hB (abs_nonneg _) (by positivity)
        _ = A * (4 * CS' / γ ^ 2 * q + 1 / (π * |γ|) * (q * |v|)) := by ring
        _ ≤ A * (4 * CS' / γ ^ 2 * (2 * (ϱ ^ 2 / (ϱ ^ 2 + v ^ 2))) +
              1 / (π * |γ|) * (2 * (ϱ * (ϱ / (ϱ + |v|))))) := by gcongr
        _ = G v := by
            simp only [hG, hg, hind, hind2, mul_zero, add_zero]
            ring
    ·
      have hB := mu_far hCμ0 hμ hγ hv
      have hv0 : 0 < |v| := lt_trans hX0 hv
      have hvne : v ≠ 0 := abs_pos.mp hv0
      have hind : Set.indicator (Set.Iic X) h₁ |v| = 0 :=
        Set.indicator_of_notMem (fun h => absurd (Set.mem_Iic.mp h) (not_le.mpr hv)) _
      have hind2 : Set.indicator (Set.Ioi X) h₂ |v| = h₂ |v| := Set.indicator_of_mem hv _
      have hq3 := inv_max_le_rho_div_sq hϱ hvne

      have hlog : 1 + Real.log |v| ≤ (1 + Real.log X) + 2 * Real.sqrt |v| / Real.sqrt X := by
        have hy : 0 < |v| / X := by positivity
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
        rw [Real.log_sqrt hy.le, Real.log_div hv0.ne' hX0.ne', Real.sqrt_div' _ hX0.le] at h1
        have : 0 ≤ Real.sqrt |v| / Real.sqrt X := by positivity
        rw [mul_div_assoc]
        linarith
      have hrp : |v| ^ (-2 : ℝ) * Real.sqrt |v| = |v| ^ (-(3 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
        norm_num
      calc F v ≤ A * q * (K₀ * (1 + Real.log |v|)) := mul_le_mul hm hB (abs_nonneg _) (by positivity)
        _ ≤ A * (ϱ ^ 2 * |v| ^ (-2 : ℝ)) * (K₀ * ((1 + Real.log X) + 2 * Real.sqrt |v| / Real.sqrt X)) := by
            have : 0 ≤ 1 + Real.log |v| := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ |v|); linarith
            gcongr
        _ = A * (K₀ * ϱ ^ 2 * h₂ |v|) := by
            simp only [h₂]
            rw [← hrp]
            field_simp
        _ ≤ G v := by
            simp only [hG, hg, hind, hind2, mul_zero, zero_add]
            nlinarith [mul_nonneg hA0 hfirst]

  have hh₁m : Measurable h₁ := measurable_const.div (measurable_const.add measurable_id)
  have hh₂m : Measurable h₂ :=
    (measurable_const.mul (measurable_id.pow_const _)).add (measurable_const.mul (measurable_id.pow_const _))
  have hint_near : Integrable fun v : ℝ => Set.indicator (Set.Iic X) h₁ |v| := by
    refine ((integrable_indicator_iff (s := Set.Icc (-X) X) (f := fun _ : ℝ => (1 : ℝ)) measurableSet_Icc).mpr
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc]))).mono'
      ((hh₁m.indicator measurableSet_Iic).comp measurable_abs).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    by_cases hv : |v| ≤ X
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hv),
        Set.indicator_of_mem (show v ∈ Set.Icc (-X) X from abs_le.mp hv)]
      simp only [h₁, Real.norm_eq_abs]
      have := abs_nonneg v
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    · rw [Set.indicator_of_notMem (fun h => hv (Set.mem_Iic.mp h)), norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hfar_bd : ∀ t : ℝ, X < t → h₂ t ≤ (1 + Real.log X + 2 / Real.sqrt X) * (2 : ℝ) ^ (3 / 2 : ℝ) *
      (1 + t) ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hA1 : t ^ (-2 : ℝ) ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hA2 : t ^ (-(3 / 2) : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ) := by
      have h := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < 1 + t) (by linarith : 1 + t ≤ 2 * t)
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
      have h2 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc t ^ (-(3 / 2) : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(3 / 2) : ℝ)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h h2.le
    have hsX : 0 ≤ 2 / Real.sqrt X := by positivity
    simp only [h₂]
    calc (1 + Real.log X) * t ^ (-2 : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ)
        ≤ (1 + Real.log X) * t ^ (-(3 / 2) : ℝ) + 2 / Real.sqrt X * t ^ (-(3 / 2) : ℝ) := by gcongr
      _ = (1 + Real.log X + 2 / Real.sqrt X) * t ^ (-(3 / 2) : ℝ) := by ring
      _ ≤ (1 + Real.log X + 2 / Real.sqrt X) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + t) ^ (-(3 / 2) : ℝ)) := by gcongr
      _ = _ := by ring
  have hint_far : Integrable fun v : ℝ => Set.indicator (Set.Ioi X) h₂ |v| := by
    refine ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul
      ((1 + Real.log X + 2 / Real.sqrt X) * (2 : ℝ) ^ (3 / 2 : ℝ))).mono'
      ((hh₂m.indicator measurableSet_Ioi).comp measurable_abs).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    by_cases hv : X < |v|
    · rw [Set.indicator_of_mem (show |v| ∈ Set.Ioi X from hv)]
      have hv0 : 0 < |v| := lt_trans hX0 hv
      have h0 : 0 ≤ h₂ |v| := by simp only [h₂]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs]
      have := hfar_bd |v| hv
      linarith
    · rw [Set.indicator_of_notMem (show |v| ∉ Set.Ioi X from hv), norm_zero]
      positivity
  have hgint : Integrable fun v : ℝ => g |v| :=
    ((hint_near.const_mul (2 * ϱ)).const_mul (1 / (π * |γ|))).add (hint_far.const_mul (K₀ * ϱ ^ 2))
  have hGint : Integrable G :=
    (((integrable_rho_sq hϱ).const_mul 2).const_mul (4 * CS' / γ ^ 2)).add hgint |>.const_mul A

  have h1 : ‖∫ r : ℝ, Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)‖ ≤ ∫ v, F v := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_add_right_eq_self (fun r : ℝ =>
      ‖Zeta23.paperFT (kwin W ψ T j k γ) r * ((Zeta23.mu r - c₀ : ℝ) : ℂ)‖) γ]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∫ v, F v ≤ ∫ v, G v :=
    integral_mono_of_nonneg (ae_of_all _ fun v => by simp only [F]; positivity) hGint (ae_of_all _ hpt)

  have hnearI : ∫ t in Set.Ioi 0, Set.indicator (Set.Iic X) h₁ t = ϱ * Real.log (1 + X / ϱ) :=
    integral_near hϱ hX0.le
  have hfarI : ∫ t in Set.Ioi 0, Set.indicator (Set.Ioi X) h₂ t =
      (1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X) := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hX0.le]
    have i1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
    have i2 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Set.Ioi X) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0
    simp only [h₂]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioi_inv_sq hX0, integral_Ioi_rpow_three_halves hX0]
  have hnearOn : IntegrableOn (Set.indicator (Set.Iic X) h₁) (Set.Ioi 0) := integrableOn_near hϱ
  have hfarOn : IntegrableOn (Set.indicator (Set.Ioi X) h₂) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left hX0.le]
    exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) hX0).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hX0).const_mul _)
  have hgI : ∫ t in Set.Ioi 0, g t = 1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ))) +
      K₀ * ϱ ^ 2 * ((1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X)) := by
    simp only [hg]
    rw [integral_add ((hnearOn.const_mul _).const_mul _) (hfarOn.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hnearI, hfarI]
  have h3 : ∫ v, G v = A * (4 * CS' / γ ^ 2 * (2 * (π * ϱ)) +
      2 * (1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ))) +
        K₀ * ϱ ^ 2 * ((1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X)))) := by
    simp only [hG]
    rw [integral_const_mul, integral_add (((integrable_rho_sq hϱ).const_mul 2).const_mul _) hgint,
      integral_const_mul, integral_const_mul, integral_rho_sq hϱ, integral_comp_abs (f := g), hgI]

  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsX0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hfar_simp : (1 + Real.log X) * (1 / X) + 2 / Real.sqrt X * (2 / Real.sqrt X) =
      2 * (5 + Real.log X) / |γ| := by
    rw [show 2 / Real.sqrt X * (2 / Real.sqrt X) = 4 / (Real.sqrt X * Real.sqrt X) by ring, hsX, hX]
    field_simp
    ring
  have hLg : 0 ≤ Real.log (1 + |γ|) := Real.log_nonneg (by linarith)
  have hiϱ : 0 ≤ 1 / ϱ := by positivity
  have hLϱ : 0 ≤ Real.log (1 + 1 / ϱ) := Real.log_nonneg (by linarith)
  have hlogX : Real.log X ≤ Real.log (1 + |γ|) := Real.log_le_log hX0 (by rw [hX]; linarith)
  have hlog1 : Real.log (1 + X / ϱ) ≤ Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    apply Real.log_le_log (by positivity)
    have : X / ϱ ≤ |γ| * (1 / ϱ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by rw [hX]; linarith) hϱ.le
    rw [show (1 + |γ|) * (1 + 1 / ϱ) = 1 + 1 / ϱ + |γ| + |γ| * (1 / ϱ) by ring]
    linarith [abs_nonneg γ]
  rw [hfar_simp] at h3
  refine h1.trans (h2.trans (le_of_eq h3 |>.trans ?_))
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  set P := ϱ / γ ^ 2
  set Q := ϱ ^ 2 / |γ|
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set B := Q * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ))
  have hB0 : 0 ≤ B := by positivity
  have e1 : 4 * CS' / γ ^ 2 * (2 * (π * ϱ)) = 8 * π * CS' * P := by simp only [P]; ring
  have e2 : 2 * (1 / (π * |γ|) * (2 * ϱ * (ϱ * Real.log (1 + X / ϱ)))) =
      4 / π * (Q * Real.log (1 + X / ϱ)) := by
    simp only [Q]; field_simp; ring
  have e3 : 2 * (K₀ * ϱ ^ 2 * (2 * (5 + Real.log X) / |γ|)) = 4 * K₀ * (Q * (5 + Real.log X)) := by
    simp only [Q]; field_simp; ring
  have e4 : ϱ ^ 2 * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ)) / |γ| = B := by
    simp only [B, Q]; ring
  rw [mul_add 2, e1, e2, e3, e4]
  have hπ : 0 < 4 / π := by positivity
  have k1 : 8 * π * CS' * P ≤ 8 * π * CS' * (P + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k2 : 4 / π * (Q * Real.log (1 + X / ϱ)) ≤ 4 / π * (P + B) := by
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    have : Q * Real.log (1 + X / ϱ) ≤ B := by
      simp only [B]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    linarith
  have k3 : 4 * K₀ * (Q * (5 + Real.log X)) ≤ 20 * K₀ * (P + B) := by
    have h5 : Q * (5 + Real.log X) ≤ 5 * B := by
      have hb : 5 * B = Q * (5 * (1 + Real.log (1 + |γ|) + Real.log (1 + 1 / ϱ))) := by simp only [B]; ring
      rw [hb]
      exact mul_le_mul_of_nonneg_left (by linarith) hQ0
    have h6 : 4 * K₀ * (Q * (5 + Real.log X)) ≤ 4 * K₀ * (5 * B) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : 20 * K₀ * B ≤ 20 * K₀ * (P + B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc 8 * π * CS' * P + (4 / π * (Q * Real.log (1 + X / ϱ)) + 4 * K₀ * (Q * (5 + Real.log X)))
      ≤ 8 * π * CS' * (P + B) + (4 / π * (P + B) + 20 * K₀ * (P + B)) := by linarith
    _ = (8 * π * CS' + 4 / π + 20 * K₀) * (P + B) := by ring

theorem norm_pole_le (W : Fin ν → Window) (j k : Fin ν) {ψ T : ℝ} (γ : ℝ) (hψ : 0 < ψ) (hT : 1 < T)
    {s : ℂ} (hs : s.re = 0) (hsi : |s.im| = 1 / 2) :
    ‖Zeta23.paperFT (kwin W ψ T j k γ) s‖ ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) *
      (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / (2 * π / (ψ * Real.log T))) ^ 2) := by
  have hL := Real.log_pos hT
  rw [paperFT_kwin W j k γ hψ hT, norm_mul, norm_star]
  set w : ℂ := (s - γ) * Real.log T / (2 * π)
  have hre : ∀ y : ℂ, y = ψ * w ∨ y = ψ * star w → |y.re| = |γ| / (2 * π / (ψ * Real.log T)) ∧
      π * |y.im| = ψ * Real.log T / 4 := by
    intro y hy
    have hw_re : w.re = -γ * Real.log T / (2 * π) := by
      simp only [w, Complex.div_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, hs]
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
      field_simp
    have hw_im : w.im = s.im * Real.log T / (2 * π) := by
      simp only [w, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hs]
      simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
      field_simp
    rcases hy with rfl | rfl
    · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hw_re, hw_im, abs_mul, abs_div, abs_neg,
        abs_of_pos hψ, abs_of_pos hL, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsi]
      refine ⟨by field_simp, by field_simp; norm_num⟩
    · simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.star_def, Complex.conj_re,
        Complex.conj_im, hw_re, hw_im, abs_mul, abs_div, abs_neg, abs_of_pos hψ, abs_of_pos hL,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hsi]
      refine ⟨by field_simp, by field_simp; norm_num⟩
  have hb : ∀ (V : Window) (y : ℂ), (y = ψ * w ∨ y = ψ * star w) →
      ‖V.check y‖ ≤ π * V.bvNorm * Real.exp (ψ * Real.log T / 4) /
        max 1 (|γ| / (2 * π / (ψ * Real.log T))) := by
    intro V y hy
    obtain ⟨h1, h2⟩ := hre y hy
    have := V.check_bound y
    rw [h1, h2] at this
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact this
  have hj := hb (W j) _ (Or.inl rfl)
  have hk := hb (W k) _ (Or.inr rfl)
  have hM : 0 < max 1 (|γ| / (2 * π / (ψ * Real.log T))) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h0 : 0 ≤ π * (W j).bvNorm * Real.exp (ψ * Real.log T / 4) /
      max 1 (|γ| / (2 * π / (ψ * Real.log T))) := by have := (W j).bvNorm_nonneg; positivity
  calc ‖(W j).check (ψ * w)‖ * ‖(W k).check (ψ * star w)‖
      ≤ (π * (W j).bvNorm * Real.exp (ψ * Real.log T / 4) / max 1 (|γ| / (2 * π / (ψ * Real.log T)))) *
        (π * (W k).bvNorm * Real.exp (ψ * Real.log T / 4) / max 1 (|γ| / (2 * π / (ψ * Real.log T)))) :=
        mul_le_mul hj hk (norm_nonneg _) h0
    _ = _ := by
        rw [show Real.exp (ψ * Real.log T / 2) = Real.exp (ψ * Real.log T / 4) * Real.exp (ψ * Real.log T / 4) by
          rw [← Real.exp_add]; ring_nf]
        field_simp

def errProf (K ψ T γ : ℝ) : ℝ :=
  2 * (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / (2 * π / (ψ * Real.log T))) ^ 2) +
    K * ((2 * π / (ψ * Real.log T)) / γ ^ 2 + (2 * π / (ψ * Real.log T)) ^ 2 *
      (1 + Real.log (1 + |γ|) + Real.log (1 + ψ * Real.log T / (2 * π))) / |γ|)

theorem Mfull_err (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ν : ℕ} (W : Fin ν → Window) (j k : Fin ν)
    {ψ T : ℝ}, 0 < ψ → 1 < T → ∀ ρ : Zeta23.zetaZeroConfig.carrier, 2 ≤ |(ρ : ℂ).im| →
      ‖Mfull W ψ T ρ j k - (((lambdaGamma T (ρ : ℂ).im : ℝ) : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ -
          star (Jwin W ψ T k j ρ))‖ ≤
        (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (ρ : ℂ).im := by
  obtain ⟨K, hK, hR⟩ := norm_R_le
  refine ⟨K, hK, fun W j k ψ T hψ hT ρ hγ => ?_⟩
  have hρ : (ρ : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH ρ.2
  rw [Mfull_sub_eq W j k hRH hψ hT hρ]
  have hp1 := norm_pole_le W j k (ρ : ℂ).im hψ hT (s := I / 2) (by simp) (by simp)
  have hp2 := norm_pole_le W j k (ρ : ℂ).im hψ hT (s := -I / 2) (by simp) (by norm_num [abs_of_neg])
  have hr := hR W j k hψ hT hγ
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hr).trans (le_of_eq_of_le rfl ?_))
  unfold errProf
  have hA : 0 ≤ (π * (W j).bvNorm) * (π * (W k).bvNorm) := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  nlinarith [hp1, hp2]

end WPA

end Distinct67
end
end Src_Distinct67_WPA_EFBounds
