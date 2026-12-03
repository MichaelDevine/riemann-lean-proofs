/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_TMA_WeightAux2

open MeasureTheory Complex
open scoped Real FourierTransform SchwartzMap

noncomputable section
namespace TMA
namespace WeightAux

open Zeta23

theorem exists_heightWeight_of_sqrt (k0 : 𝓢(ℝ, ℂ)) (q : ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hsupp : ∀ u, k0 u ≠ 0 → |u| ≤ Λ)
    (hq : ∀ x : ℝ, paperFT k0 (x : ℂ) = (q x : ℂ))
    (hq0 : q 0 = 0)
    (hq1 : ∀ x, 1 ≤ x → x ≤ 2 → 1 ≤ q x) :
    ∃ w : HeightWeight, w.h = fun x => q x ^ 2 := by

  have hk : ∀ x : ℝ, paperFT (conv k0 k0) (x : ℂ) = ((q x ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [paperFT_conv, hq]
    push_cast
    ring
  have hPF : ∀ x : ℝ, PF (conv k0 k0) x = ((q x ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [PF_apply, hk]
  have hqre : q = fun x => (PF k0 x).re := by
    funext x
    rw [PF_apply, hq, ofReal_re]
  have hqcont : Continuous q := by
    rw [hqre]
    exact Complex.continuous_re.comp (PF k0).continuous
  have hH0 : PF (conv k0 k0) 0 = 0 := by
    rw [hPF, hq0]
    simp
  have hH1 : deriv (⇑(PF (conv k0 k0))) 0 = 0 := by
    have hfun : (⇑(PF (conv k0 k0)) : ℝ → ℂ) = fun x => PF k0 x * PF k0 x := by
      funext x
      rw [PF_apply, PF_apply, paperFT_conv]
    have hd : HasDerivAt (⇑(PF k0)) (deriv (⇑(PF k0)) 0) 0 :=
      (PF k0).differentiableAt.hasDerivAt
    have h0 : PF k0 0 = 0 := by
      rw [PF_apply, hq, hq0]
      simp
    have := (hd.mul hd).deriv
    rw [hfun]
    rw [h0, mul_zero, zero_mul, add_zero] at this
    exact this
  obtain ⟨B, hB0, hB⟩ := quadratic_bound (PF (conv k0 k0)) hH0 hH1
  obtain ⟨C, hC⟩ := gamma_bound (PF (conv k0 k0)) hH0 hH1
  refine ⟨{
    k := conv k0 k0
    h := fun x => q x ^ 2
    kappa := Λ + Λ
    kappa_pos := by linarith
    k_contDiff := (conv k0 k0).smooth 2
    k_supp := conv_supp hsupp hsupp
    h_eq := hk
    h_nonneg := fun x => sq_nonneg _
    h_ge_one := fun x hx1 hx2 => by
      have := hq1 x hx1 hx2
      nlinarith
    h_cont := hqcont.pow 2
    h_int := by
      have h1 : Integrable (fun x => (PF (conv k0 k0) x).re) := (PF (conv k0 k0)).integrable.re
      have h2 : (fun x => (PF (conv k0 k0) x).re) = fun x => q x ^ 2 := by
        funext x
        rw [hPF, ofReal_re]
      rw [h2] at h1
      exact h1
    k_integral_zero := by
      rw [← paperFT_zero, hk, hq0]
      simp
    h_small := by
      refine ⟨B, fun x _ => ?_⟩
      have h1 := (hB x).1
      rw [hPF, Complex.norm_real, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    inv := by
      intro y
      rw [← paperFT_inv (conv k0 k0) y]
      congr 2
      funext s
      rw [hk]
    inv2 := by
      rw [paperFT_plancherel (conv k0 k0)]
      congr 2
      funext x
      rw [hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    inv3 := by
      rw [paperFT_triple (conv k0 k0)]
      have h1 : (fun x : ℝ => paperFT (conv k0 k0) (x : ℂ) ^ 3)
          = fun x : ℝ => (((q x ^ 2) ^ 3 : ℝ) : ℂ) := by
        funext x
        rw [hk]
        push_cast
        ring
      rw [h1, integral_complex_ofReal]
      push_cast
      ring
    gammaBound := by
      refine ⟨C, fun T hT y => ?_⟩
      have h1 := hC T hT y
      have h2 : (fun s : ℝ => PF (conv k0 k0) s * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y))
          = fun s : ℝ => ((q s ^ 2 : ℝ) : ℂ) * (omegaT T s : ℂ) * Complex.exp (Complex.I * s * y) := by
        funext s
        rw [hPF]
      rw [h2] at h1
      exact h1 }, rfl⟩

end WeightAux
end TMA
end
end Src_TMA_WeightAux2

section Src_TMA_WeightAux3

open MeasureTheory Complex Filter Topology
open scoped Real FourierTransform SchwartzMap

noncomputable section
namespace TMA
namespace WeightAux

open Zeta23

def bumpS {c : ℝ} (f : ContDiffBump c) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun u => ((f u : ℝ) : ℂ))
    (f.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp f.contDiff)

lemma bumpS_apply {c : ℝ} (f : ContDiffBump c) (u : ℝ) : bumpS f u = ((f u : ℝ) : ℂ) := rfl

lemma ssmul_apply (a : ℂ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) : (a • f) u = a * f u := rfl

lemma ssub_apply (f g : 𝓢(ℝ, ℂ)) (u : ℝ) : (f - g) u = f u - g u := rfl

lemma paperFT_smul (a : ℂ) (f : 𝓢(ℝ, ℂ)) (z : ℂ) :
    paperFT ((a • f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) z = a * paperFT f z := by
  rw [paperFT_def, paperFT_def, ← integral_const_mul_C]
  congr 1
  funext u
  rw [ssmul_apply, mul_assoc]

lemma paperFT_scale (f : 𝓢(ℝ, ℂ)) {K : ℝ} (hK : 0 < K) (x : ℝ) :
    paperFT (sScale K⁻¹ (inv_ne_zero hK.ne') f) (x : ℂ) = K * paperFT f ((K * x : ℝ) : ℂ) := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [paperFT_def, paperFT_def]
  have h := MeasureTheory.Measure.integral_comp_mul_right
    (fun v : ℝ => f v * cexp (I * ((K * x : ℝ) : ℂ) * v)) K⁻¹
  rw [inv_inv, abs_of_pos hK, Complex.real_smul] at h
  rw [← h]
  congr 1
  funext u
  simp only [sScale_apply]
  congr 2
  push_cast
  field_simp

def bump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def beta (x : ℝ) : ℝ := (paperFT (bumpS bump0) (x : ℂ)).re

lemma paperFT_bump (x : ℝ) : paperFT (bumpS bump0) (x : ℂ) = (beta x : ℂ) := by
  have hconj : (starRingEnd ℂ) (paperFT (bumpS bump0) (x : ℂ)) = paperFT (bumpS bump0) (x : ℂ) := by
    rw [paperFT_def, ← integral_conj]
    refine Eq.trans ?_
      (integral_neg_eq_self (fun u : ℝ => bumpS bump0 u * cexp (I * x * u)) volume)
    congr 1
    funext u
    change (starRingEnd ℂ) (bumpS bump0 u * cexp (I * x * u))
      = bumpS bump0 (-u) * cexp (I * x * ((-u : ℝ) : ℂ))
    rw [map_mul, bumpS_apply, bumpS_apply, Complex.conj_ofReal, ← Complex.exp_conj, bump0.neg]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have him : (paperFT (bumpS bump0) (x : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  apply Complex.ext
  · simp [beta]
  · simp [him]

lemma bump0_supp : ∀ u, bumpS bump0 u ≠ 0 → |u| ≤ 2 := by
  intro u hu
  have h1 : u ∈ Function.support (bump0 : ℝ → ℝ) := by
    rw [Function.mem_support]
    intro h
    apply hu
    rw [bumpS_apply, h, Complex.ofReal_zero]
  rw [bump0.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h1
  exact h1.le

lemma beta_zero : beta 0 = ∫ u, bump0 u := by
  have h := paperFT_zero (bumpS bump0)
  unfold beta
  rw [h]
  have h2 : (fun u => bumpS bump0 u) = fun u => ((bump0 u : ℝ) : ℂ) := rfl
  rw [h2, integral_complex_ofReal, ofReal_re]

lemma beta_zero_pos : 0 < beta 0 := by
  rw [beta_zero]
  exact bump0.integral_pos

lemma abs_beta_le (x : ℝ) : |beta x| ≤ beta 0 := by
  have h1 : ‖paperFT (bumpS bump0) (x : ℂ)‖ ≤ ∫ u, ‖bumpS bump0 u‖ := by
    have := norm_paperFT_le (bumpS bump0).integrable bump0_supp (x : ℂ)
    simpa using this
  rw [paperFT_bump, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [beta_zero]
  congr 1
  funext u
  rw [bumpS_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump0.nonneg]

lemma beta_continuous : Continuous beta := by
  have : beta = fun x => (PF (bumpS bump0) x).re := by
    funext x
    rw [PF_apply]
    rfl
  rw [this]
  exact Complex.continuous_re.comp (PF _).continuous

def BS : 𝓢(ℝ, ℂ) := conv (bumpS bump0) (bumpS bump0)

lemma BS_supp : ∀ u, BS u ≠ 0 → |u| ≤ 4 := by
  intro u hu
  have := conv_supp bump0_supp bump0_supp u hu
  linarith

lemma paperFT_BS (x : ℝ) : paperFT BS (x : ℂ) = ((beta x ^ 2 : ℝ) : ℂ) := by
  unfold BS
  rw [paperFT_conv, paperFT_bump]
  push_cast
  ring

lemma beta_sq_integrable : Integrable (fun x => beta x ^ 2) := by
  have h1 : Integrable (fun x => (PF BS x).re) := (PF BS).integrable.re
  have h2 : (fun x => (PF BS x).re) = fun x => beta x ^ 2 := by
    funext x
    rw [PF_apply, paperFT_BS, ofReal_re]
  rwa [h2] at h1

def cpsi : ℝ := ∫ x, beta x ^ 2

lemma cpsi_pos : 0 < cpsi :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (beta_continuous.pow 2) beta_sq_integrable
    (fun x => sq_nonneg (beta x)) (pow_ne_zero 2 beta_zero_pos.ne')

def p1 (x : ℝ) : ℝ := beta x ^ 2 / cpsi

lemma p1_nonneg (x : ℝ) : 0 ≤ p1 x := div_nonneg (sq_nonneg _) cpsi_pos.le

lemma p1_le (x : ℝ) : p1 x ≤ p1 0 := by
  unfold p1
  have h := abs_le.mp (abs_beta_le x)
  exact div_le_div_of_nonneg_right (sq_le_sq' h.1 h.2) cpsi_pos.le

lemma p1_zero_pos : 0 < p1 0 := div_pos (pow_pos beta_zero_pos 2) cpsi_pos

lemma p1_integrable : Integrable p1 := beta_sq_integrable.div_const _

lemma p1_continuous : Continuous p1 := (beta_continuous.pow 2).div_const _

lemma p1_integral : ∫ x, p1 x = 1 := by
  unfold p1
  rw [integral_div]
  exact div_self cpsi_pos.ne'

lemma tendsto_p1_tail : Tendsto (fun R : ℝ => ∫ z in (-R)..R, p1 z) atTop (𝓝 1) := by
  have := intervalIntegral_tendsto_integral p1_integrable tendsto_neg_atTop_atBot tendsto_id
  rw [p1_integral] at this
  exact this

def PK (K : ℝ) (hK : 0 < K) : 𝓢(ℝ, ℂ) :=
  sScale K⁻¹ (inv_ne_zero hK.ne') (((1 / cpsi : ℝ) : ℂ) • BS)

def pK (K : ℝ) (x : ℝ) : ℝ := K * p1 (K * x)

lemma paperFT_PK {K : ℝ} (hK : 0 < K) (x : ℝ) : paperFT (PK K hK) (x : ℂ) = (pK K x : ℂ) := by
  unfold PK pK p1
  rw [paperFT_scale _ hK, paperFT_smul, paperFT_BS]
  push_cast
  ring

lemma PK_supp {K : ℝ} (hK : 0 < K) : ∀ u, PK K hK u ≠ 0 → |u| ≤ 4 * K := by
  intro u hu
  have h1 : BS (u * K⁻¹) ≠ 0 := by
    intro h
    apply hu
    change (((1 / cpsi : ℝ) : ℂ) • BS) (u * K⁻¹) = 0
    rw [ssmul_apply, h, mul_zero]
  have h2 := BS_supp _ h1
  rw [abs_mul, abs_inv, abs_of_pos hK, ← div_eq_mul_inv, div_le_iff₀ hK] at h2
  exact h2

lemma pK_integral {K : ℝ} (hK : 0 < K) : ∫ x, pK K x = 1 := by
  unfold pK
  rw [integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left p1 K, abs_of_pos (inv_pos.mpr hK),
    smul_eq_mul, p1_integral, mul_one]
  exact mul_inv_cancel₀ hK.ne'

lemma pK_interval {K : ℝ} (δ : ℝ) :
    ∫ z in (-δ)..δ, pK K z = ∫ z in (-(K * δ))..(K * δ), p1 z := by
  unfold pK
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, mul_neg]

theorem exists_mollifier {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (P : 𝓢(ℝ, ℂ)) (p : ℝ → ℝ) (Λ : ℝ), 0 < Λ ∧ (∀ u, P u ≠ 0 → |u| ≤ Λ) ∧
      (∀ x : ℝ, paperFT P (x : ℂ) = (p x : ℂ)) ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ p 0) ∧ 0 < p 0 ∧
      Integrable p ∧ Continuous p ∧ ∫ x, p x = 1 ∧
      1 - η ≤ ∫ z in (-δ)..δ, p z ∧ 1 - η * p 0 ≤ ∫ z in (-δ)..δ, p z := by
  have hη'pos : 0 < min η (η * p1 0) := lt_min hη (mul_pos hη p1_zero_pos)
  have ht : Tendsto (fun K : ℝ => ∫ z in (-(K * δ))..(K * δ), p1 z) atTop (𝓝 1) :=
    tendsto_p1_tail.comp (tendsto_id.atTop_mul_const hδ)
  have hev : ∀ᶠ K : ℝ in atTop, 1 - min η (η * p1 0) < ∫ z in (-(K * δ))..(K * δ), p1 z :=
    ht.eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK, hK1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hKpos : 0 < K := by linarith
  have hp0 : pK K 0 = K * p1 0 := by
    unfold pK
    rw [mul_zero]
  refine ⟨PK K hKpos, pK K, 4 * K, by positivity, PK_supp hKpos, paperFT_PK hKpos, ?_, ?_, ?_, ?_, ?_,
    pK_integral hKpos, ?_, ?_⟩
  · intro x
    exact mul_nonneg hKpos.le (p1_nonneg _)
  · intro x
    rw [hp0]
    exact mul_le_mul_of_nonneg_left (p1_le _) hKpos.le
  · rw [hp0]
    exact mul_pos hKpos p1_zero_pos
  · exact (p1_integrable.comp_mul_left' hKpos.ne').const_mul K
  · exact continuous_const.mul (p1_continuous.comp (continuous_const.mul continuous_id))
  · rw [pK_interval]
    have := min_le_left η (η * p1 0)
    linarith
  · rw [pK_interval, hp0]
    have h1 := min_le_right η (η * p1 0)
    have h2 : η * p1 0 ≤ η * (K * p1 0) := by
      have : p1 0 ≤ K * p1 0 := le_mul_of_one_le_left p1_zero_pos.le hK1
      exact mul_le_mul_of_nonneg_left this hη.le
    linarith

end WeightAux
end TMA
end
end Src_TMA_WeightAux3

section Src_TMA_WeightAux4

open MeasureTheory Complex Filter Topology
open scoped Real FourierTransform SchwartzMap Convolution

noncomputable section
namespace TMA
namespace WeightAux

open Zeta23

lemma integrable_mul_cexp (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun u : ℝ => f u * cexp (I * (x : ℂ) * u)) := by
  refine f.integrable.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  rw [norm_cexp_I_mul]
  simp

lemma paperFT_sub (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paperFT ((f - g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (x : ℂ) = paperFT f (x : ℂ) - paperFT g (x : ℂ) := by
  rw [paperFT_def, paperFT_def, paperFT_def,
    ← integral_sub (integrable_mul_cexp f x) (integrable_mul_cexp g x)]
  congr 1
  funext u
  rw [ssub_apply, sub_mul]

lemma paperFT_mul_check (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    paperFT (fun u : ℝ => f u * paperFT g ((u * (-1) : ℝ) : ℂ)) (x : ℂ)
      = ∫ y : ℝ, g y * paperFT f ((x - y : ℝ) : ℂ) := by
  simp only [paperFT_def]
  have h1 : ∀ u : ℝ,
      f u * (∫ y : ℝ, g y * cexp (I * ((u * (-1) : ℝ) : ℂ) * y)) * cexp (I * x * u)
        = ∫ y : ℝ, f u * g y * cexp (I * ((x - y : ℝ) : ℂ) * u) := by
    intro u
    rw [← integral_const_mul_C, ← integral_mul_const_C]
    congr 1
    funext y
    have he : cexp (I * ((u * (-1) : ℝ) : ℂ) * y) * cexp (I * x * u)
        = cexp (I * ((x - y : ℝ) : ℂ) * u) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  have h2 : ∀ y : ℝ, g y * (∫ u : ℝ, f u * cexp (I * ((x - y : ℝ) : ℂ) * u))
      = ∫ u : ℝ, f u * g y * cexp (I * ((x - y : ℝ) : ℂ) * u) := by
    intro y
    rw [← integral_const_mul_C]
    congr 1
    funext u
    ring
  simp only [h1, h2]
  refine integral_integral_swap ?_
  have hfg : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (volume.prod volume) :=
    f.integrable.mul_prod g.integrable
  refine hfg.norm.mono' ?_ ?_
  · have hc : Continuous
        (Function.uncurry fun (u y : ℝ) => f u * g y * cexp (I * ((x - y : ℝ) : ℂ) * u)) := by
      change Continuous fun z : ℝ × ℝ => f z.1 * g z.2 * cexp (I * ((x - z.2 : ℝ) : ℂ) * z.1)
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with z
    change ‖f z.1 * g z.2 * cexp (I * ((x - z.2 : ℝ) : ℂ) * z.1)‖ ≤ ‖f z.1 * g z.2‖
    rw [norm_mul, norm_cexp_I_mul]
    simp

def chiB (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2 + δ, 1 / 2 + 2 * δ, by linarith, by linarith⟩

lemma chiB_one {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (h1 : 1 - δ ≤ y) (h2 : y ≤ 2 + δ) :
    chiB δ hδ y = 1 := by
  apply (chiB δ hδ).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |y - 3 / 2| ≤ 1 / 2 + δ
  rw [abs_le]
  constructor <;> linarith

lemma chiB_zero {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (h : y ≤ 1 - 2 * δ) : chiB δ hδ y = 0 := by
  apply (chiB δ hδ).zero_of_le_dist
  rw [Real.dist_eq]
  change 1 / 2 + 2 * δ ≤ |y - 3 / 2|
  rw [le_abs]
  right
  linarith

lemma chiB_integral_le {δ : ℝ} (hδ : 0 < δ) : ∫ y, chiB δ hδ y ≤ 1 + 4 * δ := by
  have h := (chiB δ hδ).integral_le_measure_closedBall (μ := volume)
  have h2 : (volume : Measure ℝ).real (Metric.closedBall (3 / 2 : ℝ) (chiB δ hδ).rOut) = 1 + 4 * δ := by
    rw [Measure.real, Real.volume_closedBall]
    change (ENNReal.ofReal (2 * (1 / 2 + 2 * δ))).toReal = 1 + 4 * δ
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [h2] at h
  exact h

def mfun (χ p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, χ y * p (x - y)

lemma mfun_eq (χ p : ℝ → ℝ) (x : ℝ) : mfun χ p x = ∫ z, χ (x - z) * p z := by
  unfold mfun
  have h := integral_sub_left_eq_self (fun y => χ y * p (x - y)) volume x
  rw [← h]
  congr 1
  funext z
  rw [sub_sub_cancel]

section mollified

variable {χ p : ℝ → ℝ} {δ : ℝ}

lemma integrable_chi_mul (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hpi : Integrable p) (x : ℝ) : Integrable (fun z => χ (x - z) * p z) := by
  refine hpi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
  exact hχ1 _

lemma mfun_nonneg (hχ0 : ∀ y, 0 ≤ χ y) (hp0 : ∀ x, 0 ≤ p x) (x : ℝ) : 0 ≤ mfun χ p x :=
  integral_nonneg fun y => mul_nonneg (hχ0 y) (hp0 _)

lemma mfun_le_one (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hp0 : ∀ x, 0 ≤ p x) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (x : ℝ) : mfun χ p x ≤ 1 := by
  rw [mfun_eq, ← hp1]
  exact integral_mono (integrable_chi_mul hχc hχ0 hχ1 hpi x) hpi
    (fun z => mul_le_of_le_one_left (hp0 z) (hχ1 _))

lemma mfun_lower (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hχone : ∀ y, 1 - δ ≤ y → y ≤ 2 + δ → χ y = 1)
    (hp0 : ∀ x, 0 ≤ p x) (hpi : Integrable p) (hδ : 0 < δ) {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    ∫ z in (-δ)..δ, p z ≤ mfun χ p x := by
  rw [mfun_eq, intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  refine integral_mono (hpi.indicator measurableSet_Ioc) (integrable_chi_mul hχc hχ0 hχ1 hpi x) ?_
  intro z
  by_cases hz : z ∈ Set.Ioc (-δ) δ
  · rw [Set.indicator_of_mem hz]
    change p z ≤ χ (x - z) * p z
    rw [hχone (x - z) (by linarith [hz.2]) (by linarith [hz.1]), one_mul]
  · rw [Set.indicator_of_notMem hz]
    exact mul_nonneg (hχ0 _) (hp0 _)

lemma mfun_zero_le (hχc : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hχzero : ∀ y, y ≤ 1 - 2 * δ → χ y = 0)
    (hp0 : ∀ x, 0 ≤ p x) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    mfun χ p 0 ≤ 1 - ∫ z in (-δ)..δ, p z := by
  rw [mfun_eq, intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    ← hp1, ← integral_sub hpi (hpi.indicator measurableSet_Ioc)]
  refine integral_mono (integrable_chi_mul hχc hχ0 hχ1 hpi 0)
    (hpi.sub (hpi.indicator measurableSet_Ioc)) ?_
  intro z
  change χ (0 - z) * p z ≤ p z - (Set.Ioc (-δ) δ).indicator p z
  by_cases hz : z ∈ Set.Ioc (-δ) δ
  · rw [Set.indicator_of_mem hz, hχzero (0 - z) (by linarith [hz.1]), zero_mul, sub_self]
  · rw [Set.indicator_of_notMem hz, sub_zero]
    exact mul_le_of_le_one_left (hp0 z) (hχ1 _)

lemma mfun_eq_convolution (χ p : ℝ → ℝ) :
    mfun χ p = (χ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] p) := by
  funext x
  rfl

lemma mfun_integrable (hχi : Integrable χ) (hpi : Integrable p) : Integrable (mfun χ p) := by
  rw [mfun_eq_convolution]
  exact hχi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hpi

lemma mfun_integral (hχi : Integrable χ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) :
    ∫ x, mfun χ p x = ∫ y, χ y := by
  rw [mfun_eq_convolution, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hχi hpi, hp1]
  simp

end mollified

theorem exists_sqrt_weight {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (k0 : 𝓢(ℝ, ℂ)) (q g : ℝ → ℝ) (Λ : ℝ), 0 < Λ ∧ (∀ u, k0 u ≠ 0 → |u| ≤ Λ) ∧
      (∀ x : ℝ, paperFT k0 (x : ℂ) = (q x : ℂ)) ∧ q 0 = 0 ∧
      (∀ x, 1 ≤ x → x ≤ 2 → 1 - 2 * η ≤ q x) ∧
      Integrable g ∧ (∀ x, |q x| ≤ g x) ∧ (∀ x, g x ≤ 1 + η) ∧ ∫ x, g x ≤ 1 + 2 * η := by
  have hδ : (0 : ℝ) < η / 4 := by positivity
  have hδ' : η / 4 ≤ 1 / 4 := by linarith
  obtain ⟨P, p, Λ, hΛ, hPs, hPp, hp0, hple, hp0pos, hpi, hpc, hp1, ht1, ht2⟩ :=
    exists_mollifier hδ hη

  set χ : ℝ → ℝ := fun y => chiB (η / 4) hδ y with hχdef
  have hχc : Continuous χ := (chiB (η / 4) hδ).continuous
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => (chiB (η / 4) hδ).nonneg
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => (chiB (η / 4) hδ).le_one
  have hχone : ∀ y, 1 - η / 4 ≤ y → y ≤ 2 + η / 4 → χ y = 1 := fun y h1 h2 => chiB_one hδ h1 h2
  have hχzero : ∀ y, y ≤ 1 - 2 * (η / 4) → χ y = 0 := fun y h => chiB_zero hδ h
  have hχi : Integrable χ := (chiB (η / 4) hδ).integrable
  have hχint : ∫ y, χ y ≤ 1 + 4 * (η / 4) := chiB_integral_le hδ

  set m : ℝ → ℝ := mfun χ p with hmdef
  set km : 𝓢(ℝ, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) P
    (sScale (-1) (by norm_num) (PF (bumpS (chiB (η / 4) hδ)))) with hkmdef
  have hkm_apply : ∀ u : ℝ, km u = P u * paperFT (bumpS (chiB (η / 4) hδ)) ((u * (-1) : ℝ) : ℂ) := by
    intro u
    rw [hkmdef, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', sScale_apply,
      PF_apply]
  have hkm : ∀ x : ℝ, paperFT km (x : ℂ) = (m x : ℂ) := by
    intro x
    have hfun : (km : ℝ → ℂ)
        = fun u : ℝ => P u * paperFT (bumpS (chiB (η / 4) hδ)) ((u * (-1) : ℝ) : ℂ) :=
      funext hkm_apply
    rw [hfun, paperFT_mul_check, hmdef]
    unfold mfun
    rw [← integral_complex_ofReal]
    congr 1
    funext y
    rw [hPp, bumpS_apply]
    push_cast
    rfl

  have hm0 : ∀ x, 0 ≤ m x := mfun_nonneg hχ0 hp0
  have hm1 : ∀ x, m x ≤ 1 := mfun_le_one hχc hχ0 hχ1 hp0 hpi hp1
  have hmlow : ∀ x, 1 ≤ x → x ≤ 2 → ∫ z in (-(η / 4))..(η / 4), p z ≤ m x :=
    fun x hx1 hx2 => mfun_lower hχc hχ0 hχ1 hχone hp0 hpi hδ hx1 hx2
  have hmzero : m 0 ≤ 1 - ∫ z in (-(η / 4))..(η / 4), p z :=
    mfun_zero_le hχc hχ0 hχ1 hχzero hp0 hpi hp1 hδ hδ'
  have hmi : Integrable m := mfun_integrable hχi hpi
  have hmint : ∫ x, m x = ∫ y, χ y := mfun_integral hχi hpi hp1

  set c1 : ℝ := m 0 / p 0 with hc1def
  have hc1nn : 0 ≤ c1 := div_nonneg (hm0 0) hp0pos.le
  have hc1p : c1 * p 0 = m 0 := div_mul_cancel₀ _ hp0pos.ne'
  have hc1η : c1 ≤ η := by
    rw [hc1def, div_le_iff₀ hp0pos]
    linarith
  have hm0η : m 0 ≤ η := by linarith
  have hcp : ∀ x, c1 * p x ≤ m 0 := by
    intro x
    rw [← hc1p]
    exact mul_le_mul_of_nonneg_left (hple x) hc1nn
  have hcp0 : ∀ x, 0 ≤ c1 * p x := fun x => mul_nonneg hc1nn (hp0 x)
  refine ⟨km - (c1 : ℂ) • P, fun x => m x - c1 * p x, fun x => m x + c1 * p x, Λ, hΛ, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro u hu
    apply hPs
    intro h
    apply hu
    rw [ssub_apply, ssmul_apply, hkm_apply, h, zero_mul, mul_zero, sub_zero]
  · intro x
    rw [paperFT_sub, paperFT_smul, hkm, hPp]
    push_cast
    ring
  · change m 0 - c1 * p 0 = 0
    rw [hc1p, sub_self]
  · intro x hx1 hx2
    have h1 := hmlow x hx1 hx2
    have h2 := hcp x
    change 1 - 2 * η ≤ m x - c1 * p x
    linarith
  · exact hmi.add (hpi.const_mul c1)
  · intro x
    change |m x - c1 * p x| ≤ m x + c1 * p x
    rw [abs_le]
    constructor <;> linarith [hm0 x, hcp0 x]
  · intro x
    change m x + c1 * p x ≤ 1 + η
    linarith [hm1 x, hcp x]
  · have h1 : ∫ x, (m x + c1 * p x) = (∫ x, m x) + c1 * ∫ x, p x := by
      rw [integral_add hmi (hpi.const_mul c1), integral_const_mul]
    rw [h1, hmint, hp1]
    linarith

end WeightAux
end TMA
end
end Src_TMA_WeightAux4

section Src_TMA_Weight

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real

noncomputable section
namespace TMA

private lemma HeightWeight.k_integrable (w : HeightWeight) : Integrable w.k :=
  w.k_contDiff.continuous.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs w.k_supp)

private lemma HeightWeight.h_le (w : HeightWeight) (x : ℝ) : w.h x ≤ ∫ u, ‖w.k u‖ := by
  have h1 := Zeta23.norm_paperFT_le w.k_integrable w.k_supp (x : ℂ)
  rw [w.h_eq, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : Real.exp (|(x : ℂ).im| * w.kappa) = 1 := by simp
  rw [h2, one_mul] at h1
  exact (le_abs_self _).trans h1

theorem HeightWeight.kap1_nonneg (w : HeightWeight) : 0 ≤ w.kap1 :=
  integral_nonneg w.h_nonneg

end TMA

end
end Src_TMA_Weight

section Src_BHB_Final

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB

namespace Final

theorem one_le_kap1 (w : TMA.HeightWeight) : 1 ≤ w.kap1 := by
  unfold TMA.HeightWeight.kap1
  have h1 : ∫ x in Set.Icc (1 : ℝ) 2, w.h x ≤ ∫ x, w.h x :=
    setIntegral_le_integral w.h_int (Eventually.of_forall w.h_nonneg)
  have h2 : ∫ _x in Set.Icc (1 : ℝ) 2, (1 : ℝ) ≤ ∫ x in Set.Icc (1 : ℝ) 2, w.h x :=
    setIntegral_mono_on continuous_const.integrableOn_Icc w.h_int.integrableOn measurableSet_Icc
      (fun x hx => w.h_ge_one x hx.1 hx.2)
  have h3 : ∫ _x in Set.Icc (1 : ℝ) 2, (1 : ℝ) = 1 := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc]
    norm_num
  linarith

theorem Ssimple_nonneg (w : Weight) (T : ℝ) : 0 ≤ Ssimple w.h T := by
  unfold Ssimple
  refine tsum_nonneg fun ρ => ?_
  split_ifs
  · exact w.h_nonneg _
  · exact le_rfl

theorem hasSum_window (F : ℂ → ℝ) (T₁ T₂ : ℝ) :
    HasSum (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        if T₁ < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T₂ then F ρ else 0)
      (∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, F ρ) := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ, G = fun ρ => if T₁ < ρ.im ∧ ρ.im ≤ T₂ then F ρ else 0 := ⟨_, rfl⟩
  have h0 : ∀ ρ ∉ ThirdMoment.zerosFinset T₁ T₂,
      (Zeta23.zetaZeroConfig.carrier).indicator G ρ = 0 := by
    intro ρ hρ
    rw [ThirdMoment.mem_zerosFinset] at hρ
    by_cases hc : ρ ∈ Zeta23.zetaZeroConfig.carrier
    · rw [Set.indicator_of_mem hc]
      have hw : ¬ (T₁ < ρ.im ∧ ρ.im ≤ T₂) := fun hw => hρ ⟨hc, hw⟩
      rw [hG]
      exact if_neg hw
    · exact Set.indicator_of_notMem hc _
  have h1 : HasSum ((Zeta23.zetaZeroConfig.carrier).indicator G)
      (∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, (Zeta23.zetaZeroConfig.carrier).indicator G ρ) :=
    hasSum_sum_of_ne_finset_zero h0
  have h2 : ∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, (Zeta23.zetaZeroConfig.carrier).indicator G ρ
      = ∑ ρ ∈ ThirdMoment.zerosFinset T₁ T₂, F ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hm := ThirdMoment.mem_zerosFinset.mp hρ
    rw [Set.indicator_of_mem (show ρ ∈ Zeta23.zetaZeroConfig.carrier from hm.1), hG]
    exact if_pos hm.2
  rw [h2] at h1
  have h3 := hasSum_subtype_iff_indicator.mpr h1
  rw [hG] at h3
  exact h3

theorem Dsc_le_Ncount {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, TMA.Dsc T ≤ (1 + η) * (Zeta23.Ncount T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, hC⟩ := Zeta23.riemannVonMangoldt_zeta.main
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (2 * π * (1 + η) * (2 + |C|) / η))
  refine ⟨max (max T₀ T₃) 3, fun T hT => ?_⟩
  have hT0' : T₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3' : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hπ : 0 < 2 * π := by positivity
  have hN := (abs_le.mp (hC T hT0')).1
  rw [Zeta23.zetaZeroConfig_N] at hN
  have hell : Zeta23.ell1 T = Real.log T - Real.log (2 * π) + 2 * Real.log 2 - 1 := by
    unfold Zeta23.ell1 Zeta23.l
    rw [Real.log_div hT.ne' hπ.ne']
  have hlog2π : Real.log (2 * π) ≤ 7 := by
    have h := Real.log_le_sub_one_of_pos hπ
    linarith [Real.pi_lt_four]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hell' : Real.log T - 8 ≤ Zeta23.ell1 T := by
    rw [hell]
    linarith
  have h1 : T / (2 * π) * (Real.log T - 8) ≤ T / (2 * π) * Zeta23.ell1 T :=
    mul_le_mul_of_nonneg_left hell' (by positivity)
  have hCL : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hL.le
  have hLT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT).trans (by linarith)
  have hCL' : |C| * Real.log T ≤ |C| * T := mul_le_mul_of_nonneg_left hLT (abs_nonneg C)
  have hN2 : TMA.Dsc T - (2 + |C|) * T ≤ (Zeta23.Ncount T (2 * T) : ℝ) := by
    unfold TMA.Dsc
    have g1 : T / (2 * π) * (Real.log T - 8) = T * Real.log T / (2 * π) - 8 / (2 * π) * T := by ring
    have g2 : 8 / (2 * π) ≤ 2 := by
      rw [div_le_iff₀ hπ]
      linarith [Real.pi_gt_three]
    have g3 : 8 / (2 * π) * T ≤ 2 * T := mul_le_mul_of_nonneg_right g2 hT.le
    linarith
  have hL0 := hT₃ T hT3
  have hηD : (1 + η) * (2 + |C|) * T ≤ η * TMA.Dsc T := by
    unfold TMA.Dsc
    rw [div_le_iff₀ hη] at hL0
    have h := mul_le_mul_of_nonneg_right hL0 (show 0 ≤ T / (2 * π) by positivity)
    calc (1 + η) * (2 + |C|) * T = 2 * π * (1 + η) * (2 + |C|) * (T / (2 * π)) := by
          field_simp
      _ ≤ Real.log T * η * (T / (2 * π)) := h
      _ = η * (T * Real.log T / (2 * π)) := by ring
  have h2 := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 1 + η by linarith)
  linarith

theorem final_arith {ε t r κ D N Ns S : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : t = ε / 100)
    (hr1 : 19 / 27 - ε / 2 ≤ r) (hr2 : r ≤ 1) (hκ1 : 1 ≤ κ) (hκ2 : κ ≤ 1 + t) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hDN : D ≤ (1 + t) * N) (hlow : r * κ * D ≤ S)
    (hup : S ≤ (1 + t) * Ns + (κ + t) * D - N) : (19 / 27 - ε) * N ≤ Ns := by
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 100 := by rw [ht]; linarith
  have ht4 : 4 * t ≤ ε / 2 := by rw [ht]; linarith
  have hc0 : 0 ≤ (1 - r) * κ + t :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) ht0.le
  have hc1 : (1 - r) * κ + t ≤ 8 / 27 + ε / 2 + 2 * t := by
    have h1 : (1 - r) * κ ≤ (1 - r) * (1 + t) := mul_le_mul_of_nonneg_left hκ2 (by linarith)
    have h2 : (1 - r) * (1 + t) ≤ (8 / 27 + ε / 2) * (1 + t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : (8 / 27 + ε / 2) * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  have h4 : N - ((1 - r) * κ + t) * D ≤ (1 + t) * Ns := by linarith
  have h5 : ((1 - r) * κ + t) * D ≤ (8 / 27 + ε / 2 + 2 * t) * ((1 + t) * N) :=
    mul_le_mul hc1 hDN hD (by linarith)
  have h6 : (8 / 27 + ε / 2 + 2 * t) * (1 + t) ≤ 8 / 27 + ε / 2 + 3 * t := by
    have h : (8 / 27 + ε / 2 + 2 * t) * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  have h7 : (8 / 27 + ε / 2 + 2 * t) * ((1 + t) * N) ≤ (8 / 27 + ε / 2 + 3 * t) * N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h6 hN
  have h8 : (19 / 27 - ε / 2 - 3 * t) * N ≤ (1 + t) * Ns := by linarith
  have h9 : (1 + t) * (19 / 27 - ε) ≤ 19 / 27 - ε / 2 - 3 * t := by
    have h : t * (19 / 27 - ε) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    linarith
  have h10 : (1 + t) * ((19 / 27 - ε) * N) ≤ (1 + t) * Ns := by
    calc (1 + t) * ((19 / 27 - ε) * N) = ((1 + t) * (19 / 27 - ε)) * N := by ring
      _ ≤ (19 / 27 - ε / 2 - 3 * t) * N := mul_le_mul_of_nonneg_right h9 hN
      _ ≤ (1 + t) * Ns := h8
  exact le_of_mul_le_mul_left h10 (by linarith)

end Final

open Final

end BHB

end
end Src_BHB_Final

section Src_BHB_WeightB

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real SchwartzMap ContDiff

noncomputable section
namespace BHB

theorem heightWeight_k_eq (w : TMA.HeightWeight) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ x : ℝ, Zeta23.paperFT f (x : ℂ) = (w.h x : ℂ)) : w.k = ⇑f := by
  funext u
  have h1 := w.inv (-u)
  have h2 := TMA.WeightAux.paperFT_inv f (-u)
  rw [neg_neg] at h1 h2
  rw [← h1, ← h2]
  congr 2
  funext s
  rw [hf]

theorem heightWeight_h_zero (w : TMA.HeightWeight) : w.h 0 = 0 := by
  have h1 := w.h_eq 0
  rw [TMA.WeightAux.paperFT_zero, w.k_integral_zero] at h1
  exact_mod_cast h1.symm

theorem exists_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Weight, w.kap1 ≤ 1 + ε ∧ ∀ x, w.h x ≤ 1 + ε := by

  obtain ⟨η, hη0, hη1, hηε⟩ :
      ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ ((1 + 2 * η) / (1 - 2 * η)) ^ 6 ≤ 1 + ε := by
    have hcont : ContinuousAt (fun η : ℝ => ((1 + 2 * η) / (1 - 2 * η)) ^ 6) 0 :=
      ContinuousAt.pow (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) 6
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ((1 + 2 * η) / (1 - 2 * η)) ^ 6 < 1 + ε :=
      hcont.eventually (gt_mem_nhds (by norm_num; exact hε))
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨η, hη, hη'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
    exact ⟨η, hη'.1, hη'.2, hη.le⟩
  obtain ⟨k0, q, g, Λ, hΛ, hsupp, hq, hq0, hq1, hgi, hqg, hg1, hgint⟩ :=
    TMA.WeightAux.exists_sqrt_weight hη0 (by linarith)

  have ha : 0 < 1 - 2 * η := by linarith
  set b : ℝ := (1 - 2 * η)⁻¹ with hbdef
  have hb1 : 1 ≤ b := by
    rw [hbdef]
    exact (one_le_inv₀ ha).mpr (by linarith)
  have hb0 : 0 < b := by linarith
  have hsupp' : ∀ u, ((b : ℂ) • k0) u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    apply hsupp
    intro h
    apply hu
    rw [TMA.WeightAux.ssmul_apply, h, mul_zero]
  have hq' : ∀ x : ℝ,
      Zeta23.paperFT (((b : ℂ) • k0 : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (x : ℂ) = ((b * q x : ℝ) : ℂ) := by
    intro x
    rw [TMA.WeightAux.paperFT_smul, hq]
    push_cast
    ring
  obtain ⟨w, hw⟩ := TMA.WeightAux.exists_heightWeight_of_sqrt ((b : ℂ) • k0) (fun x => b * q x) Λ hΛ
    hsupp' hq'
    (by
      rw [hq0, mul_zero])
    (by
      intro x hx1 hx2
      have h1 := hq1 x hx1 hx2
      change 1 ≤ b * q x
      rw [hbdef, ← div_eq_inv_mul, le_div_iff₀ ha]
      linarith)
  have hwx : ∀ x, w.h x = (b * q x) ^ 2 := fun x => by rw [hw]

  have hk : w.k = ⇑(TMA.WeightAux.conv ((b : ℂ) • k0) ((b : ℂ) • k0)) := by
    apply heightWeight_k_eq
    intro x
    rw [TMA.WeightAux.paperFT_conv, hq', hwx]
    push_cast
    ring
  have hsm : ∀ n : ℕ, ContDiff ℝ n w.k := by
    intro n
    rw [hk]
    exact (TMA.WeightAux.conv ((b : ℂ) • k0) ((b : ℂ) • k0)).smooth n

  have hg0 : ∀ x, 0 ≤ g x := fun x => (abs_nonneg _).trans (hqg x)
  have hqsq : ∀ x, q x ^ 2 ≤ g x ^ 2 := by
    intro x
    rw [← sq_abs (q x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hqg x) 2
  set t : ℝ := 1 + 2 * η with htdef
  set s : ℝ := 1 + η with hsdef
  have hs1 : 1 ≤ s := by linarith
  have hst : s ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have htb1 : 1 ≤ t * b := one_le_mul_of_one_le_of_one_le ht1 hb1
  have hρ : (t * b) ^ 6 ≤ 1 + ε := by
    have : t * b = (1 + 2 * η) / (1 - 2 * η) := by
      rw [htdef, hbdef, div_eq_mul_inv]
    rw [this]
    exact hηε
  have hgint' : ∫ x, g x ≤ t := hgint
  have hg1' : ∀ x, g x ≤ s := hg1
  refine ⟨⟨w, hsm⟩, ?_, ?_⟩
  ·
    change w.kap1 ≤ 1 + ε
    unfold TMA.HeightWeight.kap1
    rw [hw]
    have hpt : ∀ x, (b * q x) ^ 2 ≤ b ^ 2 * s * g x := by
      intro x
      have h1 : g x ^ 2 ≤ s * g x := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hg1' x) (hg0 x)
      calc (b * q x) ^ 2 = b ^ 2 * q x ^ 2 := by ring
        _ ≤ b ^ 2 * (s * g x) := mul_le_mul_of_nonneg_left ((hqsq x).trans h1) (by positivity)
        _ = b ^ 2 * s * g x := by ring
    have h1 : ∫ x, (b * q x) ^ 2 ≤ ∫ x, b ^ 2 * s * g x :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (hgi.const_mul _)
        (Eventually.of_forall hpt)
    rw [integral_const_mul] at h1
    have h2 : b ^ 2 * s * ∫ x, g x ≤ b ^ 2 * s * t :=
      mul_le_mul_of_nonneg_left hgint' (by positivity)
    have h3 : b ^ 2 * s * t ≤ (t * b) ^ 6 := by
      have e1 : b ^ 2 ≤ b ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      have e2 : s * t ≤ t ^ 6 := by
        calc s * t ≤ t * t := mul_le_mul_of_nonneg_right hst (by linarith)
          _ = t ^ 2 := by ring
          _ ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
      calc b ^ 2 * s * t = b ^ 2 * (s * t) := by ring
        _ ≤ b ^ 6 * t ^ 6 := mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = (t * b) ^ 6 := by ring
    linarith
  ·
    intro x
    change w.h x ≤ 1 + ε
    rw [hwx]
    have h1 : |b * q x| ≤ t * b := by
      rw [abs_mul, abs_of_pos hb0, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hqg x).trans ((hg1' x).trans hst)) hb0.le
    have h2 : (b * q x) ^ 2 ≤ (t * b) ^ 2 := by
      rw [← sq_abs (b * q x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (t * b) ^ 2 ≤ (t * b) ^ 6 := pow_le_pow_right₀ htb1 (by norm_num)
    linarith

theorem Weight.h_zero (w : Weight) : w.h 0 = 0 := heightWeight_h_zero w.toHeightWeight

theorem Weight.exists_schwartz (w : Weight) : ∃ H : 𝓢(ℝ, ℂ), ∀ x : ℝ, H x = (w.h x : ℂ) := by
  have hcs : HasCompactSupport w.k := Zeta23.hasCompactSupport_of_support_subset_abs w.k_supp
  have hsm : ContDiff ℝ ∞ w.k := contDiff_infty.mpr w.k_smooth
  refine ⟨TMA.WeightAux.PF (hcs.toSchwartzMap hsm), fun x => ?_⟩
  rw [TMA.WeightAux.PF_apply]
  exact w.h_eq x

theorem Weight.h_decay' (w : Weight) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |w.h x| ≤ C / (1 + |x|) ^ n := by
  obtain ⟨H, hH⟩ := w.exists_schwartz
  refine ⟨2 ^ n * (Finset.Iic ((n, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) H, by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((n, 0) : ℕ × ℕ))
    (k := n) (n := 0) le_rfl le_rfl H x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hH, Complex.norm_real, Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem Weight.h_decay (w : Weight) :
    ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, |w.h x| ≤ C / (1 + |x|) ^ n := fun n =>
  let ⟨C, _, hC⟩ := w.h_decay' n
  ⟨C, hC⟩

end BHB

end
end Src_BHB_WeightB

section Src_BHB_Red_Basic

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

def wcut (s : ℝ) : ℝ := 1 - Real.smoothTransition (s / Real.log 2)

def vcut (x : ℝ) : ℝ := wcut (Real.log x)

def Xtr (T : ℝ) : ℝ := T ^ (3 / 2 : ℝ)

def Mrange (X : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2 * X⌋₊

def dco (X : ℝ) (m : ℕ) : ℝ := Real.log m * vcut (m / X)

def Dtr (X : ℝ) (s : ℂ) : ℂ := ∑ m ∈ Mrange X, (dco X m : ℂ) * (m : ℂ) ^ (-s)

def ptr (X : ℝ) (s : ℂ) : ℂ :=
  ∫ μ in Set.Ioi (0 : ℝ), ((Real.log μ * vcut (μ / X) : ℝ) : ℂ) * (μ : ℂ) ^ (-s)

def Etr (X : ℝ) (s : ℂ) : ℂ := deriv riemannZeta s + Dtr X s - ptr X s

theorem deriv_zeta_eq (X : ℝ) (s : ℂ) : deriv riemannZeta s = -Dtr X s + ptr X s + Etr X s := by
  unfold Etr; ring

def Ztr (θ T : ℝ) (s : ℂ) : ℂ := Dtr (Xtr T) s * Bmol θ T s

def cco (θ T : ℝ) (k m : ℕ) : ℝ := bcoef θ T k * dco (Xtr T) m

structure Bump where
  k : ℝ → ℂ
  kappa : ℝ
  kappa_pos : 0 < kappa
  smooth : ∀ n : ℕ, ContDiff ℝ n k
  supp : ∀ u, k u ≠ 0 → |u| ≤ kappa

def Bump.ofWeight (w : Weight) : Bump := ⟨w.k, w.kappa, w.kappa_pos, w.k_smooth, w.k_supp⟩

def Bump.ofWeightNeg (w : Weight) : Bump :=
  ⟨fun u => w.k (-u), w.kappa, w.kappa_pos, fun n => (w.k_smooth n).comp contDiff_neg,
    fun u hu => by simpa using w.k_supp (-u) hu⟩

def Hc (w : Weight) (z : ℂ) : ℂ := Zeta23.paperFT w.k z

def zsum (h : ℝ → ℝ) (T : ℝ) (F : ℂ → ℂ) : ℂ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℂ) * F ρ * (h ((ρ : ℂ).im / T) : ℂ)

def Fpk (w : Weight) (T x : ℝ) (u : ℝ) : ℂ := (T : ℂ) * w.k (T * (u + Real.log x))

def Kx (h : ℝ → ℝ) (T x : ℝ) : ℂ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℂ) * (h ((ρ : ℂ).im / T) : ℂ)
      * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log x : ℂ)))

def Gam (w : Weight) (T x : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ r : ℝ, (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
    * (Zeta23.EF.gammaBracket r : ℂ)

def Pside (w : Weight) (T x : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (Fpk w T x (Real.log n) + Fpk w T x (-Real.log n))

def S1D (h : ℝ → ℝ) (θ T : ℝ) : ℂ := zsum h T (Ztr θ T)

def Trunc1 (h : ℝ → ℝ) (θ T : ℝ) : ℂ := zsum h T (fun s => ptr (Xtr T) s * Bmol θ T s)

def Err1 (h : ℝ → ℝ) (θ T : ℝ) : ℂ := zsum h T (fun s => Etr (Xtr T) s * Bmol θ T s)

def P1 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), (cco θ T k m : ℂ) *
    (Hc w (I / (2 * T)) + Hc w (-I / (2 * T)) / ((m : ℂ) * (k : ℂ)))

def G1 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
    ((cco θ T k m / Real.sqrt ((m : ℝ) * k) : ℝ) : ℂ) * Gam w T ((m : ℝ) * k)

def S1main (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), (cco θ T k m : ℂ) *
    ∑' n : ℕ, ((Λ n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)
      * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / n)))

def Iex (kk : ℝ → ℂ) (T l x ξ : ℝ) : ℂ :=
  ∫ u : ℝ, (((l + u / T) * Real.exp (u / (2 * T)) * vcut (x * Real.exp (u / T)) : ℝ) : ℂ) * kk u
    * cexp (-(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ)))

def Iterm1 (w : Weight) (T : ℝ) (k n : ℕ) (j : ℤ) : ℂ :=
  ((1 / (k : ℝ) : ℝ) : ℂ) * e (-((j : ℝ) * n / k))
    * Iex w.k T (Real.log ((n : ℝ) / k)) ((n : ℝ) / (k * Xtr T)) (2 * π * j * n / (k * T))

def Lterm1 (w : Weight) (T : ℝ) (k n : ℕ) (j : ℤ) : ℂ :=
  ((Real.log ((n : ℝ) / k) / k : ℝ) : ℂ) * e (-((j : ℝ) * n / k))
    * (w.h (-(2 * π * j * n / (k * T))) : ℂ)

def J01 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k n 0

def Jne1 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) *
    ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k n j

def Lsum1 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) *
    ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k n j

def S2D (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zeroMult ρ : ℝ) * ‖Ztr θ T ρ‖ ^ 2 * h ((ρ : ℂ).im / T)

def M2tr (h : ℝ → ℝ) (θ T : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ r : ℝ, h (r / T) * Zeta23.EF.gammaBracket r *
    ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2

def P2 (w : Weight) (θ T : ℝ) : ℂ :=
  (Hc w (I / (2 * T)) + Hc w (-I / (2 * T))) * Ztr θ T 0 * Ztr θ T 1

def Aof (k₁ k₂ m₁ n : ℕ) : ℝ := (n : ℝ) * m₁ * k₁ / k₂

def S2main (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
    ((cco θ T k₁ m₁ * cco θ T k₂ m₂ : ℝ) : ℂ) *
      ∑' n : ℕ, ((Λ n / Real.sqrt ((m₁ : ℝ) * k₁ * m₂ * k₂ * n) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((n : ℝ) * m₁ * k₁ / (m₂ * k₂))))

def Iterm2 (w : Weight) (T : ℝ) (k₁ k₂ m₁ n : ℕ) (j : ℤ) : ℂ :=
  ((1 / (k₂ : ℝ) : ℝ) : ℂ) * e (-((j : ℝ) * Aof k₁ k₂ m₁ n))
    * Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
        (2 * π * j * Aof k₁ k₂ m₁ n / T)

def Lterm2 (w : Weight) (T : ℝ) (k₁ k₂ m₁ n : ℕ) (j : ℤ) : ℂ :=
  ((Real.log (Aof k₁ k₂ m₁ n) / k₂ : ℝ) : ℂ) * e (-((j : ℝ) * Aof k₁ k₂ m₁ n))
    * (w.h (2 * π * j * Aof k₁ k₂ m₁ n / T) : ℂ)

def J02 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) *
    ∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0

def Jne2 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) *
    ∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j

def Lsum2 (w : Weight) (θ T : ℝ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) *
    ∑' m₁ : ℕ, (Real.log m₁ : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j

end BHB.Red
end
end Src_BHB_Red_Basic

section Src_BHB_Red_ZeroSum

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

theorem zero_eq (hRH : RiemannHypothesis) (ρ : Zeta23.zetaZeroConfig.carrier) :
    (ρ : ℂ) = 1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * I := by
  have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  have hre := Zeta23.RH_implies_on_line hRH hρ
  apply Complex.ext <;> simp [hre]

theorem zs_sum_nat_inv_sq {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℕ => 1 / (A + (n : ℝ) + 1) ^ 2) ∧
      ∑' n : ℕ, 1 / (A + (n : ℝ) + 1) ^ 2 ≤ 1 / A := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (A + (n : ℝ) + 1) ^ 2 := fun n => by positivity
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (A + (i : ℝ) + 1) ^ 2 ≤ 1 / A := by
    intro N
    have h1 : ∀ i ∈ Finset.range N,
        1 / (A + (i : ℝ) + 1) ^ 2 ≤ 1 / (A + (i : ℝ)) - 1 / (A + ((i + 1 : ℕ) : ℝ)) := by
      intro i _
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h2 : 0 < A + i := by linarith
      have h3 : 0 < A + i + 1 := by linarith
      have h4 : 1 / (A + (i : ℝ)) - 1 / (A + ((i + 1 : ℕ) : ℝ))
          = 1 / ((A + i) * (A + i + 1)) := by
        push_cast
        field_simp
        ring
      rw [h4]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc ∑ i ∈ Finset.range N, 1 / (A + (i : ℝ) + 1) ^ 2
        ≤ ∑ i ∈ Finset.range N, (1 / (A + (i : ℝ)) - 1 / (A + ((i + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum h1
      _ = 1 / (A + ((0 : ℕ) : ℝ)) - 1 / (A + (N : ℝ)) :=
          Finset.sum_range_sub' (fun i : ℕ => 1 / (A + (i : ℝ))) N
      _ ≤ 1 / A := by
          have hN : 0 ≤ 1 / (A + (N : ℝ)) := by positivity
          simp only [Nat.cast_zero, add_zero]
          linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

theorem zs_sum_int_inv_sq {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => 1 / (A + |(n : ℝ)| + 1) ^ 2) ∧
      ∑' n : ℤ, 1 / (A + |(n : ℝ)| + 1) ^ 2 ≤ 2 / A := by
  obtain ⟨hs1, ht1⟩ := zs_sum_nat_inv_sq hA
  obtain ⟨hs2, ht2⟩ := zs_sum_nat_inv_sq (show 0 < A + 1 by linarith)
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℝ, F = fun n : ℤ => 1 / (A + |(n : ℝ)| + 1) ^ 2 := ⟨_, rfl⟩
  have e1 : ∀ n : ℕ, F (n : ℤ) = 1 / (A + (n : ℝ) + 1) ^ 2 := by
    intro n
    rw [hF]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
  have e2 : ∀ n : ℕ, F (-((n : ℤ) + 1)) = 1 / (A + 1 + (n : ℝ) + 1) ^ 2 := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [hF]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [abs_neg, abs_of_nonneg hn]
    congr 2
    ring
  have hs1' : Summable (fun n : ℕ => F (n : ℤ)) := hs1.congr fun n => (e1 n).symm
  have hs2' : Summable (fun n : ℕ => F (-((n : ℤ) + 1))) := hs2.congr fun n => (e2 n).symm
  have hsF : Summable F := Summable.of_nat_of_neg_add_one (f := F) hs1' hs2'
  have htF : ∑' n : ℤ, F n ≤ 2 / A := by
    rw [tsum_of_nat_of_neg_add_one (f := F) hs1' hs2', tsum_congr e1, tsum_congr e2]
    have h3 : 1 / (A + 1) ≤ 1 / A := one_div_le_one_div_of_le hA (by linarith)
    have h4 : 2 / A = 1 / A + 1 / A := by ring
    rw [h4]
    linarith
  rw [hF] at hsF htF
  exact ⟨hsF, htF⟩

theorem zero_sum_le_of_window : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (g : ℂ → ℝ) (G : ℤ → ℝ),
    (∀ n, 0 ≤ G n) →
    (∀ ρ : Zeta23.zetaZeroConfig.carrier, 0 ≤ g ρ) →
    (∀ (ρ : Zeta23.zetaZeroConfig.carrier) (n : ℤ),
        (n : ℝ) < (ρ : ℂ).im → (ρ : ℂ).im ≤ n + 1 → g ρ ≤ G n) →
    Summable (fun n : ℤ => Real.log (|(n : ℝ)| + 3) * G n) →
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℝ) * g ρ) ∧
      ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult ρ : ℝ) * g ρ
        ≤ A₀ * ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) * G n := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  refine ⟨A₀, hA₀, ?_⟩
  intro g G hG hg hgG hsum
  have hLC := Zeta23.Tail.LocalCount.ofWindowCount Zeta23.zetaZeroConfig hA₀ hloc
  have hA0 : 0 ≤ A₀ := by linarith
  have hterm : ∀ n : ℤ, 0 ≤ Real.log (|(n : ℝ)| + 3) * G n := fun n =>
    mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (hG n)
  have hnn : (0 : Zeta23.zetaZeroConfig.carrier → ℝ)
      ≤ fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℝ) * g ρ := fun ρ =>
    mul_nonneg (Nat.cast_nonneg _) (hg ρ)
  have key : ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      ∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ
        ≤ A₀ * ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) * G n := by
    intro s
    set κ : Zeta23.zetaZeroConfig.carrier → ℤ := fun ρ => Zeta23.WeilEF.key (ρ : ℂ).im with hκ
    rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
      (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
    have hfiber : ∀ n ∈ s.image κ,
        ∑ ρ ∈ s with κ ρ = n, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ
          ≤ A₀ * (Real.log (|(n : ℝ)| + 3) * G n) := by
      intro n _
      have hwin := hLC.window n (s.filter fun ρ => κ ρ = n) (fun ρ hρ => by
        simp only [Finset.mem_filter] at hρ
        rw [← hρ.2]
        exact ⟨Zeta23.WeilEF.key_lt _, Zeta23.WeilEF.le_key_add_one _⟩)
      have hwin' : ∑ ρ ∈ s with κ ρ = n, (Zeta23.zeroMult (ρ : ℂ) : ℝ)
          ≤ A₀ * Real.log (|(n : ℝ)| + 3) := hwin
      have hpt : ∀ ρ ∈ s.filter (fun ρ => κ ρ = n),
          (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G n := by
        intro ρ hρ
        simp only [Finset.mem_filter] at hρ
        have h1 : (n : ℝ) < (ρ : ℂ).im := by rw [← hρ.2]; exact Zeta23.WeilEF.key_lt _
        have h2 : (ρ : ℂ).im ≤ (n : ℝ) + 1 := by rw [← hρ.2]; exact Zeta23.WeilEF.le_key_add_one _
        exact mul_le_mul_of_nonneg_left (hgG ρ n h1 h2) (Nat.cast_nonneg _)
      calc ∑ ρ ∈ s with κ ρ = n, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ
          ≤ ∑ ρ ∈ s with κ ρ = n, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * G n := Finset.sum_le_sum hpt
        _ = (∑ ρ ∈ s with κ ρ = n, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) * G n := by
            rw [Finset.sum_mul]
        _ ≤ A₀ * Real.log (|(n : ℝ)| + 3) * G n := mul_le_mul_of_nonneg_right hwin' (hG n)
        _ = A₀ * (Real.log (|(n : ℝ)| + 3) * G n) := by ring
    calc ∑ n ∈ s.image κ, ∑ ρ ∈ s with κ ρ = n, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ
        ≤ ∑ n ∈ s.image κ, A₀ * (Real.log (|(n : ℝ)| + 3) * G n) := Finset.sum_le_sum hfiber
      _ = A₀ * ∑ n ∈ s.image κ, Real.log (|(n : ℝ)| + 3) * G n := by rw [Finset.mul_sum]
      _ ≤ A₀ * ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) * G n :=
          mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun n _ => hterm n) hA0
  exact ⟨summable_of_sum_le hnn key, Real.tsum_le_of_sum_le hnn key⟩

theorem summable_zeros_inv_sq :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) := by
  obtain ⟨A₀, -, hZ⟩ := zero_sum_le_of_window
  have h := (hZ (fun z => 1 / (1 + |z.im|) ^ 2) (fun n => 4 / (1 + (n : ℝ) ^ 2))
    (fun n => by positivity) (fun ρ => by positivity) ?_ ?_).1
  · exact h.congr fun ρ => by ring
  · intro ρ n h1 h2
    have h3 := Zeta23.WeilEF.one_add_sq_ge h1 h2
    have h4 : (0 : ℝ) ≤ |(ρ : ℂ).im| := abs_nonneg _
    have h5 : |(ρ : ℂ).im| ^ 2 = (ρ : ℂ).im ^ 2 := sq_abs _
    show 1 / (1 + |(ρ : ℂ).im|) ^ 2 ≤ 4 / (1 + (n : ℝ) ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · exact (Zeta23.WeilEF.summable_weight.mul_left 4).congr fun n => by ring

theorem zero_sum_poly (w : Weight) (a : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ a * w.h ((ρ : ℂ).im / T)) ∧
    ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ a * w.h ((ρ : ℂ).im / T)
        ≤ C * T ^ (a + 1) * Real.log T := by
  obtain ⟨A₀, hA₀, hZ⟩ := zero_sum_le_of_window
  obtain ⟨C₀, hC₀, hdec⟩ := w.h_decay' (a + 3)
  refine ⟨A₀ * (192 * C₀), fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 1 ≤ 2 * Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  have hlogT0 : 0 ≤ Real.log T := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℝ, g = fun z : ℂ => (1 + |z.im|) ^ a * w.h (z.im / T) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ,
      G = fun n : ℤ => 64 * C₀ * T ^ (a + 3) / (2 * T + |(n : ℝ)| + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ → ℝ, M = fun n : ℤ =>
      192 * C₀ * T ^ (a + 2) * Real.log T * (1 / ((2 * T + 1) + |(n : ℝ)| + 1) ^ 2) := ⟨_, rfl⟩
  have hG0 : ∀ n, 0 ≤ G n := by
    intro n
    have hn : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
    rw [hG]
    positivity
  have hg0 : ∀ ρ : Zeta23.zetaZeroConfig.carrier, 0 ≤ g ρ := by
    intro ρ
    rw [hg]
    exact mul_nonneg (pow_nonneg (by linarith [abs_nonneg (ρ : ℂ).im]) _) (w.h_nonneg _)

  have hlogG : ∀ n : ℤ, Real.log (|(n : ℝ)| + 3) * G n ≤ M n := by
    intro n
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = |(n : ℝ)| := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by rw [hN]; exact abs_nonneg _
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * T + N + 2 := ⟨_, rfl⟩
    have hE0 : 0 < E := by rw [hE]; linarith
    have hl : Real.log (N + 3) ≤ 3 * Real.log T * (E / T) := by
      have h1 : Real.log (N + 3) = Real.log T + Real.log ((N + 3) / T) := by
        rw [Real.log_div (by linarith) hT0.ne']
        ring
      have h2 : Real.log ((N + 3) / T) ≤ (N + 3) / T := by
        have := Real.log_le_sub_one_of_pos (show 0 < (N + 3) / T by positivity)
        linarith
      have h3 : (N + 3) / T ≤ 2 * Real.log T * ((N + 3) / T) :=
        le_mul_of_one_le_left (by positivity) hlogT
      have h4 : Real.log T + 2 * Real.log T * ((N + 3) / T) ≤ 3 * Real.log T * (E / T) := by
        have h5 : Real.log T + 2 * Real.log T * ((N + 3) / T)
            = Real.log T * ((T + 2 * N + 6) / T) := by
          field_simp
          ring
        have h6 : 3 * Real.log T * (E / T) = Real.log T * (3 * E / T) := by ring
        rw [h5, h6]
        apply mul_le_mul_of_nonneg_left _ hlogT0
        apply div_le_div_of_nonneg_right _ hT0.le
        rw [hE]
        linarith
      linarith
    have hGn : 0 ≤ 64 * C₀ * T ^ (a + 3) / E ^ 3 := by positivity
    rw [hG, hM]
    simp only
    rw [← hN, show 2 * T + 1 + N + 1 = E by rw [hE]; ring, show 2 * T + N + 2 = E from hE.symm]
    calc Real.log (N + 3) * (64 * C₀ * T ^ (a + 3) / E ^ 3)
        ≤ 3 * Real.log T * (E / T) * (64 * C₀ * T ^ (a + 3) / E ^ 3) :=
          mul_le_mul_of_nonneg_right hl hGn
      _ = 192 * C₀ * T ^ (a + 2) * Real.log T * (1 / E ^ 2) := by
          field_simp
          ring
  obtain ⟨hsI, htI⟩ := zs_sum_int_inv_sq (show 0 < 2 * T + 1 by linarith)
  have hMs : Summable M := by
    rw [hM]
    exact hsI.mul_left _
  have hlog0 : ∀ n : ℤ, 0 ≤ Real.log (|(n : ℝ)| + 3) * G n := fun n =>
    mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg (n : ℝ)])) (hG0 n)
  have hs : Summable (fun n : ℤ => Real.log (|(n : ℝ)| + 3) * G n) :=
    Summable.of_nonneg_of_le hlog0 hlogG hMs
  have hK : 0 ≤ 192 * C₀ * T ^ (a + 2) * Real.log T := by positivity
  have htsum : ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) * G n
      ≤ 192 * C₀ * T ^ (a + 1) * Real.log T := by
    calc ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) * G n
        ≤ ∑' n : ℤ, M n := Summable.tsum_le_tsum hlogG hs hMs
      _ = 192 * C₀ * T ^ (a + 2) * Real.log T
            * ∑' n : ℤ, 1 / ((2 * T + 1) + |(n : ℝ)| + 1) ^ 2 := by
          rw [hM, tsum_mul_left]
      _ ≤ 192 * C₀ * T ^ (a + 2) * Real.log T * (2 / (2 * T + 1)) :=
          mul_le_mul_of_nonneg_left htI hK
      _ ≤ 192 * C₀ * T ^ (a + 2) * Real.log T * (1 / T) := by
          apply mul_le_mul_of_nonneg_left _ hK
          rw [div_le_div_iff₀ (by linarith) hT0]
          linarith
      _ = 192 * C₀ * T ^ (a + 1) * Real.log T := by
          rw [pow_succ T (a + 1)]
          field_simp

  have hgG : ∀ (ρ : Zeta23.zetaZeroConfig.carrier) (n : ℤ),
      (n : ℝ) < (ρ : ℂ).im → (ρ : ℂ).im ≤ n + 1 → g ρ ≤ G n := by
    intro ρ n h1 h2
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (ρ : ℂ).im := ⟨_, rfl⟩
    rw [← hγ] at h1 h2
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |γ| := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; exact abs_nonneg _
    have hnx : |(n : ℝ)| ≤ x + 1 := by
      rw [hx]
      exact abs_le.mpr ⟨by linarith [neg_abs_le γ], by linarith [le_abs_self γ]⟩
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = T + x := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * T + |(n : ℝ)| + 2 := ⟨_, rfl⟩
    have hD0 : 0 < D := by rw [hD]; linarith
    have hE0 : 0 < E := by rw [hE]; linarith [abs_nonneg (n : ℝ)]
    have hED : E ≤ 4 * D := by rw [hE, hD]; linarith
    have hh : w.h (γ / T) ≤ C₀ * T ^ (a + 3) / D ^ (a + 3) := by
      have h3 := (le_abs_self _).trans (hdec (γ / T))
      have h4 : 1 + |γ / T| = D / T := by
        rw [abs_div, abs_of_pos hT0, ← hx, hD]
        field_simp
      rw [h4, div_pow, div_div_eq_mul_div] at h3
      exact h3
    have hp : (1 + x) ^ a ≤ D ^ a :=
      pow_le_pow_left₀ (by linarith) (by rw [hD]; linarith) a
    have hE3 : E ^ 3 ≤ 64 * D ^ 3 := by
      have := pow_le_pow_left₀ hE0.le hED 3
      calc E ^ 3 ≤ (4 * D) ^ 3 := this
        _ = 64 * D ^ 3 := by ring
    have hR : 0 ≤ C₀ * T ^ (a + 3) / D ^ (a + 3) := by positivity
    rw [hg, hG]
    simp only
    rw [← hγ, ← hx, ← hE]
    calc (1 + x) ^ a * w.h (γ / T)
        ≤ D ^ a * (C₀ * T ^ (a + 3) / D ^ (a + 3)) :=
          mul_le_mul hp hh (w.h_nonneg _) (by positivity)
      _ = C₀ * T ^ (a + 3) / D ^ 3 := by
          rw [pow_add D a 3]
          field_simp
      _ ≤ 64 * C₀ * T ^ (a + 3) / E ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hc : 0 ≤ C₀ * T ^ (a + 3) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hE3 hc]
  obtain ⟨h1, h2⟩ := hZ g G hG0 hg0 hgG hs
  have hcongr : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ
        = (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 + |(ρ : ℂ).im|) ^ a * w.h ((ρ : ℂ).im / T) := by
    intro ρ
    rw [hg, mul_assoc]
  refine ⟨h1.congr hcongr, ?_⟩
  rw [← tsum_congr hcongr]
  calc ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * g ρ
      ≤ A₀ * ∑' n : ℤ, Real.log (|(n : ℝ)| + 3) * G n := h2
    _ ≤ A₀ * (192 * C₀ * T ^ (a + 1) * Real.log T) :=
        mul_le_mul_of_nonneg_left htsum (by linarith)
    _ = A₀ * (192 * C₀) * T ^ (a + 1) * Real.log T := by ring

theorem zero_sum_tail (w : Weight) (a b : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ a * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
      ≤ C / T ^ b := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (a + b + 2) + (a + 2) := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀, hdec⟩ := w.h_decay' N
  have hS := summable_zeros_inv_sq
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2 := ⟨_, rfl⟩
  refine ⟨C₀ * 2 ^ (a + 2) * S, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ a * w.h ((ρ : ℂ).im / T)
          * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ C₀ * 2 ^ (a + 2) / T ^ b
            * ((Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) := by
    intro ρ
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (ρ : ℂ).im := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Zeta23.zeroMult (ρ : ℂ) : ℝ) := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    rw [← hγ, ← hm]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |γ| := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; exact abs_nonneg _
    rw [← hx]
    by_cases hgt : T ^ (5 / 4 : ℝ) < x
    · rw [if_pos hgt, mul_one]
      have h54 : (T ^ (5 / 4 : ℝ)) ^ (4 : ℕ) = T ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast]
        norm_num
      have hx4 : T ^ 5 ≤ x ^ 4 := by
        rw [← h54]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) hgt.le 4
      have hT1 : (1 : ℝ) ≤ T ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hx1 : 1 < x := by linarith
      have hxpos : 0 < x := by linarith

      have hh : w.h (γ / T) ≤ C₀ * T ^ N / x ^ N := by
        have h3 := (le_abs_self _).trans (hdec (γ / T))
        have h4 : |γ / T| = x / T := by rw [abs_div, abs_of_pos hT0, ← hx]
        rw [h4] at h3
        have h5 : (x / T) ^ N ≤ (1 + x / T) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith) N
        have h6 : C₀ / (1 + x / T) ^ N ≤ C₀ / (x / T) ^ N :=
          div_le_div_of_nonneg_left hC₀ (by positivity) h5
        have h7 : C₀ / (x / T) ^ N = C₀ * T ^ N / x ^ N := by
          rw [div_pow, div_div_eq_mul_div]
        linarith
      have e1 : T ^ (N + b) = (T ^ 5) ^ (a + b + 2) := by
        rw [hN, ← pow_mul]
        congr 1
        ring
      have e2 : x ^ N = (x ^ 4) ^ (a + b + 2) * x ^ (a + 2) := by
        rw [hN, pow_add, pow_mul]
      have key : (1 + x) ^ (a + 2) * T ^ (N + b) ≤ 2 ^ (a + 2) * x ^ N := by
        have k1 : (1 + x) ^ (a + 2) ≤ (2 * x) ^ (a + 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        have k2 : (T ^ 5) ^ (a + b + 2) ≤ (x ^ 4) ^ (a + b + 2) :=
          pow_le_pow_left₀ (by positivity) hx4 _
        calc (1 + x) ^ (a + 2) * T ^ (N + b)
            = (1 + x) ^ (a + 2) * (T ^ 5) ^ (a + b + 2) := by rw [e1]
          _ ≤ (2 * x) ^ (a + 2) * (x ^ 4) ^ (a + b + 2) :=
              mul_le_mul k1 k2 (by positivity) (by positivity)
          _ = 2 ^ (a + 2) * x ^ N := by
              rw [e2, mul_pow]
              ring
      have hcore : (1 + x) ^ a * w.h (γ / T) ≤ C₀ * 2 ^ (a + 2) / T ^ b * (1 / (1 + x) ^ 2) := by
        calc (1 + x) ^ a * w.h (γ / T)
            ≤ (1 + x) ^ a * (C₀ * T ^ N / x ^ N) :=
              mul_le_mul_of_nonneg_left hh (by positivity)
          _ = (1 + x) ^ a * C₀ * T ^ N / x ^ N := by ring
          _ ≤ C₀ * 2 ^ (a + 2) / (T ^ b * (1 + x) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc (1 + x) ^ a * C₀ * T ^ N * (T ^ b * (1 + x) ^ 2)
                  = C₀ * ((1 + x) ^ (a + 2) * T ^ (N + b)) := by ring
                _ ≤ C₀ * (2 ^ (a + 2) * x ^ N) := mul_le_mul_of_nonneg_left key hC₀
                _ = C₀ * 2 ^ (a + 2) * x ^ N := by ring
          _ = C₀ * 2 ^ (a + 2) / T ^ b * (1 / (1 + x) ^ 2) := by
              rw [div_mul_div_comm, mul_one]
      calc m * (1 + x) ^ a * w.h (γ / T)
          = m * ((1 + x) ^ a * w.h (γ / T)) := by ring
        _ ≤ m * (C₀ * 2 ^ (a + 2) / T ^ b * (1 / (1 + x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcore hm0
        _ = C₀ * 2 ^ (a + 2) / T ^ b * (m / (1 + x) ^ 2) := by ring
    · rw [if_neg hgt, mul_zero]
      positivity
  have hnn : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 ≤ (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ a * w.h ((ρ : ℂ).im / T)
          * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0) := by
    intro ρ
    have h1 : (0 : ℝ) ≤ (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (by linarith [abs_nonneg (ρ : ℂ).im]) _)) (w.h_nonneg _)) h1
  have hmaj := hS.mul_left (C₀ * 2 ^ (a + 2) / T ^ b)
  have hsum := Summable.of_nonneg_of_le hnn hpt hmaj
  calc _ ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier, C₀ * 2 ^ (a + 2) / T ^ b
            * ((Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) :=
        Summable.tsum_le_tsum hpt hsum hmaj
    _ = C₀ * 2 ^ (a + 2) / T ^ b * S := by rw [tsum_mul_left, hSdef]
    _ = C₀ * 2 ^ (a + 2) * S / T ^ b := by ring

theorem zero_sum_low (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4) ∧
    ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 ≤ C / T ^ 2 := by
  obtain ⟨B, hB⟩ := w.h_small
  obtain ⟨H, hH0, hH⟩ := w.h_decay' 0
  have hS := summable_zeros_inv_sq
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2 := ⟨_, rfl⟩
  refine ⟨(|B| + H) * S, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hK0 : 0 ≤ |B| + H := add_nonneg (abs_nonneg _) hH0
  have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4
        ≤ (|B| + H) / T ^ 2 * ((Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) := by
    intro ρ
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (ρ : ℂ).im := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Zeta23.zeroMult (ρ : ℂ) : ℝ) := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    rw [← hγ, ← hm]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |γ| := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; exact abs_nonneg _
    rw [← hx]
    have hcore : w.h (γ / T) ≤ (|B| + H) * ((1 + x) ^ 2 / T ^ 2) := by
      by_cases hc : x ≤ T
      · have h1 : |γ / T| ≤ 1 := by
          rw [abs_div, abs_of_pos hT0, ← hx]
          exact div_le_one_of_le₀ hc hT0.le
        have h2 : (γ / T) ^ 2 = x ^ 2 / T ^ 2 := by rw [div_pow, hx, sq_abs]
        have h3 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
        calc w.h (γ / T) ≤ B * (γ / T) ^ 2 := hB _ h1
          _ ≤ |B| * (x ^ 2 / T ^ 2) := by
              rw [h2]
              exact mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
          _ ≤ (|B| + H) * ((1 + x) ^ 2 / T ^ 2) :=
              mul_le_mul (by linarith) (div_le_div_of_nonneg_right h3 (by positivity))
                (by positivity) hK0
      · have hc' : T < x := not_le.mp hc
        have h1 : w.h (γ / T) ≤ H := by
          have := hH (γ / T)
          rw [pow_zero, div_one] at this
          exact (le_abs_self _).trans this
        have h2 : T ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hT0.le (by linarith) 2
        have h3 : 1 ≤ (1 + x) ^ 2 / T ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        calc w.h (γ / T) ≤ H := h1
          _ ≤ |B| + H := by linarith [abs_nonneg B]
          _ ≤ (|B| + H) * ((1 + x) ^ 2 / T ^ 2) := le_mul_of_one_le_right hK0 h3
    have h1x : 0 < 1 + x := by linarith
    calc m * w.h (γ / T) / (1 + x) ^ 4
        ≤ m * ((|B| + H) * ((1 + x) ^ 2 / T ^ 2)) / (1 + x) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcore hm0) (by positivity)
      _ = (|B| + H) / T ^ 2 * (m / (1 + x) ^ 2) := by
          field_simp
  have hnn : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 ≤ (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
    intro ρ
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _))
      (pow_nonneg (by linarith [abs_nonneg (ρ : ℂ).im]) _)
  have hmaj := hS.mul_left ((|B| + H) / T ^ 2)
  have hsum := Summable.of_nonneg_of_le hnn hpt hmaj
  refine ⟨hsum, ?_⟩
  calc _ ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier, (|B| + H) / T ^ 2
            * ((Zeta23.zeroMult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ 2) :=
        Summable.tsum_le_tsum hpt hsum hmaj
    _ = (|B| + H) / T ^ 2 * S := by rw [tsum_mul_left, hSdef]
    _ = (|B| + H) * S / T ^ 2 := by ring

theorem norm_zsum_le (w : Weight) {T : ℝ} {F : ℂ → ℂ} {g : ℂ → ℝ}
    (hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖F ρ‖ ≤ g ρ)
    (hs : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * g ρ * w.h ((ρ : ℂ).im / T))) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * F ρ * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    ‖zsum w.h T F‖ ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * g ρ * w.h ((ρ : ℂ).im / T) := by
  have hn : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(Zeta23.zeroMult ρ : ℂ) * F ρ * (w.h ((ρ : ℂ).im / T) : ℂ)‖
        ≤ (Zeta23.zeroMult ρ : ℝ) * g ρ * w.h ((ρ : ℂ).im / T) := by
    intro ρ
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (w.h_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF ρ) (Nat.cast_nonneg _)) (w.h_nonneg _)
  have hsum := Summable.of_norm_bounded hs hn
  refine ⟨hsum, ?_⟩
  unfold zsum
  exact tsum_of_norm_bounded hs.hasSum hn

theorem summable_zsum_of_poly (w : Weight) {T : ℝ} (hT : 2 ≤ T) {F : ℂ → ℂ} {M : ℝ} (a : ℕ)
    (hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖F ρ‖ ≤ M * (1 + |(ρ : ℂ).im|) ^ a) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * F ρ * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  obtain ⟨C, hC⟩ := zero_sum_poly w a
  have h1 := (hC T hT).1
  refine (norm_zsum_le w (g := fun ρ => M * (1 + |ρ.im|) ^ a) hF ?_).1
  refine (h1.mul_left M).congr fun ρ => ?_
  ring

end BHB.Red
end
end Src_BHB_Red_ZeroSum

section Src_BHB_Red_Cutoff

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem wcut_of_nonpos {s : ℝ} (hs : s ≤ 0) : wcut s = 1 := by
  unfold wcut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs log_two_pos.le),
    sub_zero]

theorem wcut_of_log_two_le {s : ℝ} (hs : Real.log 2 ≤ s) : wcut s = 0 := by
  unfold wcut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div log_two_pos).mpr hs), sub_self]

theorem wcut_nonneg (s : ℝ) : 0 ≤ wcut s := by
  unfold wcut
  linarith [Real.smoothTransition.le_one (s / Real.log 2)]

theorem wcut_le_one (s : ℝ) : wcut s ≤ 1 := by
  unfold wcut
  linarith [Real.smoothTransition.nonneg (s / Real.log 2)]

theorem contDiff_wcut (n : ℕ) : ContDiff ℝ n wcut := by
  unfold wcut
  exact contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := (n : ℕ∞))).comp (contDiff_id.div_const _))

theorem iteratedDeriv_wcut_bdd (i : ℕ) : ∃ C : ℝ, ∀ s : ℝ, |iteratedDeriv i wcut s| ≤ C := by
  have hcont : Continuous (iteratedDeriv i wcut) := (contDiff_wcut i).continuous_iteratedDeriv' i
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, fun s => ?_⟩
  by_cases h0 : s < 0
  · have h1 : wcut =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with y hy
      exact wcut_of_nonpos (le_of_lt hy)
    rw [h1.iteratedDeriv_eq i, iteratedDeriv_const]
    split_ifs <;> simp
  · by_cases h2 : Real.log 2 < s
    · have h1 : wcut =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h2] with y hy
        exact wcut_of_log_two_le (le_of_lt hy)
      rw [h1.iteratedDeriv_eq i, iteratedDeriv_const]
      simp
    · have := hC s ⟨not_lt.mp h0, not_lt.mp h2⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)

theorem wcut_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, |wcut s - wcut t| ≤ C * |s - t| := by
  obtain ⟨C, hC⟩ := iteratedDeriv_wcut_bdd 1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun s t => ?_⟩
  have hd : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ wcut x := fun x _ =>
    ((contDiff_wcut 1).differentiable (by norm_num)).differentiableAt
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv wcut x‖ ≤ C := fun x _ => by
    have := hC x
    rwa [iteratedDeriv_one] at this
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le hd hb (Set.mem_univ t) (Set.mem_univ s)
  simpa [Real.norm_eq_abs] using this

theorem vcut_exp (s : ℝ) : vcut (Real.exp s) = wcut s := by
  unfold vcut
  rw [Real.log_exp]

theorem vcut_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : vcut x = 1 := by
  unfold vcut
  apply wcut_of_nonpos
  rw [← Real.log_abs]
  exact Real.log_nonpos (abs_nonneg x) hx

theorem vcut_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : vcut x = 0 := by
  unfold vcut
  apply wcut_of_log_two_le
  rw [← Real.log_abs x]
  exact Real.log_le_log (by norm_num) hx

theorem vcut_nonneg (x : ℝ) : 0 ≤ vcut x := wcut_nonneg _

theorem vcut_le_one (x : ℝ) : vcut x ≤ 1 := wcut_le_one _

theorem vcut_mul_exp {x : ℝ} (hx : 0 < x) (t : ℝ) :
    vcut (x * Real.exp t) = wcut (Real.log x + t) := by
  unfold vcut
  rw [Real.log_mul hx.ne' (Real.exp_pos t).ne', Real.log_exp]

theorem contDiff_vcut (n : ℕ) : ContDiff ℝ n vcut := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h1 : vcut =ᶠ[nhds (0 : ℝ)] fun _ => (1 : ℝ) := by
      have : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [this] with y hy
      exact vcut_of_abs_le_one (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · exact (contDiff_wcut n).contDiffAt.comp x (Real.contDiffAt_log.mpr hx)

theorem deriv_vcut_bdd : ∃ C : ℝ, ∀ x : ℝ, |deriv vcut x| ≤ C := by
  have hcont : Continuous (deriv vcut) := (contDiff_vcut 1).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : |x| ≤ 2
  · have := hC x (abs_le.mp hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hx' : 2 < |x| := not_le.mp hx
    have h1 : vcut =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      have : {y : ℝ | 2 < |y|} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hx'
      filter_upwards [this] with y hy
      exact vcut_of_two_le_abs (le_of_lt hy)
    rw [h1.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

theorem integrableOn_ptr {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : s.re < 1) :
    IntegrableOn (fun μ : ℝ => ((Real.log μ * vcut (μ / X) : ℝ) : ℂ) * (μ : ℂ) ^ (-s))
      (Set.Ioi (0 : ℝ)) := by
  set f : ℝ → ℂ := fun μ : ℝ => ((Real.log μ * vcut (μ / X) : ℝ) : ℂ) * (μ : ℂ) ^ (-s) with hf
  have hmeas : Measurable f := by
    have h1 : Measurable fun μ : ℝ => Real.log μ * vcut (μ / X) :=
      Real.measurable_log.mul
        ((contDiff_vcut 0).continuous.measurable.comp (measurable_id.div_const X))
    exact (Complex.measurable_ofReal.comp h1).mul (Complex.measurable_ofReal.pow_const (-s))
  set ε : ℝ := (1 - s.re) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hlog : ∀ μ : ℝ, 0 < μ → |Real.log μ| ≤ (μ ^ (-ε) + μ ^ ε) / ε := by
    intro μ hμ
    have h1 := Real.log_le_rpow_div hμ.le hε0
    have h2 := Real.log_le_rpow_div (inv_pos.mpr hμ).le hε0
    rw [Real.log_inv, Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le] at h2
    have p1 : 0 ≤ μ ^ ε / ε := by positivity
    have p2 : 0 ≤ μ ^ (-ε) / ε := by positivity
    rw [add_div, abs_le]
    constructor <;> linarith
  have hbound : ∀ μ ∈ Set.Ioc (0:ℝ) (2 * X),
      ‖f μ‖ ≤ (μ ^ (-ε - s.re) + μ ^ (ε - s.re)) / ε := by
    intro μ hμ
    have hμ0 : 0 < μ := hμ.1
    rw [hf]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hμ0, Complex.neg_re, abs_of_nonneg (vcut_nonneg _)]
    calc |Real.log μ| * vcut (μ / X) * μ ^ (-s.re)
        ≤ (μ ^ (-ε) + μ ^ ε) / ε * 1 * μ ^ (-s.re) := by
          have h1 : |Real.log μ| * vcut (μ / X) ≤ (μ ^ (-ε) + μ ^ ε) / ε * 1 :=
            mul_le_mul (hlog μ hμ0) (vcut_le_one _) (vcut_nonneg _)
              ((abs_nonneg _).trans (hlog μ hμ0))
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hμ0.le _)
      _ = (μ ^ (-ε - s.re) + μ ^ (ε - s.re)) / ε := by
          rw [sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add hμ0, Real.rpow_add hμ0]; ring
  have hg : IntegrableOn (fun μ : ℝ => (μ ^ (-ε - s.re) + μ ^ (ε - s.re)) / ε)
      (Set.Ioc 0 (2 * X)) := by
    have i1 : IntervalIntegrable (fun μ : ℝ => μ ^ (-ε - s.re)) volume 0 (2 * X) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have i2 : IntervalIntegrable (fun μ : ℝ => μ ^ (ε - s.re)) volume 0 (2 * X) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (i1.add i2)).div_const ε
  have hI1 : IntegrableOn f (Set.Ioc 0 (2 * X)) :=
    Integrable.mono' hg hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbound))
  have hI2 : IntegrableOn f (Set.Ioi (2 * X)) := by
    have h0 : Set.EqOn (fun _ : ℝ => (0 : ℂ)) f (Set.Ioi (2 * X)) := by
      intro μ hμ
      have hμ' : 2 * X < μ := hμ
      have hμ0 : 0 ≤ μ := by linarith
      rw [hf]
      simp only
      rw [vcut_of_two_le_abs, mul_zero, Complex.ofReal_zero, zero_mul]
      rw [abs_of_nonneg (by positivity), le_div_iff₀ hX]
      exact hμ'.le
    exact integrableOn_zero.congr_fun h0 measurableSet_Ioi
  have := hI1.union hI2
  rwa [Set.Ioc_union_Ioi_eq_Ioi (by positivity)] at this

theorem dco_nonneg (X : ℝ) (m : ℕ) : 0 ≤ dco X m := by
  unfold dco
  exact mul_nonneg (Real.log_natCast_nonneg m) (vcut_nonneg _)

theorem dco_le_log (X : ℝ) (m : ℕ) : dco X m ≤ Real.log m := by
  unfold dco
  exact mul_le_of_le_one_right (Real.log_natCast_nonneg m) (vcut_le_one _)

theorem dco_one (X : ℝ) : dco X 1 = 0 := by
  unfold dco; simp

theorem dco_zero (X : ℝ) : dco X 0 = 0 := by
  unfold dco; simp

theorem dco_eq_zero_of_notMem {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : m ∉ Mrange X) : dco X m = 0 := by
  unfold Mrange at hm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hm | hm
  · have : m = 0 := by omega
    subst this
    exact dco_zero X
  · have h1 : 2 * X < (m : ℝ) := (Nat.floor_lt (by positivity)).mp hm
    unfold dco
    rw [vcut_of_two_le_abs, mul_zero]
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hX]
    exact h1.le

theorem mem_Mrange_le {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (hm : m ∈ Mrange X) : (m : ℝ) ≤ 2 * X := by
  unfold Mrange at hm
  exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))

theorem dco_le_log_two_mul {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (hm : m ∈ Mrange X) :
    dco X m ≤ Real.log (2 * X) := by
  have h1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  exact (dco_le_log X m).trans
    (Real.log_le_log (by exact_mod_cast h1) (mem_Mrange_le hX hm))

theorem sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt m ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h3 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have h4 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
    have h5 : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ)
        ≤ 2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N) := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N)]
    linarith

theorem sum_dco_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ m ∈ Mrange X, dco X m ≤ 2 * X * Real.log (2 * X) := by
  have hX0 : 0 ≤ X := by linarith
  have hL : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ∑ m ∈ Mrange X, dco X m ≤ ∑ _m ∈ Mrange X, Real.log (2 * X) :=
        Finset.sum_le_sum fun m hm => dco_le_log_two_mul hX0 hm
    _ = (⌊2 * X⌋₊ : ℝ) * Real.log (2 * X) := by
        rw [Finset.sum_const, nsmul_eq_mul]; unfold Mrange; rw [Nat.card_Icc]; simp
    _ ≤ 2 * X * Real.log (2 * X) := by
        gcongr
        exact Nat.floor_le (by positivity)

theorem sum_dco_div_sqrt_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ m ∈ Mrange X, dco X m / Real.sqrt m ≤ 4 * Real.sqrt X * Real.log (2 * X) := by
  have hX0 : 0 ≤ X := by linarith
  have hL : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ∑ m ∈ Mrange X, dco X m / Real.sqrt m
      ≤ ∑ m ∈ Mrange X, Real.log (2 * X) * (1 / Real.sqrt m) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (dco_le_log_two_mul hX0 hm) (Real.sqrt_nonneg _)
    _ = Real.log (2 * X) * ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, 1 / Real.sqrt m := by
        rw [Finset.mul_sum]; rfl
    _ ≤ Real.log (2 * X) * (2 * Real.sqrt (⌊2 * X⌋₊ : ℝ)) := by
        gcongr
        exact sum_Icc_inv_sqrt_le _
    _ ≤ Real.log (2 * X) * (2 * (2 * Real.sqrt X)) := by
        gcongr
        calc Real.sqrt (⌊2 * X⌋₊ : ℝ) ≤ Real.sqrt (4 * X) :=
              Real.sqrt_le_sqrt (by
                have := Nat.floor_le (show 0 ≤ 2 * X by positivity)
                linarith)
          _ = 2 * Real.sqrt X := by
              rw [show (4 : ℝ) * X = 2 ^ 2 * X by ring, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num)]
    _ = 4 * Real.sqrt X * Real.log (2 * X) := by ring

theorem sum_dco_div_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ m ∈ Mrange X, dco X m / m ≤ Real.log (2 * X) * (1 + Real.log (2 * X)) := by
  have hX0 : 0 ≤ X := by linarith
  have hL : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hN : 1 ≤ ⌊2 * X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hh : ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, ((m : ℝ))⁻¹ ≤ 1 + Real.log (2 * X) := by
    have h1 := harmonic_le_one_add_log ⌊2 * X⌋₊
    rw [harmonic_eq_sum_Icc] at h1
    push_cast at h1
    refine h1.trans ?_
    have h2 : Real.log (⌊2 * X⌋₊ : ℝ) ≤ Real.log (2 * X) :=
      Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by positivity))
    linarith
  calc ∑ m ∈ Mrange X, dco X m / m ≤ ∑ m ∈ Mrange X, Real.log (2 * X) * (m : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro m hm
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (dco_le_log_two_mul hX0 hm) (by positivity)
    _ = Real.log (2 * X) * ∑ m ∈ Finset.Icc 1 ⌊2 * X⌋₊, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; rfl
    _ ≤ Real.log (2 * X) * (1 + Real.log (2 * X)) := by gcongr

theorem Xtr_pos {T : ℝ} (hT : 0 < T) : 0 < Xtr T := Real.rpow_pos_of_pos hT _

theorem one_le_Xtr {T : ℝ} (hT : 1 ≤ T) : 1 ≤ Xtr T :=
  Real.one_le_rpow hT (by norm_num)

theorem le_Xtr {T : ℝ} (hT : 1 ≤ T) : T ≤ Xtr T := by
  unfold Xtr
  calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
    _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem log_Xtr {T : ℝ} (hT : 0 < T) : Real.log (Xtr T) = 3 / 2 * Real.log T :=
  Real.log_rpow hT _

theorem sqrt_Xtr {T : ℝ} (hT : 0 < T) : Real.sqrt (Xtr T) = T ^ (3 / 4 : ℝ) := by
  unfold Xtr
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
  norm_num

end BHB.Red
end
end Src_BHB_Red_Cutoff

section Src_BHB_Red_Bounds

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
open scoped ContDiff

noncomputable section

namespace BHB.Red

theorem ptr_eq_log_scale {X : ℝ} (hX : 0 < X) (t : ℝ) :
    ptr X (1 / 2 + (t : ℂ) * I)
      = (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)
        * ∫ τ : ℝ, (((Real.log X + τ) * wcut τ * Real.exp (τ / 2) : ℝ) : ℂ)
            * cexp (-(I * (t : ℂ) * (τ : ℂ))) := by
  unfold ptr
  have himg : (fun τ : ℝ => X * Real.exp τ) '' Set.univ = Set.Ioi 0 := by
    ext μ
    constructor
    · rintro ⟨τ, -, rfl⟩
      exact mul_pos hX (Real.exp_pos τ)
    · intro hμ
      refine ⟨Real.log (μ / X), trivial, ?_⟩
      show X * Real.exp (Real.log (μ / X)) = μ
      rw [Real.exp_log (div_pos hμ hX)]
      field_simp
  have hinj : Set.InjOn (fun τ : ℝ => X * Real.exp τ) Set.univ := by
    intro a _ b _ hab
    have : Real.exp a = Real.exp b := mul_left_cancel₀ hX.ne' hab
    exact Real.exp_injective this
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    (f := fun τ : ℝ => X * Real.exp τ) (f' := fun τ => X * Real.exp τ) MeasurableSet.univ
    (fun τ _ => ((Real.hasDerivAt_exp τ).const_mul X).hasDerivWithinAt) hinj
    (fun μ : ℝ => ((Real.log μ * vcut (μ / X) : ℝ) : ℂ) * (μ : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)))
  rw [himg] at hsub
  rw [hsub, Measure.restrict_univ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  have hr : 0 < X * Real.exp τ := mul_pos hX (Real.exp_pos τ)
  have hlog : Real.log (X * Real.exp τ) = Real.log X + τ := by
    rw [Real.log_mul hX.ne' (Real.exp_pos τ).ne', Real.log_exp]
  have hv : vcut (X * Real.exp τ / X) = wcut τ := by
    rw [mul_div_cancel_left₀ _ hX.ne', vcut_exp]
  have hcp : ((X * Real.exp τ : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))
      = cexp (((Real.log X + τ : ℝ) : ℂ) * (-(1 / 2 + (t : ℂ) * I))) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le, hlog]
  have hXp : (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)
      = cexp ((Real.log X : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * I)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hX.ne'), ← Complex.ofReal_log hX.le]
  have hre : ((X * Real.exp τ : ℝ) : ℂ) = cexp (((Real.log X + τ : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hX]
  show |X * Real.exp τ| • ((((Real.log (X * Real.exp τ) * vcut (X * Real.exp τ / X) : ℝ)) : ℂ)
        * ((X * Real.exp τ : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)))
      = (X : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)
        * ((((Real.log X + τ) * wcut τ * Real.exp (τ / 2) : ℝ) : ℂ)
            * cexp (-(I * (t : ℂ) * (τ : ℂ))))
  rw [abs_of_pos hr, Complex.real_smul, hlog, hv, hcp, hXp, hre]
  have hexp : cexp (((Real.log X + τ : ℝ) : ℂ))
        * cexp (((Real.log X + τ : ℝ) : ℂ) * (-(1 / 2 + (t : ℂ) * I)))
      = cexp ((Real.log X : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * I))
        * (cexp ((τ : ℂ) / 2) * cexp (-(I * (t : ℂ) * (τ : ℂ)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcast : (((Real.log X + τ) * wcut τ * Real.exp (τ / 2) : ℝ) : ℂ)
      = (((Real.log X + τ) * wcut τ : ℝ) : ℂ) * cexp ((τ : ℂ) / 2) := by
    push_cast
    ring
  rw [hcast]
  linear_combination (((Real.log X + τ) * wcut τ : ℝ) : ℂ) * hexp

namespace BD

def Eker (t τ : ℝ) : ℂ := cexp (((1 / 2 : ℂ) - (t : ℂ) * I) * (τ : ℂ))

theorem norm_Eker (t τ : ℝ) : ‖Eker t τ‖ = Real.exp (τ / 2) := by
  unfold Eker
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

theorem continuous_Eker (t : ℝ) : Continuous (Eker t) := by
  unfold Eker; fun_prop

theorem cker_ne_zero (t : ℝ) : ((1 / 2 : ℂ) - (t : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem norm_inv_cker_le (t : ℝ) : ‖((1 / 2 : ℂ) - (t : ℂ) * I)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have h1 : (1 / 2 : ℝ) ≤ ‖((1 / 2 : ℂ) - (t : ℂ) * I)‖ := by
    have h := Complex.abs_re_le_norm ((1 / 2 : ℂ) - (t : ℂ) * I)
    have h2 : ((1 / 2 : ℂ) - (t : ℂ) * I).re = 1 / 2 := by simp
    rw [h2] at h
    exact (le_abs_self _).trans h
  calc ‖((1 / 2 : ℂ) - (t : ℂ) * I)‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    _ = 2 := by norm_num

theorem hasDerivAt_Eker (t τ : ℝ) :
    HasDerivAt (fun τ : ℝ => Eker t τ / ((1 / 2 : ℂ) - (t : ℂ) * I)) (Eker t τ) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => ((1 / 2 : ℂ) - (t : ℂ) * I) * (τ : ℂ))
      ((1 / 2 : ℂ) - (t : ℂ) * I) τ := by
    have := ((hasDerivAt_id τ).ofReal_comp).const_mul ((1 / 2 : ℂ) - (t : ℂ) * I)
    simpa using this
  have h2 := (h1.cexp).div_const ((1 / 2 : ℂ) - (t : ℂ) * I)
  have h3 : cexp (((1 / 2 : ℂ) - (t : ℂ) * I) * (τ : ℂ)) * ((1 / 2 : ℂ) - (t : ℂ) * I)
      / ((1 / 2 : ℂ) - (t : ℂ) * I) = Eker t τ := by
    unfold Eker
    rw [mul_div_assoc, div_self (cker_ne_zero t), mul_one]
  rw [h3] at h2
  exact h2

theorem integrable_mul_Eker {p : ℝ → ℝ} (hp : Continuous p)
    (hsupp : ∀ τ, Real.log 2 < τ → p τ = 0) {M : ℝ} (hM : ∀ τ, |p τ| ≤ M * (1 + |τ|)) (t : ℝ) :
    Integrable (fun τ : ℝ => (p τ : ℂ) * Eker t τ) := by
  have hcont : Continuous (fun τ : ℝ => (p τ : ℂ) * Eker t τ) :=
    (Complex.continuous_ofReal.comp hp).mul (continuous_Eker t)
  have hM0 : 0 ≤ M := by
    have := hM 0
    simp only [abs_zero, add_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  rw [← integrableOn_iff_integrable_of_support_subset (s := Set.Iic (Real.log 2))]
  · have hdom : IntegrableOn (fun τ : ℝ => M * 4 * Real.exp 1 * Real.exp ((1 / 4) * τ))
        (Set.Iic (Real.log 2)) :=
      (integrableOn_exp_mul_Iic (by norm_num) _).const_mul _
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
    have hτ' : τ ≤ Real.log 2 := hτ
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Eker]
    have h1 : 1 + |τ| ≤ 4 * Real.exp (|τ| / 4) := by
      have := Real.add_one_le_exp (|τ| / 4)
      linarith [abs_nonneg τ]
    have h2 : Real.exp (|τ| / 4) * Real.exp (τ / 2) ≤ Real.exp 1 * Real.exp ((1 / 4) * τ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rcases abs_cases τ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    have he := Real.exp_pos (τ / 2)
    calc |p τ| * Real.exp (τ / 2) ≤ M * (1 + |τ|) * Real.exp (τ / 2) := by
          gcongr; exact hM τ
      _ ≤ M * (4 * Real.exp (|τ| / 4)) * Real.exp (τ / 2) := by gcongr
      _ = M * 4 * (Real.exp (|τ| / 4) * Real.exp (τ / 2)) := by ring
      _ ≤ M * 4 * (Real.exp 1 * Real.exp ((1 / 4) * τ)) := by gcongr
      _ = M * 4 * Real.exp 1 * Real.exp ((1 / 4) * τ) := by ring
  · intro τ hτ
    by_contra h
    have h' : Real.log 2 < τ := not_le.mp h
    exact hτ (by simp [hsupp τ h'])

theorem integral_mul_Eker_ibp {u u' : ℝ → ℝ} (hu : ∀ τ, HasDerivAt u (u' τ) τ) (t : ℝ)
    (h1 : Integrable (fun τ : ℝ => (u τ : ℂ) * Eker t τ))
    (h2 : Integrable (fun τ : ℝ => (u' τ : ℂ) * Eker t τ)) :
    ∫ τ : ℝ, (u τ : ℂ) * Eker t τ
      = -(((1 / 2 : ℂ) - (t : ℂ) * I)⁻¹ * ∫ τ : ℝ, (u' τ : ℂ) * Eker t τ) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ)
    (u := fun τ : ℝ => (u τ : ℂ)) (v := fun τ : ℝ => Eker t τ / ((1 / 2 : ℂ) - (t : ℂ) * I))
    (u' := fun τ : ℝ => (u' τ : ℂ)) (v' := fun τ : ℝ => Eker t τ)
    (fun τ _ => (hu τ).ofReal_comp) (fun τ _ => hasDerivAt_Eker t τ) h1
    (by
      have := h2.div_const ((1 / 2 : ℂ) - (t : ℂ) * I)
      refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := h1.div_const ((1 / 2 : ℂ) - (t : ℂ) * I)
      refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
      simp only [Pi.mul_apply]; ring)
  rw [h, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only []
  ring

theorem deriv_wcut_eq_zero {τ : ℝ} (h : τ < 0 ∨ Real.log 2 < τ) : deriv wcut τ = 0 := by
  rcases h with h | h
  · have : wcut =ᶠ[nhds τ] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs using wcut_of_nonpos (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have : wcut =ᶠ[nhds τ] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with s hs using wcut_of_log_two_le (le_of_lt hs)
    rw [this.deriv_eq]; simp

theorem contDiff_top_wcut : ContDiff ℝ ∞ wcut := contDiff_infty.mpr contDiff_wcut

theorem contDiff_deriv_wcut : ContDiff ℝ ∞ (deriv wcut) :=
  (contDiff_infty_iff_deriv.mp contDiff_top_wcut).2

theorem hasDerivAt_wcut (τ : ℝ) : HasDerivAt wcut (deriv wcut τ) τ :=
  ((contDiff_wcut 1).differentiable (by norm_num)).differentiableAt.hasDerivAt

theorem paperFT_decay_of_smooth {ψ : ℝ → ℂ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖Zeta23.paperFT ψ (x : ℂ)‖ ≤ C / (1 + |x|) ^ n := by
  refine ⟨2 ^ n * (Finset.Iic ((n, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (TMA.WeightAux.PF (hc.toSchwartzMap hs)),
    by positivity, fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((n, 0) : ℕ × ℕ))
    (k := n) (n := 0) le_rfl le_rfl (TMA.WeightAux.PF (hc.toSchwartzMap hs)) x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, TMA.WeightAux.PF_apply] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem contDiff_psi {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun τ : ℝ => ((q τ * deriv wcut τ : ℝ) : ℂ) * cexp ((τ : ℂ) / 2)) := by
  have h1 : ContDiff ℝ ∞ (fun τ : ℝ => ((q τ * deriv wcut τ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hq.mul contDiff_deriv_wcut)
  have h2 : ContDiff ℝ ∞ (fun τ : ℝ => cexp ((τ : ℂ) / 2)) :=
    (Complex.ofRealCLM.contDiff.div_const 2).cexp
  exact h1.mul h2

theorem deriv_wcut_eq_zero_of_notMem {τ : ℝ} (hτ : τ ∉ Set.Icc 0 (Real.log 2)) :
    deriv wcut τ = 0 := by
  apply deriv_wcut_eq_zero
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  exact hτ ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem hasCompactSupport_psi (q : ℝ → ℝ) :
    HasCompactSupport (fun τ : ℝ => ((q τ * deriv wcut τ : ℝ) : ℂ) * cexp ((τ : ℂ) / 2)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := Real.log 2)) fun τ hτ => ?_
  rw [deriv_wcut_eq_zero_of_notMem hτ]
  simp

theorem integrable_deriv_wcut_mul_Eker {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    Integrable (fun τ : ℝ => ((q τ * deriv wcut τ : ℝ) : ℂ) * Eker t τ) := by
  have hc : Continuous (fun τ : ℝ => ((q τ * deriv wcut τ : ℝ) : ℂ) * Eker t τ) :=
    (Complex.continuous_ofReal.comp (hq.mul contDiff_deriv_wcut.continuous)).mul
      (continuous_Eker t)
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := Real.log 2)) fun τ hτ => ?_
  rw [deriv_wcut_eq_zero_of_notMem hτ]
  simp

theorem norm_integral_deriv_wcut_le {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖∫ τ : ℝ, ((q τ * deriv wcut τ : ℝ) : ℂ) * Eker t τ‖ ≤ C / (1 + |t|) ^ A := by
  obtain ⟨C, hC0, hC⟩ := paperFT_decay_of_smooth (contDiff_psi hq) (hasCompactSupport_psi q) A
  refine ⟨C, hC0, fun t => ?_⟩
  have h := hC (-t)
  rw [abs_neg] at h
  have he : Zeta23.paperFT
      (fun τ : ℝ => ((q τ * deriv wcut τ : ℝ) : ℂ) * cexp ((τ : ℂ) / 2)) ((-t : ℝ) : ℂ)
      = ∫ τ : ℝ, ((q τ * deriv wcut τ : ℝ) : ℂ) * Eker t τ := by
    unfold Zeta23.paperFT
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    show ((q τ * deriv wcut τ : ℝ) : ℂ) * cexp ((τ : ℂ) / 2)
        * cexp (I * ((-t : ℝ) : ℂ) * (τ : ℂ)) = ((q τ * deriv wcut τ : ℝ) : ℂ) * Eker t τ
    unfold Eker
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he] at h
  exact h

end BD

theorem norm_ptr_kernel_le (A : ℕ) : ∃ C : ℝ, ∀ L : ℝ, 0 ≤ L → ∀ t : ℝ,
    ‖∫ τ : ℝ, (((L + τ) * wcut τ * Real.exp (τ / 2) : ℝ) : ℂ) * cexp (-(I * (t : ℂ) * (τ : ℂ)))‖
      ≤ C * (L + 1) / (1 + |t|) ^ A := by
  obtain ⟨C₀, hC₀, h₀⟩ := BD.norm_integral_deriv_wcut_le (q := fun _ => 1) contDiff_const A
  obtain ⟨C₁, hC₁, h₁⟩ := BD.norm_integral_deriv_wcut_le (q := fun τ => τ) contDiff_id A
  refine ⟨4 * C₀ + 2 * C₁, fun L hL t => ?_⟩

  have hi0 : Integrable (fun τ : ℝ => (wcut τ : ℂ) * BD.Eker t τ) :=
    BD.integrable_mul_Eker (contDiff_wcut 0).continuous (fun τ h => wcut_of_log_two_le h.le) (M := 1)
      (fun τ => by
        rw [abs_of_nonneg (wcut_nonneg τ)]
        have := wcut_le_one τ
        have := abs_nonneg τ
        linarith) t
  have hi1 : Integrable (fun τ : ℝ => ((τ * wcut τ : ℝ) : ℂ) * BD.Eker t τ) :=
    BD.integrable_mul_Eker (p := fun τ => τ * wcut τ)
      (continuous_id.mul (contDiff_wcut 0).continuous)
      (fun τ h => by rw [wcut_of_log_two_le h.le, mul_zero]) (M := 1)
      (fun τ => by
        rw [abs_mul, abs_of_nonneg (wcut_nonneg τ)]
        nlinarith [wcut_le_one τ, abs_nonneg τ, wcut_nonneg τ]) t
  have hj0 : Integrable (fun τ : ℝ => ((1 * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ) :=
    BD.integrable_deriv_wcut_mul_Eker continuous_const t
  have hj1 : Integrable (fun τ : ℝ => ((τ * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ) :=
    BD.integrable_deriv_wcut_mul_Eker continuous_id t

  have e0 : ∫ τ : ℝ, (wcut τ : ℂ) * BD.Eker t τ
      = -(((1 / 2 : ℂ) - (t : ℂ) * I)⁻¹ * ∫ τ : ℝ, ((1 * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ) :=
    BD.integral_mul_Eker_ibp (u := wcut) (u' := fun τ => 1 * deriv wcut τ)
      (fun τ => by simpa using BD.hasDerivAt_wcut τ) t hi0 hj0
  have e1 : ∫ τ : ℝ, ((τ * wcut τ : ℝ) : ℂ) * BD.Eker t τ
      = -(((1 / 2 : ℂ) - (t : ℂ) * I)⁻¹ * ((∫ τ : ℝ, (wcut τ : ℂ) * BD.Eker t τ)
          + ∫ τ : ℝ, ((τ * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ)) := by
    have hsum : Integrable
        (fun τ : ℝ => ((1 * wcut τ + τ * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ) := by
      refine (hi0.add hj1).congr (Filter.Eventually.of_forall fun τ => ?_)
      simp only [Pi.add_apply]
      push_cast
      ring
    have h := BD.integral_mul_Eker_ibp (u := fun τ => τ * wcut τ)
      (u' := fun τ => 1 * wcut τ + τ * deriv wcut τ)
      (fun τ => (hasDerivAt_id τ).mul (BD.hasDerivAt_wcut τ)) t hi1 hsum
    rw [h, ← integral_add hi0 hj1]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only []
    push_cast
    ring
  have hmain : ∫ τ : ℝ, (((L + τ) * wcut τ * Real.exp (τ / 2) : ℝ) : ℂ)
        * cexp (-(I * (t : ℂ) * (τ : ℂ)))
      = (L : ℂ) * (∫ τ : ℝ, (wcut τ : ℂ) * BD.Eker t τ)
        + ∫ τ : ℝ, ((τ * wcut τ : ℝ) : ℂ) * BD.Eker t τ := by
    rw [← integral_const_mul, ← integral_add (hi0.const_mul _) hi1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only []
    have : cexp ((τ : ℂ) / 2) * cexp (-(I * (t : ℂ) * (τ : ℂ))) = BD.Eker t τ := by
      unfold BD.Eker
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [← this]
    push_cast
    ring
  rw [hmain, e1, e0]
  set c' : ℂ := ((1 / 2 : ℂ) - (t : ℂ) * I)⁻¹ with hc'
  set J0 := ∫ τ : ℝ, ((1 * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ with hJ0
  set J1 := ∫ τ : ℝ, ((τ * deriv wcut τ : ℝ) : ℂ) * BD.Eker t τ with hJ1
  have hc2 : ‖c'‖ ≤ 2 := BD.norm_inv_cker_le t
  have hD : 0 < (1 + |t|) ^ A := by positivity
  have b0 : ‖J0‖ ≤ C₀ / (1 + |t|) ^ A := h₀ t
  have b1 : ‖J1‖ ≤ C₁ / (1 + |t|) ^ A := h₁ t
  have k0 : 0 ≤ C₀ / (1 + |t|) ^ A := div_nonneg hC₀ hD.le
  have k1 : 0 ≤ C₁ / (1 + |t|) ^ A := div_nonneg hC₁ hD.le
  have n1 : ‖(L : ℂ) * c' * J0‖ ≤ L * 2 * (C₀ / (1 + |t|) ^ A) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
    gcongr
  have n2 : ‖c' * c' * J0‖ ≤ 2 * 2 * (C₀ / (1 + |t|) ^ A) := by
    rw [norm_mul, norm_mul]
    gcongr
  have n3 : ‖c' * J1‖ ≤ 2 * (C₁ / (1 + |t|) ^ A) := by
    rw [norm_mul]
    gcongr
  calc ‖(L : ℂ) * -(c' * J0) + -(c' * (-(c' * J0) + J1))‖
      = ‖c' * c' * J0 - (L : ℂ) * c' * J0 - c' * J1‖ := by congr 1; ring
    _ ≤ ‖c' * c' * J0‖ + ‖(L : ℂ) * c' * J0‖ + ‖c' * J1‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 2 * 2 * (C₀ / (1 + |t|) ^ A) + L * 2 * (C₀ / (1 + |t|) ^ A)
          + 2 * (C₁ / (1 + |t|) ^ A) := add_le_add (add_le_add n2 n1) n3
    _ ≤ (4 * (C₀ / (1 + |t|) ^ A) + 2 * (C₁ / (1 + |t|) ^ A)) * (L + 1) := by nlinarith
    _ = (4 * C₀ + 2 * C₁) * (L + 1) / (1 + |t|) ^ A := by ring

theorem norm_ptr_le (A : ℕ) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
    ‖ptr X (1 / 2 + (t : ℂ) * I)‖ ≤ C * Real.sqrt X * Real.log X / (1 + |t|) ^ A := by
  obtain ⟨C, hC⟩ := norm_ptr_kernel_le A
  refine ⟨3 * |C|, fun X hX t => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hD : 0 < (1 + |t|) ^ A := by positivity
  have hre : ((1 / 2 : ℂ) - (t : ℂ) * I).re = 1 / 2 := by simp
  rw [ptr_eq_log_scale hX0 t, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0, hre,
    ← Real.sqrt_eq_rpow]
  have h := hC (Real.log X) (by linarith) t
  have h1 : C * (Real.log X + 1) ≤ |C| * (3 * Real.log X) := by
    calc C * (Real.log X + 1) ≤ |C| * (Real.log X + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (3 * Real.log X) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  calc Real.sqrt X * ‖∫ τ : ℝ, (((Real.log X + τ) * wcut τ * Real.exp (τ / 2) : ℝ) : ℂ)
          * cexp (-(I * (t : ℂ) * (τ : ℂ)))‖
      ≤ Real.sqrt X * (C * (Real.log X + 1) / (1 + |t|) ^ A) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg X)
    _ ≤ Real.sqrt X * (|C| * (3 * Real.log X) / (1 + |t|) ^ A) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hD.le) (Real.sqrt_nonneg X)
    _ = 3 * |C| * Real.sqrt X * Real.log X / (1 + |t|) ^ A := by ring

theorem norm_deriv_zeta_le : ∃ C : ℝ, ∀ t : ℝ,
    ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖ ≤ C * (1 + |t|) := by
  refine ⟨32, fun t => ?_⟩
  set c : ℂ := 1 / 2 + (t : ℂ) * I with hc
  have hcre : c.re = 1 / 2 := by simp [hc]
  have hcn : ‖c‖ ≤ 1 / 2 + |t| := by
    calc ‖c‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = 1 / 2 + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        norm_num

  have hre : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 4 → 1 / 4 ≤ z.re := by
    intro z hz
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, hcre] at h1
    have := (abs_le.mp (h1.trans hz)).1
    linarith
  have hne : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 4 → 1 / 4 ≤ ‖1 - z‖ := by
    intro z hz
    have h1 : |(1 - z).re| ≤ ‖1 - z‖ := Complex.abs_re_le_norm _
    have h2 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, hcre] at h2
    have h3 := (abs_le.mp (h2.trans hz)).2
    rw [Complex.sub_re, Complex.one_re] at h1
    have h4 : 1 - z.re ≤ |1 - z.re| := le_abs_self _
    linarith
  have hne1 : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 4 → z ≠ 1 := by
    intro z hz h
    have := hne z hz
    rw [h, sub_self, norm_zero] at this
    linarith
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball c (1 / 4)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hz' : z ∈ Metric.closedBall c (1 / 4) :=
      Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    exact (differentiableAt_riemannZeta (hne1 z hz')).differentiableWithinAt
  have hb : ∀ z ∈ Metric.sphere c (1 / 4), ‖riemannZeta z‖ ≤ 8 * (1 + |t|) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hz' : ‖z - c‖ ≤ 1 / 4 := hz.le
    have h1 := hre z hz'
    have h2 := hne z hz'
    have h3 : ‖z‖ ≤ 3 / 4 + |t| := by
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 1 / 4 + (1 / 2 + |t|) := add_le_add hz' hcn
        _ = 3 / 4 + |t| := by ring
    have hz0 : 0 < z.re := by linarith
    have h4 := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hz0 (hne1 z hz')
    have h5 : 1 / ‖1 - z‖ ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h6 : ‖z‖ / z.re ≤ 4 * (3 / 4 + |t|) := by
      rw [div_le_iff₀ hz0]
      have : 0 ≤ 3 / 4 + |t| := by positivity
      nlinarith
    have := abs_nonneg t
    linarith
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) hd hb
  calc ‖deriv riemannZeta c‖ ≤ 8 * (1 + |t|) / (1 / 4) := h
    _ = 32 * (1 + |t|) := by ring

theorem continuous_deriv_zeta_line :
    Continuous (fun t : ℝ => deriv riemannZeta (1 / 2 + (t : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : ContinuousAt (deriv riemannZeta) (1 / 2 + (t : ℂ) * I) :=
    (differentiableAt_deriv_riemannZeta hne).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (1 / 2 + (t : ℂ) * I)) t := by fun_prop
  exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + (t : ℂ) * I)) h1 h2

namespace BD

theorem Ppoly_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ppoly x ∧ Ppoly x ≤ 1 := by
  unfold Ppoly
  constructor
  · nlinarith
  · nlinarith

end BD

theorem abs_bcoef_le_one {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |bcoef θ T k| ≤ 1 := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hky : (k : ℝ) ≤ T ^ θ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) θ)).mp (Finset.mem_Icc.mp hk).2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy1 : 1 < T ^ θ := Real.one_lt_rpow hT hθ
  have hly : 0 < Real.log (T ^ θ) := Real.log_pos hy1
  unfold bcoef ymol
  rw [abs_mul]
  have h1 : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hx0 : 0 ≤ Real.log (T ^ θ / k) / Real.log (T ^ θ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hk0).mpr hky)) hly.le
  have hx1 : Real.log (T ^ θ / k) / Real.log (T ^ θ) ≤ 1 := by
    rw [div_le_one hly]
    exact Real.log_le_log (by positivity) (div_le_self (by positivity) hk1')
  obtain ⟨hp0, hp1⟩ := BD.Ppoly_mem_Icc hx0 hx1
  rw [abs_of_nonneg hp0]
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 hp1 hp0 zero_le_one
    _ = 1 := one_mul 1

theorem one_le_of_mem_Krange {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) : 1 ≤ k :=
  (Finset.mem_Icc.mp hk).1

theorem le_of_mem_Krange {θ T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : k ∈ Krange θ T) : (k : ℝ) ≤ T ^ θ := by
  have h1 := (Finset.mem_Icc.mp hk).2
  have h2 : (0 : ℝ) ≤ T ^ θ := Real.rpow_nonneg hT θ
  exact (Nat.le_floor_iff h2).mp h1

namespace BD

theorem card_Krange_le {θ T : ℝ} (hT : 0 ≤ T) : ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  unfold Krange ymol
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_nonneg hT θ)

theorem sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, 1 / Real.sqrt k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt n := by
      have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      rw [div_le_iff₀ hs]
      have ha : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hb : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))]
    linarith

end BD

theorem sum_abs_bcoef_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) :
    ∑ k ∈ Krange θ T, |bcoef θ T k| ≤ T ^ θ := by
  calc ∑ k ∈ Krange θ T, |bcoef θ T k| ≤ ∑ k ∈ Krange θ T, (1 : ℝ) :=
        Finset.sum_le_sum fun k hk => abs_bcoef_le_one hθ hT hk
    _ = (Krange θ T).card := by simp
    _ ≤ T ^ θ := BD.card_Krange_le (by linarith)

theorem sum_abs_bcoef_div_sqrt_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) :
    ∑ k ∈ Krange θ T, |bcoef θ T k| / Real.sqrt k ≤ 2 * T ^ (θ / 2) := by
  have hT0 : 0 ≤ T := by linarith
  have hy0 : 0 ≤ T ^ θ := Real.rpow_nonneg hT0 θ
  calc ∑ k ∈ Krange θ T, |bcoef θ T k| / Real.sqrt k
      ≤ ∑ k ∈ Krange θ T, 1 / Real.sqrt k := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact div_le_div_of_nonneg_right (abs_bcoef_le_one hθ hT hk) (Real.sqrt_nonneg _)
    _ ≤ 2 * Real.sqrt (⌊ymol θ T⌋₊ : ℝ) := BD.sum_Icc_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt (T ^ θ) := by
        have : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T ^ θ := Nat.floor_le hy0
        have := Real.sqrt_le_sqrt this
        linarith
    _ = 2 * T ^ (θ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
        congr 2
        ring

theorem sum_abs_bcoef_div_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) :
    ∑ k ∈ Krange θ T, |bcoef θ T k| / k ≤ 1 + θ * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hy1 : 1 < T ^ θ := Real.one_lt_rpow hT hθ
  have hN : 0 < ⌊ymol θ T⌋₊ := Nat.floor_pos.mpr hy1.le
  calc ∑ k ∈ Krange θ T, |bcoef θ T k| / k
      ≤ ∑ k ∈ Krange θ T, ((k : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← one_div]
        exact div_le_div_of_nonneg_right (abs_bcoef_le_one hθ hT hk) (Nat.cast_nonneg k)
    _ = ((harmonic ⌊ymol θ T⌋₊ : ℚ) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ 1 + Real.log (⌊ymol θ T⌋₊ : ℝ) := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log (T ^ θ) := by
        have : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T ^ θ := Nat.floor_le (by unfold ymol; linarith)
        have := Real.log_le_log (by exact_mod_cast hN) this
        linarith
    _ = 1 + θ * Real.log T := by rw [Real.log_rpow hT0]

theorem norm_Bmol_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Bmol θ T s‖ ≤ 2 * T ^ (θ / 2) := by
  unfold Bmol
  calc ‖∑ k ∈ Krange θ T, (bcoef θ T k : ℂ) * (k : ℂ) ^ (-s)‖
      ≤ ∑ k ∈ Krange θ T, ‖(bcoef θ T k : ℂ) * (k : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Krange θ T, |bcoef θ T k| / Real.sqrt k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : 0 < k := one_le_of_mem_Krange hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hk0,
          Complex.neg_re, hs, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg k)]
        exact (div_eq_mul_inv _ _).symm
    _ ≤ 2 * T ^ (θ / 2) := sum_abs_bcoef_div_sqrt_le hθ hT

theorem abs_gammaBracket_le : ∃ C : ℝ, ∀ r : ℝ,
    |Zeta23.EF.gammaBracket r| ≤ C * Real.log (2 + |r|) := by
  obtain ⟨C, hC0, hC⟩ := TMA.Kernel.rho_bound
  refine ⟨2 * C + 4, fun r => ?_⟩
  have hr := abs_nonneg r
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog : Real.log 2 ≤ Real.log (2 + |r|) := Real.log_le_log (by norm_num) (by linarith)
  have h1 : |TMA.Kernel.rho r| ≤ C := by
    refine (hC r).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg r]
  have h2 : Real.log (r ^ 2 + 1) ≤ 2 * Real.log (2 + |r|) := by
    have : Real.log ((2 + |r|) ^ 2) = 2 * Real.log (2 + |r|) := by
      rw [Real.log_pow]; norm_num
    rw [← this]
    apply Real.log_le_log (by positivity)
    rw [← sq_abs r]
    nlinarith
  have h20 : 0 ≤ Real.log (r ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg r])
  have h3 : Real.log (2 * π) ≤ 3 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    rw [← this]
    apply Real.log_le_log (by positivity)
    have := Real.pi_lt_four
    linarith
  have h30 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by have := Real.pi_gt_three; linarith)
  have key : Zeta23.EF.gammaBracket r
      = TMA.Kernel.rho r + (1 / 2) * Real.log (r ^ 2 + 1) - Real.log (2 * π) := by
    unfold TMA.Kernel.rho; ring
  rw [key]
  have h4 := abs_le.mp h1
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_Hc_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖Hc w (I / (2 * T))‖ ≤ C / T ∧ ‖Hc w (-I / (2 * T))‖ ≤ C / T := by
  refine ⟨w.kappa * ∫ u, ‖w.k u‖, w.kappa, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le w.kappa_pos hT
  have hn1 : ‖I / (2 * (T : ℂ))‖ = 1 / (2 * T) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    norm_num
  have hn2 : ‖-I / (2 * (T : ℂ))‖ = 1 / (2 * T) := by
    rw [neg_div, norm_neg, hn1]
  have hle : 1 / (2 * T) * w.kappa ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have h1 := TMA.Kernel.norm_paperFT_k_le w.toHeightWeight (z := I / (2 * (T : ℂ)))
    (by rw [hn1]; exact hle)
  have h2 := TMA.Kernel.norm_paperFT_k_le w.toHeightWeight (z := -I / (2 * (T : ℂ)))
    (by rw [hn2]; exact hle)
  rw [hn1] at h1
  rw [hn2] at h2
  have he : 2 * (1 / (2 * T)) * w.kappa * ∫ u, ‖w.k u‖ = (w.kappa * ∫ u, ‖w.k u‖) / T := by
    field_simp
  rw [he] at h1 h2
  exact ⟨h1, h2⟩

theorem h_le (w : Weight) : ∃ C : ℝ, ∀ x : ℝ, w.h x ≤ C := by
  obtain ⟨C, _, hC⟩ := w.h_decay' 0
  refine ⟨C, fun x => ?_⟩
  have := hC x
  rw [pow_zero, div_one] at this
  exact (le_abs_self _).trans this

theorem k_neg (w : Weight) (u : ℝ) : w.k (-u) = (starRingEnd ℂ) (w.k u) := by
  have h1 := w.inv u
  have h2 := w.inv (-u)
  rw [neg_neg] at h2
  have hc : (starRingEnd ℂ) (1 / (2 * (π : ℂ))) = 1 / (2 * (π : ℂ)) := by
    have : (1 / (2 * (π : ℂ))) = ((1 / (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.conj_ofReal]
  rw [← h1, ← h2, map_mul, ← integral_conj, hc]
  congr 1
  · congr 1
    ext s
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    simp

theorem paperFT_ofWeightNeg (w : Weight) (ξ : ℝ) :
    Zeta23.paperFT (Bump.ofWeightNeg w).k (ξ : ℂ) = (w.h (-ξ) : ℂ) := by
  rw [← w.h_eq (-ξ)]
  unfold Zeta23.paperFT
  have h := integral_neg_eq_self
    (fun u : ℝ => w.k u * cexp (I * ((-ξ : ℝ) : ℂ) * (u : ℂ))) volume
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show w.k (-u) * cexp (I * (ξ : ℂ) * (u : ℂ)) = w.k (-u) * cexp (I * ((-ξ : ℝ) : ℂ) * ((-u : ℝ) : ℂ))
  congr 2
  push_cast
  ring

theorem integral_ofWeight (w : Weight) : ∫ u, (Bump.ofWeight w).k u = 0 := w.k_integral_zero

theorem integral_ofWeightNeg (w : Weight) : ∫ u, (Bump.ofWeightNeg w).k u = 0 := by
  have h := integral_neg_eq_self (fun u : ℝ => w.k u) volume
  have h2 : ∫ u, (Bump.ofWeightNeg w).k u = ∫ u : ℝ, w.k (-u) := rfl
  rw [h2, h]
  exact w.k_integral_zero

end BHB.Red
end
end Src_BHB_Red_Bounds
