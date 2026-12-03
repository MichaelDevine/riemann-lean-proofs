/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer001
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_Red_CS

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

theorem deriv_zeta_eq_zero_of_mult_ne_one (ρ : Zeta23.zetaZeroConfig.carrier)
    (h : Zeta23.zeroMult ρ ≠ 1) : deriv riemannZeta (ρ : ℂ) = 0 := by
  have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  by_contra hd
  have hne : (ρ : ℂ) ≠ 1 := by
    intro h1
    have h2 := hρ.2.2
    rw [h1, Complex.one_re] at h2
    exact lt_irrefl _ h2
  have han : AnalyticAt ℂ riemannZeta (ρ : ℂ) := by
    have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    exact hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hne)
  have h1 := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hρ.1 hd
  apply h
  unfold Zeta23.zeroMult
  rw [h1]
  rfl

theorem norm_deriv_mul_Bmol_le (hRH : RiemannHypothesis) {θ T : ℝ} (hθ : 0 < θ) (hT : 2 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ≤ M * (1 + |(ρ : ℂ).im|) := by
  obtain ⟨C, hC⟩ := norm_deriv_zeta_le
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hy : 0 ≤ T ^ (θ / 2) := Real.rpow_nonneg hT0.le _
  refine ⟨|C| * (2 * T ^ (θ / 2)), by positivity, fun ρ => ?_⟩
  have hz := zero_eq hRH ρ
  have hre : (ρ : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH ρ.2
  have hg : 0 ≤ 1 + |(ρ : ℂ).im| := by positivity
  have h1 : ‖deriv riemannZeta (ρ : ℂ)‖ ≤ |C| * (1 + |(ρ : ℂ).im|) := by
    have h0 := hC (ρ : ℂ).im
    rw [← hz] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hg)
  have h2 : ‖Bmol θ T (ρ : ℂ)‖ ≤ 2 * T ^ (θ / 2) := norm_Bmol_le hθ hT1 hre
  rw [norm_mul]
  calc ‖deriv riemannZeta (ρ : ℂ)‖ * ‖Bmol θ T (ρ : ℂ)‖
      ≤ (|C| * (1 + |(ρ : ℂ).im|)) * (2 * T ^ (θ / 2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (abs_nonneg C) hg)
    _ = |C| * (2 * T ^ (θ / 2)) * (1 + |(ρ : ℂ).im|) := by ring

theorem summable_S2 (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ) (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T)) := by
  obtain ⟨M, _, hM⟩ := norm_deriv_mul_Bmol_le hRH hθ hT
  obtain ⟨C, hC⟩ := zero_sum_poly w 2
  have h1 := (hC T hT).1
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (h1.mul_left (M ^ 2))
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (w.h_nonneg _)
  · have h2 : ‖deriv riemannZeta (ρ : ℂ) * Bmol θ T (ρ : ℂ)‖ ^ 2 ≤ (M * (1 + |(ρ : ℂ).im|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM ρ) 2
    have hm : (0 : ℝ) ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    have hh := w.h_nonneg ((ρ : ℂ).im / T)
    calc (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ‖deriv riemannZeta (ρ : ℂ) * Bmol θ T (ρ : ℂ)‖ ^ 2
            * w.h ((ρ : ℂ).im / T)
        ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (M * (1 + |(ρ : ℂ).im|)) ^ 2 * w.h ((ρ : ℂ).im / T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm) hh
      _ = M ^ 2 * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2
            * w.h ((ρ : ℂ).im / T)) := by ring

theorem summable_S1 (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ) (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (deriv riemannZeta ρ * Bmol θ T ρ)
        * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  obtain ⟨M, _, hM⟩ := norm_deriv_mul_Bmol_le hRH hθ hT
  exact summable_zsum_of_poly w hT (F := fun s => deriv riemannZeta s * Bmol θ T s) (M := M) 1
    (fun ρ => by rw [pow_one]; exact hM ρ)

theorem summable_Ssimple (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if Zeta23.zeroMult ρ = 1 then w.h ((ρ : ℂ).im / T) else 0) := by
  have hg := TMA.summable_cw hRH w.toHeightWeight hT
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hg
  · split_ifs
    · exact w.h_nonneg _
    · exact le_rfl
  · unfold TMA.cw
    split_ifs with hm
    · rw [hm, Nat.cast_one, one_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)

theorem norm_S1_term (w : Weight) (θ T : ℝ) (ρ : Zeta23.zetaZeroConfig.carrier) :
    ‖(Zeta23.zeroMult ρ : ℂ) * (deriv riemannZeta ρ * Bmol θ T ρ) * (w.h ((ρ : ℂ).im / T) : ℂ)‖
      = if Zeta23.zeroMult ρ = 1
          then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ * w.h ((ρ : ℂ).im / T) else 0 := by
  by_cases hm : Zeta23.zeroMult (ρ : ℂ) = 1
  · rw [if_pos hm, hm, Nat.cast_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (w.h_nonneg _)]
  · rw [if_neg hm, deriv_zeta_eq_zero_of_mult_ne_one ρ hm, zero_mul, mul_zero, zero_mul, norm_zero]

theorem summable_simple_sq (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if Zeta23.zeroMult ρ = 1
        then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T) else 0) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_S2 hRH w hθ hT)
  · split_ifs
    · exact mul_nonneg (sq_nonneg _) (w.h_nonneg _)
    · exact le_rfl
  · split_ifs with hm
    · rw [hm, Nat.cast_one, one_mul]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (w.h_nonneg _)

theorem norm_S1_le_simple (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) :
    ‖S1 w.h θ T‖ ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (if Zeta23.zeroMult ρ = 1
        then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ * w.h ((ρ : ℂ).im / T) else 0) := by
  have hs := (summable_S1 hRH w hθ hT).norm
  unfold S1
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  exact tsum_congr (norm_S1_term w θ T)

theorem cauchy_schwarz_simple (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) :
    (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (if Zeta23.zeroMult ρ = 1
        then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ * w.h ((ρ : ℂ).im / T) else 0)) ^ 2
      ≤ Ssimple w.h T * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (if Zeta23.zeroMult ρ = 1
            then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T) else 0) := by
  have hT0 : 0 < T := by linarith
  set u : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if Zeta23.zeroMult ρ = 1 then w.h ((ρ : ℂ).im / T) else 0 with hu
  set v : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if Zeta23.zeroMult ρ = 1
      then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T) else 0 with hv
  have hu0 : ∀ ρ, 0 ≤ u ρ := by
    intro ρ
    simp only [hu]
    split_ifs
    · exact w.h_nonneg _
    · exact le_rfl
  have hv0 : ∀ ρ, 0 ≤ v ρ := by
    intro ρ
    simp only [hv]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (w.h_nonneg _)
    · exact le_rfl
  have hus : Summable u := summable_Ssimple hRH w hT0
  have hvs : Summable v := summable_simple_sq hRH w hθ hT

  have hprod : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (if Zeta23.zeroMult ρ = 1
        then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ * w.h ((ρ : ℂ).im / T) else 0)
        = Real.sqrt (u ρ) * Real.sqrt (v ρ) := by
    intro ρ
    simp only [hu, hv]
    split_ifs with hm
    · have hh := w.h_nonneg ((ρ : ℂ).im / T)
      rw [← Real.sqrt_mul hh]
      have he : w.h ((ρ : ℂ).im / T)
            * (‖deriv riemannZeta (ρ : ℂ) * Bmol θ T (ρ : ℂ)‖ ^ 2 * w.h ((ρ : ℂ).im / T))
          = (‖deriv riemannZeta (ρ : ℂ) * Bmol θ T (ρ : ℂ)‖ * w.h ((ρ : ℂ).im / T)) ^ 2 := by ring
      rw [he, Real.sqrt_sq (mul_nonneg (norm_nonneg _) hh)]
    · rw [Real.sqrt_zero, mul_zero]
  have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ^ (2 : ℝ) = x := by
    intro x hx
    rw [Real.rpow_two, Real.sq_sqrt hx]
  have hfs : Summable (fun ρ => Real.sqrt (u ρ) ^ (2 : ℝ)) :=
    hus.congr fun ρ => (hsq _ (hu0 ρ)).symm
  have hgs : Summable (fun ρ => Real.sqrt (v ρ) ^ (2 : ℝ)) :=
    hvs.congr fun ρ => (hsq _ (hv0 ρ)).symm
  have hH := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun ρ => Real.sqrt_nonneg (u ρ)) (fun ρ => Real.sqrt_nonneg (v ρ)) hfs hgs
  have e1 : (∑' ρ, Real.sqrt (u ρ) ^ (2 : ℝ)) = ∑' ρ, u ρ :=
    tsum_congr fun ρ => hsq _ (hu0 ρ)
  have e2 : (∑' ρ, Real.sqrt (v ρ) ^ (2 : ℝ)) = ∑' ρ, v ρ :=
    tsum_congr fun ρ => hsq _ (hv0 ρ)
  rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hA : 0 ≤ ∑' ρ, u ρ := tsum_nonneg hu0
  have hB : 0 ≤ ∑' ρ, v ρ := tsum_nonneg hv0
  have hS0 : 0 ≤ ∑' ρ, Real.sqrt (u ρ) * Real.sqrt (v ρ) :=
    tsum_nonneg fun ρ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfin : (∑' ρ, Real.sqrt (u ρ) * Real.sqrt (v ρ)) ^ 2 ≤ (∑' ρ, u ρ) * ∑' ρ, v ρ := by
    calc (∑' ρ, Real.sqrt (u ρ) * Real.sqrt (v ρ)) ^ 2
        ≤ (Real.sqrt (∑' ρ, u ρ) * Real.sqrt (∑' ρ, v ρ)) ^ 2 := pow_le_pow_left₀ hS0 hH 2
      _ = (∑' ρ, u ρ) * ∑' ρ, v ρ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  rw [tsum_congr hprod]
  exact hfin

theorem tsum_simple_le_S2 (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) :
    ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (if Zeta23.zeroMult ρ = 1
          then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T) else 0)
      ≤ S2 w.h θ T := by
  unfold S2
  refine Summable.tsum_le_tsum (fun ρ => ?_) (summable_simple_sq hRH w hθ hT)
    (summable_S2 hRH w hθ hT)
  split_ifs with hm
  · rw [hm, Nat.cast_one, one_mul]
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (w.h_nonneg _)

theorem Ssimple_nonneg (w : Weight) (T : ℝ) : 0 ≤ Ssimple w.h T := by
  unfold Ssimple
  refine tsum_nonneg fun ρ => ?_
  split_ifs
  · exact w.h_nonneg _
  · exact le_rfl

theorem cauchy_schwarz_zeros' (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) : ‖S1 w.h θ T‖ ^ 2 ≤ Ssimple w.h T * S2 w.h θ T := by
  have h1 := norm_S1_le_simple hRH w hθ hT
  have h2 := cauchy_schwarz_simple hRH w hθ hT
  have h3 := tsum_simple_le_S2 hRH w hθ hT
  calc ‖S1 w.h θ T‖ ^ 2
      ≤ (∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (if Zeta23.zeroMult ρ = 1
            then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ * w.h ((ρ : ℂ).im / T) else 0)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ Ssimple w.h T * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (if Zeta23.zeroMult ρ = 1
            then ‖deriv riemannZeta ρ * Bmol θ T ρ‖ ^ 2 * w.h ((ρ : ℂ).im / T) else 0) := h2
    _ ≤ Ssimple w.h T * S2 w.h θ T := mul_le_mul_of_nonneg_left h3 (Ssimple_nonneg w T)

end BHB.Red
end
end Src_BHB_Red_CS

section Src_BHB_Red_Osc

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB.Red

def opD (T : ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, a => a
  | n + 1, a => fun u => deriv (opD T n a) u - ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ) * opD T n a u

def ephase (T ξ u : ℝ) : ℂ := cexp (-(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ)))

theorem norm_ephase (T ξ u : ℝ) : ‖ephase T ξ u‖ = 1 := by
  unfold ephase
  have h : -(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ))
      = ((-(ξ * (T * (Real.exp (u / T) - 1))) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem opD_succ (T : ℝ) (n : ℕ) (a : ℝ → ℂ) (u : ℝ) :
    opD T (n + 1) a u
      = deriv (opD T n a) u - ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ) * opD T n a u := rfl

theorem hasDerivAt_ephase {T : ℝ} (hT : T ≠ 0) (ξ u : ℝ) :
    HasDerivAt (ephase T ξ) (-(I * (ξ : ℂ)) * (Real.exp (u / T) : ℂ) * ephase T ξ u) u := by
  have h1 : HasDerivAt (fun u : ℝ => T * (Real.exp (u / T) - 1)) (Real.exp (u / T)) u := by
    have h0 : HasDerivAt (fun u : ℝ => u / T) (1 / T) u := (hasDerivAt_id' u).div_const T
    have h := (h0.exp.sub_const 1).const_mul T
    refine h.congr_deriv ?_
    field_simp
  have h2 : HasDerivAt (fun u : ℝ => ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ))
      ((Real.exp (u / T) : ℝ) : ℂ) u := h1.ofReal_comp
  have h3 := ((h2.const_mul (I * (ξ : ℂ))).neg).cexp
  have h4 : HasDerivAt (ephase T ξ)
      (cexp (-(I * (ξ : ℂ) * ((T * (Real.exp (u / T) - 1) : ℝ) : ℂ)))
        * -(I * (ξ : ℂ) * ((Real.exp (u / T) : ℝ) : ℂ))) u := h3
  refine h4.congr_deriv ?_
  unfold ephase
  ring

theorem continuous_ephase {T : ℝ} (hT : T ≠ 0) (ξ : ℝ) : Continuous (ephase T ξ) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_ephase hT ξ u).continuousAt

theorem opD_contDiff (T : ℝ) (n m : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ (n + m : ℕ) a) :
    ContDiff ℝ m (opD T n a) := by
  induction n generalizing m with
  | zero => simpa [opD] using ha
  | succ n ih =>
    have h1 : ContDiff ℝ ((m + 1 : ℕ)) (opD T n a) := by
      apply ih (m + 1)
      have e : n + 1 + m = n + (m + 1) := by ring
      rw [← e]; exact ha
    have h2 : ContDiff ℝ m (deriv (opD T n a)) := by
      apply ContDiff.deriv'
      exact_mod_cast h1
    have h3 : ContDiff ℝ m (opD T n a) := h1.of_le (by exact_mod_cast Nat.le_succ m)
    show ContDiff ℝ m (fun u => deriv (opD T n a) u - _ * opD T n a u)
    exact h2.sub (contDiff_const.mul h3)

theorem opD_eq_zero (T : ℝ) (n : ℕ) {a : ℝ → ℂ} {κ : ℝ} (hs : ∀ u, a u ≠ 0 → |u| ≤ κ) {u : ℝ}
    (hu : κ < |u|) : opD T n a u = 0 := by
  induction n generalizing u with
  | zero =>
    by_contra h
    exact absurd (hs u h) (not_le.mpr hu)
  | succ n ih =>
    have hev : opD T n a =ᶠ[nhds u] fun _ => 0 := by
      have hopen : IsOpen {v : ℝ | κ < |v|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact ih hv
    rw [opD_succ, hev.deriv_eq, ih hu]
    simp

theorem opD_hasCompactSupport (T : ℝ) (n : ℕ) {a : ℝ → ℂ} (hc : HasCompactSupport a) :
    HasCompactSupport (opD T n a) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have h : HasCompactSupport
        (deriv (opD T n a) - (fun _ => ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)) * opD T n a) :=
      ih.deriv.sub ih.mul_left
    exact h

theorem integral_ephase_step {a : ℝ → ℂ} (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) {T ξ : ℝ}
    (hT : 0 < T) (hξ : ξ ≠ 0) (c : ℝ) :
    ∫ u : ℝ, a u * (Real.exp (-(c * u / T)) : ℂ) * ephase T ξ u
      = (1 / (I * (ξ : ℂ))) * ∫ u : ℝ, (deriv a u - (((c + 1) / T : ℝ) : ℂ) * a u)
          * (Real.exp (-((c + 1) * u / T)) : ℂ) * ephase T ξ u := by

  have hEd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (Real.exp (-((c + 1) * u / T)) : ℂ))
      (((-((c + 1) / T) * Real.exp (-((c + 1) * u / T)) : ℝ)) : ℂ) u := by
    intro u
    have h0 : HasDerivAt (fun u : ℝ => -((c + 1) * u / T)) (-((c + 1) / T)) u := by
      have h : HasDerivAt (fun u : ℝ => -((c + 1) * u / T)) (-((c + 1) * 1 / T)) u :=
        (((hasDerivAt_id' u).const_mul (c + 1)).div_const T).neg
      refine h.congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-((c + 1) * u / T)))
        (-((c + 1) / T) * Real.exp (-((c + 1) * u / T))) u := by
      refine h0.exp.congr_deriv ?_
      ring
    exact h1.ofReal_comp
  have had : ∀ u, HasDerivAt a (deriv a u) u := fun u =>
    ((ha.differentiable (by norm_num)) u).hasDerivAt
  have hgd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => a u * (Real.exp (-((c + 1) * u / T)) : ℂ))
      ((deriv a u - (((c + 1) / T : ℝ) : ℂ) * a u) * (Real.exp (-((c + 1) * u / T)) : ℂ)) u := by
    intro u
    have h : HasDerivAt (fun u : ℝ => a u * (Real.exp (-((c + 1) * u / T)) : ℂ)) _ u :=
      (had u).mul (hEd u)
    refine h.congr_deriv ?_
    push_cast
    ring
  have hvd : ∀ u : ℝ, HasDerivAt (ephase T ξ)
      (-(I * (ξ : ℂ)) * (Real.exp (u / T) : ℂ) * ephase T ξ u) u :=
    fun u => hasDerivAt_ephase hT.ne' ξ u
  have hEc : Continuous (fun u : ℝ => (Real.exp (-((c + 1) * u / T)) : ℂ)) :=
    continuous_iff_continuousAt.mpr fun u => (hEd u).continuousAt
  have hvc : Continuous (ephase T ξ) := continuous_ephase hT.ne' ξ
  have hv'c : Continuous (fun u : ℝ => -(I * (ξ : ℂ)) * (Real.exp (u / T) : ℂ) * ephase T ξ u) := by
    have h : Continuous fun u : ℝ => (Real.exp (u / T) : ℂ) := by fun_prop
    exact (continuous_const.mul h).mul hvc
  have hgc : Continuous (fun u : ℝ => a u * (Real.exp (-((c + 1) * u / T)) : ℂ)) :=
    ha.continuous.mul hEc
  have hg'c : Continuous (fun u : ℝ =>
      (deriv a u - (((c + 1) / T : ℝ) : ℂ) * a u) * (Real.exp (-((c + 1) * u / T)) : ℂ)) :=
    ((ha.continuous_deriv le_rfl).sub (continuous_const.mul ha.continuous)).mul hEc
  have hgs : HasCompactSupport (fun u : ℝ => a u * (Real.exp (-((c + 1) * u / T)) : ℂ)) :=
    hc.mul_right
  have hg's : HasCompactSupport (fun u : ℝ =>
      (deriv a u - (((c + 1) / T : ℝ) : ℂ) * a u) * (Real.exp (-((c + 1) * u / T)) : ℂ)) := by
    have h : HasCompactSupport (fun u : ℝ => deriv a u - (((c + 1) / T : ℝ) : ℂ) * a u) :=
      hc.deriv.sub hc.mul_left
    exact h.mul_right
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun u : ℝ => a u * (Real.exp (-((c + 1) * u / T)) : ℂ)) (v := ephase T ξ)
    (u' := fun u : ℝ =>
      (deriv a u - (((c + 1) / T : ℝ) : ℂ) * a u) * (Real.exp (-((c + 1) * u / T)) : ℂ))
    (v' := fun u : ℝ => -(I * (ξ : ℂ)) * (Real.exp (u / T) : ℂ) * ephase T ξ u)
    (fun x _ => hgd x) (fun x _ => hvd x)
    ((hgc.mul hv'c).integrable_of_hasCompactSupport hgs.mul_right)
    ((hg'c.mul hvc).integrable_of_hasCompactSupport hg's.mul_right)
    ((hgc.mul hvc).integrable_of_hasCompactSupport hgs.mul_right)
  have e1 : ∀ u : ℝ, a u * (Real.exp (-((c + 1) * u / T)) : ℂ)
        * (-(I * (ξ : ℂ)) * (Real.exp (u / T) : ℂ) * ephase T ξ u)
      = -(I * (ξ : ℂ)) * (a u * (Real.exp (-(c * u / T)) : ℂ) * ephase T ξ u) := by
    intro u
    have hexp : (Real.exp (-((c + 1) * u / T)) : ℂ) * (Real.exp (u / T) : ℂ)
        = (Real.exp (-(c * u / T)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      field_simp
      ring
    rw [← hexp]
    ring
  simp only [e1] at key
  rw [integral_const_mul] at key
  have hIξ : I * (ξ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hξ)
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hIξ]
  linear_combination -key

theorem integral_ephase_eq (n : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ n a) (hc : HasCompactSupport a)
    {T ξ : ℝ} (hT : 0 < T) (hξ : ξ ≠ 0) :
    ∫ u : ℝ, a u * ephase T ξ u
      = (1 / (I * (ξ : ℂ))) ^ n
          * ∫ u : ℝ, opD T n a u * (Real.exp (-((n : ℝ) * u / T)) : ℂ) * ephase T ξ u := by
  induction n with
  | zero => simp [opD]
  | succ n ih =>
    have ha' : ContDiff ℝ n a := ha.of_le (by exact_mod_cast Nat.le_succ n)
    have h1 : ContDiff ℝ 1 (opD T n a) := by
      have h := opD_contDiff T n 1 (a := a) (by exact_mod_cast ha)
      exact_mod_cast h
    rw [ih ha', integral_ephase_step h1 (opD_hasCompactSupport T n hc) hT hξ (n : ℝ), pow_succ,
      mul_assoc]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [opD_succ, Nat.cast_add, Nat.cast_one]

theorem norm_integral_ephase_le (n : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ n a) (hc : HasCompactSupport a)
    {T ξ : ℝ} (hT : 0 < T) (hξ : ξ ≠ 0) :
    ‖∫ u : ℝ, a u * ephase T ξ u‖
      ≤ (1 / |ξ| ^ n) * ∫ u : ℝ, ‖opD T n a u‖ * Real.exp (-((n : ℝ) * u / T)) := by
  rw [integral_ephase_eq n ha hc hT hξ, norm_mul, norm_pow]
  have h1 : ‖1 / (I * (ξ : ℂ))‖ = 1 / |ξ| := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, one_div_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext u
  rw [norm_mul, norm_mul, norm_ephase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem opD_deriv_comm (T : ℝ) (n : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ (n + 1 : ℕ) a) :
    opD T n (deriv a) = deriv (opD T n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ha' : ContDiff ℝ (n + 1 : ℕ) a := ha.of_le (by exact_mod_cast Nat.le_succ (n + 1))
    have ih' := ih ha'
    have h2 : ContDiff ℝ ((1 + 1 : ℕ)) (opD T n a) := opD_contDiff T n (1 + 1) (a := a) ha
    have hd1 : Differentiable ℝ (opD T n a) := h2.differentiable (by norm_num)
    have hd2 : Differentiable ℝ (deriv (opD T n a)) := by
      have h : ContDiff ℝ 1 (deriv (opD T n a)) := by
        apply ContDiff.deriv'
        exact_mod_cast h2
      exact h.differentiable (by norm_num)
    funext u
    have e : opD T (n + 1) a
        = fun u => deriv (opD T n a) u - ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ) * opD T n a u := rfl
    rw [opD_succ, ih', e, deriv_fun_sub (hd2 u) ((hd1 u).const_mul _), deriv_const_mul _ (hd1 u)]

theorem norm_opD_le (n : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ n a) {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ‖opD T n a u‖ ≤ ((n : ℝ) + 1) ^ n * ∑ i ∈ Finset.range (n + 1), ‖iteratedDeriv i a u‖ := by
  induction n generalizing a with
  | zero => simp [opD]
  | succ n ih =>
    have ha' : ContDiff ℝ n a := ha.of_le (by exact_mod_cast Nat.le_succ n)
    have hda : ContDiff ℝ n (deriv a) := by
      apply ContDiff.deriv'
      exact_mod_cast ha
    have e : opD T (n + 1) a u
        = opD T n (deriv a) u - ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ) * opD T n a u := by
      rw [opD_succ, opD_deriv_comm T n ha]
    have b1 := ih hda
    have b2 := ih ha'
    set S : ℝ := ∑ i ∈ Finset.range (n + 1 + 1), ‖iteratedDeriv i a u‖ with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
    have s1 : ∑ i ∈ Finset.range (n + 1), ‖iteratedDeriv i (deriv a) u‖ ≤ S := by
      rw [hS, Finset.sum_range_succ' _ (n + 1)]
      simp only [iteratedDeriv_succ']
      linarith [norm_nonneg (iteratedDeriv 0 a u)]
    have s2 : ∑ i ∈ Finset.range (n + 1), ‖iteratedDeriv i a u‖ ≤ S := by
      rw [hS, Finset.sum_range_succ _ (n + 1)]
      linarith [norm_nonneg (iteratedDeriv (n + 1) a u)]
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
    have hcn : ‖((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)‖ ≤ (n : ℝ) + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      push_cast
      exact div_le_self (by positivity) hT
    have hp : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ n := by positivity
    rw [e]
    calc ‖opD T n (deriv a) u - ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ) * opD T n a u‖
        ≤ ‖opD T n (deriv a) u‖ + ‖((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ)‖ * ‖opD T n a u‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ ((n : ℝ) + 1) ^ n * S + ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ n * S) := by
          have t1 : ‖opD T n (deriv a) u‖ ≤ ((n : ℝ) + 1) ^ n * S :=
            b1.trans (mul_le_mul_of_nonneg_left s1 hp)
          have t2 : ‖opD T n a u‖ ≤ ((n : ℝ) + 1) ^ n * S :=
            b2.trans (mul_le_mul_of_nonneg_left s2 hp)
          exact add_le_add t1 (mul_le_mul hcn t2 (norm_nonneg _) (by positivity))
      _ = ((n : ℝ) + 1) ^ n * ((n : ℝ) + 2) * S := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (n + 1) * S := by
          refine mul_le_mul_of_nonneg_right ?_ hS0
          push_cast
          have h1 : ((n : ℝ) + 1) ^ n ≤ ((n : ℝ) + 1 + 1) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith) n
          rw [pow_succ]
          have h2 : (n : ℝ) + 2 = (n : ℝ) + 1 + 1 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem norm_integral_ephase_le_of_bound (n : ℕ) {a : ℝ → ℂ} (ha : ContDiff ℝ n a) {κ M : ℝ}
    (hκ : 0 ≤ κ) (hs : ∀ u, a u ≠ 0 → |u| ≤ κ)
    (hM : ∀ i : ℕ, i ≤ n → ∀ u : ℝ, ‖iteratedDeriv i a u‖ ≤ M) {T ξ : ℝ} (hT : 1 ≤ T) (hξ : ξ ≠ 0) :
    ‖∫ u : ℝ, a u * ephase T ξ u‖
      ≤ 2 * κ * Real.exp (n * κ) * ((n : ℝ) + 1) ^ (n + 1) * M / |ξ| ^ n := by
  have hc : HasCompactSupport a := Zeta23.hasCompactSupport_of_support_subset_abs hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le n) 0)
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have h1 := norm_integral_ephase_le n ha hc hT0 hξ
  have hξ' : 0 < |ξ| ^ n := pow_pos (abs_pos.mpr hξ) n
  set C : ℝ := ((n : ℝ) + 1) ^ (n + 1) * M * Real.exp (n * κ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ u ∈ Set.Icc (-κ) κ,
      ‖‖opD T n a u‖ * Real.exp (-((n : ℝ) * u / T))‖ ≤ C := by
    intro u hu
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have t1 : ‖opD T n a u‖ ≤ ((n : ℝ) + 1) ^ (n + 1) * M := by
      refine (norm_opD_le n ha hT u).trans ?_
      have hsum : ∑ i ∈ Finset.range (n + 1), ‖iteratedDeriv i a u‖ ≤ ((n : ℝ) + 1) * M := by
        have h := Finset.sum_le_card_nsmul (Finset.range (n + 1))
          (fun i => ‖iteratedDeriv i a u‖) M
          (fun i hi => hM i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) u)
        simpa using h
      calc ((n : ℝ) + 1) ^ n * ∑ i ∈ Finset.range (n + 1), ‖iteratedDeriv i a u‖
          ≤ ((n : ℝ) + 1) ^ n * (((n : ℝ) + 1) * M) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ((n : ℝ) + 1) ^ (n + 1) * M := by ring
    have t2 : Real.exp (-((n : ℝ) * u / T)) ≤ Real.exp (n * κ) := by
      apply Real.exp_le_exp.mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : -((n : ℝ) * u / T) = (n : ℝ) * (-u) / T := by ring
      rw [h3]
      have h4 : (n : ℝ) * (-u) ≤ n * κ := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hn
      calc (n : ℝ) * (-u) / T ≤ n * κ / T := div_le_div_of_nonneg_right h4 hT0.le
        _ ≤ n * κ := div_le_self (mul_nonneg hn hκ) hT
    exact mul_le_mul t1 t2 (Real.exp_pos _).le (by positivity)
  have h2 : ∫ u : ℝ, ‖opD T n a u‖ * Real.exp (-((n : ℝ) * u / T)) ≤ C * (2 * κ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-κ) κ)]
    · have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-κ) κ)
        (by simp) hpt
      rw [Real.volume_real_Icc_of_le (by linarith)] at h
      have e : κ - -κ = 2 * κ := by ring
      rw [e] at h
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
    · intro u hu
      have hu' : κ < |u| := by
        by_contra hcon
        exact hu (abs_le.mp (not_lt.mp hcon))
      rw [opD_eq_zero T n hs hu', norm_zero, zero_mul]
  calc ‖∫ u : ℝ, a u * ephase T ξ u‖
      ≤ (1 / |ξ| ^ n) * ∫ u : ℝ, ‖opD T n a u‖ * Real.exp (-((n : ℝ) * u / T)) := h1
    _ ≤ (1 / |ξ| ^ n) * (C * (2 * κ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * κ * Real.exp (n * κ) * ((n : ℝ) + 1) ^ (n + 1) * M / |ξ| ^ n := by
        rw [hC]; ring

end BHB.Red
end
end Src_BHB_Red_Osc

section Src_BHB_Red_Trunc

open MeasureTheory Complex
open scoped BigOperators Real FourierTransform

noncomputable section

namespace BHB.Red

def gdiff (X X' : ℝ) (s : ℂ) (μ : ℝ) : ℂ :=
  if 0 < μ then ((Real.log μ * (vcut (μ / X') - vcut (μ / X)) : ℝ) : ℂ) * (μ : ℂ) ^ (-s) else 0

theorem gdiff_eq_zero {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) {μ : ℝ}
    (hμ : μ ≤ X ∨ 2 * X' ≤ μ) : gdiff X X' s μ = 0 := by
  unfold gdiff
  split_ifs with h0
  · have hX' : 0 < X' := hX.trans_le hXX'
    rcases hμ with hμ | hμ
    · have h1 : vcut (μ / X') = 1 := by
        apply vcut_of_abs_le_one
        rw [abs_of_pos (div_pos h0 hX'), div_le_one hX']
        exact hμ.trans hXX'
      have h2 : vcut (μ / X) = 1 := by
        apply vcut_of_abs_le_one
        rw [abs_of_pos (div_pos h0 hX), div_le_one hX]
        exact hμ
      rw [h1, h2]; simp
    · have h1 : vcut (μ / X') = 0 := by
        apply vcut_of_two_le_abs
        rw [abs_of_pos (div_pos h0 hX'), le_div_iff₀ hX']
        exact hμ
      have h2 : vcut (μ / X) = 0 := by
        apply vcut_of_two_le_abs
        rw [abs_of_pos (div_pos h0 hX), le_div_iff₀ hX]
        nlinarith
      rw [h1, h2]; simp
  · rfl

theorem gdiff_contDiff {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) (n : ℕ) :
    ContDiff ℝ n (gdiff X X' s) := by
  rw [contDiff_iff_contDiffAt]
  intro μ₀
  by_cases h0 : 0 < μ₀
  ·
    have h1 : gdiff X X' s =ᶠ[nhds μ₀] fun μ : ℝ =>
        ((Real.log μ * (vcut (μ / X') - vcut (μ / X)) : ℝ) : ℂ)
          * cexp (-s * (Real.log μ : ℂ)) := by
      filter_upwards [Ioi_mem_nhds h0] with μ hμ
      have hμ' : 0 < μ := hμ
      unfold gdiff
      rw [if_pos hμ', Complex.cpow_def_of_ne_zero (by exact_mod_cast hμ'.ne'),
        ← Complex.ofReal_log hμ'.le, mul_comm (Real.log μ : ℂ) (-s)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    have hlog : ContDiffAt ℝ n Real.log μ₀ := Real.contDiffAt_log.mpr h0.ne'
    have hv : ∀ Y : ℝ, ContDiffAt ℝ n (fun μ : ℝ => vcut (μ / Y)) μ₀ := fun Y =>
      ((contDiff_vcut n).comp (contDiff_id.div_const Y)).contDiffAt
    have h2 : ContDiffAt ℝ n (fun μ : ℝ => Real.log μ * (vcut (μ / X') - vcut (μ / X))) μ₀ :=
      hlog.mul ((hv X').sub (hv X))
    have h3 : ContDiffAt ℝ n
        (fun μ : ℝ => ((Real.log μ * (vcut (μ / X') - vcut (μ / X)) : ℝ) : ℂ)) μ₀ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp μ₀ h2
    have h4 : ContDiffAt ℝ n (fun μ : ℝ => cexp (-s * (Real.log μ : ℂ))) μ₀ := by
      have h5 : ContDiffAt ℝ n (fun μ : ℝ => (Real.log μ : ℂ)) μ₀ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp μ₀ hlog
      exact (contDiffAt_const.mul h5).cexp
    exact h3.mul h4
  ·
    have h1 : gdiff X X' s =ᶠ[nhds μ₀] fun _ => (0 : ℂ) := by
      have : Set.Iio X ∈ nhds μ₀ := Iio_mem_nhds (by linarith)
      filter_upwards [this] with μ hμ
      exact gdiff_eq_zero hX hXX' s (Or.inl (le_of_lt hμ))
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem gdiff_hasCompactSupport {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) :
    HasCompactSupport (gdiff X X' s) := by
  refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc X (2 * X'))) ?_
  intro μ hμ
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hμ
  rcases hμ with hμ | hμ
  · exact gdiff_eq_zero hX hXX' s (Or.inl hμ.le)
  · exact gdiff_eq_zero hX hXX' s (Or.inr hμ.le)

theorem tsum_gdiff {X X' : ℝ} (hX : 1 ≤ X) (hXX' : X ≤ X') (s : ℂ) :
    ∑' m : ℤ, gdiff X X' s m = Dtr X' s - Dtr X s := by
  have hX0 : 0 < X := by linarith
  have hX'0 : 0 < X' := by linarith
  have hterm : ∀ n : ℕ, gdiff X X' s ((n : ℤ) : ℝ)
      = (dco X' n : ℂ) * (n : ℂ) ^ (-s) - (dco X n : ℂ) * (n : ℂ) ^ (-s) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [gdiff, dco_zero]
    · have hn : (0 : ℝ) < ((n : ℤ) : ℝ) := by exact_mod_cast h
      unfold gdiff dco
      rw [if_pos hn]
      push_cast
      ring
  have hsub : Mrange X ⊆ Mrange X' := by
    unfold Mrange
    apply Finset.Icc_subset_Icc le_rfl
    exact Nat.floor_le_floor (by linarith)
  rw [tsum_eq_sum (s := (Mrange X').map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    simp only [Nat.castEmbedding_apply]
    rw [Finset.sum_congr rfl (fun n _ => hterm n), Finset.sum_sub_distrib]
    unfold Dtr
    congr 1
    symm
    apply Finset.sum_subset hsub
    intro n _ hn
    rw [dco_eq_zero_of_notMem hX0 hn]; simp
  · intro b hb
    rcases le_or_gt b 0 with hb0 | hb0
    · unfold gdiff
      rw [if_neg]
      exact not_lt.mpr (by exact_mod_cast hb0)
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb0.le
      have hn : n ∉ Mrange X' := by
        intro h
        exact hb (Finset.mem_map.mpr ⟨n, h, rfl⟩)
      rw [hterm, dco_eq_zero_of_notMem hX'0 hn, dco_eq_zero_of_notMem hX0 (fun h => hn (hsub h))]
      simp

theorem poisson_gdiff {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) :
    Summable (fun j : ℤ => 𝓕 (gdiff X X' s) (j : ℝ)) ∧
      ∑' m : ℤ, gdiff X X' s m = ∑' j : ℤ, 𝓕 (gdiff X X' s) (j : ℝ) := by
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gdiff X X' s) :=
    contDiff_infty.mpr (fun n => gdiff_contDiff hX hXX' s n)
  set f : SchwartzMap ℝ ℂ := (gdiff_hasCompactSupport hX hXX' s).toSchwartzMap hsm with hf
  have hfc : (f : ℝ → ℂ) = gdiff X X' s := rfl
  have hF : ((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (gdiff X X' s) := by
    rw [SchwartzMap.fourier_coe, hfc]
  have hsum : Summable (fun j : ℤ => 𝓕 (gdiff X X' s) (j : ℝ)) := by
    have h1 := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
    rw [hF] at h1
    exact h1
  refine ⟨hsum, ?_⟩
  have h := SchwartzMap.tsum_eq_tsum_fourier f 0
  rw [hF, hfc] at h
  simpa using h

theorem fourier_gdiff_zero {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') {s : ℂ} (hs : s.re < 1) :
    𝓕 (gdiff X X' s) (0 : ℝ) = ptr X' s - ptr X s := by
  have hX' : 0 < X' := hX.trans_le hXX'
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
  · unfold ptr
    rw [← integral_sub (integrableOn_ptr hX' hs) (integrableOn_ptr hX hs)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro μ hμ
    simp only [gdiff, if_pos (show 0 < μ from hμ)]
    push_cast; ring
  · intro μ hμ
    simp only [gdiff, if_neg (show ¬ 0 < μ from hμ)]

def gamp (X X' : ℝ) (s : ℂ) (τ : ℝ) : ℂ :=
  ((τ * (wcut (τ - Real.log X') - wcut (τ - Real.log X)) : ℝ) : ℂ) * cexp ((1 - s) * (τ : ℂ))

theorem fourier_gdiff_eq {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) (j : ℤ) :
    𝓕 (gdiff X X' s) (j : ℝ) = ∫ τ : ℝ, gamp X X' s τ * ephase 1 (2 * π * j) τ := by
  have hX' : 0 < X' := hX.trans_le hXX'
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
  swap
  · intro μ hμ
    simp only [gdiff, if_neg (show ¬ 0 < μ from hμ), smul_zero]
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_injective.injOn),
    setIntegral_univ]
  congr 1
  funext τ
  have hpos := Real.exp_pos τ
  have hv : ∀ Y : ℝ, 0 < Y → vcut (Real.exp τ / Y) = wcut (τ - Real.log Y) := by
    intro Y hY
    unfold vcut
    rw [Real.log_div hpos.ne' hY.ne', Real.log_exp]
  have hcpow : ((Real.exp τ : ℝ) : ℂ) ^ (-s) = cexp (-s * (τ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
      Real.log_exp, mul_comm]

  have hph : cexp (((-2 * π * Real.exp τ * (j : ℝ) : ℝ) : ℂ) * I) = ephase 1 (2 * π * j) τ := by
    unfold ephase
    have h1 : -(I * ((2 * π * (j : ℝ) : ℝ) : ℂ) * ((1 * (Real.exp (τ / 1) - 1) : ℝ) : ℂ))
        = ((-2 * π * Real.exp τ * (j : ℝ) : ℝ) : ℂ) * I + (j : ℂ) * (2 * π * I) := by
      simp only [div_one, one_mul]
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp : cexp ((1 - s) * (τ : ℂ)) = (Real.exp τ : ℂ) * cexp (-s * (τ : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    ring
  rw [abs_of_pos hpos, hph]
  unfold gdiff gamp
  rw [if_pos hpos, Real.log_exp, hv X hX, hv X' hX', hcpow, Complex.real_smul, smul_eq_mul, hexp]
  ring

theorem gamp_contDiff (X X' : ℝ) (s : ℂ) (n : ℕ) : ContDiff ℝ n (gamp X X' s) := by
  unfold gamp
  have hw : ∀ a : ℝ, ContDiff ℝ n (fun τ : ℝ => wcut (τ - a)) := fun a =>
    (contDiff_wcut n).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ n
      (fun τ : ℝ => τ * (wcut (τ - Real.log X') - wcut (τ - Real.log X))) :=
    contDiff_id.mul ((hw _).sub (hw _))
  have h3 : ContDiff ℝ n
      (fun τ : ℝ => ((τ * (wcut (τ - Real.log X') - wcut (τ - Real.log X)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h2
  have h4 : ContDiff ℝ n (fun τ : ℝ => cexp ((1 - s) * (τ : ℂ))) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact h3.mul h4

namespace Trp

theorem gamp_eq_zero {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) {τ : ℝ}
    (hτ : τ ≤ Real.log X ∨ Real.log 2 + Real.log X' ≤ τ) : gamp X X' s τ = 0 := by
  have hl : Real.log X ≤ Real.log X' := Real.log_le_log hX hXX'
  unfold gamp
  rcases hτ with hτ | hτ
  · rw [wcut_of_nonpos (by linarith), wcut_of_nonpos (by linarith)]; simp
  · rw [wcut_of_log_two_le (by linarith), wcut_of_log_two_le (by linarith)]; simp

end Trp

theorem gamp_hasCompactSupport {X X' : ℝ} (hX : 0 < X) (hXX' : X ≤ X') (s : ℂ) :
    HasCompactSupport (gamp X X' s) := by
  refine HasCompactSupport.intro
    (isCompact_Icc : IsCompact (Set.Icc (Real.log X) (Real.log 2 + Real.log X'))) ?_
  intro τ hτ
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hτ
  rcases hτ with hτ | hτ
  · exact Trp.gamp_eq_zero hX hXX' s (Or.inl hτ.le)
  · exact Trp.gamp_eq_zero hX hXX' s (Or.inr hτ.le)

namespace Trp

theorem opD_eventuallyEq_zero (T : ℝ) (n : ℕ) {a : ℝ → ℂ} {u : ℝ}
    (h : a =ᶠ[nhds u] fun _ => (0 : ℂ)) : opD T n a =ᶠ[nhds u] fun _ => (0 : ℂ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 : deriv (opD T n a) =ᶠ[nhds u] deriv (fun _ => (0 : ℂ)) := ih.deriv
    have h2 : opD T (n + 1) a
        = fun u => deriv (opD T n a) u - ((((n + 1 : ℕ) : ℝ) / T : ℝ) : ℂ) * opD T n a u := rfl
    rw [h2]
    filter_upwards [h1, ih] with v hv1 hv2
    rw [hv1, hv2]
    simp

theorem norm_iteratedDeriv_mul_le_of_bounds {f g : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (x : ℝ) {a b : ℝ} (ha : ∀ i ≤ n, ‖iteratedDeriv i f x‖ ≤ a)
    (hb : ∀ i ≤ n, ‖iteratedDeriv i g x‖ ≤ b) :
    ∀ i ≤ n, ‖iteratedDeriv i (fun y => f y * g y) x‖ ≤ 2 ^ n * a * b := by
  intro i hi
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le n))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le n))
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hin : ((i : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hi
  refine (norm_iteratedFDeriv_mul_le hf hg x hin).trans ?_
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k f x‖
          * ‖iteratedFDeriv ℝ (i - k) g x‖
      ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * a * b := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have h1 := ha k (hk'.trans hi)
        have h2 := hb (i - k) ((Nat.sub_le i k).trans hi)
        gcongr
    _ = 2 ^ i * a * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ n * a * b := by
        have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
        gcongr

theorem norm_iteratedDeriv_ofReal_id_le (i : ℕ) (τ : ℝ) :
    ‖iteratedDeriv i (fun y : ℝ => (y : ℂ)) τ‖ ≤ 1 + |τ| := by
  have hd : deriv (fun y : ℝ => (y : ℂ)) = fun _ => (1 : ℂ) := by
    funext y
    have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    exact h.deriv
  have h0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
  rcases i with _ | i
  · rw [iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [iteratedDeriv_succ', hd, iteratedDeriv_const]
    split_ifs
    · rw [norm_one]; linarith
    · rw [norm_zero]; linarith

theorem norm_iteratedDeriv_Wdiff_le {n : ℕ} {M : ℝ}
    (hM : ∀ i ≤ n, ∀ s, |iteratedDeriv i wcut s| ≤ M) (a a' : ℝ) (i : ℕ) (hi : i ≤ n) (τ : ℝ) :
    ‖iteratedDeriv i (fun y : ℝ => ((wcut (y - a') - wcut (y - a) : ℝ) : ℂ)) τ‖ ≤ 2 * M := by
  have hw : ∀ b : ℝ, ContDiff ℝ i (fun y : ℝ => wcut (y - b)) := fun b =>
    (contDiff_wcut i).comp (contDiff_id.sub contDiff_const)
  have hW : ContDiff ℝ i (fun y : ℝ => wcut (y - a') - wcut (y - a)) := (hw a').sub (hw a)
  have h1 : ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ fun y : ℝ => wcut (y - a') - wcut (y - a)) τ‖
      = ‖iteratedFDeriv ℝ i (fun y : ℝ => wcut (y - a') - wcut (y - a)) τ‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hW.contDiffAt le_rfl
  have h2 : (Complex.ofRealLI ∘ fun y : ℝ => wcut (y - a') - wcut (y - a))
      = fun y : ℝ => ((wcut (y - a') - wcut (y - a) : ℝ) : ℂ) := rfl
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← h2, h1,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h3 : iteratedDeriv i (fun y : ℝ => wcut (y - a') - wcut (y - a)) τ
      = iteratedDeriv i wcut (τ - a') - iteratedDeriv i wcut (τ - a) := by
    have h4 := iteratedDeriv_sub (hw a').contDiffAt (hw a).contDiffAt (x := τ)
    rw [show (fun y : ℝ => wcut (y - a') - wcut (y - a))
        = (fun y : ℝ => wcut (y - a')) - (fun y : ℝ => wcut (y - a)) from rfl, h4,
      iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
  rw [h3, Real.norm_eq_abs]
  calc |iteratedDeriv i wcut (τ - a') - iteratedDeriv i wcut (τ - a)|
      ≤ |iteratedDeriv i wcut (τ - a')| + |iteratedDeriv i wcut (τ - a)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM i hi _) (hM i hi _)
    _ = 2 * M := by ring

theorem iteratedDeriv_cexp_mul_ofReal (c : ℂ) (i : ℕ) :
    iteratedDeriv i (fun y : ℝ => cexp (c * (y : ℂ)))
      = fun y : ℝ => c ^ i * cexp (c * (y : ℂ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h1 : HasDerivAt (fun y : ℝ => cexp (c * (y : ℂ))) (cexp (c * (y : ℂ)) * (c * 1)) y := by
      have h2 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) y := by
        have h3 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := by
          simpa using (hasDerivAt_id y).ofReal_comp
        exact h3.const_mul c
      exact h2.cexp
    have h3 := h1.const_mul (c ^ i)
    rw [h3.deriv]
    ring

end Trp

theorem norm_opD_gamp_le (A : ℕ) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ X' : ℝ, X ≤ X' → ∀ t τ : ℝ,
    ‖opD 1 A (gamp X X' (1 / 2 + (t : ℂ) * I)) τ‖
      ≤ C * (1 + |t|) ^ A * (1 + |τ|) * Real.exp (τ / 2)
        * (if Real.log X ≤ τ then 1 else 0) := by

  choose Cw hCw using iteratedDeriv_wcut_bdd
  set M : ℝ := ∑ i ∈ Finset.range (A + 1), Cw i with hM
  have hCw0 : ∀ i, 0 ≤ Cw i := fun i => (abs_nonneg _).trans (hCw i 0)
  have hMle : ∀ i ≤ A, ∀ s, |iteratedDeriv i wcut s| ≤ M := by
    intro i hi s
    refine (hCw i s).trans ?_
    exact Finset.single_le_sum (f := Cw) (fun j _ => hCw0 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨((A : ℝ) + 1) ^ A * ((A : ℝ) + 1) * 2 ^ A * 2 ^ A * (2 * M), ?_⟩
  intro X hX X' hXX' t τ
  have hX0 : 0 < X := by linarith
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  by_cases hτ : Real.log X ≤ τ
  · rw [if_pos hτ, mul_one]
    let f1 : ℝ → ℂ := fun y => (y : ℂ)
    let f2 : ℝ → ℂ := fun y => ((wcut (y - Real.log X') - wcut (y - Real.log X) : ℝ) : ℂ)
    let f3 : ℝ → ℂ := fun y => cexp ((1 - s) * (y : ℂ))
    have hg : gamp X X' s = fun y => (f1 y * f2 y) * f3 y := by
      funext y
      simp only [gamp, f1, f2, f3]
      push_cast
      ring
    have hw : ∀ b : ℝ, ContDiff ℝ A (fun y : ℝ => wcut (y - b)) := fun b =>
      (contDiff_wcut A).comp (contDiff_id.sub contDiff_const)
    have hc1 : ContDiff ℝ A f1 := Complex.ofRealCLM.contDiff
    have hc2 : ContDiff ℝ A f2 := Complex.ofRealCLM.contDiff.comp ((hw _).sub (hw _))
    have hc3 : ContDiff ℝ A f3 := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    have hb1 : ∀ i ≤ A, ‖iteratedDeriv i f1 τ‖ ≤ 1 + |τ| :=
      fun i _ => Trp.norm_iteratedDeriv_ofReal_id_le i τ
    have hb2 : ∀ i ≤ A, ‖iteratedDeriv i f2 τ‖ ≤ 2 * M :=
      fun i hi => Trp.norm_iteratedDeriv_Wdiff_le hMle _ _ i hi τ
    have hb3 : ∀ i ≤ A, ‖iteratedDeriv i f3 τ‖ ≤ (1 + |t|) ^ A * Real.exp (τ / 2) := by
      intro i hi
      simp only [f3]
      rw [Trp.iteratedDeriv_cexp_mul_ofReal, norm_mul, norm_pow, Complex.norm_exp]
      have hc : ‖1 - s‖ ≤ 1 + |t| := by
        have e1 : 1 - s = (1 / 2 : ℂ) + (-(t : ℂ)) * I := by rw [hs]; ring
        rw [e1]
        calc ‖(1 / 2 : ℂ) + (-(t : ℂ)) * I‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(-(t : ℂ)) * I‖ := norm_add_le _ _
          _ = 1 / 2 + |t| := by simp
          _ ≤ 1 + |t| := by linarith
      have hre : ((1 - s) * (τ : ℂ)).re = τ / 2 := by
        rw [hs]
        simp
        ring
      rw [hre]
      have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      have hpw : ‖1 - s‖ ^ i ≤ (1 + |t|) ^ A :=
        calc ‖1 - s‖ ^ i ≤ (1 + |t|) ^ i := pow_le_pow_left₀ (norm_nonneg _) hc i
          _ ≤ (1 + |t|) ^ A := pow_le_pow_right₀ h1t hi
      gcongr
    have hb12 := Trp.norm_iteratedDeriv_mul_le_of_bounds hc1 hc2 τ hb1 hb2
    have hb123 := Trp.norm_iteratedDeriv_mul_le_of_bounds (hc1.mul hc2) hc3 τ hb12 hb3
    have hop := norm_opD_le A (gamp_contDiff X X' s A) (T := 1) le_rfl τ
    rw [hg] at hop ⊢
    calc ‖opD 1 A (fun y => f1 y * f2 y * f3 y) τ‖
        ≤ ((A : ℝ) + 1) ^ A * ∑ i ∈ Finset.range (A + 1),
            ‖iteratedDeriv i (fun y => f1 y * f2 y * f3 y) τ‖ := hop
      _ ≤ ((A : ℝ) + 1) ^ A * ∑ i ∈ Finset.range (A + 1),
            (2 ^ A * (2 ^ A * (1 + |τ|) * (2 * M)) * ((1 + |t|) ^ A * Real.exp (τ / 2))) := by
          gcongr with i hi
          exact hb123 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = ((A : ℝ) + 1) ^ A * ((A : ℝ) + 1) * 2 ^ A * 2 ^ A * (2 * M) * (1 + |t|) ^ A
            * (1 + |τ|) * Real.exp (τ / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  ·
    rw [if_neg hτ, mul_zero]
    have h0 : gamp X X' s =ᶠ[nhds τ] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds (not_le.mp hτ)] with y hy
      exact Trp.gamp_eq_zero hX0 hXX' s (Or.inl (le_of_lt hy))
    have h1 := (Trp.opD_eventuallyEq_zero 1 A h0).self_of_nhds
    rw [h1, norm_zero]

namespace Trp

theorem tail_integrable_and_le (A : ℕ) (hA : 1 ≤ A) {X : ℝ} (hX : 2 ≤ X) :
    Integrable (fun τ : ℝ => (1 + |τ|) * Real.exp (τ / 2) * (if Real.log X ≤ τ then 1 else 0)
        * Real.exp (-((A : ℝ) * τ / 1))) ∧
      ∫ τ : ℝ, (1 + |τ|) * Real.exp (τ / 2) * (if Real.log X ≤ τ then 1 else 0)
          * Real.exp (-((A : ℝ) * τ / 1))
        ≤ 48 * Real.sqrt X * Real.log X / X ^ A := by
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hX
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hLhalf : 1 / 2 < L := by linarith
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set K : ℝ := 4 * (1 + L) * Real.exp (-((A : ℝ) - 1 / 2) * L) * Real.exp (L / 4) with hK
  set F : ℝ → ℝ := fun τ : ℝ => (1 + |τ|) * Real.exp (τ / 2) * (if L ≤ τ then 1 else 0)
        * Real.exp (-((A : ℝ) * τ / 1)) with hF
  set G : ℝ → ℝ := (Set.Ici L).indicator (fun τ : ℝ => K * Real.exp (-(1 / 4) * τ)) with hG
  have hF0 : ∀ τ, 0 ≤ F τ := by
    intro τ
    simp only [hF]
    split_ifs <;> positivity
  have hFG : ∀ τ, F τ ≤ G τ := by
    intro τ
    by_cases hτ : L ≤ τ
    · have hmem : τ ∈ Set.Ici L := hτ
      simp only [hF, hG, if_pos hτ, mul_one, Set.indicator_of_mem hmem, div_one]
      have hτ0 : 0 ≤ τ := by linarith
      rw [abs_of_nonneg hτ0]
      have hu : 0 ≤ τ - L := by linarith
      have h1 : 1 + τ ≤ (1 + L) * (4 * Real.exp ((τ - L) / 4)) := by
        have h2 : (τ - L) / 4 + 1 ≤ Real.exp ((τ - L) / 4) := Real.add_one_le_exp _
        have h3 : 1 + (τ - L) ≤ 4 * Real.exp ((τ - L) / 4) := by linarith
        have h4 : 1 + τ ≤ (1 + L) * (1 + (τ - L)) := by nlinarith
        have h5 : (0 : ℝ) ≤ 1 + L := by linarith
        exact h4.trans (mul_le_mul_of_nonneg_left h3 h5)
      have h6 : Real.exp (τ / 2) * Real.exp (-((A : ℝ) * τ))
          ≤ Real.exp (-((A : ℝ) - 1 / 2) * L - (τ - L) / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h7 : (1 / 2 : ℝ) * (τ - L) ≤ ((A : ℝ) - 1 / 2) * (τ - L) :=
          mul_le_mul_of_nonneg_right (by linarith) hu
        nlinarith
      have e1 : Real.exp ((τ - L) / 4) * Real.exp (-((A : ℝ) - 1 / 2) * L - (τ - L) / 2)
          = Real.exp (-((A : ℝ) - 1 / 2) * L) * Real.exp (L / 4) * Real.exp (-(1 / 4) * τ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc (1 + τ) * Real.exp (τ / 2) * Real.exp (-((A : ℝ) * τ))
          = (1 + τ) * (Real.exp (τ / 2) * Real.exp (-((A : ℝ) * τ))) := by ring
        _ ≤ ((1 + L) * (4 * Real.exp ((τ - L) / 4)))
              * Real.exp (-((A : ℝ) - 1 / 2) * L - (τ - L) / 2) :=
            mul_le_mul h1 h6 (by positivity) (by positivity)
        _ = K * Real.exp (-(1 / 4) * τ) := by
            rw [hK]
            linear_combination (4 * (1 + L)) * e1
    · have hmem : τ ∉ Set.Ici L := hτ
      simp only [hF, hG, if_neg hτ, mul_zero, zero_mul, Set.indicator_of_notMem hmem]
      exact le_rfl
  have hGint : Integrable G := by
    have h1 : IntegrableOn (fun τ : ℝ => K * Real.exp (-(1 / 4) * τ)) (Set.Ici L) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        ((integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 4) : ℝ) < 0) L).const_mul K)
    exact h1.integrable_indicator measurableSet_Ici
  have hFmeas : Measurable F := by
    have h1 : Measurable (fun τ : ℝ => (1 + |τ|) * Real.exp (τ / 2)) :=
      ((continuous_const.add continuous_abs).mul
        (Real.continuous_exp.comp (continuous_id.div_const 2))).measurable
    have h2 : Measurable (fun τ : ℝ => if L ≤ τ then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    have h3 : Measurable (fun τ : ℝ => Real.exp (-((A : ℝ) * τ / 1))) :=
      (Real.continuous_exp.comp
        (((continuous_const.mul continuous_id).div_const 1).neg)).measurable
    exact (h1.mul h2).mul h3
  have hFint : Integrable F :=
    hGint.mono' hFmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_of_nonneg (hF0 τ)]
        exact hFG τ)
  refine ⟨hFint, ?_⟩
  have hGval : ∫ τ : ℝ, G τ = 16 * (1 + L) * Real.exp (-((A : ℝ) - 1 / 2) * L) := by
    rw [hG, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-(1 / 4) : ℝ) < 0) L, hK]
    have e2 : Real.exp (L / 4) * Real.exp (-(1 / 4) * L) = 1 := by
      rw [← Real.exp_add]
      have : L / 4 + -(1 / 4) * L = 0 := by ring
      rw [this, Real.exp_zero]
    have e3 : -Real.exp (-(1 / 4) * L) / (-(1 / 4)) = 4 * Real.exp (-(1 / 4) * L) := by ring
    rw [e3]
    linear_combination (16 * (1 + L) * Real.exp (-((A : ℝ) - 1 / 2) * L)) * e2
  have hexp : Real.exp (-((A : ℝ) - 1 / 2) * L) = Real.sqrt X / X ^ A := by
    have e4 : -((A : ℝ) - 1 / 2) * L = L / 2 + -((A : ℝ) * L) := by ring
    rw [e4, Real.exp_add, Real.exp_neg, Real.exp_half, Real.exp_nat_mul, hL, Real.exp_log hX0,
      div_eq_mul_inv]
  calc ∫ τ : ℝ, F τ ≤ ∫ τ : ℝ, G τ := integral_mono hFint hGint hFG
    _ = 16 * (1 + L) * (Real.sqrt X / X ^ A) := by rw [hGval, hexp]
    _ ≤ 16 * (3 * L) * (Real.sqrt X / X ^ A) := by
        have h8 : 1 + L ≤ 3 * L := by linarith
        have h9 : 0 ≤ Real.sqrt X / X ^ A := by positivity
        gcongr
    _ = 48 * Real.sqrt X * L / X ^ A := by ring

end Trp

theorem norm_fourier_gdiff_le (A : ℕ) (hA : 1 ≤ A) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ X' : ℝ, X ≤ X' →
    ∀ t : ℝ, ∀ j : ℤ, j ≠ 0 →
      ‖𝓕 (gdiff X X' (1 / 2 + (t : ℂ) * I)) (j : ℝ)‖
        ≤ C * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A / |(j : ℝ)| ^ A := by
  obtain ⟨C1, hC1⟩ := norm_opD_gamp_le A
  refine ⟨|C1| * 48, ?_⟩
  intro X hX X' hXX' t j hj
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  rw [fourier_gdiff_eq hX0 hXX' s j]
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hξ : (2 * π * (j : ℝ)) ≠ 0 := by positivity
  have h1 := norm_integral_ephase_le A (gamp_contDiff X X' s A) (gamp_hasCompactSupport hX0 hXX' s)
    (T := 1) one_pos hξ
  obtain ⟨hTint, hTle⟩ := Trp.tail_integrable_and_le A hA hX
  have h2 : ∫ u : ℝ, ‖opD 1 A (gamp X X' s) u‖ * Real.exp (-((A : ℝ) * u / 1))
      ≤ ∫ u : ℝ, |C1| * (1 + |t|) ^ A * ((1 + |u|) * Real.exp (u / 2)
          * (if Real.log X ≤ u then 1 else 0) * Real.exp (-((A : ℝ) * u / 1))) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun u => by positivity)
    · exact hTint.const_mul _
    · refine Filter.Eventually.of_forall (fun u => ?_)
      have h3 := hC1 X hX X' hXX' t u
      have h4 : (0 : ℝ) ≤ (1 + |t|) ^ A * (1 + |u|) * Real.exp (u / 2)
          * (if Real.log X ≤ u then 1 else 0) := by
        split_ifs <;> positivity
      have h5 : ‖opD 1 A (gamp X X' s) u‖ ≤ |C1| * ((1 + |t|) ^ A * (1 + |u|) * Real.exp (u / 2)
          * (if Real.log X ≤ u then 1 else 0)) := by
        calc ‖opD 1 A (gamp X X' s) u‖
            ≤ C1 * ((1 + |t|) ^ A * (1 + |u|) * Real.exp (u / 2)
                * (if Real.log X ≤ u then 1 else 0)) := by
              refine h3.trans (le_of_eq ?_)
              ring
          _ ≤ |C1| * ((1 + |t|) ^ A * (1 + |u|) * Real.exp (u / 2)
                * (if Real.log X ≤ u then 1 else 0)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C1) h4
      calc ‖opD 1 A (gamp X X' s) u‖ * Real.exp (-((A : ℝ) * u / 1))
          ≤ |C1| * ((1 + |t|) ^ A * (1 + |u|) * Real.exp (u / 2)
                * (if Real.log X ≤ u then 1 else 0)) * Real.exp (-((A : ℝ) * u / 1)) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = _ := by ring
  rw [integral_const_mul] at h2
  have hjabs : 0 < |(j : ℝ)| := abs_pos.mpr hj0
  have hξabs : |(j : ℝ)| ≤ |2 * π * (j : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h2π : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    nlinarith
  have hpow : |(j : ℝ)| ^ A ≤ |2 * π * (j : ℝ)| ^ A := pow_le_pow_left₀ (abs_nonneg _) hξabs A
  have hpowpos : 0 < |(j : ℝ)| ^ A := pow_pos hjabs A
  have hY0 : 0 ≤ |C1| * (1 + |t|) ^ A * (48 * Real.sqrt X * Real.log X / X ^ A) := by positivity
  calc ‖∫ τ : ℝ, gamp X X' s τ * ephase 1 (2 * π * j) τ‖
      ≤ 1 / |2 * π * (j : ℝ)| ^ A
          * ∫ u : ℝ, ‖opD 1 A (gamp X X' s) u‖ * Real.exp (-((A : ℝ) * u / 1)) := h1
    _ ≤ 1 / |2 * π * (j : ℝ)| ^ A
          * (|C1| * (1 + |t|) ^ A * (48 * Real.sqrt X * Real.log X / X ^ A)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_left hTle (by positivity))
    _ ≤ 1 / |(j : ℝ)| ^ A
          * (|C1| * (1 + |t|) ^ A * (48 * Real.sqrt X * Real.log X / X ^ A)) := by
        apply mul_le_mul_of_nonneg_right _ hY0
        exact one_div_le_one_div_of_le hpowpos hpow
    _ = |C1| * 48 * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A / |(j : ℝ)| ^ A := by
        rw [div_pow]
        ring

theorem trunc_diff_le (A : ℕ) (hA : 2 ≤ A) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ X' : ℝ, X ≤ X' → ∀ t : ℝ,
    ‖(Dtr X' (1 / 2 + (t : ℂ) * I) - ptr X' (1 / 2 + (t : ℂ) * I))
        - (Dtr X (1 / 2 + (t : ℂ) * I) - ptr X (1 / 2 + (t : ℂ) * I))‖
      ≤ C * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A := by
  obtain ⟨C, hC⟩ := norm_fourier_gdiff_le A (by omega)
  have hA' : (1 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hsumA : Summable (fun j : ℤ => |(j : ℝ)| ^ (-(A : ℝ))) := Real.summable_abs_int_rpow hA'
  set Z : ℝ := ∑' j : ℤ, |(j : ℝ)| ^ (-(A : ℝ)) with hZ
  refine ⟨|C| * Z, ?_⟩
  intro X hX X' hXX' t
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hsre : s.re < 1 := by
    rw [hs]
    simp
    norm_num
  obtain ⟨hsum, hpois⟩ := poisson_gdiff hX0 hXX' s
  have h1 := tsum_gdiff hX1 hXX' s
  have h0 := fourier_gdiff_zero hX0 hXX' hsre
  set F : ℤ → ℂ := fun j => 𝓕 (gdiff X X' s) (j : ℝ) with hF
  have hsplit : ∑' j : ℤ, F j = F 0 + ∑' j : ℤ, (if j = 0 then 0 else F j) :=
    hsum.tsum_eq_add_tsum_ite 0
  have hF0 : F 0 = ptr X' s - ptr X s := by
    simp only [hF, Int.cast_zero]
    exact h0

  have hkey : (Dtr X' s - ptr X' s) - (Dtr X s - ptr X s)
      = ∑' j : ℤ, (if j = 0 then 0 else F j) := by
    have h2 : Dtr X' s - Dtr X s = F 0 + ∑' j : ℤ, (if j = 0 then 0 else F j) := by
      rw [← h1, hpois, hsplit]
    rw [hF0] at h2
    linear_combination h2
  rw [hkey]
  set B : ℝ := Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ j : ℤ, ‖(if j = 0 then 0 else F j)‖ ≤ |C| * B * |(j : ℝ)| ^ (-(A : ℝ)) := by
    intro j
    split_ifs with hj
    · rw [norm_zero]
      positivity
    · have h3 := hC X hX X' hXX' t j hj
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
      calc ‖F j‖ ≤ C * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A / |(j : ℝ)| ^ A := h3
        _ = C * (B * (|(j : ℝ)| ^ A)⁻¹) := by rw [hB]; ring
        _ ≤ |C| * (B * (|(j : ℝ)| ^ A)⁻¹) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| * B * (|(j : ℝ)| ^ A)⁻¹ := by ring
  have hsummaj : HasSum (fun j : ℤ => |C| * B * |(j : ℝ)| ^ (-(A : ℝ))) (|C| * B * Z) :=
    hsumA.hasSum.mul_left _
  calc ‖∑' j : ℤ, (if j = 0 then 0 else F j)‖ ≤ |C| * B * Z :=
        tsum_of_norm_bounded hsummaj hterm
    _ = |C| * Z * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A := by rw [hB]; ring

end BHB.Red
end
end Src_BHB_Red_Trunc

section Src_BHB_Red_Limit

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB.Red

def Psharp (s : ℂ) (x : ℝ) : ℂ :=
  (Real.log x : ℂ) * (x : ℂ) ^ (1 - s) / (1 - s) - (x : ℂ) ^ (1 - s) / (1 - s) ^ 2

def Asharp (s : ℂ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)

theorem hasDerivAt_Psharp {s : ℂ} (hs : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Psharp s y) ((Real.log x : ℂ) * (x : ℂ) ^ (-s)) x := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x := by
    have := hasDerivAt_ofReal_cpow_const (x := x) hx.ne' h1s
    simpa [show (1 - s - 1) = -s by ring] using this
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have h := ((hlog.mul hpow).div_const (1 - s)).sub (hpow.div_const ((1 - s) ^ 2))
  have h2 : HasDerivAt (fun y : ℝ => Psharp s y)
      ((((x⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ (1 - s) + (Real.log x : ℂ) * ((1 - s) * (x : ℂ) ^ (-s)))
          / (1 - s)
        - (1 - s) * (x : ℂ) ^ (-s) / (1 - s) ^ 2) x := h
  refine h2.congr_deriv ?_
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have : (x : ℂ) ^ (1 - s) = (x : ℂ) * (x : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hxc, Complex.cpow_one]
  rw [this]
  push_cast
  field_simp
  ring

theorem norm_Psharp_le (t : ℝ) : ∃ C : ℝ, ∀ x : ℝ, 0 < x →
    ‖Psharp (1 / 2 + (t : ℂ) * I) x‖ ≤ C * Real.sqrt x * (1 + |Real.log x|) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  refine ⟨1 / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2, fun x hx => ?_⟩
  have hnorm : ‖(x : ℂ) ^ (1 - s)‖ = Real.sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.sqrt_eq_rpow]
    congr 1
    simp [hs]; norm_num
  unfold Psharp
  calc ‖(Real.log x : ℂ) * (x : ℂ) ^ (1 - s) / (1 - s) - (x : ℂ) ^ (1 - s) / (1 - s) ^ 2‖
      ≤ ‖(Real.log x : ℂ) * (x : ℂ) ^ (1 - s) / (1 - s)‖ + ‖(x : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ :=
        norm_sub_le _ _
    _ = |Real.log x| * Real.sqrt x / ‖1 - s‖ + Real.sqrt x / ‖1 - s‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_div, norm_pow, hnorm, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (1 / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2) * Real.sqrt x * (1 + |Real.log x|) := by
      have e : (1 / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2) * Real.sqrt x * (1 + |Real.log x|)
          = (|Real.log x| * Real.sqrt x / ‖1 - s‖ + Real.sqrt x / ‖1 - s‖ ^ 2)
            + (Real.sqrt x / ‖1 - s‖ + |Real.log x| * Real.sqrt x / ‖1 - s‖ ^ 2) := by ring
      rw [e]
      have : 0 ≤ Real.sqrt x / ‖1 - s‖ + |Real.log x| * Real.sqrt x / ‖1 - s‖ ^ 2 := by positivity
      linarith

theorem TRL.integral_log_rpow_Ioi {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => x ^ (-(3 / 2) : ℝ) * Real.log x) (Set.Ioi a) ∧
    ∫ x in Set.Ioi a, x ^ (-(3 / 2) : ℝ) * Real.log x = (2 * Real.log a + 4) / Real.sqrt a := by
  set g : ℝ → ℝ := fun x => -((2 * Real.log x + 4) * x ^ (-(1 / 2) : ℝ)) with hg
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt g (x ^ (-(3 / 2) : ℝ) * Real.log x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos (ha.trans hx)
    have h1 := ((Real.hasDerivAt_log hx0.ne').const_mul 2).add_const 4
    have h2 := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2)) (Or.inl hx0.ne')
    have h3 := (h1.mul h2).neg
    refine h3.congr_deriv ?_
    have e1 : x ^ (-(1 / 2) - 1 : ℝ) = x ^ (-(3 / 2) : ℝ) := by norm_num
    have e2 : x ^ (-(1 / 2) : ℝ) = x ^ (-(3 / 2) : ℝ) * x := by
      rw [← Real.rpow_add_one hx0.ne']; norm_num
    rw [e1, e2]
    field_simp
    ring
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ x ^ (-(3 / 2) : ℝ) * Real.log x := by
    intro x hx
    have hx1 : 1 ≤ x := ha.trans (le_of_lt hx)
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx1)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have t1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have t2 : Tendsto (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have t3 := ((t1.const_mul 2).add (t2.const_mul 4)).neg
    simp only [mul_zero, add_zero, neg_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [hg]
    rw [Real.rpow_neg hx.le]
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  have ha0 : 0 < a := by linarith
  simp only [hg]
  rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow]
  field_simp
  ring

theorem norm_zeta0_remainders_le (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))
        * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1)‖ ≤ 2 / Real.sqrt N ∧
    ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))
        * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) * (-(Real.log x : ℂ))‖
      ≤ (Real.log N + 2) / Real.sqrt N := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  constructor
  · have h1 := ZetaBnd_aux1b N hN (σ := 1 / 2) (t := t) (by norm_num)
    have e : (N : ℝ) ^ (-(1 / 2) : ℝ) / (1 / 2) = 2 / Real.sqrt N := by
      rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
      field_simp
    rw [e] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [div_cpow_eq_cpow_neg]
    congr 2
    push_cast
    ring
  · obtain ⟨hint, hval⟩ := TRL.integral_log_rpow_Ioi hN0
    calc ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))
            * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) * (-(Real.log x : ℂ))‖
        ≤ ∫ x in Set.Ioi (N : ℝ), 1 / 2 * (x ^ (-(3 / 2) : ℝ) * Real.log x) := by
          refine norm_integral_le_of_norm_le (hint.const_mul (1 / 2)) ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
          have hx1 : (1 : ℝ) < x := lt_of_le_of_lt hN0 hx
          have hx0 : (0 : ℝ) < x := by linarith
          have ha : ‖(⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)‖ ≤ 1 / 2 := by
            have := ZetaSum_aux1_3 x
            have e : (⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by
              push_cast; ring
            rw [e, Complex.norm_real]
            exact this
          have hb : ‖(x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1)‖ = x ^ (-(3 / 2) : ℝ) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            congr 1
            simp; norm_num
          have hc : ‖-(Real.log x : ℂ)‖ = Real.log x := by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg hx1.le)]
          rw [norm_mul, norm_mul, hb, hc, mul_assoc]
          exact mul_le_mul_of_nonneg_right ha
            (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx1.le))
      _ = 1 / 2 * ((2 * Real.log N + 4) / Real.sqrt N) := by
          rw [integral_const_mul, hval]
      _ = (Real.log N + 2) / Real.sqrt N := by ring

theorem deriv_zeta_sharp_nat (t : ℝ) : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) + Asharp (1 / 2 + (t : ℂ) * I) N
        - Psharp (1 / 2 + (t : ℂ) * I) N‖
      ≤ C * (1 + Real.log N) / Real.sqrt N := by
  refine ⟨3 + 2 * ‖(1 / 2 + (t : ℂ) * I : ℂ)‖, fun N hN => ?_⟩
  obtain ⟨hI1, hI2⟩ := norm_zeta0_remainders_le t N hN
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : 0 < s.re := by simp [hs]
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hd : deriv riemannZeta s = ζ₀' N s := by
    rw [← DerivZeta0EqDerivZeta hN hre hne, (HasDerivAtZeta0 hN hre hne).deriv]
  have hA : Asharp s N = -∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * (Real.log n : ℂ) := by
    unfold Asharp
    rw [Nat.floor_natCast, ← Finset.sum_neg_distrib]
    have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
      intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.cpow_neg]; ring
    · intro n hn hn'
      have : n = 0 := by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc] at hn'; omega
      subst this; simp
  have key : deriv riemannZeta s + Asharp s N - Psharp s N
      = (Real.log N : ℂ) * (N : ℂ) ^ (-s) / 2
        + ((∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1))
          + s * ∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)
              * (-(Real.log x : ℂ))) := by
    rw [hd, hA]
    unfold ζ₀' Psharp
    rw [Complex.ofReal_natCast]
    ring
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN0
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hn1 : ‖(Real.log N : ℂ) * (N : ℂ) ^ (-s) / 2‖ = Real.log N / 2 / Real.sqrt N := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have : (-s).re = -(1 / 2 : ℝ) := by simp [hs]
    rw [this, Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
    simp only [Complex.norm_ofNat]
    field_simp
  rw [key]
  calc _ ≤ ‖(Real.log N : ℂ) * (N : ℂ) ^ (-s) / 2‖
        + (‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)‖
          + ‖s‖ * ‖∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) * (x : ℂ) ^ (-s - 1)
              * (-(Real.log x : ℂ))‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
        rw [norm_mul]
    _ ≤ Real.log N / 2 / Real.sqrt N + (2 / Real.sqrt N
          + ‖s‖ * ((Real.log N + 2) / Real.sqrt N)) := by
        rw [hn1]
        exact add_le_add le_rfl (add_le_add hI1 (mul_le_mul_of_nonneg_left hI2 (norm_nonneg _)))
    _ = (Real.log N / 2 + 2 + ‖s‖ * (Real.log N + 2)) / Real.sqrt N := by ring
    _ ≤ (3 + 2 * ‖s‖) * (1 + Real.log N) / Real.sqrt N := by
        apply div_le_div_of_nonneg_right _ hsq.le
        nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg s) hlogN]

theorem deriv_zeta_sharp (t : ℝ) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ‖deriv riemannZeta (1 / 2 + (t : ℂ) * I) + Asharp (1 / 2 + (t : ℂ) * I) x
        - Psharp (1 / 2 + (t : ℂ) * I) x‖
      ≤ C * (1 + Real.log x) / Real.sqrt x := by
  obtain ⟨C₀, hC₀⟩ := deriv_zeta_sharp_nat t
  refine ⟨2 * (|C₀| + 1), fun x hx => ?_⟩
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hx0 : 0 < x := by linarith
  have hN : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hA : Asharp s x = Asharp s N := by unfold Asharp; rw [Nat.floor_natCast]
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hP : ‖Psharp s x - Psharp s N‖ ≤ Real.log x / Real.sqrt N * ‖x - N‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ => Psharp s y)
      (s := Set.Icc (N : ℝ) x)
      (fun y hy => (hasDerivAt_Psharp hne (lt_of_lt_of_le hNpos hy.1)).hasDerivWithinAt) ?_
      (convex_Icc _ _) (Set.left_mem_Icc.mpr hNx) (Set.right_mem_Icc.mpr hNx)
    intro y hy
    have hy1 : 1 ≤ y := hN0.trans hy.1
    have hy0 : 0 < y := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1),
      Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have : (-s).re = -(1 / 2 : ℝ) := by simp [hs]
    rw [this, Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div₀ hlogx (Real.log_le_log hy0 hy.2) hsqN (Real.sqrt_le_sqrt hy.1)
  have hnat := hC₀ N hN
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log hNpos hNx
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN0
  have hxN' : ‖x - N‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h1 : ‖deriv riemannZeta s + Asharp s x - Psharp s x‖
      ≤ (|C₀| + 1) * (1 + Real.log x) / Real.sqrt N := by
    have e : deriv riemannZeta s + Asharp s x - Psharp s x
        = (deriv riemannZeta s + Asharp s N - Psharp s N) - (Psharp s x - Psharp s N) := by
      rw [hA]; ring
    rw [e]
    calc _ ≤ ‖deriv riemannZeta s + Asharp s N - Psharp s N‖ + ‖Psharp s x - Psharp s N‖ :=
          norm_sub_le _ _
      _ ≤ C₀ * (1 + Real.log N) / Real.sqrt N + Real.log x / Real.sqrt N * ‖x - N‖ :=
          add_le_add hnat hP
      _ ≤ |C₀| * (1 + Real.log x) / Real.sqrt N + Real.log x / Real.sqrt N * 1 := by
          apply add_le_add
          · apply div_le_div_of_nonneg_right _ hsqN.le
            calc C₀ * (1 + Real.log N) ≤ |C₀| * (1 + Real.log N) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
              _ ≤ |C₀| * (1 + Real.log x) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left hxN' (div_nonneg hlogx hsqN.le)
      _ ≤ (|C₀| + 1) * (1 + Real.log x) / Real.sqrt N := by
          rw [mul_one, ← add_div]
          apply div_le_div_of_nonneg_right _ hsqN.le
          nlinarith [abs_nonneg C₀]
  have hsq : Real.sqrt x ≤ 2 * Real.sqrt N := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hNpos.le]
    linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ hsqN hsqx]
  have hA0 : 0 ≤ (|C₀| + 1) * (1 + Real.log x) := by positivity
  calc (|C₀| + 1) * (1 + Real.log x) * Real.sqrt x
      ≤ (|C₀| + 1) * (1 + Real.log x) * (2 * Real.sqrt N) := mul_le_mul_of_nonneg_left hsq hA0
    _ = 2 * (|C₀| + 1) * (1 + Real.log x) * Real.sqrt N := by ring

theorem TRL.deriv_vcut_eq_zero_of_abs_lt_one {y : ℝ} (hy : |y| < 1) : deriv vcut y = 0 := by
  have h1 : vcut =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    have : {z : ℝ | |z| < 1} ∈ 𝓝 y := (isOpen_lt continuous_abs continuous_const).mem_nhds hy
    filter_upwards [this] with z hz
    exact vcut_of_abs_le_one (le_of_lt hz)
  rw [h1.deriv_eq, deriv_const]

theorem TRL.deriv_vcut_eq_zero_of_two_lt_abs {y : ℝ} (hy : 2 < |y|) : deriv vcut y = 0 := by
  have h1 : vcut =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    have : {z : ℝ | 2 < |z|} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_abs).mem_nhds hy
    filter_upwards [this] with z hz
    exact vcut_of_two_le_abs (le_of_lt hz)
  rw [h1.deriv_eq, deriv_const]

theorem TRL.deriv_vcut_scale_eq_zero {X : ℝ} (hX : 0 < X) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : μ < X ∨ 2 * X < μ) : deriv vcut (μ / X) = 0 := by
  rcases h with h | h
  · apply TRL.deriv_vcut_eq_zero_of_abs_lt_one
    rw [abs_of_nonneg (div_nonneg hμ hX.le), div_lt_one hX]
    exact h
  · apply TRL.deriv_vcut_eq_zero_of_two_lt_abs
    rw [abs_of_nonneg (div_nonneg hμ hX.le), lt_div_iff₀ hX]
    exact h

theorem TRL.continuous_deriv_vcut : Continuous (deriv vcut) :=
  (contDiff_vcut 1).continuous_deriv (by norm_num)

theorem TRL.hasDerivAt_vcut_scale (X μ : ℝ) :
    HasDerivAt (fun ν : ℝ => vcut (ν / X)) (deriv vcut (μ / X) / X) μ := by
  have h1 : HasDerivAt vcut (deriv vcut (μ / X)) (μ / X) :=
    ((contDiff_vcut 1).differentiable (by norm_num) (μ / X)).hasDerivAt
  have h2 : HasDerivAt (fun ν : ℝ => ν / X) (1 / X) μ := (hasDerivAt_id μ).div_const X
  have h3 := h1.comp μ h2
  refine h3.congr_deriv ?_
  ring

theorem TRL.continuous_deriv_vcut_scale (X : ℝ) :
    Continuous (fun μ : ℝ => deriv vcut (μ / X) / X) :=
  (TRL.continuous_deriv_vcut.comp (continuous_id.div_const X)).div_const X

theorem TRL.integrable_deriv_vcut_scale {X : ℝ} (hX : 0 < X) :
    Integrable (fun μ : ℝ => deriv vcut (μ / X) / X) := by
  refine (TRL.continuous_deriv_vcut_scale X).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * X)) (b := 2 * X)) fun μ hμ => ?_
  have h2 : 2 < |μ / X| := by
    rw [abs_div, abs_of_pos hX, lt_div_iff₀ hX]
    by_contra hcon
    exact hμ (abs_le.mp (not_lt.mp hcon))
  rw [TRL.deriv_vcut_eq_zero_of_two_lt_abs h2, zero_div]

theorem integral_deriv_vcut {X : ℝ} (hX : 0 < X) :
    ∫ μ in Set.Ioi (0 : ℝ), deriv vcut (μ / X) / X = -1 := by
  have hlim : Tendsto (fun μ : ℝ => vcut (μ / X)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * X)] with μ hμ
    symm
    apply vcut_of_two_le_abs
    rw [abs_of_nonneg (div_nonneg (by nlinarith) hX.le), le_div_iff₀ hX]
    exact hμ
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun μ _ => TRL.hasDerivAt_vcut_scale X μ)
    (TRL.integrable_deriv_vcut_scale hX).integrableOn hlim]
  rw [zero_div, vcut_of_abs_le_one (by simp)]
  norm_num

theorem integral_abs_deriv_vcut : ∃ C : ℝ, ∀ X : ℝ, 0 < X →
    (∀ μ : ℝ, 0 < μ → (μ < X ∨ 2 * X < μ) → deriv vcut (μ / X) = 0) ∧
    ∫ μ in Set.Ioi (0 : ℝ), |deriv vcut (μ / X) / X| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := deriv_vcut_bdd
  refine ⟨C₀, fun X hX => ⟨fun μ hμ h => TRL.deriv_vcut_scale_eq_zero hX hμ.le h, ?_⟩⟩
  have hsub : Set.Icc X (2 * X) ⊆ Set.Ioi (0 : ℝ) := fun μ hμ => lt_of_lt_of_le hX hμ.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
  · have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc X (2 * X))
      (f := fun μ : ℝ => |deriv vcut (μ / X) / X|) (C := C₀ / X)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun μ _ => by
        rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hX]
        exact div_le_div_of_nonneg_right (hC₀ _) hX.le)
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1
    have e : C₀ / X * (2 * X - X) = C₀ := by field_simp; ring
    rw [e] at h1
    exact (le_abs_self _).trans h1
  · intro μ hμ
    have hμ0 : 0 < μ := hμ.1
    have : μ < X ∨ 2 * X < μ := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hμ.2 ⟨hcon.1, hcon.2⟩
    rw [TRL.deriv_vcut_scale_eq_zero hX hμ0.le this, zero_div, abs_zero]

theorem Dtr_eq_integral {X : ℝ} (hX : 1 ≤ X) (s : ℂ) :
    Dtr X s = -∫ μ in Set.Ioi (0 : ℝ), Asharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ) := by
  have hX0 : 0 < X := by linarith
  set c : ℕ → ℂ := fun n => (Real.log n : ℂ) * (n : ℂ) ^ (-s) with hc
  set f : ℝ → ℂ := fun μ => ((vcut (μ / X) : ℝ) : ℂ) with hf
  have hfd : ∀ μ, HasDerivAt f ((deriv vcut (μ / X) / X : ℝ) : ℂ) μ := fun μ =>
    (TRL.hasDerivAt_vcut_scale X μ).ofReal_comp
  have hderiv : deriv f = fun μ => ((deriv vcut (μ / X) / X : ℝ) : ℂ) :=
    funext fun μ => (hfd μ).deriv
  have hc0 : c 0 = 0 := by simp [hc]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, c k = ∑ k ∈ Finset.Icc 1 n, c k := by
    intro n
    symm
    apply Finset.sum_subset
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      have : k = 0 := by rw [Finset.mem_Icc] at hk hk'; omega
      rw [this, hc0]
  have habel := sum_mul_eq_sub_integral_mul c (f := f) (b := 2 * X) (by positivity)
    (fun t _ => (hfd t).differentiableAt)
    (by rw [hderiv]; exact (TRL.integrable_deriv_vcut_scale hX0).ofReal.integrableOn)
  have hf2 : f (2 * X) = 0 := by
    simp only [hf]
    rw [vcut_of_two_le_abs, Complex.ofReal_zero]
    rw [mul_div_assoc, div_self hX0.ne', mul_one]
    simp
  rw [hf2, zero_mul, zero_sub] at habel
  have hD : Dtr X s = ∑ k ∈ Finset.Icc 0 ⌊2 * X⌋₊, f k * c k := by
    unfold Dtr Mrange
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 ⌊2 * X⌋₊)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hf, hc, dco]
      push_cast
      ring
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      have : k = 0 := by rw [Finset.mem_Icc] at hk hk'; omega
      rw [this, hc0, mul_zero]
  rw [hD, habel]
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) (2 * X) ⊆ Set.Ioi 0)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun μ _ => ?_
    simp only [hderiv]
    rw [hsum, mul_comm]
    rfl
  · intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ.1
    have : 2 * X < μ := by
      by_contra hcon
      exact hμ.2 ⟨hμ0, not_lt.mp hcon⟩
    rw [TRL.deriv_vcut_scale_eq_zero hX0 hμ0.le (Or.inr this), zero_div, Complex.ofReal_zero,
      mul_zero]

theorem TRL.integrableOn_Asharp_mul {X : ℝ} (hX : 0 < X) (s : ℂ) :
    IntegrableOn (fun μ : ℝ => Asharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have h1 := integrableOn_mul_sum_Icc (fun n : ℕ => (Real.log n : ℂ) * (n : ℂ) ^ (-s)) (m := 1)
    (a := 0) (b := 2 * X) le_rfl
    (g := fun μ : ℝ => ((deriv vcut (μ / X) / X : ℝ) : ℂ))
    (TRL.integrable_deriv_vcut_scale hX).ofReal.integrableOn
  have h2 : IntegrableOn (fun μ : ℝ => Asharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Icc 0 (2 * X)) := by
    refine h1.congr_fun (fun μ _ => ?_) measurableSet_Icc
    simp only [Asharp]
    rw [mul_comm]
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := hμ.1
  have : 2 * X < μ := by
    by_contra hcon
    exact hμ.2 ⟨hμ0.le, not_lt.mp hcon⟩
  rw [TRL.deriv_vcut_scale_eq_zero hX hμ0.le (Or.inr this), zero_div, Complex.ofReal_zero,
    mul_zero]

theorem TRL.integrableOn_Psharp_mul {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : s ≠ 1) :
    IntegrableOn (fun μ : ℝ => Psharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have h2 : IntegrableOn (fun μ : ℝ => Psharp s μ * ((deriv vcut (μ / X) / X : ℝ) : ℂ))
      (Set.Icc X (2 * X)) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.mul
    · intro μ hμ
      exact (hasDerivAt_Psharp hs (lt_of_lt_of_le hX hμ.1)).continuousAt.continuousWithinAt
    · exact (Complex.continuous_ofReal.comp (TRL.continuous_deriv_vcut_scale X)).continuousOn
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := hμ.1
  have : μ < X ∨ 2 * X < μ := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hμ.2 ⟨hcon.1, hcon.2⟩
  rw [TRL.deriv_vcut_scale_eq_zero hX hμ0.le this, zero_div, Complex.ofReal_zero, mul_zero]

theorem ptr_eq_integral {X : ℝ} (hX : 0 < X) (t : ℝ) :
    ptr X (1 / 2 + (t : ℂ) * I)
      = -∫ μ in Set.Ioi (0 : ℝ), Psharp (1 / 2 + (t : ℂ) * I) μ
          * ((deriv vcut (μ / X) / X : ℝ) : ℂ) := by
  obtain ⟨CP, hCP⟩ := norm_Psharp_le t
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : s.re < 1 := by simp [hs]; norm_num
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  set u : ℝ → ℂ := fun μ => Psharp s μ with hu
  set u' : ℝ → ℂ := fun μ => (Real.log μ : ℂ) * (μ : ℂ) ^ (-s) with hu'
  set v : ℝ → ℂ := fun μ => ((vcut (μ / X) : ℝ) : ℂ) with hv
  set v' : ℝ → ℂ := fun μ => ((deriv vcut (μ / X) / X : ℝ) : ℂ) with hv'
  have hud : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x hx => hasDerivAt_Psharp hne hx
  have hvd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x _ =>
    (TRL.hasDerivAt_vcut_scale X x).ofReal_comp
  have huv' : IntegrableOn (u * v') (Set.Ioi (0 : ℝ)) := TRL.integrableOn_Psharp_mul hX hne
  have hu'v : IntegrableOn (u' * v) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_ptr hX hre).congr_fun (fun μ _ => ?_) measurableSet_Ioi
    simp only [hu', hv, Pi.mul_apply]
    push_cast
    ring
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun μ : ℝ => CP * (Real.sqrt μ + |Real.log μ * μ ^ (1 / 2 : ℝ)|))
        (𝓝[>] 0) (𝓝 0) := by
      have t1 : Tendsto (fun μ : ℝ => Real.sqrt μ) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [Real.sqrt_zero] at this
      have t2 := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).abs
      have t3 := (t1.add t2).const_mul CP
      simpa using t3
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have h1 := hCP μ hμ0
    have hv1 : ‖v μ‖ ≤ 1 := by
      simp only [hv]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vcut_nonneg _)]
      exact vcut_le_one _
    calc ‖(u * v) μ‖ = ‖u μ‖ * ‖v μ‖ := by rw [Pi.mul_apply, norm_mul]
      _ ≤ ‖u μ‖ * 1 := mul_le_mul_of_nonneg_left hv1 (norm_nonneg _)
      _ ≤ CP * Real.sqrt μ * (1 + |Real.log μ|) := by rw [mul_one]; exact h1
      _ = CP * (Real.sqrt μ + |Real.log μ * μ ^ (1 / 2 : ℝ)|) := by
          rw [abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg μ)]
          ring
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * X)] with μ hμ
    have : vcut (μ / X) = 0 := by
      apply vcut_of_two_le_abs
      rw [abs_of_nonneg (div_nonneg (by nlinarith) hX.le), le_div_iff₀ hX]
      exact hμ
    simp only [Pi.mul_apply, hv, this, Complex.ofReal_zero, mul_zero]
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd huv' hu'v h_zero h_infty
  simp only [hu, hv'] at h
  rw [h, sub_zero, zero_sub, neg_neg]
  unfold ptr
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [hu', hv]
  push_cast
  ring

theorem trunc_limit_bound (t : ℝ) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    ‖(-Dtr X (1 / 2 + (t : ℂ) * I) + ptr X (1 / 2 + (t : ℂ) * I))
        - deriv riemannZeta (1 / 2 + (t : ℂ) * I)‖
      ≤ C * (1 + Real.log X) / Real.sqrt X := by
  obtain ⟨C₁, hC₁⟩ := deriv_zeta_sharp t
  obtain ⟨C₂, hC₂⟩ := integral_abs_deriv_vcut
  have hC₂0 : 0 ≤ C₂ :=
    (integral_nonneg fun μ => abs_nonneg _).trans (hC₂ 1 one_pos).2
  refine ⟨2 * |C₁| * C₂, fun X hX => ?_⟩
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  set g : ℝ → ℂ := fun μ => ((deriv vcut (μ / X) / X : ℝ) : ℂ) with hg
  have hgi : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    (TRL.integrable_deriv_vcut_scale hX0).ofReal.integrableOn
  have hAi := TRL.integrableOn_Asharp_mul hX0 s
  have hPi := TRL.integrableOn_Psharp_mul hX0 hne
  have hgint : ∫ μ in Set.Ioi (0 : ℝ), g μ = -1 := by
    simp only [hg]
    rw [integral_complex_ofReal, integral_deriv_vcut hX0]
    norm_num
  have key : (-Dtr X s + ptr X s) - deriv riemannZeta s
      = ∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ := by
    have e : ∀ μ : ℝ, (deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ
        = deriv riemannZeta s * g μ + Asharp s μ * g μ - Psharp s μ * g μ := fun μ => by ring
    simp only [e]
    have i1 : ∫ μ in Set.Ioi (0 : ℝ),
          (deriv riemannZeta s * g μ + Asharp s μ * g μ - Psharp s μ * g μ)
        = (∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s * g μ + Asharp s μ * g μ))
          - ∫ μ in Set.Ioi (0 : ℝ), Psharp s μ * g μ :=
      integral_sub ((hgi.const_mul _).add hAi) hPi
    have i2 : ∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s * g μ + Asharp s μ * g μ)
        = (∫ μ in Set.Ioi (0 : ℝ), deriv riemannZeta s * g μ)
          + ∫ μ in Set.Ioi (0 : ℝ), Asharp s μ * g μ :=
      integral_add (hgi.const_mul _) hAi
    have i3 : ∫ μ in Set.Ioi (0 : ℝ), deriv riemannZeta s * g μ
        = deriv riemannZeta s * ∫ μ in Set.Ioi (0 : ℝ), g μ := integral_const_mul _ _
    rw [i1, i2, i3, hgint, Dtr_eq_integral hX1 s, ptr_eq_integral hX0 t]
    ring
  rw [key]
  set K : ℝ := |C₁| * (1 + Real.log (2 * X)) / Real.sqrt X with hK
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ), ‖(deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ‖
      ≤ K * |deriv vcut (μ / X) / X| := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    rw [norm_mul]
    have hgn : ‖g μ‖ = |deriv vcut (μ / X) / X| := by
      simp only [hg]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hgn]
    by_cases hcase : μ < X ∨ 2 * X < μ
    · rw [TRL.deriv_vcut_scale_eq_zero hX0 hμ0.le hcase, zero_div, abs_zero, mul_zero, mul_zero]
    · rw [not_or, not_lt, not_lt] at hcase
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hμ1 : 1 ≤ μ := hX1.trans hcase.1
      refine (hC₁ μ hμ1).trans ?_
      have hsqμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
      have hlogμ : 0 ≤ Real.log μ := Real.log_nonneg hμ1
      calc C₁ * (1 + Real.log μ) / Real.sqrt μ
          ≤ |C₁| * (1 + Real.log (2 * X)) / Real.sqrt μ := by
            apply div_le_div_of_nonneg_right _ hsqμ.le
            calc C₁ * (1 + Real.log μ) ≤ |C₁| * (1 + Real.log μ) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
              _ ≤ |C₁| * (1 + Real.log (2 * X)) :=
                  mul_le_mul_of_nonneg_left
                    (by linarith [Real.log_le_log hμ0 hcase.2]) (abs_nonneg _)
        _ ≤ K := by
            rw [hK]
            exact div_le_div_of_nonneg_left (by positivity) hsqX (Real.sqrt_le_sqrt hcase.1)
  have habsint : IntegrableOn (fun μ : ℝ => |deriv vcut (μ / X) / X|) (Set.Ioi (0 : ℝ)) :=
    (TRL.integrable_deriv_vcut_scale hX0).abs.integrableOn
  calc ‖∫ μ in Set.Ioi (0 : ℝ), (deriv riemannZeta s + Asharp s μ - Psharp s μ) * g μ‖
      ≤ ∫ μ in Set.Ioi (0 : ℝ), K * |deriv vcut (μ / X) / X| :=
        norm_integral_le_of_norm_le (habsint.const_mul K)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
    _ = K * ∫ μ in Set.Ioi (0 : ℝ), |deriv vcut (μ / X) / X| := integral_const_mul _ _
    _ ≤ K * C₂ := mul_le_mul_of_nonneg_left (hC₂ X hX0).2 hK0
    _ ≤ 2 * |C₁| * C₂ * (1 + Real.log X) / Real.sqrt X := by
        rw [hK, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hsqX.le
        have hl : Real.log (2 * X) ≤ 1 + Real.log X := by
          rw [Real.log_mul (by norm_num) hX0.ne']
          linarith [Real.log_two_lt_d9]
        have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
        have h3 : 1 + Real.log (2 * X) ≤ 2 * (1 + Real.log X) := by linarith
        calc |C₁| * (1 + Real.log (2 * X)) * C₂
            ≤ |C₁| * (2 * (1 + Real.log X)) * C₂ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) hC₂0
          _ = 2 * |C₁| * C₂ * (1 + Real.log X) := by ring

theorem tendsto_trunc (t : ℝ) :
    Tendsto (fun X : ℝ => -Dtr X (1 / 2 + (t : ℂ) * I) + ptr X (1 / 2 + (t : ℂ) * I)) atTop
      (𝓝 (deriv riemannZeta (1 / 2 + (t : ℂ) * I))) := by
  obtain ⟨C, hC⟩ := trunc_limit_bound t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun X : ℝ => C * (1 + Real.log X) / Real.sqrt X) atTop (𝓝 0) := by
    have t1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have t2 : Tendsto (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have t3 := (t2.add t1).const_mul C
    simp only [add_zero, mul_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    field_simp
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 2).mono fun X hX => hC X hX) hlim

end BHB.Red
end
end Src_BHB_Red_Limit

section Src_BHB_Red_TruncMain

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real

noncomputable section

namespace BHB.Red

theorem Etr_le (A : ℕ) (hA : 2 ≤ A) : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
    ‖Etr X (1 / 2 + (t : ℂ) * I)‖ ≤ C * Real.sqrt X * Real.log X * ((1 + |t|) / X) ^ A := by
  obtain ⟨C, hC⟩ := trunc_diff_le A hA
  refine ⟨C, fun X hX t => ?_⟩
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have h1 := tendsto_trunc t
  rw [← hs] at h1
  have h2 : Tendsto (fun X' : ℝ => (Dtr X' s - ptr X' s) - (Dtr X s - ptr X s)) atTop
      (𝓝 (-(Etr X s))) := by
    have e1 : (fun X' : ℝ => (Dtr X' s - ptr X' s) - (Dtr X s - ptr X s))
        = fun X' : ℝ => -(-Dtr X' s + ptr X' s) - (Dtr X s - ptr X s) := by
      funext X'; ring
    have e2 : -(Etr X s) = -(deriv riemannZeta s) - (Dtr X s - ptr X s) := by
      unfold Etr; ring
    rw [e1, e2]
    exact h1.neg.sub tendsto_const_nhds
  have h4 := h2.norm
  rw [norm_neg] at h4
  exact le_of_tendsto h4 (Filter.eventually_atTop.mpr ⟨X, fun X' hX' => hC X hX X' hX' t⟩)

theorem Etr_poly : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ,
    ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ 2 := by
  obtain ⟨C, hC⟩ := Etr_le 2 le_rfl
  refine ⟨|C|, fun T hT t => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hX0 : 0 < Xtr T := by linarith
  have h := hC (Xtr T) hX t
  have hsq : Real.sqrt (Xtr T) ≤ Xtr T := by
    rw [Real.sqrt_le_left hX0.le]
    nlinarith
  have hlog : Real.log (Xtr T) ≤ Xtr T := by
    linarith [Real.log_le_sub_one_of_pos hX0]
  have hlog0 : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  have ht : 0 ≤ 1 + |t| := by positivity
  have hkey : Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [div_pow]
    have h5 : Real.sqrt (Xtr T) * Real.log (Xtr T) ≤ Xtr T ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hsq hlog hlog0 hX0.le
    calc Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) ^ 2 / Xtr T ^ 2)
        ≤ Xtr T ^ 2 * ((1 + |t|) ^ 2 / Xtr T ^ 2) := by gcongr
      _ = (1 + |t|) ^ 2 := by field_simp
  have hpos : 0 ≤ Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2 := by positivity
  calc ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
      ≤ C * Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2 := h
    _ = C * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2) := by ring
    _ ≤ |C| * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ ≤ |C| * (1 + |t|) ^ 2 := mul_le_mul_of_nonneg_left hkey (abs_nonneg C)

theorem Etr_small (b : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ t : ℝ, |t| ≤ T ^ (5 / 4 : ℝ) →
    ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖ ≤ C / T ^ b := by
  obtain ⟨C, hC⟩ := Etr_le (4 * b + 8) (by omega)
  refine ⟨|C| * (3 / 2 * 2 ^ (4 * b + 8)), fun T hT t ht => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hX0 : 0 < Xtr T := by linarith
  have h := hC (Xtr T) hX t
  have hsq : Real.sqrt (Xtr T) ≤ T := by
    rw [sqrt_Xtr hT0]
    calc T ^ (3 / 4 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T := Real.rpow_one T
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlog : Real.log (Xtr T) ≤ 3 / 2 * T := by
    rw [log_Xtr hT0]
    have : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
    linarith
  have hlogX0 : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  have h54 : (1 : ℝ) ≤ T ^ (5 / 4 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hratio : (1 + |t|) / Xtr T ≤ 2 * T ^ (-(1 / 4) : ℝ) := by
    rw [div_le_iff₀ hX0]
    have e : T ^ (-(1 / 4) : ℝ) * Xtr T = T ^ (5 / 4 : ℝ) := by
      unfold Xtr
      rw [← Real.rpow_add hT0]
      norm_num
    calc 1 + |t| ≤ 2 * T ^ (5 / 4 : ℝ) := by linarith
      _ = 2 * T ^ (-(1 / 4) : ℝ) * Xtr T := by rw [mul_assoc, e]
  have hratio0 : 0 ≤ (1 + |t|) / Xtr T := by positivity
  have hpow : ((1 + |t|) / Xtr T) ^ (4 * b + 8) ≤ 2 ^ (4 * b + 8) / T ^ (b + 2) := by
    have e : (T ^ (-(1 / 4) : ℝ)) ^ (4 * b + 8) = (T ^ (b + 2))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast T (b + 2),
        ← Real.rpow_neg hT0.le]
      congr 1
      push_cast
      ring
    calc ((1 + |t|) / Xtr T) ^ (4 * b + 8) ≤ (2 * T ^ (-(1 / 4) : ℝ)) ^ (4 * b + 8) :=
          pow_le_pow_left₀ hratio0 hratio _
      _ = 2 ^ (4 * b + 8) / T ^ (b + 2) := by rw [mul_pow, e, div_eq_mul_inv]
  have hTb : 0 < T ^ b := pow_pos hT0 b
  have hpos : 0 ≤ Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8) := by
    positivity
  have hkey : Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)
      ≤ 3 / 2 * 2 ^ (4 * b + 8) / T ^ b := by
    calc Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)
        ≤ T * (3 / 2 * T) * (2 ^ (4 * b + 8) / T ^ (b + 2)) := by gcongr
      _ = 3 / 2 * 2 ^ (4 * b + 8) / T ^ b := by
          have e2 : T ^ (b + 2) = T ^ b * T ^ 2 := pow_add T b 2
          rw [e2]
          field_simp
  calc ‖Etr (Xtr T) (1 / 2 + (t : ℂ) * I)‖
      ≤ C * Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8) := h
    _ = C * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)) := by ring
    _ ≤ |C| * (Real.sqrt (Xtr T) * Real.log (Xtr T) * ((1 + |t|) / Xtr T) ^ (4 * b + 8)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ ≤ |C| * (3 / 2 * 2 ^ (4 * b + 8) / T ^ b) := mul_le_mul_of_nonneg_left hkey (abs_nonneg C)
    _ = |C| * (3 / 2 * 2 ^ (4 * b + 8)) / T ^ b := by ring

end BHB.Red
end
end Src_BHB_Red_TruncMain

section Src_BHB_Red_Explicit

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Red

theorem Fpk_eq_Fx (w : Weight) {T : ℝ} (hT : 1 < T) (x : ℝ) :
    Fpk w T x = TMA.Kernel.Fx w.toHeightWeight T (-(Real.log x) / Real.log T) 1 := by
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  funext u
  unfold Fpk TMA.Kernel.Fx
  congr 2
  field_simp
  ring

theorem Fpk_contDiff (w : Weight) (T x : ℝ) : ContDiff ℝ 2 (Fpk w T x) := by
  unfold Fpk
  exact contDiff_const.mul (w.k_contDiff.comp (by fun_prop))

theorem Fpk_hasCompactSupport (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    HasCompactSupport (Fpk w T x) := by
  have key : ∀ u, Fpk w T x u ≠ 0 → |u| ≤ w.kappa / T + |Real.log x| := by
    intro u hu
    have hk : w.k (T * (u + Real.log x)) ≠ 0 := by
      intro h0; apply hu; unfold Fpk; rw [h0, mul_zero]
    have h1 := w.k_supp _ hk
    rw [abs_mul, abs_of_pos hT] at h1
    have h2 : |u + Real.log x| ≤ w.kappa / T := by
      rw [le_div_iff₀ hT]; linarith [mul_comm T |u + Real.log x|]
    calc |u| = |(u + Real.log x) - Real.log x| := by ring_nf
      _ ≤ |u + Real.log x| + |Real.log x| := abs_sub _ _
      _ ≤ _ := by linarith
  exact Zeta23.hasCompactSupport_of_support_subset_abs key

theorem paperFT_Fpk (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) (z : ℂ) :
    Zeta23.paperFT (Fpk w T x) z
      = cexp (-(I * z * (Real.log x : ℂ))) * Zeta23.paperFT w.k (z / T) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -Real.log x := ⟨_, rfl⟩
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ,
      G = fun v => (T : ℂ) * (w.k v * cexp (I * z * ((v / T + c : ℝ) : ℂ))) := ⟨_, rfl⟩
  have h1 : Zeta23.paperFT (Fpk w T x) z = ∫ u : ℝ, G (T * (u - c)) := by
    unfold Zeta23.paperFT Fpk
    congr 1; ext u
    simp only [hG]
    have h2 : T * (u - c) / T + c = u := by field_simp; ring
    have h3 : u - c = u + Real.log x := by rw [hc]; ring
    rw [h2, h3]; ring
  rw [h1, integral_sub_right_eq_self (fun u : ℝ => G (T * u)) c,
    Measure.integral_comp_mul_left G T, abs_of_pos (inv_pos.mpr hT)]
  simp only [hG]
  rw [Zeta23.integral_const_mul_C, Complex.real_smul, ← mul_assoc]
  have h4 : ((T⁻¹ : ℝ) : ℂ) * (T : ℂ) = 1 := by
    rw [Complex.ofReal_inv]; exact inv_mul_cancel₀ hT0
  rw [h4, one_mul]
  unfold Zeta23.paperFT
  rw [← Zeta23.integral_const_mul_C]
  congr 1; ext v
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [hc]
  push_cast
  field_simp
  ring

theorem zero_term_Fpk (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (Zeta23.zetaZeroConfig.mult ρ : ℂ) * Zeta23.paperFT (Fpk w T x) (Zeta23.gammaOf ρ)
      = (Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
          * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log x : ℂ))) := by
  have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  rw [TMA.Kernel.gammaOf_eq_im hRH hρ, paperFT_Fpk w hT]
  have h1 : (((ρ : ℂ).im : ℝ) : ℂ) / (T : ℂ) = (((ρ : ℂ).im / T : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, w.h_eq, Zeta23.zetaZeroConfig_mult]
  ring

theorem summable_Kx (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
        * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log x : ℂ)))) := by
  have h := (Zeta23.WeilEF.EF_lit_zetaZeroConfig (Fpk w T x) (Fpk_contDiff w T x)
    (Fpk_hasCompactSupport w hT x)).1
  exact h.congr (fun ρ => zero_term_Fpk hRH w hT x ρ)

theorem Kx_eq_literatureRHS (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Kx w.h T x = Zeta23.EF.literatureRHS (Fpk w T x) := by
  rw [← (Zeta23.WeilEF.EF_lit_zetaZeroConfig (Fpk w T x) (Fpk_contDiff w T x)
    (Fpk_hasCompactSupport w hT x)).2]
  unfold Kx
  exact tsum_congr (fun ρ => (zero_term_Fpk hRH w hT x ρ).symm)

theorem pole_Fpk (w : Weight) {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    Zeta23.paperFT (Fpk w T x) (I / 2) = Hc w (I / (2 * T)) * (Real.sqrt x : ℂ) ∧
    Zeta23.paperFT (Fpk w T x) (-I / 2) = Hc w (-I / (2 * T)) / (Real.sqrt x : ℂ) := by
  have hsq : (Real.sqrt x : ℂ) = cexp ((Real.log x : ℂ) / 2) := by
    have h1 : Real.sqrt x = Real.exp (Real.log x / 2) := by
      rw [Real.exp_half, Real.exp_log hx]
    rw [h1, Complex.ofReal_exp]
    push_cast; rfl
  have he1 : -(I * (I / 2) * (Real.log x : ℂ)) = (Real.log x : ℂ) / 2 := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (-(Real.log x : ℂ) / 2) * hI
  have he2 : -(I * (-I / 2) * (Real.log x : ℂ)) = -((Real.log x : ℂ) / 2) := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination ((Real.log x : ℂ) / 2) * hI
  have hz1 : I / 2 / (T : ℂ) = I / (2 * T) := by rw [div_div]
  have hz2 : -I / 2 / (T : ℂ) = -I / (2 * T) := by rw [div_div]
  constructor
  · rw [paperFT_Fpk w hT, he1, hz1, ← hsq]
    unfold Hc
    ring
  · rw [paperFT_Fpk w hT, he2, hz2, Complex.exp_neg, ← hsq]
    unfold Hc
    exact (div_eq_inv_mul _ _).symm

theorem gamma_Fpk (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (Fpk w T x) r * (Zeta23.EF.gammaBracket r : ℂ)
      = Gam w T x := by
  unfold Gam
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  show Zeta23.paperFT (Fpk w T x) r * (Zeta23.EF.gammaBracket r : ℂ)
    = (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
      * (Zeta23.EF.gammaBracket r : ℂ)
  have h1 : (r : ℂ) / (T : ℂ) = ((r / T : ℝ) : ℂ) := by push_cast; rfl
  rw [paperFT_Fpk w hT, h1, w.h_eq]
  ring

theorem Kx_eq (hRH : RiemannHypothesis) (w : Weight) {T x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    Kx w.h T x = Hc w (I / (2 * T)) * (Real.sqrt x : ℂ) + Hc w (-I / (2 * T)) / (Real.sqrt x : ℂ)
      - Pside w T x + Gam w T x := by
  rw [Kx_eq_literatureRHS hRH w hT x]
  unfold Zeta23.EF.literatureRHS
  rw [(pole_Fpk w hT hx).1, (pole_Fpk w hT hx).2, gamma_Fpk w hT x]
  rfl

theorem Pside_of_one_le (w : Weight) {T x : ℝ} (hT : 0 < T) (hκ : w.kappa < T * Real.log 2)
    (hx : 1 ≤ x) :
    Pside w T x = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
      * ((T : ℂ) * w.k (T * Real.log (x / n))) := by
  unfold Pside
  refine tsum_congr fun n => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : (Λ n : ℝ) = 0 := by
      interval_cases n
      · simp
      · exact ArithmeticFunction.vonMangoldt_apply_one
    rw [h0]; simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hx0 : 0 < x := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : Fpk w T x (Real.log n) = 0 := by
      unfold Fpk
      rw [TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
      have h3 : T * Real.log 2 ≤ T * (Real.log n + Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith) hT.le
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h2 : Fpk w T x (-Real.log n) = (T : ℂ) * w.k (T * Real.log (x / n)) := by
      unfold Fpk
      rw [Real.log_div hx0.ne' hn0.ne', neg_add_eq_sub]
    rw [h1, h2, zero_add]

theorem integrable_Gam (w : Weight) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    Integrable (fun r : ℝ => (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
      * (Zeta23.EF.gammaBracket r : ℂ)) := by
  have h := Zeta23.EF.integrable_paperFT_mul_mu (Fpk_contDiff w T x)
    (Fpk_hasCompactSupport w hT x) Zeta23.gammaFacts
  refine (h.const_mul (2 * π : ℂ)).congr (Filter.Eventually.of_forall fun r => ?_)
  show (2 * π : ℂ) * (Zeta23.paperFT (Fpk w T x) r * (Zeta23.mu r : ℂ))
    = (w.h (r / T) : ℂ) * cexp (-(I * (r : ℂ) * (Real.log x : ℂ)))
      * (Zeta23.EF.gammaBracket r : ℂ)
  have h1 : (r : ℂ) / (T : ℂ) = ((r / T : ℝ) : ℂ) := by push_cast; rfl
  rw [paperFT_Fpk w hT, h1, w.h_eq, TMA.Kernel.gammaBracket_eq_mu]
  push_cast; ring

theorem norm_Gam_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ x : ℝ, 2 ≤ x →
    ‖Gam w T x‖ ≤ C / T := by
  obtain ⟨Cg, hCg⟩ := w.gammaBound
  obtain ⟨CR, hCR0, hCR⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCg0 : 0 ≤ Cg := by
    have h := hCg 2 le_rfl 0
    have h1 : Cg / (1 + (0 : ℝ) ^ 2) = Cg := by norm_num
    rw [h1] at h
    exact (norm_nonneg _).trans h
  refine ⟨Cg / Real.log 2 ^ 2 + CR, max 2 (w.kappa / Real.log 2 + 1), fun T hT x hx => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hTκ : w.kappa < T * Real.log 2 := by
    have h1 : w.kappa / Real.log 2 + 1 ≤ T := (le_max_right _ _).trans hT
    have h2 : w.kappa / Real.log 2 < T := by linarith
    rwa [div_lt_iff₀ hlog2] at h2
  have hL : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hTlog : T * Real.log 2 ≤ T * Real.log x := mul_le_mul_of_nonneg_left hlogx hT0.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -(Real.log x) / Real.log T := ⟨_, rfl⟩
  have hA : TMA.Asc T σ * 1 = -(T * Real.log x) := by
    unfold TMA.Asc; rw [hσ]; field_simp
  rw [← gamma_Fpk w hT0 x, Fpk_eq_Fx w hT1 x, ← hσ,
    TMA.Kernel.gamma_split w.toHeightWeight hT0, hA]
  have hpk : TMA.packet w.k T σ 0 1 = 0 := by
    unfold TMA.packet
    rw [sub_zero, hA, neg_neg, TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [hpk, mul_zero, zero_add]
  have hk : ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ Cg / (1 + (-(T * Real.log x)) ^ 2) := hCg T hT2 _
  have hR := hCR T hT1.le (-(T * Real.log x))
  have hden : (T * Real.log 2) ^ 2 ≤ 1 + (-(T * Real.log x)) ^ 2 := by
    have h1 : (T * Real.log 2) ^ 2 ≤ (T * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hTlog 2
    have h2 : (-(T * Real.log x)) ^ 2 = (T * Real.log x) ^ 2 := by ring
    rw [h2]; linarith
  have hk' : ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ Cg / Real.log 2 ^ 2 / T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    calc T * ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
        ≤ T * (Cg / (1 + (-(T * Real.log x)) ^ 2)) := by gcongr
      _ ≤ T * (Cg / (T * Real.log 2) ^ 2) := by
          gcongr
      _ = Cg / Real.log 2 ^ 2 / T := by field_simp
  calc ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))
          + TMA.Kernel.Rterm w.toHeightWeight T (-(T * Real.log x))‖
      ≤ ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
          + ‖TMA.Kernel.Rterm w.toHeightWeight T (-(T * Real.log x))‖ := norm_add_le _ _
    _ ≤ Cg / Real.log 2 ^ 2 / T + CR / T := add_le_add hk' hR
    _ = (Cg / Real.log 2 ^ 2 + CR) / T := by ring

theorem zero_eq_half_add (hRH : RiemannHypothesis) (ρ : Zeta23.zetaZeroConfig.carrier) :
    (ρ : ℂ) = 1 / 2 + (((ρ : ℂ).im : ℝ) : ℂ) * I := by
  have hre := Zeta23.RH_implies_on_line hRH ρ.2
  apply Complex.ext <;> simp [hre]

theorem ofReal_cpow_neg_half_add {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    (x : ℂ) ^ (-(1 / 2 + (γ : ℂ) * I))
      = (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * cexp (-(I * (γ : ℂ) * (Real.log x : ℂ))) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsq : (((Real.sqrt x)⁻¹ : ℝ) : ℂ) = cexp (-((Real.log x : ℂ) / 2)) := by
    have h1 : (Real.sqrt x)⁻¹ = Real.exp (-(Real.log x / 2)) := by
      rw [Real.exp_neg, Real.exp_half, Real.exp_log hx]
    rw [h1, Complex.ofReal_exp]
    push_cast; rfl
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, hsq, ← Complex.exp_add]
  congr 1
  ring

theorem natCast_cpow_neg_zero (hRH : RiemannHypothesis) {N : ℕ} (hN : 1 ≤ N)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    (N : ℂ) ^ (-(ρ : ℂ)) = (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
      * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N : ℂ))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := ofReal_cpow_neg_half_add hN0 (ρ : ℂ).im
  rw [← zero_eq_half_add hRH ρ, Complex.ofReal_natCast] at h
  exact h

theorem zsum_natCast_cpow (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * (N : ℂ) ^ (-(ρ : ℂ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    zsum w.h T (fun s => (N : ℂ) ^ (-s)) = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * Kx w.h T N := by
  have hterm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℂ) * (N : ℂ) ^ (-(ρ : ℂ)) * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
            * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N : ℂ)))) := by
    intro ρ
    rw [natCast_cpow_neg_zero hRH hN ρ]
    ring
  constructor
  · exact ((summable_Kx hRH w hT N).mul_left _).congr (fun ρ => (hterm ρ).symm)
  · unfold zsum Kx
    rw [← tsum_mul_left]
    exact tsum_congr hterm

theorem zsum_cpow_mul_conj (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 0 < T) {N₁ N₂ : ℕ}
    (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℂ) * ((N₁ : ℂ) ^ (-(ρ : ℂ)) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(ρ : ℂ))))
        * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    zsum w.h T (fun s => (N₁ : ℂ) ^ (-s) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-s)))
      = (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ) * Kx w.h T ((N₁ : ℝ) / N₂) := by
  have hN1 : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have hN2 : (0 : ℝ) < N₂ := by exact_mod_cast h2
  have hterm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℂ) * ((N₁ : ℂ) ^ (-(ρ : ℂ)) * (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(ρ : ℂ))))
          * (w.h ((ρ : ℂ).im / T) : ℂ)
        = (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ)
          * ((Zeta23.zeroMult ρ : ℂ) * (w.h ((ρ : ℂ).im / T) : ℂ)
            * cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log ((N₁ : ℝ) / N₂) : ℂ)))) := by
    intro ρ
    have hconj : (starRingEnd ℂ) ((N₂ : ℂ) ^ (-(ρ : ℂ)))
        = (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ)
          * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N₂ : ℂ)) := by
      rw [natCast_cpow_neg_zero hRH h2 ρ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hexp : cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log ((N₁ : ℝ) / N₂) : ℂ)))
        = cexp (-(I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N₁ : ℂ)))
          * cexp (I * (((ρ : ℂ).im : ℝ) : ℂ) * (Real.log N₂ : ℂ)) := by
      rw [← Complex.exp_add, Real.log_div hN1.ne' hN2.ne']
      congr 1
      push_cast; ring
    have hsqrt : (((Real.sqrt ((N₁ : ℝ) * N₂))⁻¹ : ℝ) : ℂ)
        = (((Real.sqrt N₁)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ) := by
      rw [Real.sqrt_mul hN1.le, mul_inv]
      push_cast; rfl
    rw [natCast_cpow_neg_zero hRH h1 ρ, hconj, hexp, hsqrt]
    ring
  constructor
  · exact ((summable_Kx hRH w hT ((N₁ : ℝ) / N₂)).mul_left _).congr (fun ρ => (hterm ρ).symm)
  · unfold zsum Kx
    rw [← tsum_mul_left]
    exact tsum_congr hterm

end BHB.Red

end
end Src_BHB_Red_Explicit
