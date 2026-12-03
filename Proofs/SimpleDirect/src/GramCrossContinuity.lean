/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0. Generalizes the BHB.MTP.ZN and
   continuousOn_JJ_integrand proofs in Kristian Muri Knausgård's public Lean source
   knausgard-rh-localised-simple-71338 (Apache-2.0). -/
import GramCrossDiagonal
open Complex BHB.MTP BHB.MT BHB Distinct67
open scoped Nat Real ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
namespace FortyBoxGram.Native
theorem differentiableAt_crossSS (g h : FortyBoxMellin.Family) (y : ℝ) {ε α ν β w : ℂ} (h3 : 0 < (1 + ε + ν).re) :
    DifferentiableAt ℂ (fun ε => crossSS g h y ε α ν β w) ε := by
  unfold crossSS
  apply DifferentiableAt.fun_sum
  intro k₁ hk₁
  apply DifferentiableAt.fun_sum
  intro k₂ hk₂
  have hk₁0 : (k₁ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₁).1
    exact_mod_cast (show k₁ ≠ 0 by omega)
  have hk₂0 : (k₂ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₂).1
    exact_mod_cast (show k₂ ≠ 0 by omega)
  have d1 : DifferentiableAt ℂ (fun ε : ℂ => (k₁ : ℂ) ^ (-1 - (ε + w))) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₁0)
  have d2 : DifferentiableAt ℂ (fun ε : ℂ => (k₂ : ℂ) ^ (ε + w)) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₂0)
  have h3' : 0 < ((1 + ε) + ν).re := h3
  have d3 : DifferentiableAt ℂ (fun ε : ℂ => Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) ε :=
    DifferentiableAt.comp (g := Thq α ν β (k₂ / Nat.gcd k₁ k₂)) (f := fun ε : ℂ => 1 + ε) ε
      (ZN.differentiableAt_Thq _ h3') (by fun_prop)
  exact (differentiableAt_const _).fun_mul ((d1.fun_mul d2).fun_mul d3)

theorem continuousOn_cross_integrand (g h : FortyBoxMellin.Family) (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ContinuousOn (fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
          * crossSS g h (ymol θ T) ε α ν β ww) (sqBdy (4 * rhoT T)) := by
  refine ⟨Real.exp 1, fun T hT α ν β ww hα hν hβ _ => ?_⟩
  have hT1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  have hρ := rhoT_pos hT1
  have hρ50 : rhoT T ≤ 1 / 50 := by
    have e : rhoT T * Real.log T = 1 / 50 := by
      unfold rhoT
      field_simp
    nlinarith
  intro ε hε
  have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 6 * rhoT T := by
    have := norm_le_of_mem_sqBdy hε
    linarith
  obtain ⟨h2a, h2b, h3a, h3b, h4a, h4b⟩ := ZN.shift_bounds h4 h6 hα hν hβ
  have hre : ∀ z : ℂ, ‖z‖ ≤ 7 * rhoT T → 1 / 2 < (1 + z).re := by
    intro z hz
    have := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have n1 : ε ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 4) h4
  have n2 : ε + α ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h2a
  have n3 : ε + ν + β ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 2) h3a
  have n4 : ε + ν ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h4a
  have dz : ∀ g : ℂ → ℂ, DifferentiableAt ℂ g ε → g ε ≠ 1 →
      DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (g ε)) ε := fun g hg hne =>
    DifferentiableAt.comp (g := riemannZeta) (f := g) ε (differentiableAt_riemannZeta hne) hg
  have hz1 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε)) ε :=
    dz (fun ε => 1 + ε) (by fun_prop) (fun h0 => n1 (by linear_combination h0))
  have hz2 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + α)) ε :=
    dz (fun ε => 1 + ε + α) (by fun_prop) (fun h0 => n2 (by linear_combination h0))
  have hz3 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + ν + β)) ε :=
    dz (fun ε => 1 + ε + ν + β) (by fun_prop) (fun h0 => n3 (by linear_combination h0))
  have hz4 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + ν)) ε :=
    dz (fun ε => 1 + ε + ν) (by fun_prop) (fun h0 => n4 (by linear_combination h0))
  have hre4 : 1 / 2 < (1 + ε + ν).re := by
    rw [add_assoc]
    exact hre _ h4b
  have hz4' : riemannZeta (1 + ε + ν) ≠ 0 := BHB.riemannZeta_ne_zero_of_RH hRH hre4
  have hZ : DifferentiableAt ℂ (fun ε : ℂ => Zsh α ν β (1 + ε)) ε := by
    unfold Zsh
    exact ((hz1.fun_mul hz2).fun_mul hz3).fun_div hz4 hz4'
  have hre1 : 0 < (1 + ε).re := by
    have := hre ε (by linarith)
    linarith
  have hH : DifferentiableAt ℂ (fun ε : ℂ => Ht w.h (1 + ε)) ε :=
    DifferentiableAt.comp (g := Ht w.h) (f := fun ε : ℂ => 1 + ε) ε
      (Ht_differentiableAt w hre1) (by fun_prop)
  have hc0 : ((T / (2 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < T / (2 * π) := by positivity
    exact_mod_cast this.ne'
  have hc : DifferentiableAt ℂ (fun ε : ℂ => ((T / (2 * π) : ℝ) : ℂ) ^ ε) ε :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hc0)
  have hS : DifferentiableAt ℂ (fun ε : ℂ => crossSS g h (ymol θ T) ε α ν β ww) ε :=
    differentiableAt_crossSS g h (ymol θ T) (by linarith)
  exact (((hH.fun_mul hc).fun_mul hZ).fun_mul hS).continuousAt.continuousWithinAt

end FortyBoxGram.Native
end
