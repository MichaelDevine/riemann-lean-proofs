/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer026
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainTP_LeadInt

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace LI

theorem add_ne_zero_of_norm_lt {ε z : ℂ} (h : ‖z‖ < ‖ε‖) : ε + z ≠ 0 := by
  intro h0
  have e : ε = -z := by linear_combination h0
  rw [e, norm_neg] at h
  exact lt_irrefl _ h

end LI

theorem continuousOn_Glead_kernel {ρ : ℝ} (hρ : 0 < ρ) (ly L₀ : ℝ) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exp (x.1 * (L₀ : ℂ)) * (Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1
          * SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
  have hS : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
      SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := continuous_SSlead ly
  have hE : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => exp (x.1 * (L₀ : ℂ))) := by fun_prop
  have hZ : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1)
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
    unfold Zl
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hε, hp⟩ := hx
    obtain ⟨hα, hν, hβ, -⟩ := hp
    have h4 : 4 * ρ ≤ ‖x.1‖ := norm_ge_of_mem_sqBdy hε
    have hνβ : ‖x.2.2.1 + x.2.2.2.1‖ < ‖x.1‖ :=
      lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    have n1 : x.1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h4
      linarith
    have n2 : x.1 + x.2.1 ≠ 0 := LI.add_ne_zero_of_norm_lt (by linarith)
    have n3 : x.1 + x.2.2.1 + x.2.2.2.1 ≠ 0 := by
      rw [add_assoc]
      exact LI.add_ne_zero_of_norm_lt hνβ
    exact mul_ne_zero (mul_ne_zero n1 n2) n3
  exact hE.continuousOn.mul (hZ.mul hS.continuousOn)

theorem JJlead_eq (κ θ T : ℝ) :
    JJlead κ θ T = fun α ν β w => ((κ : ℂ) * (2 * π * I)⁻¹) * sqInt (4 * rhoT T) (fun ε =>
      exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β w)) := by
  funext α ν β w
  unfold JJlead
  ring

theorem polyCont_JJlead (κ θ : ℝ) {T : ℝ} (hT : 1 < T) : PolyCont (rhoT T) (JJlead κ θ T) := by
  have hρ := rhoT_pos hT
  rw [JJlead_eq]
  exact (polyCont_sqInt (by positivity)
    (continuousOn_Glead_kernel hρ (Real.log (ymol θ T)) (L0 T))).const_mul _

theorem DDc_JJlead (κ : ℝ) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 1 < T) :
    DDc (rhoT T) (JJlead κ θ T) = (κ : ℂ) * (leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ) := by
  have hρ := rhoT_pos hT
  have hr : (0 : ℝ) < 4 * rhoT T := by positivity
  have hly : 0 < Real.log (ymol θ T) := by
    rw [log_ymol (by linarith) θ]
    exact mul_pos hθ (Real.log_pos hT)
  rw [JJlead_eq, DDc_const_mul,
    DDc_sqInt hρ hr.le (continuousOn_Glead_kernel hρ (Real.log (ymol θ T)) (L0 T))]
  have e : sqInt (4 * rhoT T) (fun ε => DDc (rhoT T) (fun α ν β w =>
        exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β w)))
      = sqInt (4 * rhoT T) (fun ε => exp (ε * (L0 T : ℝ)) * Xi (Real.log (ymol θ T)) ε) := by
    apply sqInt_congr hr.le
    intro ε hε
    have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
    rw [DDc_const_mul, DDc_Glead hly hρ (by linarith)]
  rw [e, mul_assoc, sqInt_exp_Xi hr hly.ne']

end BHB.MTP
end
end Src_BHB_MainTP_LeadInt

section Src_BHB_MainTP_Main

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem leadPoly_approx {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    |leadPoly (L - c) (θ * L) - -(cP θ) / 2 * L ^ 3| ≤ K * L ^ 2 := by
  set a2 : ℝ := -(4 * c * 13 / (96 * θ)) - 3 * c / 12 + 38 * θ * c / 240 + 49 * θ ^ 2 * c / 288
    with ha2
  set a1 : ℝ := 6 * c ^ 2 * 13 / (96 * θ) + 3 * c ^ 2 / 12 - 19 * θ * c ^ 2 / 240 with ha1
  set a0 : ℝ := -(4 * c ^ 3 * 13 / (96 * θ)) - c ^ 3 / 12 with ha0
  set am : ℝ := c ^ 4 * 13 / (96 * θ) with ham
  refine ⟨|a2| + |a1| + |a0| + |am|, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have e : leadPoly (L - c) (θ * L) - -(cP θ) / 2 * L ^ 3 = a2 * L ^ 2 + a1 * L + a0 + am / L := by
    rw [← leadPoly_diag hθ.ne' hL0.ne']
    unfold leadPoly
    rw [ha2, ha1, ha0, ham]
    field_simp
    ring
  rw [e]
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have h1L2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hinv : 1 / L ≤ L ^ 2 := by
    rw [div_le_iff₀ hL0]
    nlinarith
  have b2 : |a2 * L ^ 2| = |a2| * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2)]
  have b1 : |a1 * L| ≤ |a1| * L ^ 2 := by
    rw [abs_mul, abs_of_pos hL0]
    exact mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
  have b0 : |a0| ≤ |a0| * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1L2 (abs_nonneg a0)
    linarith
  have bm : |am / L| ≤ |am| * L ^ 2 := by
    rw [abs_div, abs_of_pos hL0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  calc |a2 * L ^ 2 + a1 * L + a0 + am / L|
      ≤ |a2 * L ^ 2| + |a1 * L| + |a0| + |am / L| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ |a2| * L ^ 2 + |a1| * L ^ 2 + |a0| * L ^ 2 + |am| * L ^ 2 := by
        rw [b2]
        linarith
    _ = (|a2| + |a1| + |a0| + |am|) * L ^ 2 := by ring

theorem MainP_near (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C₁ η C₂ T₀ : ℝ, 0 < η ∧ 0 ≤ C₂ ∧ ∀ T ≥ T₀, 1 < T ∧
      ‖MainP w.h θ T - ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ))
          * ((w.kap1 : ℂ) * (leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ))‖
        ≤ 4 * (C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T)) / rhoT T ^ 3 := by
  obtain ⟨C₁, η, T₁, hη, h1⟩ := MainPsh_approx hRH w hθ hθ'
  obtain ⟨C₂, T₂, hC₂, h2⟩ := JJ_approx hRH w hθ hθ'
  refine ⟨C₁, η, C₂, max (max T₁ T₂) 2, hη, hC₂, ?_⟩
  intro T hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  refine ⟨hT3, ?_⟩
  have hT0 : 0 < T := by linarith
  have hρ := rhoT_pos hT3
  have hL : 0 < Real.log T := Real.log_pos hT3
  set c : ℂ := (-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ) with hc
  set Lead : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => c * JJlead w.kap1 θ T α ν β ww with hLead
  set Err : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => MainPsh w.h θ T α ν β ww - Lead α ν β ww
    with hErr
  have hcn : ‖c‖ = T / π := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    field_simp

  have hLeadc : PolyCont (rhoT T) Lead := (polyCont_JJlead w.kap1 θ hT3).const_mul c
  have hMc : PolyCont (rhoT T) (MainPsh w.h θ T) := polyCont_MainPsh w θ hT0 (rhoT T)
  have hErrc : PolyCont (rhoT T) Err := hMc.sub hLeadc

  have hE : ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖Err α ν β ww‖ ≤ C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T) := by
    intro α ν β ww hα hν hβ hww
    have a1 := h1 T hT1 α ν β ww hα hν hβ hww
    have a2 := h2 T hT2 α ν β ww hα hν hβ hww
    have e : Err α ν β ww
        = (MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww))
          + c * (JJ w.h θ T α ν β ww - JJlead w.kap1 θ T α ν β ww) := by
      rw [hErr, hLead, hc]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add a1 ?_)
    rw [norm_mul, hcn]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)

  have hsplit : MainPsh w.h θ T = fun α ν β ww => Lead α ν β ww + Err α ν β ww := by
    funext α ν β ww
    rw [hErr]
    ring
  have hDD : MainP w.h θ T = DDc (rhoT T) Lead + DDc (rhoT T) Err := by
    rw [MainP_eq_DDc w θ hT0 hρ]
    conv_lhs => rw [hsplit]
    exact DDc_add hρ hLeadc hErrc
  have hLeadv : DDc (rhoT T) Lead
      = c * ((w.kap1 : ℂ) * (leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ)) := by
    rw [hLead, DDc_const_mul, DDc_JJlead w.kap1 hθ hT3]
  rw [hDD, hLeadv, add_sub_cancel_left]
  exact norm_DDc_le hρ hE

end BHB.MTP

namespace BHB

open BHB.MT BHB.MTP

theorem MainP_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(MainP w.h θ T).re - cP θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C₁, η, C₂, T₁, hη, hC₂, h1⟩ := MainP_near hRH w hθ hθ'
  obtain ⟨K, hK, hKb⟩ := leadPoly_approx hθ (Real.log (2 * π))
  have hπ : (0 : ℝ) < π := Real.pi_pos

  set A : ℝ := (|w.kap1| * K + 500000 * C₂) / π with hA
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := (1000000 * |C₁| + 1) / δ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨max (max T₁ (Real.exp (2 * A / δ + 1))) (max (B ^ (1 / η)) 3), ?_⟩
  intro T hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (2 * A / δ + 1) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTB : B ^ (1 / η) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hT1', hmain⟩ := h1 T hT1
  set L : ℝ := Real.log T with hLdef
  have hL1 : 2 * A / δ + 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hTe
    rwa [Real.log_exp] at this
  have hLpos : 1 ≤ L := by
    have : 0 ≤ 2 * A / δ := by positivity
    linarith
  have hL0 : 0 < L := by linarith

  have hAL : A / L ≤ δ / 2 := by
    rw [div_le_iff₀ hL0]
    have h2 : 2 * A / δ ≤ L := by linarith
    rw [div_le_iff₀ hδ] at h2
    linarith

  have hTη : B ≤ T ^ η := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hTB hη.le
    rwa [← Real.rpow_mul hB0.le, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one] at h
  have hTηpos : 0 < T ^ η := Real.rpow_pos_of_pos hT0 η
  have hpow : T ^ (1 - η) = T / T ^ η := by
    rw [Real.rpow_sub hT0, Real.rpow_one]
  have hC1T : 1000000 * |C₁| * T ^ (1 - η) ≤ δ * T := by
    rw [hpow, ← mul_div_assoc, div_le_iff₀ hTηpos]
    have h3 : 1000000 * |C₁| ≤ δ * B := by
      rw [hB]
      field_simp
      linarith [abs_nonneg C₁]
    calc 1000000 * |C₁| * T ≤ δ * B * T := mul_le_mul_of_nonneg_right h3 hT0.le
      _ ≤ δ * T ^ η * T := by
          apply mul_le_mul_of_nonneg_right _ hT0.le
          exact mul_le_mul_of_nonneg_left hTη hδ.le
      _ = δ * T * T ^ η := by ring

  set X : ℂ := ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ))
    * ((w.kap1 : ℂ) * (leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ)) with hX
  have hXre : X.re = -(T / π) * (w.kap1 * leadPoly (L - Real.log (2 * π)) (θ * L)) := by
    have e : X = ((-2 * (T / (2 * π)) * (w.kap1 * leadPoly (L0 T) (Real.log (ymol θ T))) : ℝ) : ℂ) := by
      rw [hX]
      push_cast
      ring
    have e2 : (-2 * (T / (2 * π)) : ℝ) = -(T / π) := by
      field_simp
    rw [e, Complex.ofReal_re, L0_eq hT0, log_ymol hT0 θ, e2]
  have hlead : |X.re - cP θ * w.kap1 * T * L ^ 3 / (2 * π)| ≤ T / π * (|w.kap1| * (K * L ^ 2)) := by
    have e : X.re - cP θ * w.kap1 * T * L ^ 3 / (2 * π)
        = -(T / π) * (w.kap1 * (leadPoly (L - Real.log (2 * π)) (θ * L) - -(cP θ) / 2 * L ^ 3)) := by
      rw [hXre]
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < T / π), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hKb L hLpos) (abs_nonneg _)) (by positivity)

  have hρ3 : 4 * (C₁ * T ^ (1 - η) + T / π * (C₂ / L)) / rhoT T ^ 3
      = 500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2) := by
    unfold rhoT
    rw [← hLdef]
    field_simp
    ring
  have hre : |(MainP w.h θ T).re - X.re|
      ≤ 500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2) := by
    rw [← hρ3, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hmain
  have hTpow : 0 ≤ T ^ (1 - η) := Real.rpow_nonneg hT0.le _
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have h500 : 500000 * C₁ * T ^ (1 - η) * L ^ 3 ≤ δ / 2 * T * L ^ 3 := by
    have h4 : 500000 * C₁ * T ^ (1 - η) ≤ δ / 2 * T := by
      have : C₁ * T ^ (1 - η) ≤ |C₁| * T ^ (1 - η) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hTpow
      nlinarith
    exact mul_le_mul_of_nonneg_right h4 hL3

  have hTL2 : T / π * (|w.kap1| * (K * L ^ 2)) + T / π * (500000 * C₂ * L ^ 2)
      ≤ δ / 2 * T * L ^ 3 := by
    have e : T / π * (|w.kap1| * (K * L ^ 2)) + T / π * (500000 * C₂ * L ^ 2)
        = A / L * (T * L ^ 3) := by
      rw [hA]
      field_simp
    rw [e]
    calc A / L * (T * L ^ 3) ≤ δ / 2 * (T * L ^ 3) :=
          mul_le_mul_of_nonneg_right hAL (by positivity)
      _ = δ / 2 * T * L ^ 3 := by ring
  calc |(MainP w.h θ T).re - cP θ * w.kap1 * T * L ^ 3 / (2 * π)|
      ≤ |(MainP w.h θ T).re - X.re| + |X.re - cP θ * w.kap1 * T * L ^ 3 / (2 * π)| := by
        have e : (MainP w.h θ T).re - cP θ * w.kap1 * T * L ^ 3 / (2 * π)
            = ((MainP w.h θ T).re - X.re) + (X.re - cP θ * w.kap1 * T * L ^ 3 / (2 * π)) := by
          ring
        rw [e]
        exact abs_add_le _ _
    _ ≤ (500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2))
          + T / π * (|w.kap1| * (K * L ^ 2)) := add_le_add hre hlead
    _ ≤ δ / 2 * T * L ^ 3 + δ / 2 * T * L ^ 3 := by linarith
    _ = δ * T * L ^ 3 := by ring

end BHB

end
end Src_BHB_MainTP_Main

section Src_BHB_Full

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB

theorem remaining2_of_RH (hRH : RiemannHypothesis) : Remaining2 where
  mM := fun w _ hθ hθ' => M2inf_asymp hRH w hθ hθ'
  mP := fun w _ hθ hθ' => MainP_asymp hRH w hθ hθ'

theorem inputs_of_RH (hRH : RiemannHypothesis) : Inputs :=
  inputs_of_remaining hRH (remaining_of_remaining2 hRH (remaining2_of_RH hRH))

end BHB

end
end Src_BHB_Full

section Src_Distinct855_Pointwise

namespace Distinct855

noncomputable def phiPoly (x y s t fr fi : ℝ) : ℝ :=
  (4000961/10000000:ℝ)*1 +
    (-(861713/2000000):ℝ)*x +
    (-(1346279/10000000):ℝ)*(x^2+y^2) +
    (-(2245279/10000000):ℝ)*(x^2-y^2) +
    (1916423/10000000:ℝ)*(x*(x^2+y^2)) +
    (-(1187579/10000000):ℝ)*(x^2+y^2)^2 +
    (5305643/5000000:ℝ)*s +
    (-(1173537/2500000):ℝ)*(s^2+t^2) +
    (1861787/5000000:ℝ)*(x*s+y*t) +
    (1370837/10000000:ℝ)*((x^2-y^2)*s+2*x*y*t) +
    (1513847/2500000:ℝ)*fr +
    (2124877/10000000:ℝ)*(fr*x+fi*y) +
    (31291/400000:ℝ)*(fr*(x^2-y^2)+fi*(2*x*y)) +
    (-(2678627/5000000):ℝ)*(fr*s+fi*t) +
    (-(1528773/10000000):ℝ)*(fr^2+fi^2)

theorem simple_sos (x y s t fr fi : ℝ) :
    1 - phiPoly x y s t fr fi =
      (5999039/10000000:ℝ)*((1:ℝ)+(4308565/11998078:ℝ)*x+(-(5305643/5999039):ℝ)*s+(-(3027694/5999039):ℝ)*fr+(1461305/11998078:ℝ)*x^2+(-(61411909/449927925):ℝ)*y^2)^2 +
      (32554150948243/239961560000000:ℝ)*(x+(1043684173818/32554150948243:ℝ)*s+(595592811814/32554150948243:ℝ)*fr+(-(29289520212319/32554150948243):ℝ)*x^2+(-(4347699965272769/4883122642236450):ℝ)*y^2)^2 +
      (27699409/375000000:ℝ)*(y+(-(139634025/55398818):ℝ)*t+(-(159365775/110797636):ℝ)*fi+(326232231/443190544:ℝ)*x*y)^2 +
      (733998992815417/20346344342651875000:ℝ)*(s+(213455535931985/838855991789048:ℝ)*fr+(-(5599287150491547/23487967770093344):ℝ)*x^2+(-(376947203246139487/3523195165514001600):ℝ)*y^2)^2 +
      (81438214389/553988180000000:ℝ)*(t+(80411185847/162876428778:ℝ)*fi+(-(167069108531/651505715112):ℝ)*x*y)^2 +
      (96036579717805363/4194279958945240000000:ℝ)*(fr+(-(3429428930649331/29549716836247804):ℝ)*x^2+(-(235575436866500287/4432457525437170600):ℝ)*y^2)^2 +
      (835005992587/32575285755600000:ℝ)*(fi+(-(57532944521/513849841592):ℝ)*x*y)^2 +
      (11176459935589153161/295497168362478040000000:ℝ)*(x^2+(295134834878677007947/670587596135349189660:ℝ)*y^2)^2 +
      (5118182457780289/123323961982080000000:ℝ)*(x*y)^2 +
      (8204859226284493856830656251/281646790376846659657200000000000:ℝ)*(y^2)^2 := by
  unfold phiPoly
  ring

theorem le_one (x y s t fr fi : ℝ) : phiPoly x y s t fr fi ≤ 1 := by
  have h := simple_sos x y s t fr fi
  have h' : 0 ≤ (5999039/10000000:ℝ)*((1:ℝ)+(4308565/11998078:ℝ)*x+(-(5305643/5999039):ℝ)*s+(-(3027694/5999039):ℝ)*fr+(1461305/11998078:ℝ)*x^2+(-(61411909/449927925):ℝ)*y^2)^2 +
      (32554150948243/239961560000000:ℝ)*(x+(1043684173818/32554150948243:ℝ)*s+(595592811814/32554150948243:ℝ)*fr+(-(29289520212319/32554150948243):ℝ)*x^2+(-(4347699965272769/4883122642236450):ℝ)*y^2)^2 +
      (27699409/375000000:ℝ)*(y+(-(139634025/55398818):ℝ)*t+(-(159365775/110797636):ℝ)*fi+(326232231/443190544:ℝ)*x*y)^2 +
      (733998992815417/20346344342651875000:ℝ)*(s+(213455535931985/838855991789048:ℝ)*fr+(-(5599287150491547/23487967770093344):ℝ)*x^2+(-(376947203246139487/3523195165514001600):ℝ)*y^2)^2 +
      (81438214389/553988180000000:ℝ)*(t+(80411185847/162876428778:ℝ)*fi+(-(167069108531/651505715112):ℝ)*x*y)^2 +
      (96036579717805363/4194279958945240000000:ℝ)*(fr+(-(3429428930649331/29549716836247804):ℝ)*x^2+(-(235575436866500287/4432457525437170600):ℝ)*y^2)^2 +
      (835005992587/32575285755600000:ℝ)*(fi+(-(57532944521/513849841592):ℝ)*x*y)^2 +
      (11176459935589153161/295497168362478040000000:ℝ)*(x^2+(295134834878677007947/670587596135349189660:ℝ)*y^2)^2 +
      (5118182457780289/123323961982080000000:ℝ)*(x*y)^2 +
      (8204859226284493856830656251/281646790376846659657200000000000:ℝ)*(y^2)^2 := by positivity
  linarith

end Distinct855

end Src_Distinct855_Pointwise

section Src_FejerMultiplicity

noncomputable section
open Complex MeasureTheory Real Set Filter Topology Zeta23
open scoped BigOperators ComplexConjugate

namespace FejerMultiplicity

private abbrev profile := Taper.taperProfile_smoothstep

def band (L : ℝ) := Finset.Ioc 0 ⌊Real.exp L⌋₊

def probe (b T : ℝ) (ρ : ℂ) : ℂ :=
  ∑ n ∈ BHB.Krange b T,
    (((ArithmeticFunction.vonMangoldt n / Real.log T) *
      (1-Real.log n/(b*Real.log T))/b : ℝ) : ℂ) * (n : ℂ)^(-ρ)

theorem on_line_power {ρ : ℂ} (hr : ρ.re = 1/2) {n : ℕ} (hn : 0 < n) :
    (n : ℂ)^(-ρ) = ((Real.sqrt n)⁻¹ : ℝ) * Complex.exp (-I*ρ.im*(Real.log n : ℝ)) := by
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast hn
  have hnℂ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : -ρ = ((-(1/2 : ℝ) : ℝ) : ℂ) + (-I*(ρ.im : ℂ)) := by
    rw [← ρ.re_add_im, hr]
    simp
    ring
  rw [h, Complex.cpow_add _ _ hnℂ]
  have hpow : (n : ℂ)^((-(1/2 : ℝ) : ℝ) : ℂ) = ((Real.sqrt n)⁻¹ : ℝ) := by
    change ((n : ℝ) : ℂ)^_ = _
    rw [← Complex.ofReal_cpow hnℝ.le, Real.rpow_neg hnℝ.le, ← Real.sqrt_eq_rpow]
  rw [hpow, Complex.cpow_def_of_ne_zero hnℂ, ← Complex.natCast_log]
  congr 2
  ring

end FejerMultiplicity
end
end Src_FejerMultiplicity

section Src_FejerPrimeMoments

noncomputable section
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace FejerPrimeMoments

def coeff (X : ℝ) (n : ℕ) : ℝ :=
  TMA.lamCoeff n * (1-Real.log n/Real.log X) / Real.log X

def indices (X : ℝ) := Finset.Icc 2 ⌊X⌋₊

theorem integer_gap {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hne : n ≠ r) :
    1/((n:ℝ)+1) ≤ |Real.log n-Real.log r| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hgap := TMA.Packets.one_div_le_log_sub_log hn (Nat.lt_succ_self n)
    have hle := Real.log_le_log (show (0:ℝ) < n+1 by positivity)
      (show (n:ℝ)+1 ≤ r by exact_mod_cast h)
    push_cast at hgap
    linarith [neg_le_abs (Real.log n-Real.log r)]
  · have hgap := TMA.Packets.one_div_le_log_sub_log hr h
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hle : 1/((n:ℝ)+1) ≤ 1/n := by gcongr; linarith
    linarith [le_abs_self (Real.log n-Real.log r)]

theorem sample (w : TMA.HeightWeight) {T u : ℝ} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hT : 0 < T) (hκ : w.kappa*((n:ℝ)+1) < T)
    (hu : |u| = T*|Real.log n - Real.log r|) :
    w.k u = if n = r then w.k 0 else 0 := by
  split_ifs with h
  · subst r
    simp only [sub_self,abs_zero,mul_zero,abs_eq_zero] at hu
    rw [hu]
  · apply TMA.Kernel.k_eq_zero_of_lt
    rw [hu]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (integer_gap hn hr h) hT.le)
    rw [mul_one_div,lt_div_iff₀ (by positivity)]
    exact hκ

theorem sampled_K0 (w : TMA.HeightWeight) {T b : ℝ} (hT : 1 < T) (hb : 0 < b)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hκn : w.kappa*((n:ℝ)+1) < T) (hκm : w.kappa*((m:ℝ)+1) < T) :
    TMA.K0 w.k T b (TMA.lamOf T b n - TMA.lamOf T b m) =
      (Real.log (T/(2*π)):ℂ)*((T:ℂ)*(if n=m then w.k 0 else 0)) -
        ∑ k ∈ Finset.Icc 2 (TMA.Nmax T b), (TMA.lamCoeff k : ℂ)*
          ((T:ℂ)*(if n=m*k then w.k 0 else 0) +
           (T:ℂ)*(if m=n*k then w.k 0 else 0)) := by
  have hT₀ : 0 < T := by linarith
  have hL : b*Real.log T ≠ 0 := (mul_pos hb (Real.log_pos hT)).ne'
  unfold TMA.K0 TMA.packet
  congr 1
  · congr 2
    apply sample w hn hm hT₀ hκn
    unfold TMA.Asc TMA.lamOf
    rw [sub_zero, abs_neg, show T*(b*Real.log T)*(Real.log n/(b*Real.log T) -
        Real.log m/(b*Real.log T)) = T*(Real.log n-Real.log m) by field_simp [(Real.log_pos hT).ne',hb.ne']]
    rw [abs_mul,abs_of_pos hT₀]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk₀ : (k:ℝ) ≠ 0 := by positivity
    have hn₀ : (n:ℝ) ≠ 0 := by positivity
    have hm₀ : (m:ℝ) ≠ 0 := by positivity
    congr 1
    apply congrArg₂ (·+·)
    · congr 1
      apply sample w hn (Nat.mul_pos hm hk') hT₀ hκn
      simp only [TMA.Asc,TMA.lamOf,Nat.cast_mul,Real.log_mul hm₀ hk₀,abs_neg]
      rw [show T*(b*Real.log T)*(Real.log n/(b*Real.log T)-Real.log m/(b*Real.log T)-
          Real.log k/(b*Real.log T))=T*(Real.log n-(Real.log m+Real.log k)) by field_simp [(Real.log_pos hT).ne',hb.ne']; ring,
        abs_mul,abs_of_pos hT₀]
    · congr 1
      apply sample w hm (Nat.mul_pos hn hk') hT₀ hκm
      simp only [TMA.Asc,TMA.lamOf,Nat.cast_mul,Real.log_mul hn₀ hk₀,abs_neg,sub_neg_eq_add]
      rw [show T*(b*Real.log T)*(Real.log n/(b*Real.log T)-Real.log m/(b*Real.log T)+
          Real.log k/(b*Real.log T))=T*((Real.log n+Real.log k)-Real.log m) by field_simp [(Real.log_pos hT).ne',hb.ne']; ring,
        abs_mul,abs_of_pos hT₀,abs_sub_comm (Real.log m)]

theorem log_distance {n m : ℕ} {T : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hnT : (n:ℝ) ≤ T) (hmT : (m:ℝ) ≤ T) :
    |(n:ℝ)-m| ≤ T*|Real.log n-Real.log m| := by
  have ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : b ≤ T) :
      b-a ≤ T*(Real.log b-Real.log a) := by
    have hb := lt_of_lt_of_le ha hab
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne',inv_div] at h
    have hp := mul_le_mul_of_nonneg_right h hb.le
    have he : (1-a/b)*b = b-a := by field_simp
    rw [he] at hp
    exact hp.trans (by rw [mul_comm]; gcongr; exact sub_nonneg.mpr (Real.log_le_log ha hab))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases le_total (m:ℝ) n with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm' h))]
    exact ordered hm' h hnT
  · rw [abs_sub_comm,abs_sub_comm (Real.log n),
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn' h))]
    exact ordered hn' h hmT

def weight (k : ℤ) : ℝ := 1/(1+(k:ℝ)^2)

theorem weight_summable : Summable weight := by
  have hs := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  have hz : Summable (fun k : ℤ => if k=0 then (1:ℝ) else 0) := (hasSum_ite_eq 0 (1:ℝ)).summable
  apply Summable.of_nonneg_of_le (fun k => by unfold weight; positivity) _ (hz.add hs)
  intro k
  by_cases hk : k=0
  · simp [hk,weight]
  · simp only [weight,if_neg hk,zero_add]
    have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero h) (by linarith)

theorem weight_row (S : Finset ℕ) (m : ℕ) :
    ∑ n ∈ S, weight ((n:ℤ)-m) ≤ ∑' k : ℤ, weight k := by
  let e : ℕ ↪ ℤ := ⟨fun n => (n:ℤ)-m,fun a b h => by dsimp at h; omega⟩
  have h := weight_summable.sum_le_tsum (S.map e) (fun k _ => by unfold weight; positivity)
  rw [Finset.sum_map] at h
  exact h

theorem schur (S : Finset ℕ) (a : ℕ → ℝ) :
    ∑ n ∈ S, ∑ m ∈ S, |a n*a m| *weight ((n:ℤ)-m) ≤
      (∑' k : ℤ, weight k)*∑ n ∈ S, (a n)^2 := by
  have he (n m : ℕ) : weight ((n:ℤ)-m) = weight ((m:ℤ)-n) := by
    unfold weight; push_cast; ring
  let B (n m : ℕ) := a n^2*weight ((m:ℤ)-n)
  have hrow (n : ℕ) : ∑ m ∈ S, B n m ≤ a n^2*(∑' k : ℤ, weight k) := by
    simp only [B,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (weight_row S n) (sq_nonneg _)
  have hpt (n m : ℕ) :
      2*(|a n*a m| *weight ((n:ℤ)-m)) ≤ B n m + B m n := by
    dsimp [B]; rw [← he n m,abs_mul,← add_mul]
    have hm := mul_le_mul_of_nonneg_right
      (show 2*(|a n| *|a m|) ≤ a n^2+a m^2 by nlinarith [sq_abs (a n),sq_abs (a m),sq_nonneg (|a n| - |a m|)])
      (show 0 ≤ weight ((n:ℤ)-m) by unfold weight; positivity)
    linarith only [hm]
  have h := Finset.sum_le_sum (s := S) fun n _ => Finset.sum_le_sum (s := S) fun m _ => hpt n m
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun n m => B m n)] at h
  have hx := Finset.sum_le_sum (s := S) fun n _ => hrow n
  rw [← Finset.sum_mul,mul_comm] at hx
  linarith

theorem kernel_decay (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1) : ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, |x| ≤ 1 →
      ‖TMA.Kfull w.h T b x - TMA.K0 w.k T b x‖ ≤ C + T*(G/(1+(TMA.Asc T b*x)^2)) := by
  obtain ⟨G,hG⟩ := w.gammaBound
  obtain ⟨R,hR₀,hR⟩ := TMA.Kernel.norm_Rterm_le w
  let P := 2*(w.kappa*∫ u, ‖w.k u‖)
  have hi : 0 ≤ ∫ u, ‖w.k u‖ := integral_nonneg fun _ => norm_nonneg _
  have hP : 0 ≤ P := mul_nonneg (by norm_num) (mul_nonneg w.kappa_pos.le hi)
  refine ⟨2*P+R,max G 0,by positivity,le_max_right _ _,?_⟩
  have hl2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop w.kappa,
    eventually_ge_atTop (w.kappa/Real.log 2),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hκ hκ' hL
  rw [div_le_iff₀ hl2] at hκ'
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  intro x hx
  have h₁ := TMA.Kernel.norm_pole_le w hT₁ hκ hb.le hb' hx (ε := I/2) (by simp)
  have h₂ := TMA.Kernel.norm_pole_le w hT₁ hκ hb.le hb' hx (ε := -I/2) (by simp)
  have h₃ := hR T hT₁.le (TMA.Asc T b*x)
  have h_g := hG T hT (TMA.Asc T b*x)
  change ‖TMA.Kernel.komega w T (TMA.Asc T b*x)‖ ≤ _ at h_g
  have h₄ : ‖(T:ℂ)*TMA.Kernel.komega w T (TMA.Asc T b*x)‖ ≤
      T*(max G 0/(1+(TMA.Asc T b*x)^2)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT₀]
    exact mul_le_mul_of_nonneg_left (h_g.trans (by gcongr; exact le_max_left ..)) hT₀.le
  have hP' := div_le_self hP hL
  have hR' := div_le_self hR₀ hT₁.le
  change _ ≤ P/Real.log T at h₁ h₂
  rw [TMA.Kernel.E_eq hRH w hT₁ hκ' hb hx]
  exact norm_add₄_le.trans (by linarith only [h₁,h₂,h₃,h₄,hP',hR'])

theorem sampled_error (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1) : ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧
    ∀ᶠ T : ℝ in atTop, ∀ n ∈ BHB.Krange b T, ∀ m ∈ BHB.Krange b T,
      let x := TMA.lamOf T b n - TMA.lamOf T b m
      ‖TMA.Kfull w.h T b x - TMA.K0 w.k T b x‖ ≤ C + T*G*weight ((n:ℤ)-m) := by
  obtain ⟨C,G,hC,hG,h⟩ := kernel_decay hRH w hb hb'
  refine ⟨C,G,hC,hG,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with T hT hT₂
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hlen : T^b ≤ T := by
    calc _ ≤ T^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hb'
         _ = T := Real.rpow_one T
  have ht (n : ℕ) (hn : n ∈ BHB.Krange b T) : 0 < n ∧ (n:ℝ) ≤ T ∧ TMA.lamOf T b n ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
    have h₂' := (Nat.le_floor_iff (Real.rpow_nonneg hp.le b)).mp h₂
    have hln := Real.log_le_log (by linarith : 0 < (n:ℝ)) h₂'
    rw [Real.log_rpow hp] at hln
    exact ⟨h₁,h₂'.trans hlen,div_nonneg (Real.log_nonneg hn₁) (mul_pos hb hl).le,
      (div_le_one (mul_pos hb hl)).mpr hln⟩
  intro n hn m hm
  obtain ⟨hn₁,hnT,hnl,hnu⟩ := ht n hn
  obtain ⟨hm₁,hmT,hml,hmu⟩ := ht m hm
  let x := TMA.lamOf T b n - TMA.lamOf T b m
  have hx : |x| ≤ 1 := by dsimp [x]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hscale : TMA.Asc T b*x=T*(Real.log n - Real.log m) := by
    unfold x TMA.Asc TMA.lamOf
    field_simp [hb.ne',hl.ne']
  have hd := log_distance hn₁ hm₁ hnT hmT
  rw [← abs_of_pos hp,← abs_mul] at hd
  have hs := sq_le_sq.mpr hd
  apply (hT x hx).trans
  rw [hscale,mul_assoc]
  unfold weight
  push_cast
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hG (by positivity) (by linarith)

def polynomial (S : Finset ℕ) (a : ℕ → ℝ) (T b : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ S, (a n:ℂ)*TMA.phase T b z (TMA.lamOf T b n)

def gram (S : Finset ℕ) (a : ℕ → ℝ) (T b : ℝ) (K : ℝ → ℂ) : ℝ :=
  ∑ n ∈ S, ∑ m ∈ S, a n*a m*(K (TMA.lamOf T b n-TMA.lamOf T b m)).re

theorem phase_sub (T b : ℝ) (z : ℂ) (x y : ℝ) :
    TMA.phase T b z (x-y) = TMA.phase T b z x*(starRingEnd ℂ) (TMA.phase T b z y) := by
  unfold TMA.phase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem absolute_gram_error (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
    ∀ (S : Finset ℕ), S ⊆ BHB.Krange b T → ∀ a : ℕ → ℝ,
      (∑ n ∈ S, ∑ m ∈ S, |a n*a m| * ‖(TMA.Kfull w.h T b - TMA.K0 w.k T b)
        (TMA.lamOf T b n-TMA.lamOf T b m)‖) ≤
        D*T*∑ n ∈ S, a n^2 := by
  obtain ⟨C,G,hC,hG,h⟩ := sampled_error hRH w hb hb'
  let M := ∑' k : ℤ, weight k
  have hM : 0 ≤ M := tsum_nonneg fun k => by unfold weight; positivity
  refine ⟨C+G*M,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with T hT hT₂
  intro S hS a
  have hp : 0 ≤ T := by linarith
  have hcard : (S.card:ℝ) ≤ T := by
    have hcard := Finset.card_le_card hS
    simp only [BHB.Krange,BHB.ymol,Nat.card_Icc,Nat.add_sub_cancel] at hcard
    have hfloor := Nat.floor_le (Real.rpow_nonneg hp b)
    have hbT := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) hb'
    rw [Real.rpow_one] at hbT
    exact (Nat.cast_le.mpr hcard).trans (hfloor.trans hbT)
  have hpt (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S) :
      let x := TMA.lamOf T b n-TMA.lamOf T b m
      |a n*a m| * ‖(TMA.Kfull w.h T b - TMA.K0 w.k T b) x‖ ≤
        C*(|a n| *|a m|) + T*G*(|a n*a m| * weight ((n:ℤ)-m)) := by
    dsimp only [Pi.sub_apply]
    have h1 := mul_le_mul_of_nonneg_left (hT n (hS hn) m (hS hm))
      (abs_nonneg (a n*a m))
    simp only [abs_mul] at h1 ⊢
    linarith only [h1]
  have hf := Finset.sum_le_sum (s := S) fun n hn => Finset.sum_le_sum (s := S) fun m hm => hpt n hn m hm
  refine hf.trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => |a n|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,nsmul_eq_mul] at hcs
  have he : 0 ≤ ∑ n ∈ S, a n^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hcard he)) hC
  have h₂ := mul_le_mul_of_nonneg_left (schur S a) (mul_nonneg hp hG)
  dsimp [M]
  nlinarith only [h₁,h₂]

def divisorMass (K n m : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 K, TMA.lamCoeff k *
  ((if n=m*k then (1:ℝ) else 0) + (if m=n*k then 1 else 0))

theorem divisorMass_nonneg (K n m : ℕ) : 0 ≤ divisorMass K n m := by
  unfold divisorMass
  apply Finset.sum_nonneg
  intro k _
  have h : 0 ≤ TMA.lamCoeff k := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  split_ifs <;> positivity

theorem sampled_real (w : TMA.HeightWeight) {T b : ℝ} (hT : 1 < T) (hb : 0 < b)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hκn : w.kappa*((n:ℝ)+1) < T) (hκm : w.kappa*((m:ℝ)+1) < T) :
    (TMA.K0 w.k T b (TMA.lamOf T b n-TMA.lamOf T b m)).re =
       (if n=m then T*(w.kap1/(2*π))*Real.log (T/(2*π)) else 0)
       - T*(w.kap1/(2*π))*divisorMass (TMA.Nmax T b) n m := by
  rw [sampled_K0 w hT hb hn hm hκn hκm, TMA.T12.k_zero,Complex.sub_re,Complex.re_sum]
  congr 1
  · split_ifs
    · simp only [Complex.re_ofReal_mul,Complex.ofReal_re]; ring
    · simp
  · unfold divisorMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp only [Complex.re_ofReal_mul,Complex.ofReal_re,Complex.add_re,Complex.zero_re,mul_zero,zero_add,add_zero] <;> ring

theorem eventual_sample (w : TMA.HeightWeight) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ n ∈ BHB.Krange b T, w.kappa*((n:ℝ)+1) < T := by
  filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < 1-b)).eventually_gt_atTop (2*w.kappa),
    eventually_ge_atTop (2:ℝ)] with T hε hT
  have hp : 0 < T := by linarith
  have h₁ : 1 ≤ T^b := Real.one_le_rpow (by linarith) hb.le
  intro n hn
  have h₂ := (Nat.le_floor_iff (Real.rpow_nonneg hp.le b)).mp (Finset.mem_Icc.mp hn).2
  have h := mul_lt_mul_of_pos_right hε (Real.rpow_pos_of_pos hp b)
  rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1 ≤ 2*T^b) w.kappa_pos.le).trans_lt (by linarith)

end FejerPrimeMoments
end
end Src_FejerPrimeMoments

section Src_PrimePairDiagonal

open MeasureTheory Filter
open scoped BigOperators ArithmeticFunction Topology

noncomputable section

namespace PrimePairDiagonal

def through (r : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 ⌊T ^ r⌋₊,
    Λ n ^ 2 / n * f (Real.log n / Real.log T)) / Real.log T ^ 2

theorem through_limit (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) :
    Tendsto (through r f) atTop (𝓝 (∫ x in (0 : ℝ)..r, x * f x)) := by
  have hs : ContDiff ℝ 1 (fun y : ℝ => f (r*y)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  obtain ⟨C,hC⟩ := TMA.primeSum_asymp _ hs
  have hI : r^2 * (∫ y in (0:ℝ)..1, y*f (r*y)) = ∫ x in (0:ℝ)..r, x*f x := by
    have h := intervalIntegral.smul_integral_comp_mul_left
      (a := (0:ℝ)) (b := 1) (fun x : ℝ => x*f x) r
    simp only [smul_eq_mul, mul_zero, mul_one, mul_assoc, intervalIntegral.integral_const_mul] at h
    linear_combination h
  have hlim : Tendsto (fun T : ℝ => C*r / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hr).eventually_ge_atTop 2] with T hT hX
  have hT0 : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hb := hC (T^r) hX
  rw [Real.log_rpow hT0 r] at hb
  simp only [show ∀ z : ℝ, r*(z/(r*Real.log T))=z/Real.log T by
    intro z; field_simp] at hb
  rw [Real.norm_eq_abs, through, ← hI]
  have heq (a b : ℝ) : a / Real.log T ^ 2 - r^2*b =
      (a-(r*Real.log T)^2*b)/Real.log T^2 := by field_simp
  rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hL), div_le_iff₀ (sq_pos_of_pos hL)]
  exact hb.trans_eq (by field_simp)

end PrimePairDiagonal
end
end Src_PrimePairDiagonal

section Src_FejerBands

noncomputable section
open Complex Real Filter Topology MeasureTheory FejerPrimeMoments
open scoped BigOperators ArithmeticFunction

namespace FejerBands

def support (u v T : ℝ) : Finset ℕ :=
  indices (T^v) \ indices (T^u)

def partialSum (f : ℝ → ℝ) (b T : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ BHB.Krange b T, ((Λ n / Real.log T * f (Real.log n/Real.log T) : ℝ) : ℂ) * (n:ℂ)^(-z)

def value (f : ℝ → ℝ) (u v T : ℝ) (z : ℂ) : ℂ := partialSum f v T z - partialSum f u T z

private theorem split {b T : ℝ} (hT : 1 ≤ T) (hb : 0 ≤ b) :
    BHB.Krange b T = insert 1 (indices (T^b)) := by
  have hfloor : 1 ≤ ⌊T^b⌋₊ := (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) b)).mpr
    (by simpa using Real.one_le_rpow hT hb)
  ext n
  simp only [BHB.Krange,BHB.ymol,indices,Finset.mem_Icc,Finset.mem_insert]
  omega

def sharp (T : ℝ) (g : ℂ → ℝ) : ℝ :=
  ∑ z ∈ ThirdMoment.zerosFinset T (2*T), (Zeta23.zeroMult z:ℝ)*g z

end FejerBands
end
end Src_FejerBands

section Src_PrimeVariance

noncomputable section
open Complex Real Filter Topology MeasureTheory FejerPrimeMoments
open scoped BigOperators ArithmeticFunction

namespace PrimeVariance

theorem hermitian_at_zeros (hRH : RiemannHypothesis) (w : TMA.HeightWeight)
    {T : ℝ} (hT : 0 < T) (S U : Finset ℕ) (a b : ℕ → ℝ) :
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
      (polynomial S a T 1 z * (starRingEnd ℂ) (polynomial U b T 1 z)).re)
      (∑ n ∈ S, ∑ m ∈ U, a n*b m*(TMA.Kfull w.h T 1
        (TMA.lamOf T 1 n-TMA.lamOf T 1 m)).re) := by
  have h (n m : ℕ) := (Complex.hasSum_re (TMA.Kernel.summable_cw_phase hRH w hT 1
    (TMA.lamOf T 1 n-TMA.lamOf T 1 m)).hasSum).mul_left (a n*b m)
  have hsum := hasSum_sum (s := S) fun n _ => hasSum_sum (s := U) fun m _ => h n m
  convert hsum using 1 <;> try rfl
  funext z
  simp only [polynomial,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm (s := U) (t := S)]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [phase_sub]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem proper_power_error (X : ℝ) (f : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ n ∈ indices X, |f n| ≤ M) :
    |(∑ n ∈ indices X, Λ n^2/n*f n) -
      (∑ n ∈ (indices X).filter Nat.Prime, Λ n^2/n*f n)| ≤ M*1537 := by
  let d (n : ℕ) := Λ n*(Real.log n-Λ n)/n
  have hd (n : ℕ) : 0 ≤ d n := div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.mpr ArithmeticFunction.vonMangoldt_le_log)) (Nat.cast_nonneg _)
  have hpp {n : ℕ} (hn : ¬n.Prime) : Λ n^2/n ≤ d n := by
    by_cases hΛ : Λ n = 0
    · simp only [hΛ,zero_pow (by decide : 2≠0),zero_div]; exact hd _
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have h2 : 2 ≤ k := by
      by_contra! hl
      have : k=1 := by omega
      simp [this,hp] at hn
    have h₂ : (2:ℝ) ≤ k := by exact_mod_cast h2
    have h₀ : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
    unfold d
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k≠0),
      ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (Real.log p))]
  have heq := Finset.sum_filter_add_sum_filter_not (indices X) Nat.Prime (fun n => Λ n^2/n*f n)
  rw [show (∑ n ∈ indices X, Λ n^2/n*f n) - (∑ n ∈ (indices X).filter Nat.Prime, Λ n^2/n*f n) =
    ∑ n ∈ (indices X).filter (fun n => ¬ n.Prime), Λ n^2/n*f n by linarith only [heq]]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ (indices X).filter (fun n => ¬n.Prime), M*d n := by
      apply Finset.sum_le_sum
      intro n hn
      have hkn := Finset.mem_filter.mp hn
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Λ n^2/n),mul_comm M]
      exact mul_le_mul (hpp hkn.2) (hf n hkn.1) (abs_nonneg _) (hd n)
    _ ≤ ∑ n ∈ indices X, M*d n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun n _ _ => mul_nonneg hM (hd n))
    _ ≤ M*1537 := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hM
      rw [indices,← TMA.PrimeSum.sum_Ioc_zero_eq_sum_Icc_two d (by simp [d])]
      exact Zeta23.Cheb.defect_bounded_explicit X

theorem prime_diagonal_limit (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ Set.Icc 0 r, |f x| ≤ M) :
    Tendsto (fun T : ℝ => (∑ n ∈ (indices (T^r)).filter Nat.Prime,
      Λ n^2/n*f (Real.log n/Real.log T))/Real.log T^2) atTop (𝓝 (∫ x in (0:ℝ)..r, x*f x)) := by
  let P (T : ℝ) := (∑ n ∈ (indices (T^r)).filter Nat.Prime,
      Λ n^2/n*f (Real.log n/Real.log T))/Real.log T^2
  have he : Tendsto (fun T => PrimePairDiagonal.through r f T - P T) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      have h₀ : 0 < T := by linarith
      have hL := Real.log_pos hT
      have hbound := proper_power_error (T^r) (fun n => f (Real.log n/Real.log T)) hM
        (fun n hn => by
          have hkn := Finset.mem_Icc.mp hn
          have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hx := Real.log_le_log (by linarith) ((Nat.le_floor_iff (Real.rpow_nonneg h₀.le r)).mp hkn.2)
          rw [Real.log_rpow h₀] at hx
          exact hb _ ⟨div_nonneg (Real.log_nonneg hn₁) hL.le,(div_le_iff₀ hL).mpr hx⟩)
      simp only [Real.norm_eq_abs,PrimePairDiagonal.through,P,← sub_div,abs_div,
        abs_of_nonneg (sq_nonneg (Real.log T))]
      exact div_le_div_of_nonneg_right hbound (sq_nonneg _)
    · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).comp Real.tendsto_log_atTop)
  simpa only [sub_zero,sub_sub_cancel] using (PrimePairDiagonal.through_limit f hf hr).sub he

theorem sharp_majorized (w : TMA.HeightWeight) {T v : ℝ} (hT : 0 < T)
    (f g : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z) (hfg : ∀ z : Zeta23.zetaZeroConfig.carrier, f z ≤ g z)
    (hg : HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z*g z) v) :
    FejerBands.sharp T f ≤ v := by
  apply hasSum_le _ (BHB.Final.hasSum_window (fun z => (Zeta23.zeroMult z:ℝ)*f z) T (2*T)) hg
  intro z
  have hw := mul_nonneg (Nat.cast_nonneg (Zeta23.zeroMult z) : (0:ℝ) ≤ _) (w.h_nonneg (z.val.im/T))
  apply le_trans _ (mul_le_mul_of_nonneg_left (hfg z) hw)
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (w.h_ge_one _ ((one_le_div hT).mpr h.1.le) ((div_le_iff₀ hT).mpr h.2))) (hf _)
  · exact mul_nonneg hw (hf _)

end PrimeVariance
end
end Src_PrimeVariance

section Src_PairMoments_Basic

noncomputable section
open Complex Real Filter Topology FejerPrimeMoments
open scoped BigOperators ArithmeticFunction

namespace PairMoments

def kzero (w : TMA.HeightWeight) (T : ℝ) (n m : ℕ) : ℝ :=
  (if n = m then T*(w.kap1/(2*π))*Real.log (T/(2*π)) else 0) -
    T*(w.kap1/(2*π))*divisorMass (TMA.Nmax T 1) n m

theorem hermitian_two (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ (S S' : Finset ℕ), S ⊆ BHB.Krange s T → S' ⊆ BHB.Krange s T →
    ∀ a b : ℕ → ℝ, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
      (polynomial S a T 1 z * (starRingEnd ℂ) (polynomial S' b T 1 z)).re) v ∧
    |v - ∑ n ∈ S, ∑ m ∈ S', a n*b m*kzero w T n m| ≤ D*T*(∑ n ∈ S, a n^2 + ∑ m ∈ S', b m^2) := by
  obtain ⟨D,hD,h⟩ := absolute_gram_error hRH w (b := 1) zero_lt_one le_rfl
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [h,eventual_sample w hs hs',eventually_gt_atTop (1:ℝ)] with T he hκ hT
  intro S S' hS hS' a b
  have hT₀ : 0 < T := by linarith
  have hsub : BHB.Krange s T ⊆ BHB.Krange 1 T := Finset.Icc_subset_Icc_right
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le hs'.le))
  refine ⟨_,PrimeVariance.hermitian_at_zeros hRH w hT₀ S S' a b,?_⟩
  let J := S ∪ S'
  let e (n : ℕ) : ℝ := (if n ∈ S then |a n| else 0) + (if n ∈ S' then |b n| else 0)
  let X (n m : ℕ) : ℝ := ‖(TMA.Kfull w.h T 1 - TMA.K0 w.k T 1) (TMA.lamOf T 1 n-TMA.lamOf T 1 m)‖
  have hX (n m : ℕ) : 0 ≤ X n m := norm_nonneg _
  have he0 (n : ℕ) : 0 ≤ e n := by
    dsimp only [e]; split_ifs <;> positivity
  have hea (n : ℕ) (hn : n ∈ S) : |a n| ≤ e n := by
    dsimp only [e]; rw [if_pos hn]; split_ifs <;> linarith [abs_nonneg (b n)]
  have heb (n : ℕ) (hn : n ∈ S') : |b n| ≤ e n := by
    dsimp only [e]; rw [if_pos hn]; split_ifs <;> linarith [abs_nonneg (a n)]
  have hpt (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S') :
      |a n*b m*(TMA.Kfull w.h T 1 (TMA.lamOf T 1 n-TMA.lamOf T 1 m)).re - a n*b m*kzero w T n m| ≤
        |e n*e m| * X n m := by
    have hk := sampled_real w hT zero_lt_one (Finset.mem_Icc.mp (hS hn)).1
      (Finset.mem_Icc.mp (hS' hm)).1 (hκ _ (hS hn)) (hκ _ (hS' hm))
    rw [kzero,← hk,← mul_sub,← Complex.sub_re,abs_mul]
    apply mul_le_mul _ (Complex.abs_re_le_norm _) (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((hea n hn).trans (le_abs_self _)) ((heb m hm).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  have hsum : |(∑ n ∈ S, ∑ m ∈ S', a n*b m*(TMA.Kfull w.h T 1 (TMA.lamOf T 1 n-TMA.lamOf T 1 m)).re) -
      ∑ n ∈ S, ∑ m ∈ S', a n*b m*kzero w T n m| ≤ ∑ n ∈ J, ∑ m ∈ J, |e n*e m| * X n m := by
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ n ∈ S, ∑ m ∈ S', |e n*e m| * X n m :=
        Finset.sum_le_sum fun n hn => (Finset.abs_sum_le_sum_abs ..).trans
          (Finset.sum_le_sum fun m hm => hpt n hn m hm)
      _ ≤ ∑ n ∈ S, ∑ m ∈ J, |e n*e m| * X n m :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun m _ _ => mul_nonneg (abs_nonneg _) (hX n m))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun n _ _ => Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hX n m))
  have hJ : J ⊆ BHB.Krange 1 T := Finset.union_subset (hS.trans hsub) (hS'.trans hsub)
  have herr := he J hJ e
  have hen : ∑ n ∈ J, e n^2 ≤ 2*(∑ n ∈ S, a n^2 + ∑ m ∈ S', b m^2) := by
    have hpt2 (n : ℕ) : e n^2 ≤ 2*((if n ∈ S then a n^2 else 0) + (if n ∈ S' then b n^2 else 0)) := by
      dsimp only [e]
      split_ifs <;> nlinarith [sq_abs (a n),sq_abs (b n),sq_nonneg (|a n| - |b n|)]
    apply (Finset.sum_le_sum fun n _ => hpt2 n).trans_eq
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_ite_mem,
      Finset.union_inter_cancel_left,Finset.union_inter_cancel_right]
  have hDT : 0 ≤ D*T := mul_nonneg hD hT₀.le
  calc
    _ ≤ D*T*∑ n ∈ J, e n^2 := hsum.trans herr
    _ ≤ D*T*(2*(∑ n ∈ S, a n^2 + ∑ m ∈ S', b m^2)) := mul_le_mul_of_nonneg_left hen hDT
    _ = _ := by ring

def pairSet (S : Finset ℕ) : Finset ℕ := (S ×ˢ S).image (fun x => x.1*x.2)

def pairCoeff (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ (S ×ˢ S).filter (fun x => x.1*x.2 = n), a x.1*a x.2

theorem pair_sum (S : Finset ℕ) (a : ℕ → ℝ) (G : ℕ → ℝ) :
    ∑ n ∈ pairSet S, pairCoeff S a n*G n = ∑ p ∈ S, ∑ q ∈ S, a p*a q*G (p*q) := by
  have h : ∀ n ∈ pairSet S, pairCoeff S a n*G n =
      ∑ x ∈ (S ×ˢ S).filter (fun x => x.1*x.2 = n), a x.1*a x.2*G (x.1*x.2) := by
    intro n _
    rw [pairCoeff,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h,Finset.sum_fiberwise_of_maps_to (t := pairSet S) (g := fun x : ℕ × ℕ => x.1*x.2)
    (fun x hx => Finset.mem_image_of_mem _ hx),Finset.sum_product]

theorem pair_sum_complex (S : Finset ℕ) (a : ℕ → ℝ) (G : ℕ → ℂ) :
    ∑ n ∈ pairSet S, (pairCoeff S a n:ℂ)*G n = ∑ p ∈ S, ∑ q ∈ S, (a p:ℂ)*a q*G (p*q) := by
  have h : ∀ n ∈ pairSet S, (pairCoeff S a n:ℂ)*G n =
      ∑ x ∈ (S ×ˢ S).filter (fun x => x.1*x.2 = n), (a x.1:ℂ)*a x.2*G (x.1*x.2) := by
    intro n _
    rw [pairCoeff,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2,Complex.ofReal_mul]
  rw [Finset.sum_congr rfl h,Finset.sum_fiberwise_of_maps_to (t := pairSet S) (g := fun x : ℕ × ℕ => x.1*x.2)
    (fun x hx => Finset.mem_image_of_mem _ hx),Finset.sum_product]

theorem pair_double (S S' : Finset ℕ) (a c : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ pairSet S, ∑ m ∈ S', pairCoeff S a n*c m*F n m =
      ∑ p ∈ S, ∑ q ∈ S, a p*a q*∑ m ∈ S', c m*F (p*q) m := by
  rw [← pair_sum S a (fun n => ∑ m ∈ S', c m*F n m)]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem pair_quad (S : Finset ℕ) (a : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ pairSet S, ∑ m ∈ pairSet S, pairCoeff S a n*pairCoeff S a m*F n m =
      ∑ p ∈ S, ∑ q ∈ S, a p*a q*∑ r ∈ S, ∑ t ∈ S, a r*a t*F (p*q) (r*t) := by
  rw [pair_double]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [pair_sum S a (fun m => F (p*q) m)]

theorem phase_mul {T : ℝ} (z : ℂ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    TMA.phase T 1 z (TMA.lamOf T 1 (n*m)) =
      TMA.phase T 1 z (TMA.lamOf T 1 n)*TMA.phase T 1 z (TMA.lamOf T 1 m) := by
  unfold TMA.phase TMA.lamOf
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem pair_polynomial (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℝ) (T : ℝ) (z : ℂ) :
    polynomial (pairSet S) (pairCoeff S a) T 1 z = (polynomial S a T 1 z)^2 := by
  unfold polynomial
  rw [pair_sum_complex,sq,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [phase_mul z (hS p hp) (hS q hq)]
  ring

theorem omega_semi {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ArithmeticFunction.cardFactors (p*q) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]

theorem semi_eq_iff {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p*q = r*t ↔ (r = p ∧ t = q) ∨ (r = q ∧ t = p) := by
  constructor
  · intro h
    have hdvd : r ∣ p*q := ⟨t,h⟩
    rcases (Nat.Prime.dvd_mul hr).mp hdvd with hd | hd
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
      subst he
      exact Or.inl ⟨rfl,(Nat.eq_of_mul_eq_mul_left hr.pos h).symm⟩
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
      subst he
      exact Or.inr ⟨rfl,(Nat.eq_of_mul_eq_mul_left hr.pos (by rw [← h,mul_comm])).symm⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact mul_comm _ _

theorem semi_ne_mul {p q r t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hk : 2 ≤ k) : p*q ≠ r*t*k := by
  intro h
  have h₁ := omega_semi hp hq
  rw [h,ArithmeticFunction.cardFactors_mul (Nat.mul_ne_zero hr.ne_zero ht.ne_zero) (by omega),
    omega_semi hr ht] at h₁
  have h₂ := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < k by omega)
  omega

def rest (S' : Finset ℕ) (c : ℕ → ℝ) (K n : ℕ) : ℝ :=
  ∑ m ∈ S', c m*∑ k ∈ Finset.Icc 2 K, TMA.lamCoeff k*(if m = n*k then (1:ℝ) else 0)

end PairMoments
end
end Src_PairMoments_Basic

section Src_MultiplicityProbe

noncomputable section
open Filter
open scoped BigOperators Real

namespace MultiplicityProbe

abbrev theta : ℝ := 499/1000
abbrev width : ℝ := 99/100
abbrev slope : ℝ := 43/100
abbrev scale : ℝ := 5/12

def detector (T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * BHB.Bmol theta T s / (Real.log T : ℂ)

def probeThrough (b T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ BHB.Krange b T,
    (((ArithmeticFunction.vonMangoldt n / Real.log T) *
      (1-Real.log n/(width*Real.log T))/width : ℝ) : ℂ) * (n : ℂ)^(-s)

abbrev probe := probeThrough width
abbrev shortProbe := probeThrough (7/10)
def tail (T : ℝ) (s : ℂ) : ℂ := probe T s - shortProbe T s

def sq (z : ℂ) : ℝ := z.re^2+z.im^2

open Zeta23 in

abbrev count (T : ℝ) : ℝ := Zeta23.Ncount T (2*T)

private abbrev lam : ℝ := 143/1000
private abbrev ma : ℝ := 9493/12000

namespace Reflected

abbrev c : ℝ := 1219/2500
abbrev d : ℝ := 11/50
abbrev a : ℝ := 429/1000
abbrev h : ℝ := 999/1000

def value (z w : ℂ) : ℝ := 1-(c-2*d*w.re-a*z.re)^2-(-2*d*w.im-a*z.im)^2

end Reflected

namespace PrimePair

private abbrev center : ℝ := 59/50
private abbrev arch : ℝ := 100/99+1/100000
private abbrev coeff : ℝ := 1/(2*(2-center)^2)

def value (w : ℂ) : ℝ := 1-coeff*(arch-2*w.re-center)^2

abbrev Bin := Fin 12

def upper : Bin → ℚ :=
  ![7696339,7354570,6937915,6451720,5900500,5288140,
    4618050,3893318,3116915,2292210,1425221,549888]
def ratio (k : Bin) : ℚ := upper (Fin.rev k)/upper k
def step (k : Bin) : ℚ := ratio k -
  if k.val=0 then 0 else ratio ⟨k.val-1,by omega⟩

def pairWeight (i j : Bin) : ℚ :=
  1 - ∑ k : Bin, if k ≤ i ∧ j ≤ Fin.rev k then step k*ratio j else 0

theorem pairWeight_eq (i j : Bin) : pairWeight i j =
    if 11 ≤ i.val+j.val then 0 else 1-ratio i*ratio j := by
  revert i j
  decide +kernel

theorem support (i j : Bin) (hc : pairWeight i j ≠ 0) :
    (9*((i.val:ℚ)+11)/200)+(9*((j.val:ℚ)+11)/200) ≤ 36/25 := by
  have hh : ¬ 11 ≤ i.val+j.val := by
    intro h
    exact hc (by rw [pairWeight_eq, if_pos h])
  have hs : (i.val:ℚ)+(j.val:ℚ) ≤ 10 := by exact_mod_cast (show i.val+j.val ≤ 10 by omega)
  linarith

end PrimePair
end MultiplicityProbe
end
end Src_MultiplicityProbe

section Src_ShortProbe

noncomputable section
open Filter MultiplicityProbe
open scoped BigOperators

namespace ShortProbe

def band (u v T : ℝ) (z : ℂ) : ℂ := probeThrough v T z-probeThrough u T z

def Dyadic (κ : ℝ) : Prop := ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
  (κ-ε)*(Zeta23.Ncount T (2*T):ℝ) ≤ Zeta23.N0star T (2*T)

def Cumulative (κ : ℝ) : Prop := ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
  (κ-ε)*(Zeta23.Ncount 0 T:ℝ) ≤ Zeta23.N0star 0 T

theorem intervals {κ : ℝ} (h : ∀ᶠ T in atTop, κ*count T ≤ (Zeta23.N0star T (2*T):ℝ)) :
    Dyadic κ ∧ Cumulative κ := by
  have hd : Dyadic κ := by
    intro ε hε
    apply eventually_atTop.mp
    filter_upwards [h] with T hT
    change (κ-ε)*count T ≤ _
    linarith only [hT,mul_nonneg hε.le (show 0 ≤ count T from Nat.cast_nonneg _)]
  exact ⟨hd,Zeta23.cumulative_of_dyadic Zeta23.zetaSeam Zeta23.riemannVonMangoldt_zeta
    (fun _ _ _ => Zeta23.N0star_add' Zeta23.zetaSeam) hd⟩

namespace RealResidual

def value (a w : ℂ) : ℂ :=
  ⟨0.44238-0.530*w.re-0.398*a.re, -0.530*w.im-0.398*a.im⟩

abbrev lengthExponent : ℝ := 4999999/10000000

def mollified (T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s / (Real.log T : ℂ) * ∑ k ∈ BHB.Krange lengthExponent T,
    let y := BHB.ymol lengthExponent T
    let v := Real.log (y/k)/Real.log y
    (((ArithmeticFunction.moebius k : ℝ)*(1.78*v-0.78*v^2) : ℝ) : ℂ) * (k:ℂ)^(-s)

def shortPrimes (T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ (BHB.Krange lengthExponent T).filter Nat.Prime,
    let x := Real.log k/Real.log T
    ((x*(1-x/5-9*x^2/20) : ℝ) : ℂ)*(k:ℂ)^(-s)

def centerU : ℝ := -lengthExponent^2/2+lengthExponent^3/15+9*lengthExponent^4/80

def centerY : ℝ :=
  0.44238+0.530*0.999/6-0.398*(1/2+lengthExponent*(1/2+0.78/6))

end RealResidual
end ShortProbe
end
end Src_ShortProbe

section Src_ReflectedVariance

noncomputable section
open Complex Real Filter Topology MeasureTheory MultiplicityProbe FejerPrimeMoments ShortProbe
open scoped BigOperators

namespace ShortProbe
namespace RealResidual

def shortSet (T : ℝ) := (BHB.Krange lengthExponent T).filter Nat.Prime

def shortWeight (x : ℝ) := x*(1-x/5-9*x^2/20)

def shortCoeff (T : ℝ) (n : ℕ) :=
  shortWeight (Real.log n/Real.log T)*(Real.sqrt n)⁻¹

def profile (x : ℝ) := 1-x/5-9*x^2/20

def energyU : ℝ :=
  let t := lengthExponent
  t^2/2-2*t^3/15-(43/50)*t^4/4+(9/50)*t^5/5+(81/400)*t^6/6

theorem short_indices (T : ℝ) :
    shortSet T = (indices (T^lengthExponent)).filter Nat.Prime := by
  ext n
  simp only [shortSet,Finset.mem_filter,indices,BHB.Krange,BHB.ymol,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_,h⟩,hp⟩; exact ⟨⟨hp.two_le,h⟩,hp⟩
  · rintro ⟨⟨_,h⟩,hp⟩; exact ⟨⟨hp.one_le,h⟩,hp⟩

theorem profile_bounds {x : ℝ} (hx : x ∈ Set.Icc 0 lengthExponent) :
    profile x ∈ Set.Icc 0 1 := by
  have hx₀ := hx.1
  have hx₁ : x ≤ 1 := hx.2.trans (by norm_num [lengthExponent])
  have hu : x^2 ≤ 1 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
  unfold profile
  constructor <;> nlinarith [sq_nonneg x]

theorem short_coeff_limits :
    Tendsto (fun T => (∑ n ∈ shortSet T, shortCoeff T n*TMA.lamCoeff n)/Real.log T) atTop (𝓝 (-centerU)) ∧
    Tendsto (fun T => ∑ n ∈ shortSet T, shortCoeff T n^2) atTop (𝓝 energyU) := by
  have hprofile : ContDiff ℝ 1 profile := by unfold profile; fun_prop
  have hlo := PrimeVariance.prime_diagonal_limit profile hprofile (r := lengthExponent)
    (by norm_num [lengthExponent]) zero_le_one (fun x hx => by
      rw [abs_of_nonneg (profile_bounds hx).1]; exact (profile_bounds hx).2)
  have hhi := PrimeVariance.prime_diagonal_limit (fun x => profile x^2) (hprofile.pow 2)
    (r := lengthExponent) (by norm_num [lengthExponent]) zero_le_one (fun x hx => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact (pow_le_pow_left₀ (profile_bounds hx).1
        (profile_bounds hx).2 2).trans_eq (one_pow _))
  have hI : (∫ x in (0:ℝ)..lengthExponent, x*profile x) = -centerU := by
    let F := fun x : ℝ => x^2/2-x^3/15-9*x^4/80
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := lengthExponent) (f := F)
      (f' := fun x => x*profile x) (fun x _ => by
        convert! ((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 15)).sub
          (((hasDerivAt_pow 4 x).const_mul 9).div_const 80)) using 1
        dsimp [F,profile]
        ring)
      ((continuous_id.mul hprofile.continuous).intervalIntegrable ..)
    rw [h]; dsimp [F,centerU]; ring
  have hJ : (∫ x in (0:ℝ)..lengthExponent, x*profile x^2) = energyU := by
    let F := fun x : ℝ => x^2/2-2*x^3/15-(43/50)*x^4/4+(9/50)*x^5/5+(81/400)*x^6/6
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := lengthExponent) (f := F)
      (f' := fun x => x*profile x^2) (fun x _ => by
        convert! ((((((hasDerivAt_pow 2 x).div_const 2).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 15)).sub
          (((hasDerivAt_pow 4 x).const_mul (43/50)).div_const 4)).add
          (((hasDerivAt_pow 5 x).const_mul (9/50)).div_const 5)).add
          (((hasDerivAt_pow 6 x).const_mul (81/400)).div_const 6)) using 1
        dsimp [F,profile]
        ring)
      ((continuous_id.mul (hprofile.continuous.pow 2)).intervalIntegrable ..)
    simpa [energyU,F] using h
  rw [hI] at hlo
  rw [hJ] at hhi
  have ham (T : ℝ) {n : ℕ} (hp : n.Prime) :
      shortCoeff T n=TMA.lamCoeff n*profile (Real.log n/Real.log T)/Real.log T := by
    simp only [shortCoeff,shortWeight,profile,TMA.lamCoeff,ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  have hs (n : ℕ) : TMA.lamCoeff n^2=ArithmeticFunction.vonMangoldt n^2/n := by
    simp [TMA.lamCoeff,div_pow,Real.sq_sqrt]
  constructor
  · apply hlo.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    rw [← short_indices,Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_filter.mp hn).2
    rw [ham T hp,← hs]
    ring
  · apply hhi.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    rw [← short_indices,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_filter.mp hn).2
    rw [ham T hp,← hs]
    ring

theorem short_on_line {T : ℝ} (hT : 1 < T) {z : ℂ} (hz : z.re=1/2) :
    (starRingEnd ℂ) (shortPrimes T z) = polynomial (shortSet T) (shortCoeff T) T 1 z := by
  unfold shortPrimes polynomial shortSet
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnp := (Finset.mem_filter.mp hn).2.pos
  rw [FejerMultiplicity.on_line_power hz hnp,map_mul,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,← Complex.exp_conj]
  have hp : TMA.phase T 1 z (TMA.lamOf T 1 n) =
      Complex.exp ((starRingEnd ℂ) (-I*(z.im:ℂ)*(Real.log n:ℂ))) := by
    unfold TMA.phase TMA.lamOf
    congr 1
    simp only [map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal]
    push_cast
    field_simp [(Real.log_pos hT).ne']
  rw [hp,← mul_assoc]
  congr 1
  simp only [shortCoeff,shortWeight,Complex.ofReal_mul]

end RealResidual
end ShortProbe
end
end Src_ReflectedVariance

section Src_ReflectedPrincipal

noncomputable section
open Real MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

namespace ReflectedPrincipal

def below (x : ℝ) := Finset.Ioc 0 ⌊x⌋₊

def partialSum (f : ℕ → ℝ) (x : ℝ) := ∑ n ∈ below x, f n

private theorem mem_below {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ below x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  simp only [below,Finset.mem_Ioc,Nat.le_floor_iff hx]

private theorem extend {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hzx : z ≤ x) (u : ℕ → ℝ) :
    (∑ n ∈ below z, u n) = ∑ n ∈ below x, if (n:ℝ) ≤ z then u n else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter,mem_below hx,mem_below hz]
  exact ⟨fun h => ⟨⟨h.1,h.2.trans hzx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

private theorem row (f g : ℕ → ℝ) {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (hzx : z ≤ x) :
    (∑ d ∈ below z, f d*partialSum g (x/d)) =
      ∑ d ∈ below x, ∑ m ∈ below x,
        if (d:ℝ) ≤ z ∧ (d:ℝ)*m ≤ x then f d*g m else 0 := by
  rw [extend hx.le hz hzx]
  apply Finset.sum_congr rfl
  intro d hd
  have hn := ((mem_below hx.le).mp hd).1
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast hn
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hn
  by_cases hdz : (d:ℝ) ≤ z
  · simp only [hdz,true_and,partialSum,if_true]
    rw [extend hx.le (div_nonneg hx.le hdpos.le) (div_le_self hx.le hd1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : (m:ℝ) ≤ x/d
    · have ht : (d:ℝ)*m ≤ x := by simpa only [mul_comm] using (le_div_iff₀ hdpos).mp h
      simp [h,ht]
    · have ht : ¬(d:ℝ)*m ≤ x := by simpa only [le_div_iff₀ hdpos,mul_comm (m:ℝ) d] using h
      simp [h,ht]
  · simp [hdz]

theorem hyperbola (f g : ArithmeticFunction ℝ) {x z : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x) :
    partialSum (fun n => (f*g : ArithmeticFunction ℝ) n) x = (∑ d ∈ below z, f d*partialSum g (x/d)) +
      ∑ m ∈ below (x/z), g m*(partialSum f (x/m)-partialSum f z) := by
  have hx : 0 < x := by linarith
  have hzpos : 0 < z := by linarith
  have hY := div_nonneg hx.le hzpos.le
  have hYx := div_le_self hx.le hz
  have hall : partialSum (fun n => (f*g : ArithmeticFunction ℝ) n) x = ∑ d ∈ below x, ∑ m ∈ below x,
      if (d:ℝ)*m ≤ x then f d*g m else 0 := by
    unfold partialSum below
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter,Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro m _
    simp only [Nat.le_floor_iff hx.le,Nat.cast_mul]
  rw [hall,row f g hx hzpos.le hzx]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [row g f hx hY hYx]
  have hrect (m : ℕ) : g m*partialSum f z =
      ∑ d ∈ below x, if (d:ℝ) ≤ z then g m*f d else 0 := by
    rw [partialSum,extend hx.le hzpos.le hzx,Finset.mul_sum]
    simp_rw [mul_ite,mul_zero]
  have hrectangle : (∑ m ∈ below (x/z), g m*partialSum f z) =
      ∑ m ∈ below x, ∑ d ∈ below x, if (m:ℝ) ≤ x/z ∧ (d:ℝ) ≤ z then g m*f d else 0 := by
    rw [extend hx.le hY hYx]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : (m:ℝ) ≤ x/z <;> simp [hm,hrect]
  rw [hrectangle]
  rw [Finset.sum_comm (s:=below x) (t:=below x) (f:=fun m d =>
    if (m:ℝ) ≤ x/z ∧ (m:ℝ)*d ≤ x then g m*f d else 0)]
  rw [Finset.sum_comm (s:=below x) (t:=below x) (f:=fun m d =>
    if (m:ℝ) ≤ x/z ∧ (d:ℝ) ≤ z then g m*f d else 0)]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast ((mem_below hx.le).mp hd).1
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast ((mem_below hx.le).mp hm).1
  simp only [mul_comm (g m) (f d),mul_comm (m:ℝ) d,le_div_iff₀ hzpos]
  by_cases hd' : (d:ℝ) ≤ z <;> by_cases hm' : (m:ℝ)*z ≤ x
  · have hdm : (d:ℝ)*m ≤ x := (mul_comm (d:ℝ) m) ▸ (mul_le_mul_of_nonneg_left hd' hmpos.le).trans hm'
    simp [hd',hm',hdm]
  · simp [hd',hm']
  · simp [hd',hm']
  · have hdm : ¬(d:ℝ)*m ≤ x := by nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hd')) hmpos]
    simp [hd',hm',hdm]

private def logPrim (x : ℝ) := x*Real.log x-x

private theorem logPrim_increment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)*Real.log a ≤ logPrim b-logPrim a ∧ logPrim b-logPrim a ≤ (b-a)*Real.log b := by
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [Real.log_div ha.ne' hb.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hb.ne',mul_one] at hu
  rw [Real.log_div hb.ne' ha.ne',mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at hl
  unfold logPrim
  constructor <;> linarith only [hl,hu]

private theorem log_nat_sum (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (∑ i ∈ Finset.Ioc 0 n, Real.log i)-logPrim n-1 ∧
    (∑ i ∈ Finset.Ioc 0 n, Real.log i)-logPrim n-1 ≤ Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [logPrim]
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h := logPrim_increment hn' (show 0 < (n:ℝ)+1 by positivity)
    rw [Finset.sum_Ioc_succ_top (by omega : 0≤n),Nat.cast_succ]
    constructor <;> linarith only [h.1,h.2,ih.1,ih.2]

theorem log_sum {x : ℝ} (hx : 1 ≤ x) :
    |partialSum (fun n => Real.log n) x-(x*Real.log x-x)| ≤ 1+Real.log x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have h := log_nat_sum n hn
  have hd := logPrim_increment hn₀ (show 0 < x by linarith)
  have hlx := Real.log_nonneg hx
  have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  change |(∑ i ∈ Finset.Ioc 0 n, Real.log i)-logPrim x| ≤ _
  rw [abs_le]
  constructor <;> nlinarith only [h.1,h.2,hd.1,hd.2,Real.log_le_log hn₀ hnx,
    mul_nonneg (sub_nonneg.mpr hnx) hln,mul_nonneg (sub_nonneg.mpr hxn.le) hlx]

private theorem count_below {x : ℝ} (hx : 0 ≤ x) : ((below x).card:ℝ) ≤ x := by
  simpa [below] using Nat.floor_le hx

private def mob (n : ℕ) : ℝ := μ n

private theorem mob_moment {C : ℝ} (hC : BHB.MT.MobiusHyp C) {x z : ℝ}
    (hz : 1 ≤ z) (hzx : z ≤ x) :
    |(∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d))-1| ≤
       C*z^(-(1/32):ℝ)*(1025+Real.log x) := by
  have hi : Finset.Icc 1 ⌊z⌋₊ = below z := Finset.Icc_succ_left_eq_Ioc ..
  have hc := hC.2 1 le_rfl z hz
  have he := BHB.MT.MO.mobius_moment_explicit hC (d:=1) le_rfl hz
    (G:=id) contDiff_id (B:=0) (by simp)
  simp only [BHB.mobiusF_one,mul_one,Nat.totient_one,Nat.cast_one,div_one,
    add_zero,id_eq,Nat.coprime_one_right_eq_true,
    Finset.filter_true,hi] at he
  simp only [BHB.mobiusF_one,mul_one] at hc
  have hM : BHB.MT.Mcop 1 z = ∑ d ∈ below z, mob d/d := by simp [BHB.MT.Mcop,mob,hi]
  let E := (∑ d ∈ below z, mob d/d*Real.log d)-(-1+Real.log z*BHB.MT.Mcop 1 z)
  have hE : |E| ≤ 1024*C*z^(-(1/32):ℝ) := by simpa [E,mob] using he
  have hmain : (∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d))-1 =
      (Real.log x-1-Real.log z)*BHB.MT.Mcop 1 z-E := by
    dsimp [E]; rw [hM]
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  have hlog := Real.log_nonneg hz
  have hlogx := Real.log_le_log (by linarith : 0 < z) hzx
  have ha : |Real.log x-1-Real.log z| ≤ 1+Real.log x := by rw [abs_le]; constructor <;> linarith
  rw [hmain]
  apply (abs_sub ..).trans
  rw [abs_mul]
  calc
    _ ≤ (1+Real.log x)*(C*z^(-(1/32):ℝ))+1024*C*z^(-(1/32):ℝ) :=
      add_le_add (mul_le_mul ha hc (abs_nonneg _) (by linarith)) hE
    _ = _ := by ring

private theorem mob_head {x z : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x) :
    |(∑ d ∈ below z, mob d*partialSum (fun i => Real.log i) (x/d)) -
      x*(∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d))| ≤ z*(1+Real.log x) := by
  have hx := hz.trans hzx
  have hxpos : 0 < x := by linarith
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ below z, (1+Real.log x) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd₀,hdz⟩ := (mem_below (by linarith : 0 ≤ z)).mp hd
      have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd₀
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd₀
      have he := log_sum ((one_le_div hdpos).mpr (hdz.trans hzx))
      have hm : |mob d| ≤ 1 := by unfold mob; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
      have hlog := Real.log_le_log (div_pos hxpos hdpos) (div_le_self hxpos.le hd1)
      have hid : mob d*partialSum (fun i => Real.log i) (x/d)-
          x*(mob d/d*(Real.log x-1-Real.log d)) =
          mob d*(partialSum (fun i => Real.log i) (x/d)-(x/d*Real.log (x/d)-x/d)) := by
        rw [Real.log_div hxpos.ne' hdpos.ne']; ring
      rw [hid,abs_mul]
      simpa only [one_mul] using mul_le_mul hm (he.trans (by linarith : 1+Real.log (x/d) ≤ 1+Real.log x))
        (abs_nonneg _) zero_le_one
    _ = ((below z).card:ℝ)*(1+Real.log x) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (by linarith)) (by linarith [Real.log_nonneg hx])

private theorem mob_tail {C x z : ℝ} (hC : 0 < C)
    (hM : ∀ u : ℝ, 1 ≤ u → |partialSum mob u| ≤ C*u^(1-1/32:ℝ))
    (hz : 1 ≤ z) (hzx : z ≤ x) :
    |∑ m ∈ below (x/z), Real.log m*(partialSum mob (x/m)-partialSum mob z)| ≤
      (x/z)*(Real.log x*(2*C*x^(1-1/32:ℝ))) := by
  have hx := hz.trans hzx
  have hxpos : 0 < x := by linarith
  have hzpos : 0 < z := by linarith
  have hpow {u : ℝ} (hu : 1 ≤ u) (hux : u ≤ x) :
      |partialSum mob u| ≤ C*x^(1-1/32:ℝ) := (hM u hu).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hux (by norm_num)) hC.le)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _m ∈ below (x/z), Real.log x*(2*C*x^(1-1/32:ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm₀,hmx⟩ := (mem_below (div_nonneg hxpos.le hzpos.le)).mp hm
      have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm₀
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm₀
      have hmle := hmx.trans (div_le_self hxpos.le hz)
      have ht := hpow ((one_le_div hmpos).mpr hmle) (div_le_self hxpos.le hm1)
      have hs := hpow hz hzx
      rw [abs_mul,abs_of_nonneg (Real.log_nonneg hm1)]
      exact mul_le_mul (Real.log_le_log hmpos hmle)
        ((abs_sub ..).trans (by linarith only [ht,hs])) (abs_nonneg _) (Real.log_nonneg hx)
    _ = ((below (x/z)).card:ℝ)*(Real.log x*(2*C*x^(1-1/32:ℝ))) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (div_nonneg hxpos.le hzpos.le))
      (by positivity [Real.log_nonneg hx])

theorem psi_of_RH (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum ArithmeticFunction.vonMangoldt x-x| ≤ K*x^(63/64:ℝ)*(1+Real.log x) := by
  obtain ⟨C,hC,hM,_,hM₁⟩ := BHB.mobius_bounds_of_RH hRH
  have hyp : BHB.MT.MobiusHyp C := ⟨hC,hM₁⟩
  have hs (u : ℝ) (hu : 1 ≤ u) : |partialSum mob u| ≤ C*u^(1-1/32:ℝ) := by
    simpa only [partialSum,mob,below,← show Finset.Icc 1 ⌊u⌋₊=Finset.Ioc 0 ⌊u⌋₊ from
      Finset.Icc_succ_left_eq_Ioc ..] using hM u hu
  refine ⟨1+1027*C,by positivity,?_⟩
  intro x hx
  let z := x^(63/64:ℝ)
  have hxpos : 0 < x := by linarith
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hzx : z ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show (63/64:ℝ) ≤ 1 by norm_num)
  let V := ∑ d ∈ below z, mob d/d*(Real.log x-1-Real.log d)
  let H := ∑ d ∈ below z, mob d*partialSum (fun n => Real.log n) (x/d)
  let R := ∑ m ∈ below (x/z), Real.log m*(partialSum mob (x/m)-partialSum mob z)
  have he : partialSum ArithmeticFunction.vonMangoldt x = H+R := by
    have h := hyperbola (μ : ArithmeticFunction ℝ) ArithmeticFunction.log hz hzx
    simpa only [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,H,R,partialSum,mob,
      ArithmeticFunction.log_apply,ArithmeticFunction.intCoe_apply] using h
  have ht := mob_tail hC hs hz hzx
  change |R| ≤ _ at ht
  have hh := mob_head hz hzx
  change |H-x*V| ≤ _ at hh
  have hm := mob_moment hyp hz hzx
  change |V-1| ≤ _ at hm
  have he₁ : x*z^(-(1/32):ℝ) ≤ z := by
    dsimp [z]; rw [← Real.rpow_mul hxpos.le]
    calc
      x*x^((63/64:ℝ)*(-(1/32))) = x^(1+(63/64:ℝ)*(-(1/32))) := by
        rw [Real.rpow_add hxpos,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he₂ : x/z*x^(1-1/32:ℝ)=z := by
    dsimp [z]
    rw [div_mul_eq_mul_div,div_eq_iff (Real.rpow_pos_of_pos hxpos _).ne',← Real.rpow_add hxpos]
    calc
      x*x^(1-1/32:ℝ) = x^(1+(1-1/32):ℝ) := by rw [Real.rpow_add hxpos,Real.rpow_one]
      _ = _ := by norm_num
  have hlog := Real.log_nonneg hx
  rw [he,show H+R-x=(H-x*V)+x*(V-1)+R by ring]
  have hxm : |x*(V-1)| ≤ x*(C*z^(-(1/32):ℝ)*(1025+Real.log x)) := by
    rw [abs_mul,abs_of_pos hxpos]
    exact mul_le_mul_of_nonneg_left hm hxpos.le
  apply ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hh hxm)) ht)).trans
  change _ ≤ (1+1027*C)*z*(1+Real.log x)
  have hb := mul_le_mul_of_nonneg_right he₁ (show 0 ≤ C*(1025+Real.log x) by positivity)
  have hc := congrArg (fun t => t*(2*C*Real.log x)) he₂
  nlinarith only [hb,hc,mul_nonneg (mul_nonneg hC.le (by linarith : 0 ≤ z)) hlog,
    mul_nonneg hC.le (by linarith : 0 ≤ z)]

private theorem prefix_Icc (f : ℕ → ℝ) (h₀ : f 0 = 0) (x : ℝ) :
    ∑ i ∈ Finset.Icc 0 ⌊x⌋₊, f i = partialSum f x := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons,h₀,zero_add]
  rfl

theorem partial_summation (f : ℕ → ℝ) (hf : f 0 = 0) {w w' : ℝ → ℝ} {x : ℝ}
    (hx : 1 ≤ x) (hd : ∀ u ∈ Set.Icc 1 x, HasDerivAt w (w' u) u)
    (hw : ContinuousOn w' (Set.Icc 1 x)) :
    partialSum (fun n => w n*f n) x = w x*partialSum f x -
      ∫ u in (1:ℝ)..x, w' u*partialSum f u := by
  have hi : IntegrableOn (deriv w) (Set.Icc 1 x) := hw.integrableOn_Icc.congr_fun
    (fun u hu => (hd u hu).deriv.symm) measurableSet_Icc
  have he := sum_mul_eq_sub_integral_mul₀ f hf x (fun u hu => (hd u hu).differentiableAt) hi
  rw [← prefix_Icc (fun n => w n*f n) (by simp [hf]),he,prefix_Icc f hf,
    intervalIntegral.integral_of_le hx]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
    rw [(hd u ⟨hu.1.le,hu.2⟩).deriv,prefix_Icc f hf]

def weightedMangoldt (n : ℕ) : ℝ := Real.log n * ArithmeticFunction.vonMangoldt n

theorem weighted_mangoldt_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum weightedMangoldt x - (x*Real.log x-x)| ≤ C*x^(127/128:ℝ) := by
  obtain ⟨K,hK,hψ⟩ := psi_of_RH hRH
  refine ⟨1+2*K*257^2,by positivity,?_⟩
  intro x hx
  let S := partialSum ArithmeticFunction.vonMangoldt
  let D := K*x^(63/64:ℝ)*(1+Real.log x)
  have hxpos : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have hD : ∀ u ∈ Set.Icc 1 x, |S u-u| ≤ D := by
    intro u hu
    apply (hψ u hu.1).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by norm_num)) hK.le
    · linarith [Real.log_le_log (by linarith [hu.1]) hu.2]
    · linarith [Real.log_nonneg hu.1]
    · positivity
  have hi : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 x) :=
    continuousOn_inv₀.mono fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
  have h0 : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
  have hs := partial_summation _ h0 hx
    (fun u hu => Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne') hi
  change partialSum weightedMangoldt x = Real.log x*S x - ∫ u in (1:ℝ)..x, u⁻¹*S u at hs
  have hsi : IntervalIntegrable (fun u : ℝ => u⁻¹*S u) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have h := integrableOn_mul_sum_Icc ArithmeticFunction.vonMangoldt (m:=0) zero_le_one hi.integrableOn_Icc
    simpa only [prefix_Icc _ h0,S] using h
  have he : (∫ u in (1:ℝ)..x, u⁻¹*(S u-u)) = (∫ u in (1:ℝ)..x, u⁻¹*S u)-(x-1) := by
    rw [← show (∫ _u in (1:ℝ)..x, (1:ℝ))=x-1 by simp,
      ← intervalIntegral.integral_sub hsi intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    dsimp only
    rw [mul_sub,inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one hu.1).ne']
  have hI : |∫ u in (1:ℝ)..x, u⁻¹*(S u-u)| ≤ D*Real.log x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le («μ»:=volume)
      (f:=fun u : ℝ => u⁻¹*(S u-u)) (g:=fun u : ℝ => D*u⁻¹) hx
      (Filter.Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (lt_trans zero_lt_one hu.1)),mul_comm D]
        exact mul_le_mul_of_nonneg_left (hD u ⟨hu.1.le,hu.2⟩) (by positivity [lt_trans zero_lt_one hu.1]))
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx |>.mpr (continuousOn_const.mul hi).integrableOn_Icc)
    simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one hxpos,
      div_one] using h
  have h₁ : |Real.log x*(S x-x)| ≤ Real.log x*D := by
    rw [abs_mul,abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left (hD x ⟨hx,le_rfl⟩) hlog
  let J := ∫ u in (1:ℝ)..x, u⁻¹*(S u-u)
  have hid : partialSum weightedMangoldt x - (x*Real.log x-x) = 1+Real.log x*(S x-x)-J := by
    dsimp [J]; rw [hs,he]; ring
  rw [hid]
  apply ((abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (le_of_eq abs_one) h₁)) hI)).trans
  have hε := Real.log_le_rpow_div hxpos.le (show (0:ℝ)<1/256 by norm_num)
  let V := x^(1/256:ℝ)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hv : 1+Real.log x ≤ 257*V := by dsimp [V] at *; linarith
  have hv₂ := mul_self_le_mul_self (by linarith : 0 ≤ 1+Real.log x) hv
  have hp : x^(63/64:ℝ)*(V*V)=x^(127/128:ℝ) := by
    dsimp [V]; rw [← Real.rpow_add hxpos,← Real.rpow_add hxpos]; norm_num
  have hlarge : 1 ≤ x^(127/128:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hv₂ (show 0 ≤ K*x^(63/64:ℝ) by positivity)
  have ht := congrArg (fun y => K*y) hp
  dsimp [D]
  nlinarith only [hb,ht,hlarge,mul_nonneg (show 0 ≤ K*x^(63/64:ℝ) by positivity)
    (show 0 ≤ 1+Real.log x by linarith)]

private theorem measurable_partialSum (f : ℕ → ℝ) : Measurable (partialSum f) :=
  (measurable_of_countable (f:=fun N : ℕ => ∑ n ∈ Finset.Ioc 0 N, f n)).comp Nat.measurable_floor

theorem harmonic_transfer {f : ℕ → ℝ} (hf : f 0 = 0) {a b K δ : ℝ}
    (hδ : 0 < δ)
    (hS : ∀ u : ℝ, 1 ≤ u → |partialSum f u-u*(a*Real.log u+b)| ≤ K*u^(1-δ)) :
    ∃ c : ℝ, ∀ x : ℝ, 1 ≤ x →
      |partialSum (fun n => f n/n) x -
        (a/2*(Real.log x)^2+(a+b)*Real.log x+c)| ≤ (K+K/δ)*x^(-δ) := by
  let E := fun u : ℝ => partialSum f u-u*(a*Real.log u+b)
  let R := fun u : ℝ => E u/u^2
  have hR : Measurable R := by
    dsimp [R,E]
    exact ((measurable_partialSum f).sub (measurable_id.mul
      ((measurable_const.mul Real.measurable_log).add measurable_const))).div (measurable_id.pow_const 2)
  have hbound (u : ℝ) (hu : 1 ≤ u) : |R u| ≤ K*u^(-δ-1) := by
    have hu₀ : 0 < u := by linarith
    have he : u^(1-δ) / u^2 = u^(-δ-1) := by
      rw [← Real.rpow_natCast u 2,← Real.rpow_sub hu₀]; congr 1; push_cast; ring
    dsimp [R]
    rw [abs_div,abs_of_pos (pow_pos hu₀ _),← he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hS u hu) (sq_nonneg u)
  have hneg : -δ-1 < -1 := by linarith
  have hi : IntegrableOn R (Set.Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hneg zero_lt_one).const_mul K)
      hR.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with u hu
    exact (Real.norm_eq_abs _).le.trans (hbound u hu.le)
  refine ⟨b+∫ u in Set.Ioi 1, R u,?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have ht : |∫ u in Set.Ioi x, R u| ≤ K/δ*x^(-δ) := by
    have h := MeasureTheory.norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt hneg hx₀).const_mul K)
      (f:=R) (by
        filter_upwards [ae_restrict_mem («μ»:=volume) (measurableSet_Ioi (a:=x))] with u hu
        exact (Real.norm_eq_abs _).le.trans (hbound u (hx.trans hu.le)))
    rw [Real.norm_eq_abs,integral_const_mul,integral_Ioi_rpow_of_lt hneg hx₀,
      show -δ-1+1= -δ by ring] at h
    convert h using 1; ring
  have hE : |E x/x| ≤ K*x^(-δ) := by
    rw [abs_div,abs_of_pos hx₀]
    calc
      |E x|/x ≤ (K*x^(1-δ))/x := div_le_div_of_nonneg_right (hS x hx) hx₀.le
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub_one hx₀.ne']; congr 2; ring
  let P := fun u : ℝ => (a/2)*(Real.log u)^2+b*Real.log u
  let Q := fun u : ℝ => (a*Real.log u+b)/u
  have hcont : ContinuousOn Q (Set.Icc 1 x) := by
    have hn : ∀ u ∈ Set.Icc 1 x, u ≠ 0 := fun u hu => (lt_of_lt_of_le zero_lt_one hu.1).ne'
    exact ((continuousOn_const.mul (Real.continuousOn_log.mono hn)).add continuousOn_const).div continuousOn_id hn
  have hQint : IntervalIntegrable Q volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hcont.integrableOn_Icc
  have hQ : (∫ u in (1:ℝ)..x, Q u) = P x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P) (f':=Q) (a:=1) (b:=x)
      (fun u hu => by
        rw [Set.uIcc_of_le hx] at hu
        have hL := Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hu.1).ne'
        exact (((hL.pow 2).const_mul (a/2)).add (hL.const_mul b)).congr_deriv (by dsimp [Q]; ring)) hQint
    simpa [P] using h
  have hRint : IntervalIntegrable R volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hparts := partial_summation f hf hx (w:=fun u => u⁻¹) (w':=fun u => -(u^2)⁻¹)
    (fun u hu => by
      have hn := (lt_of_lt_of_le zero_lt_one hu.1).ne'
      exact hasDerivAt_inv hn)
    ((continuousOn_inv₀.comp (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hu.1).ne').neg)
  have hparts' : partialSum (fun n => f n/n) x = partialSum f x/x +
      (∫ u in (1:ℝ)..x, Q u)+(∫ u in (1:ℝ)..x, R u) := by
    simp_rw [div_eq_inv_mul] at ⊢
    rw [hparts]
    have he : (∫ u in (1:ℝ)..x, -(u^2)⁻¹*partialSum f u) =
        -(∫ u in (1:ℝ)..x, (Q u+R u)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      dsimp [R,E,Q]
      field_simp [(lt_of_lt_of_le zero_lt_one hu.1).ne']; ring
    rw [he,intervalIntegral.integral_add hQint hRint]; ring
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hx
  have hmain : partialSum f x/x = a*Real.log x+b+E x/x := by
    dsimp [E]; field_simp [hx₀.ne']; ring
  rw [hparts',hmain,hQ,← htail]
  dsimp only [P]
  convert (abs_sub (E x/x) (∫ u in Set.Ioi x, R u)).trans (add_le_add hE ht) using 1 <;>
    congr 1 <;> ring

private def ones : ArithmeticFunction ℝ := ArithmeticFunction.zeta

private theorem ones_pos {n : ℕ} (hn : 0 < n) : ones n = 1 := by
  simp [ones,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn.ne']

private theorem ones_sum (x : ℝ) : partialSum ones x = ⌊x⌋₊ := by
  calc
    _ = ∑ _n ∈ below x, (1:ℝ) := Finset.sum_congr rfl fun n hn => ones_pos (Finset.mem_Ioc.mp hn).1
    _ = _ := by simp [below]

def harmonicSum (x : ℝ) := partialSum (fun n => (1:ℝ)/n) x
def harmonicLog (x : ℝ) := partialSum (fun n => Real.log n/n) x
def harmonicMangoldt (x : ℝ) := partialSum (fun n => weightedMangoldt n/n) x

private theorem floor_error {x : ℝ} (hx : 0 ≤ x) : |(⌊x⌋₊:ℝ)-x| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
  linarith [Nat.lt_floor_add_one x]

theorem harmonic_estimates (hRH : RiemannHypothesis) :
    ∃ c₀ c₁ c₂ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |harmonicSum x-(Real.log x+c₀)| ≤ K*x^(-(1/128):ℝ) ∧
      |harmonicLog x-((Real.log x)^2/2+c₁)| ≤ K*x^(-(1/128):ℝ) ∧
      |harmonicMangoldt x-((Real.log x)^2/2+c₂)| ≤ K*x^(-(1/128):ℝ) := by
  have h₀ := harmonic_transfer (f:=ones) ones.map_zero (a:=0) (b:=1) (K:=1) (δ:=1/128)
    (by norm_num) (fun x hx => by
      simp only [zero_mul,zero_add,mul_one,one_mul,ones_sum]
      exact (floor_error (by linarith)).trans (Real.one_le_rpow hx (by norm_num)))
  obtain ⟨c₀,h₀⟩ := h₀
  have h₁ := harmonic_transfer (f:=fun n => Real.log n) (by simp) (a:=1) (b:= -1)
    (K:=3) (δ:=1/128) (by norm_num) (fun x hx => by
      have he := log_sum hx
      have hx₀ : 0 ≤ x := by linarith
      have hL := Real.log_le_rpow_div hx₀ (show (0:ℝ)<1/2 by norm_num)
      have hp := Real.rpow_le_rpow_of_exponent_le hx (show (1/2:ℝ) ≤ 1-1/128 by norm_num)
      have hlarge := Real.one_le_rpow hx (show (0:ℝ) ≤ 1-1/128 by norm_num)
      rw [one_mul,mul_add,mul_neg_one]
      apply he.trans; linarith)
  obtain ⟨c₁,h₁⟩ := h₁
  obtain ⟨C,hC,hA⟩ := weighted_mangoldt_of_RH hRH
  have h₂ := harmonic_transfer (f:=weightedMangoldt) (by simp [weightedMangoldt])
    (a:=1) (b:= -1) (K:=C) (δ:=1/128) (by norm_num) (fun x hx => by
      simpa only [one_mul,mul_add,mul_neg_one,sub_eq_add_neg,show (1+ -(1/128):ℝ)=127/128 by norm_num]
        using hA x hx)
  obtain ⟨c₂,h₂⟩ := h₂
  refine ⟨c₀,c₁,c₂,387+129*C,by positivity,?_⟩
  intro x hx
  have hp := Real.rpow_nonneg (show 0 ≤ x by linarith) (-(1/128):ℝ)
  have he : partialSum (fun n => ones n/n) x = harmonicSum x := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [ones_pos (Finset.mem_Ioc.mp hn).1]
  specialize h₀ x hx
  specialize h₁ x hx
  specialize h₂ x hx
  rw [he] at h₀
  norm_num only [zero_div,zero_mul,zero_add,one_mul,add_neg_cancel,mul_zero,add_zero] at h₀ h₁ h₂
  dsimp only [harmonicLog,harmonicMangoldt]
  constructor
  · exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith) hp)
  constructor
  · rw [show (Real.log x)^2/2=(1/2)*(Real.log x)^2 by ring]
    exact h₁.trans (mul_le_mul_of_nonneg_right (show 387 ≤ 387+129*C by linarith) hp)
  · rw [show (Real.log x)^2/2=(1/2)*(Real.log x)^2 by ring]
    exact h₂.trans (mul_le_mul_of_nonneg_right (show C+C/(1/128:ℝ) ≤ 387+129*C by linarith) hp)

private def mangoldtCoeff : ArithmeticFunction ℝ := ⟨weightedMangoldt,by simp [weightedMangoldt]⟩

private theorem mangoldt_nonneg (n : ℕ) : 0 ≤ weightedMangoldt n :=
  mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticFunction.vonMangoldt_nonneg)

theorem kap2_split {x s : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    partialSum BHB.MT.kap2 x = (∑ j ∈ below s, partialSum weightedMangoldt (x/j)) +
      ∑ d ∈ below (x/s), weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊) := by
  have h := hyperbola ones mangoldtCoeff hs hsx
  have hconv (n : ℕ) : (ones*mangoldtCoeff) n = BHB.MT.kap2 n := by
    rw [ones,ArithmeticFunction.coe_zeta_mul_apply]
    simp only [BHB.MT.kap2,mangoldtCoeff,ArithmeticFunction.coe_mk,weightedMangoldt,mul_comm]
  simp only [hconv,ones_sum] at h
  simp only [mangoldtCoeff,ArithmeticFunction.coe_mk] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ones_pos (Finset.mem_Ioc.mp hj).1,one_mul]

private theorem head_estimate {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum weightedMangoldt t-(t*Real.log t-t)| ≤ K*t^(127/128:ℝ))
    {x s : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    |(∑ j ∈ below s, partialSum weightedMangoldt (x/j)) -
      x*((Real.log x-1)*harmonicSum s-harmonicLog s)| ≤ s*(K*x^(127/128:ℝ)) := by
  have hx₀ : 0 < x := by linarith
  have he : x*((Real.log x-1)*harmonicSum s-harmonicLog s) =
      ∑ j ∈ below s, ((x/j)*Real.log (x/j)-x/j) := by
    unfold harmonicSum harmonicLog partialSum
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hj).1
    rw [Real.log_div hx₀.ne' hj₀.ne']; ring
  rw [he,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ below s, K*x^(127/128:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj₀,hjs⟩ := (mem_below (by linarith : 0 ≤ s)).mp hj
      have hjpos : 0 < (j:ℝ) := by exact_mod_cast hj₀
      apply (hA _ ((one_le_div hjpos).mpr (hjs.trans hsx))).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hx₀.le hjpos.le)
        (div_le_self hx₀.le (by exact_mod_cast hj₀)) (by norm_num)) hK
    _ = ((below s).card:ℝ)*(K*x^(127/128:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_below (by linarith)) (by positivity)

private theorem floor_estimate {s x : ℝ} (hs : 1 ≤ s) (hsx : s ≤ x) :
    |(∑ d ∈ below (x/s), weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊)) -
      (x*harmonicMangoldt (x/s)-s*partialSum weightedMangoldt (x/s))| ≤
      2*partialSum weightedMangoldt (x/s) := by
  unfold harmonicMangoldt partialSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro d hd
  have hf := floor_error (x:=x/d) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hs' := floor_error (x:=s) (by linarith)
  have he := (abs_sub ((⌊x/d⌋₊:ℝ)-x/d) ((⌊s⌋₊:ℝ)-s)).trans (add_le_add hf hs')
  have hi : weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊) -
      (x*(weightedMangoldt d/d)-s*weightedMangoldt d) =
      weightedMangoldt d*(((⌊x/d⌋₊:ℝ)-x/d)-((⌊s⌋₊:ℝ)-s)) := by ring
  rw [hi,abs_mul,abs_of_nonneg (mangoldt_nonneg _),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (mangoldt_nonneg _)

def hyperbolaMain (x s z : ℝ) := x*((Real.log x-1)*harmonicSum s-harmonicLog s+
  harmonicMangoldt z-Real.log z+1)

theorem kap2_main_bound {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum weightedMangoldt t-(t*Real.log t-t)| ≤ K*t^(127/128:ℝ))
    {x s z : ℝ} (hs : 1 ≤ s) (hz : 1 ≤ z) (hsz : s*z=x) :
    |partialSum BHB.MT.kap2 x - hyperbolaMain x s z| ≤
      s*(K*x^(127/128:ℝ))+2*partialSum weightedMangoldt z+s*(K*z^(127/128:ℝ)) := by
  have hs₀ : 0 < s := by linarith
  have hsx : s ≤ x := by nlinarith
  have hzs : x/s=z := (div_eq_iff hs₀.ne').mpr (by linarith only [hsz])
  have hH := head_estimate hK hA hs hsx
  have hF := floor_estimate hs hsx
  rw [hzs] at hF
  have hE : |s*(partialSum weightedMangoldt z-(z*Real.log z-z))| ≤ s*(K*z^(127/128:ℝ)) := by
    rw [abs_mul,abs_of_pos hs₀]; exact mul_le_mul_of_nonneg_left (hA z hz) hs₀.le
  rw [kap2_split hs hsx,hzs]
  let H := ∑ j ∈ below s, partialSum weightedMangoldt (x/j)
  let F := ∑ d ∈ below z, weightedMangoldt d*((⌊x/d⌋₊:ℝ)-⌊s⌋₊)
  change |H+F-hyperbolaMain x s z| ≤ _
  rw [show H+F-hyperbolaMain x s z =
      (H-x*((Real.log x-1)*harmonicSum s-harmonicLog s))+
      (F-(x*harmonicMangoldt z-s*partialSum weightedMangoldt z))-
      s*(partialSum weightedMangoldt z-(z*Real.log z-z)) by unfold hyperbolaMain; rw [← hsz]; ring]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hH hF)) hE)

private theorem main_polynomial {c₀ c₁ c₂ K x s z : ℝ} (hs : 1 ≤ s) (hz : 1 ≤ z) (hprod : s*z=x)
    (h₀ : |harmonicSum s-(Real.log s+c₀)| ≤ K*s^(-(1/128):ℝ))
    (h₁ : |harmonicLog s-((Real.log s)^2/2+c₁)| ≤ K*s^(-(1/128):ℝ))
    (h₂ : |harmonicMangoldt z-((Real.log z)^2/2+c₂)| ≤ K*z^(-(1/128):ℝ)) :
    |hyperbolaMain x s z-x*((Real.log x)^2/2+(c₀-1)*Real.log x+(c₂-c₀-c₁+1))| ≤
      x*(((1+Real.log x)*(K*s^(-(1/128):ℝ))+K*s^(-(1/128):ℝ))+K*z^(-(1/128):ℝ)) := by
  have hsum : Real.log x=Real.log s+Real.log z := by
    rw [← hprod,Real.log_mul (by linarith : s ≠ 0) (by linarith : z ≠ 0)]
  have hx : 1 ≤ x := by nlinarith [mul_le_mul hs hz zero_le_one (by linarith : 0 ≤ s)]
  have hlog := Real.log_nonneg hx
  let e₀ := harmonicSum s-(Real.log s+c₀)
  let e₁ := harmonicLog s-((Real.log s)^2/2+c₁)
  let e₂ := harmonicMangoldt z-((Real.log z)^2/2+c₂)
  have he : hyperbolaMain x s z-x*((Real.log x)^2/2+(c₀-1)*Real.log x+(c₂-c₀-c₁+1)) =
      x*((Real.log x-1)*e₀-e₁+e₂) := by dsimp [hyperbolaMain,e₀,e₁,e₂]; rw [hsum]; ring
  have hL : |Real.log x-1| ≤ 1+Real.log x := by rw [abs_le]; constructor <;> linarith
  rw [he,abs_mul,abs_of_pos (by linarith : 0 < x)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply (abs_add_le ..).trans
  apply add_le_add _ h₂
  apply (abs_sub ..).trans
  apply add_le_add _ h₁
  rw [abs_mul]
  exact mul_le_mul hL h₀ (abs_nonneg _) (by linarith)

private theorem cut_power {x : ℝ} (hx : 1 ≤ x) {a b c : ℝ} (h : a+b ≤ c) :
    x^a*x^b ≤ x^c := by
  rw [← Real.rpow_add (by linarith : 0 < x)]
  exact Real.rpow_le_rpow_of_exponent_le hx h

theorem kap2_summatory_of_RH (hRH : RiemannHypothesis) :
    ∃ b c D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x →
      |partialSum BHB.MT.kap2 x-x*((Real.log x)^2/2+b*Real.log x+c)| ≤
        D*x^(1-1/65536:ℝ) := by
  obtain ⟨C,hC,hA⟩ := weighted_mangoldt_of_RH hRH
  obtain ⟨c₀,c₁,c₂,K,hK,hH⟩ := harmonic_estimates hRH
  refine ⟨c₀-1,c₂-c₀-c₁+1,4*C+131072+65539*K,by positivity,?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  let s := x^(1/256:ℝ)
  let z := x^(255/256:ℝ)
  let U := x^(1-1/65536:ℝ)
  let V := x^(1/65536:ℝ)
  have hs : 1 ≤ s := Real.one_le_rpow hx (by norm_num)
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have hsz : s*z=x := by dsimp [s,z]; rw [← Real.rpow_add hx₀]; norm_num
  have he₁ := kap2_main_bound hC.le hA hs hz hsz
  have he₂ := main_polynomial hs hz hsz (hH s hs).1 (hH s hs).2.1 (hH z hz).2.2
  have hL := Real.log_le_rpow_div hx₀.le (show (0:ℝ)<1/65536 by norm_num)
  have hV : 1 ≤ V := Real.one_le_rpow hx (by norm_num)
  have hlog : 1+Real.log x ≤ 65537*V := by dsimp [V] at *; linarith
  have hsz₁ : s*x^(127/128:ℝ) ≤ U := cut_power hx (by norm_num)
  have hzpow : z^(127/128:ℝ) ≤ U := by
    dsimp [z,U]; rw [← Real.rpow_mul hx₀.le]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsz₂ : s*z^(127/128:ℝ) ≤ U := by
    dsimp [s,z,U]; rw [← Real.rpow_mul hx₀.le]; exact cut_power hx (by norm_num)
  have hzV : z*V ≤ U := cut_power hx (by norm_num)
  have hzl : Real.log z ≤ Real.log x := Real.log_le_log (by linarith) (by nlinarith)
  have hA' : partialSum weightedMangoldt z ≤ (65536+C)*U := by
    have ha := (le_abs_self _).trans (hA z hz)
    have hl : Real.log z ≤ 65536*V := by dsimp [V]; linarith
    have hj := mul_le_mul_of_nonneg_left hl (show 0 ≤ z by linarith)
    nlinarith only [ha,hj,hzV,mul_le_mul_of_nonneg_left hzpow hC.le,show 0 ≤ z by linarith]
  have hsp : x*s^(-(1/128):ℝ) ≤ U := by
    dsimp [s,U]; rw [← Real.rpow_mul hx₀.le]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+(1/256:ℝ)*(-(1/128)) ≤ 1-1/65536)
  have hzp : x*z^(-(1/128):ℝ) ≤ U := by
    dsimp [z,U]; rw [← Real.rpow_mul hx₀.le]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+(255/256:ℝ)*(-(1/128)) ≤ 1-1/65536)
  have hsvp : x*(s^(-(1/128):ℝ)*V) ≤ U := by
    dsimp [s,V,U]; rw [← Real.rpow_mul hx₀.le,← Real.rpow_add hx₀]
    simpa only [Real.rpow_one] using cut_power hx (a:=1) (by norm_num :
      1+((1/256:ℝ)*(-(1/128))+1/65536) ≤ 1-1/65536)
  have hwt : x*((1+Real.log x)*(K*s^(-(1/128):ℝ))) ≤ 65537*K*U := by
    have h₁ := mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ x*(K*s^(-(1/128):ℝ)) by positivity [lt_of_lt_of_le zero_lt_one hs])
    have h₂ := mul_le_mul_of_nonneg_left hsvp (show 0 ≤ 65537*K by positivity)
    nlinarith only [h₁,h₂]
  apply (abs_sub_le (partialSum BHB.MT.kap2 x) (hyperbolaMain x s z) _).trans
  apply (add_le_add he₁ he₂).trans
  change _ ≤ (4*C+131072+65539*K)*U
  nlinarith only [hA',hwt,mul_le_mul_of_nonneg_left hsz₁ hC.le,
    mul_le_mul_of_nonneg_left hsz₂ hC.le,mul_le_mul_of_nonneg_left hsp hK.le,
    mul_le_mul_of_nonneg_left hzp hK.le]

end ReflectedPrincipal
end
end Src_ReflectedPrincipal

section Src_RamanujanPrincipal

noncomputable section
open ReflectedPrincipal Real
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

namespace RamanujanPrincipal

def shiftFactor (d : ℕ) := ∑ p ∈ d.primeFactors, (1+1/((p:ℝ)-1))*(Real.log p)^2

private def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n*f n,by simp⟩

private theorem log_product (f g : ArithmeticFunction ℝ) :
    logWeight (f*g) = logWeight f*g + f*logWeight g := by
  ext n
  change Real.log n*(f*g) n=(logWeight f*g) n+(f*logWeight g) n
  simp only [ArithmeticFunction.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have h := Nat.mem_divisorsAntidiagonal.mp ht
  have ha : (t.1:ℝ) ≠ 0 := by exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal ht
  have hb : (t.2:ℝ) ≠ 0 := by exact_mod_cast Nat.right_ne_zero_of_mem_divisorsAntidiagonal ht
  change Real.log n*(f t.1*g t.2)=Real.log t.1*f t.1*g t.2+f t.1*(Real.log t.2*g t.2)
  rw [← h.1,Nat.cast_mul,Real.log_mul ha hb]
  ring

private abbrev Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
private abbrev M : ArithmeticFunction ℝ := μ
private abbrev L : ArithmeticFunction ℝ := ArithmeticFunction.log
private abbrev V : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt

private theorem log_ones : logWeight Z=L := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [logWeight,Z,L,ArithmeticFunction.natCoe_apply,hn]

theorem second_log_difference : M*logWeight L = logWeight V+V*V := by
  have hv : Z*V=L := ArithmeticFunction.zeta_mul_vonMangoldt
  have hm : M*Z=1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hl : M*L=V := ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  calc
    M*logWeight L = M*(logWeight Z*V + Z*logWeight V) := by rw [← log_product,hv]
    _ = _ := by rw [log_ones,mul_add,← mul_assoc,hl,← mul_assoc,hm,one_mul,add_comm]

private def primeCorrection : ArithmeticFunction ℝ :=
  ⟨fun p => if p.Prime then (1+1/((p:ℝ)-1))*(Real.log p)^2 else 0,by simp⟩

private theorem shift_as_convolution (d : ℕ) : shiftFactor d=(Z*primeCorrection) d := by
  rw [Z,ArithmeticFunction.coe_zeta_mul_apply,shiftFactor,Nat.primeFactors_eq_to_filter_divisors_prime,
    Finset.sum_filter]
  rfl

private theorem mob_transform (f : ArithmeticFunction ℝ) (k : ℕ) :
    (∑ d ∈ k.divisors, (μ (k/d):ℝ)*f d)=(M*f) k := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' fun i j => M i*f j]
  rfl

def quadratic (b c t : ℝ) := t^2/2+b*t+c

def principalPolynomial (k : ℕ) (b c t : ℝ) :=
  ∑ d ∈ k.divisors, (μ (k/d):ℝ)*(quadratic b c (t-Real.log d)+shiftFactor d)

theorem principal_polynomial (k : ℕ) (b c t : ℝ) :
    principalPolynomial k b c t = quadratic b c t*(1:ArithmeticFunction ℝ) k -
      (t+b)*ArithmeticFunction.vonMangoldt k +
      (weightedMangoldt k+(V*V) k)/2+primeCorrection k := by
  have m₀ := mob_transform Z k
  rw [show M*Z=1 from ArithmeticFunction.coe_moebius_mul_coe_zeta] at m₀
  have m₁ := mob_transform L k
  rw [show M*L=V from ArithmeticFunction.moebius_mul_log_eq_vonMangoldt] at m₁
  have m₂ := mob_transform (logWeight L) k
  rw [second_log_difference,ArithmeticFunction.add_apply] at m₂
  have m₃ := mob_transform (Z*primeCorrection) k
  rw [← mul_assoc,show M*Z=1 from ArithmeticFunction.coe_moebius_mul_coe_zeta,one_mul] at m₃
  change _=quadratic b c t*(1:ArithmeticFunction ℝ) k-(t+b)*V k+((logWeight V) k+(V*V) k)/2+primeCorrection k
  rw [← m₀,← m₁,← m₂,← m₃]
  unfold principalPolynomial
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hz : Z d=1 := by
    simp [Z,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']
  rw [hz,shift_as_convolution]
  change (μ (k/d):ℝ)*(quadratic b c (t-Real.log d)+(Z*primeCorrection) d) =
    quadratic b c t*((μ (k/d):ℝ)*1)-(t+b)*((μ (k/d):ℝ)*Real.log d)+
    ((μ (k/d):ℝ)*(Real.log d*Real.log d))/2+(μ (k/d):ℝ)*(Z*primeCorrection) d
  unfold quadratic
  ring

theorem principal_one (b c t : ℝ) : principalPolynomial 1 b c t=quadratic b c t := by
  simp [principal_polynomial,V,primeCorrection,weightedMangoldt]

end RamanujanPrincipal
end
end Src_RamanujanPrincipal
