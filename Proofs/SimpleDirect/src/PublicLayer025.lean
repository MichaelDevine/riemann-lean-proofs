/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer024
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainTP_Pert

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem pert_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
    ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ∀ n : ℕ, 1 ≤ n → ∀ V ∈ Set.Icc 0 ly, ∀ F : ℝ → ℂ, ContDiff ℝ 1 F → ∀ M₀ M₁ : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖F v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv F v‖ ≤ M₁) →
      ‖∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
            (∏ p ∈ q.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1)) * F (Real.log q)
          - (F 0 + ∫ v in (0 : ℝ)..V, F v * Dker ε α ν β w v)‖
        ≤ C * ρ * (1 + varpi n) * (M₀ + V * M₁) := by
  obtain ⟨C₁, hC₁⟩ := norm_dp_sub_le

  set c : ℝ := max 20 C₁ with hc
  have hc20 : (20 : ℝ) ≤ c := le_max_left _ _
  have hcC : C₁ ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  obtain ⟨C, hC⟩ := meanvalue_mult (c / 100)
  refine ⟨|C| * c, by positivity, ?_⟩
  intro ly ρ hly hρ hρly ε α ν β w hε hα hν hβ hw n hn V hV F hF M₀ M₁ hM₀ hM₁
  have hγ : 0 < c * ρ := by positivity
  have hγB : c * ρ * ly ≤ c / 100 := by
    have := mul_le_mul_of_nonneg_left hρly hc0.le
    calc c * ρ * ly = c * (ρ * ly) := by ring
      _ ≤ c * (1 / 100) := this
      _ = c / 100 := by ring
  have hm1 : ∀ t ∈ Set.Icc 0 ly, ‖deriv (msh ε α ν β w) t‖ ≤ c * ρ := by
    intro t ht
    refine (norm_deriv_msh_le hρ hρly hε hα hν hβ hw ht).trans ?_
    exact mul_le_mul_of_nonneg_right hc20 hρ.le
  have hm2 : ∀ t ∈ Set.Icc 0 ly, ‖deriv (deriv (msh ε α ν β w)) t‖ * ly ≤ c * ρ := by
    intro t ht
    refine (norm_deriv2_msh_le hρ hρly hε hα hν hβ hw ht).trans ?_
    nlinarith
  have hdp : ∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖(1 - taup ε α ν β w p) / ((p : ℂ) - 1) - msh ε α ν β w (Real.log p) / (p : ℂ)‖
        ≤ c * ρ * Real.log p / (p : ℝ) ^ 2 := by
    intro p hp hpl
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have h1 : ρ * Real.log p ≤ 1 / 100 :=
      (mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly
    refine (hC₁ ρ p hp hρ h1 ε α ν β w hε hα hν hβ hw).trans ?_
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    apply div_le_div_of_nonneg_right _ hp2.le
    have : C₁ * (ρ * Real.log p) ≤ c * (ρ * Real.log p) :=
      mul_le_mul_of_nonneg_right hcC (mul_nonneg hρ.le hlp)
    calc C₁ * ρ * Real.log p = C₁ * (ρ * Real.log p) := by ring
      _ ≤ c * (ρ * Real.log p) := this
      _ = c * ρ * Real.log p := by ring
  have hK : ∀ v ∈ Set.Icc 0 ly, (v : ℂ) * Dker ε α ν β w v
      = msh ε α ν β w v + ∫ u in (0 : ℝ)..v, msh ε α ν β w u * Dker ε α ν β w (v - u) :=
    fun v hv => Dker_volterra ε α ν β w hv.1
  have key := hC ly (c * ρ) hly hγ hγB (msh ε α ν β w) (contDiff_msh ε α ν β w 2)
    (msh_zero ε α ν β w) hm1 hm2 (fun p => (1 - taup ε α ν β w p) / ((p : ℂ) - 1)) hdp
    (Dker ε α ν β w) (continuous_Dker ε α ν β w) hK n hn V hV F hF M₀ M₁ hM₀ hM₁
  refine key.trans ?_
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hV.1⟩)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hV.1⟩)
  have hvar : 0 ≤ varpi n := by
    unfold varpi
    apply Finset.sum_nonneg
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have hX : 0 ≤ ρ * (1 + varpi n) * (M₀ + V * M₁) := by
    have : 0 ≤ V * M₁ := mul_nonneg hV.1 hM₁0
    positivity
  calc C * (c * ρ) * (1 + varpi n) * (M₀ + V * M₁)
      = C * c * (ρ * (1 + varpi n) * (M₀ + V * M₁)) := by ring
    _ ≤ |C| * c * (ρ * (1 + varpi n) * (M₀ + V * M₁)) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul_of_nonneg_right (le_abs_self C) hc0.le
    _ = |C| * c * ρ * (1 + varpi n) * (M₀ + V * M₁) := by ring

end BHB.MTP
end
end Src_BHB_MainTP_Pert

section Src_BHB_MainTP_LeadBd

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace LB

theorem dPpoly_sub_div (ly V v : ℝ) : dPpoly ((V - v) / ly) = dPpoly (V / ly) + v / ly := by
  unfold dPpoly
  ring

theorem dPpoly_add_div (ly V : ℝ) : dPpoly (V / ly) + V / ly = 3 / 2 := by
  unfold dPpoly
  ring

theorem continuous_dPpoly : Continuous dPpoly := by
  unfold dPpoly
  fun_prop

theorem continuous_Ppoly : Continuous Ppoly := by
  unfold Ppoly
  fun_prop

theorem hasDerivAt_dPpoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => dPpoly (V / ly)) (-(1 / ly)) V := by
  have h := (hasDerivAt_dPpoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_Ppoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => Ppoly (V / ly)) (dPpoly (V / ly) / ly) V := by
  have h := (hasDerivAt_Ppoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_AAm_aux (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAm ly lam)
      (((-1 / ly ^ 2 : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => dPpoly (V / ly) / ly) (-1 / ly ^ 2) V :=
    ((hasDerivAt_dPpoly_div ly V).div_const ly).congr_deriv (by ring)
  have h2 := hasDerivAt_Ppoly_div ly V
  have hfun : AAm ly lam = fun V : ℝ =>
      ((dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul lam)

theorem div_mem {ly V : ℝ} (hly : 0 < ly) (hV : V ∈ Set.Icc 0 ly) : 0 ≤ V / ly ∧ V / ly ≤ 1 :=
  ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩

end LB

theorem contDiff_AAm (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (AAm ly lam) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun V => (LB.hasDerivAt_AAm_aux ly lam V).differentiableAt, ?_⟩
  have hd : deriv (AAm ly lam)
      = fun V : ℝ => ((-1 / ly ^ 2 : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ) :=
    funext fun V => (LB.hasDerivAt_AAm_aux ly lam V).deriv
  rw [hd]
  have h : Continuous (fun V : ℝ => dPpoly (V / ly) / ly) :=
    (LB.continuous_dPpoly.comp (continuous_id.div_const ly)).div_const ly
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp h))

theorem hasDerivAt_AAm (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAm ly lam) (((-1 / ly ^ 2 : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)) V :=
  LB.hasDerivAt_AAm_aux ly lam V

theorem norm_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖AAm ly lam V‖ ≤ 3 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  obtain ⟨hp0, hp1⟩ := Ppoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  have h1 : ‖((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 3 / 2 / ly := by
    rw [Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    exact div_le_div_of_nonneg_right hd1 hly0.le
  have h2 : ‖lam * ((Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ 1 / ly := by
    rw [norm_mul, Complex.norm_of_nonneg hp0]
    calc ‖lam‖ * Ppoly (V / ly) ≤ 1 / ly * 1 :=
          mul_le_mul hlam' hp1 hp0 (by positivity)
      _ = 1 / ly := mul_one _
  have h3 : (3 : ℝ) / 2 / ly + 1 / ly ≤ 3 / ly := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hly0.le
  unfold AAm
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)

theorem norm_deriv_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖deriv (AAm ly lam) V‖ ≤ 3 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  rw [(hasDerivAt_AAm ly lam V).deriv]
  have h1 : ‖((-1 / ly ^ 2 : ℝ) : ℂ)‖ ≤ 1 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly ^ 2)]
  have h2 : ‖lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 3 / 2 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    calc ‖lam‖ * (dPpoly (V / ly) / ly) ≤ 1 / ly * (3 / 2 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right hd1 hly0.le)
            (div_nonneg hd0 hly0.le) (by positivity)
      _ = 3 / 2 / ly ^ 2 := by
          field_simp
  have h3 : (1 : ℝ) / ly ^ 2 + 3 / 2 / ly ^ 2 ≤ 3 / ly ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)

namespace LB

theorem QQm_eq (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    QQm ly ε α ν β w V = ((1 / ly : ℝ) : ℂ) * (((dPpoly (V / ly) : ℝ) : ℂ)
      + ((dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) := by
  have hD := continuous_Dker ε α ν β w
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hi1 : IntervalIntegrable
      (fun v : ℝ => ((dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v) volume 0 V :=
    (continuous_const.mul hD).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun v : ℝ => ((1 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) volume 0 V :=
    (continuous_const.mul hD1).intervalIntegrable _ _
  have hint : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
      = ((dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
        + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v := by
    calc (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
        = ∫ v in (0 : ℝ)..V, (((dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            + ((1 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          show ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            = ((dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
              + ((1 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)
          rw [dPpoly_sub_div]
          push_cast
          ring
      _ = _ := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  unfold QQm
  rw [hint]
  ring

theorem hasDerivAt_primitive_Dker (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) (Dker ε α ν β w V) V :=
  ((continuous_Dker ε α ν β w).integral_hasStrictDerivAt 0 V).hasDerivAt

theorem continuous_primitive_Dker (ε α ν β w : ℂ) :
    Continuous (fun V : ℝ => ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) :=
  continuous_iff_continuousAt.2 fun V => (hasDerivAt_primitive_Dker ε α ν β w V).continuousAt

theorem hasDerivAt_QQm_aux (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V := by
  have hD := continuous_Dker ε α ν β w
  have hI0 := hasDerivAt_primitive_Dker ε α ν β w V
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hI1 : HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v)
      ((V : ℂ) * Dker ε α ν β w V) V :=
    (hD1.integral_hasStrictDerivAt 0 V).hasDerivAt
  have hP : HasDerivAt (fun V : ℝ => ((dPpoly (V / ly) : ℝ) : ℂ)) ((-(1 / ly) : ℝ) : ℂ) V :=
    (hasDerivAt_dPpoly_div ly V).ofReal_comp
  have hfun : QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((dPpoly (V / ly) : ℝ) : ℂ)
      + ((dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) :=
    funext fun V => QQm_eq ly ε α ν β w V
  rw [hfun]
  have h := ((hP.fun_add (hP.fun_mul hI0)).fun_add
    (hI1.const_mul ((1 / ly : ℝ) : ℂ))).const_mul ((1 / ly : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have h32 : ((dPpoly (V / ly) : ℝ) : ℂ) = 3 / 2 - ((V / ly : ℝ) : ℂ) := by
    have e : dPpoly (V / ly) = 3 / 2 - V / ly := by linarith [dPpoly_add_div ly V]
    rw [e]
    push_cast
    ring
  rw [h32]
  push_cast
  ring

theorem norm_primitive_Dker_le {ρ ly : ℝ} (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 20 * ρ * V := by
  have h : ‖∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 20 * ρ * |V - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    exact norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
  rwa [sub_zero, abs_of_nonneg hV.1] at h

theorem norm_integral_dP_Dker_le {ρ ly : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 30 * ρ * V := by
  have h : ‖∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 3 / 2 * (20 * ρ) * |V - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    have hy0 : 0 ≤ (V - v) / ly := div_nonneg (by linarith [hv.2]) hly.le
    have hy1 : (V - v) / ly ≤ 1 := (div_le_one hly).2 (by linarith [hv.1, hV.2])
    obtain ⟨he0, he1⟩ := dPpoly_mem hy0 hy1
    have hDv : ‖Dker ε α ν β w v‖ ≤ 20 * ρ :=
      norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
    rw [norm_mul, Complex.norm_of_nonneg he0]
    exact mul_le_mul he1 hDv (norm_nonneg _) (by norm_num)
  rw [sub_zero, abs_of_nonneg hV.1] at h
  linarith

end LB

theorem contDiff_QQm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (QQm ly ε α ν β w) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun V => (LB.hasDerivAt_QQm_aux ly ε α ν β w V).differentiableAt, ?_⟩
  have hd : deriv (QQm ly ε α ν β w)
      = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) :=
    funext fun V => (LB.hasDerivAt_QQm_aux ly ε α ν β w V).deriv
  rw [hd]
  exact continuous_const.mul ((continuous_const.add
    (continuous_const.mul (continuous_Dker ε α ν β w))).sub
    (continuous_const.mul (LB.continuous_primitive_Dker ε α ν β w)))

theorem hasDerivAt_QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V :=
  LB.hasDerivAt_QQm_aux ly ε α ν β w V

theorem norm_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) : ‖QQm ly ε α ν β w V‖ ≤ 2 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  have hint := LB.norm_integral_dP_Dker_le hly0 hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hsum : ‖((dPpoly (V / ly) : ℝ) : ℂ)
      + ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hd0]
    linarith
  unfold QQm
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly)]
  calc 1 / ly * ‖((dPpoly (V / ly) : ℝ) : ℂ)
        + ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 1 / ly * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / ly := by ring

theorem norm_deriv_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (QQm ly ε α ν β w) V‖ ≤ 2 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / ly := by positivity
  have hI0 := LB.norm_primitive_Dker_le hρ hρly hε hα hν hβ hw hV
  have hDV : ‖Dker ε α ν β w V‖ ≤ 20 * ρ := norm_Dker_le hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ 1 / 100 * (1 / ly) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hly0]
    exact hρly
  rw [(hasDerivAt_QQm ly ε α ν β w V).deriv]
  have h1 : ‖((-1 / ly : ℝ) : ℂ)‖ = 1 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg ht0]
  have h2 : ‖(3 / 2 : ℂ) * Dker ε α ν β w V‖ ≤ 3 / 2 * (20 * ρ) := by
    have e : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_left hDV (by norm_num)
  have h3 : ‖((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1 / ly * (20 * ρ * V) := by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hI0 ht0
  have h4 : 1 / ly * (20 * ρ * V) ≤ 1 / ly * (20 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0
  have hsum : ‖((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
      - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 2 * (1 / ly) := by
    refine (norm_sub_le _ _).trans ?_
    have h12 := norm_add_le ((-1 / ly : ℝ) : ℂ) ((3 / 2 : ℂ) * Dker ε α ν β w V)
    linarith
  rw [norm_mul, Complex.norm_of_nonneg ht0]
  calc 1 / ly * ‖((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1 / ly * (2 * (1 / ly)) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 2 / ly ^ 2 := by ring

theorem SSlead_eq_integral_reflect (ly : ℝ) (ε α ν β w : ℂ) :
    SSlead ly ε α ν β w
      = ∫ u in (0 : ℝ)..ly, AAm ly (ε + w) (ly - u) * QQm ly ε α ν β w (ly - u) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly)
    (fun V : ℝ => AAm ly (ε + w) V * QQm ly ε α ν β w V) ly
  rw [sub_self, sub_zero] at h
  exact h.symm

theorem norm_SSlead_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) : ‖SSlead ly ε α ν β w‖ ≤ 6 / ly := by
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
    linarith
  have h : ‖∫ V in (0 : ℝ)..ly, AAm ly (ε + w) V * QQm ly ε α ν β w V‖
      ≤ 3 / ly * (2 / ly) * |ly - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun V hV => ?_
    rw [Set.uIoc_of_le hly0.le] at hV
    have hV' : V ∈ Set.Icc 0 ly := ⟨hV.1.le, hV.2⟩
    rw [norm_mul]
    exact mul_le_mul (norm_AAm_le hly hlam hV') (norm_QQm_le hly hρ hρly hε hα hν hβ hw hV')
      (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_pos hly0] at h
  unfold SSlead
  refine h.trans (le_of_eq ?_)
  field_simp
  norm_num

theorem continuous_QQm_joint (ly : ℝ) :
    Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      QQm ly x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by
  have hf : Continuous (Function.uncurry (fun (x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) (v : ℝ) =>
      ((dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v)) := by
    have hg1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ => (p.1.2 - p.2) / ly) := by
      fun_prop
    have h1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (LB.continuous_dPpoly.comp hg1)
    have hg : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((p.1.1, p.2) : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ)) := by
      fun_prop

    have h2 := continuous_Dker_joint.comp hg
    exact h1.mul h2
  have hI : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      ∫ v in (0 : ℝ)..x.2, ((dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_snd
  have hg0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => x.2 / ly) := by fun_prop
  have h0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((dPpoly (x.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (LB.continuous_dPpoly.comp hg0)
  exact continuous_const.mul (h0.add hI)

theorem continuous_SSlead (ly : ℝ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hA : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      AAm ly (p.1.1 + p.1.2.2.2.2) p.2) := by
    have hg : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.2 / ly) := by fun_prop
    have h1 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
        ((dPpoly (p.2 / ly) / ly : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((LB.continuous_dPpoly.comp hg).div_const ly)
    have h2 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((Ppoly (p.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (LB.continuous_Ppoly.comp hg)
    have h3 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.1.1 + p.1.2.2.2.2) := by
      fun_prop
    exact h1.add (h3.mul h2)
  have hf : Continuous (Function.uncurry (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (V : ℝ) =>
      AAm ly (x.1 + x.2.2.2.2) V * QQm ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 V)) :=
    hA.mul (continuous_QQm_joint ly)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 ly

end BHB.MTP
end
end Src_BHB_MainTP_LeadBd

section Src_BHB_MainTP_AAQQAux1

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP.AQ

open BHB.MT

theorem sum_Icc_sum_divisors {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, F d (k / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), F d e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk1, hkN⟩, hdk, hk0⟩ := h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have hdk' : d ≤ k := Nat.le_of_dvd (by omega) hdk
    exact ⟨⟨hd0, hdk'.trans hkN⟩, Nat.div_pos hdk' hd0, Nat.div_le_div_right hkN⟩
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdN⟩, he1, heN⟩ := h
    refine ⟨⟨Nat.mul_pos hd1 he1, ?_⟩, Dvd.intro _ rfl, (Nat.mul_pos hd1 he1).ne'⟩
    calc d * e ≤ d * (N / d) := Nat.mul_le_mul_left _ heN
      _ ≤ N := Nat.mul_div_le N d
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left e h.1.1]
  · rintro ⟨k, d⟩ h
    rfl

theorem sqfree_minFac_split {q : ℕ} (hq : Squarefree q) (hq2 : 2 ≤ q) :
    q.minFac.Prime ∧ Squarefree (q / q.minFac) ∧ q / q.minFac ∈ q.divisors ∧
    q / (q / q.minFac) = q.minFac ∧ q.minFac ∉ (q / q.minFac).primeFactors ∧
    q.primeFactors = insert q.minFac (q / q.minFac).primeFactors := by
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : q.minFac ∣ q := Nat.minFac_dvd q
  obtain ⟨m, hm⟩ := hdvd
  have hm' : q / q.minFac = m := by
    have e : q / q.minFac = q.minFac * m / q.minFac := by rw [← hm]
    rw [e, Nat.mul_div_cancel_left m hp.pos]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm; omega)
  have hsq : Squarefree (q.minFac * m) := hm ▸ hq
  obtain ⟨hcop, -, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
  have hnot : q.minFac ∉ m.primeFactors := by
    intro h
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop (Nat.dvd_of_mem_primeFactors h)
  rw [hm']
  refine ⟨hp, hsqm, ?_, ?_, hnot, ?_⟩
  · rw [Nat.mem_divisors]
    exact ⟨Dvd.intro_left _ hm.symm, by omega⟩
  · conv_lhs => rw [hm]
    exact Nat.mul_div_cancel _ hm0
  · conv_lhs => rw [hm]
    rw [hcop.primeFactors_mul, hp.primeFactors]
    rfl

theorem sum_sqfree_prod_le_exp {a : ℕ → ℝ} (N : ℕ) (ha : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ a p) :
    ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) := by
  set a' : ℕ → ℝ := fun p => if p.Prime ∧ p ≤ N then a p else 0 with ha'
  have ha'0 : ∀ p : ℕ, 0 ≤ a' p := by
    intro p
    simp only [ha']
    split_ifs with h
    · exact ha p h.1 h.2
    · exact le_rfl
  have h1 : ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p
      = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, a' p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    split_ifs with hsq
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd : p ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      simp only [ha']
      rw [if_pos ⟨hpp, hpd.trans hdN⟩]
    · rw [TA.moebius_sq_of_not_squarefree hsq, zero_mul]
  have h2 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a' p
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [ha']
    rw [if_pos ⟨hp.2, hp.1.2⟩]
  rw [h1, ← h2]
  exact (sum_sqfree_prod_le ha'0 N).trans (prod_primes_le_exp ha'0 N)

theorem sum_sqfree_ge_two_le {c : ℕ → ℝ} (hc : ∀ p : ℕ, 0 ≤ c p) (N : ℕ) :
    ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ q.primeFactors, c p
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
          * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e := by
  classical
  set G : ℕ → ℕ → ℝ := fun d e =>
    if Squarefree d ∧ e.Prime then (∏ p ∈ d.primeFactors, c p) * c e else 0 with hG
  have hG0 : ∀ d e, 0 ≤ G d e := by
    intro d e
    simp only [hG]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun p _ => hc p) (hc e)
    · exact le_rfl
  have hS0 : ∀ k : ℕ, 0 ≤ ∑ d ∈ k.divisors, G d (k / d) := fun k =>
    Finset.sum_nonneg fun d _ => hG0 d _
  calc ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ q.primeFactors, c p
      ≤ ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∑ d ∈ q.divisors, G d (q / d) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        obtain ⟨hp, hsqm, hdiv, hquot, hnot, hpf⟩ := sqfree_minFac_split hq.2 hq.1.1
        have h1 : ∏ p ∈ q.primeFactors, c p = G (q / q.minFac) (q / (q / q.minFac)) := by
          simp only [hG]
          rw [hquot, if_pos ⟨hsqm, hp⟩, hpf, Finset.prod_insert hnot, mul_comm]
        rw [h1]
        exact Finset.single_le_sum (fun d _ => hG0 d _) hdiv
    _ ≤ ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors, G d (q / d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_Icc] at hq
          rw [Finset.mem_Icc]
          exact ⟨by omega, hq.1.2⟩
        · intro q _ _
          exact hS0 q
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), G d e := sum_Icc_sum_divisors N G
    _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
          * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs with hsq
        · rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [hG]
          by_cases he : e.Prime
          · rw [if_pos ⟨hsq, he⟩, if_pos he]
          · rw [if_neg (fun h => he h.2), if_neg he]
        · refine Finset.sum_eq_zero fun e _ => ?_
          simp only [hG]
          rw [if_neg (fun h => hsq h.1)]

theorem sum_vonMangoldt_rpow_le {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * (n : ℝ) ^ (δ - 1)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ := by
  have hzpos : 0 < z := by linarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hK1 := PR.one_le_K
  set G : ℝ → ℝ := fun s => Real.exp (δ * s) with hG
  have hGC : ContDiff ℝ 1 G := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hGd : ∀ s, HasDerivAt G (δ * G s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => δ * s) δ s := by
      simpa using (hasDerivAt_id s).const_mul δ
    exact h1.exp.congr_deriv (by simp only [hG]; ring)
  have hderivG : deriv G = fun s => δ * G s := funext (fun s => (hGd s).deriv)
  have hGpos : ∀ s, 0 < G s := fun s => Real.exp_pos _
  have hGV : G (Real.log z) = z ^ δ := by
    simp only [hG]
    rw [Real.rpow_def_of_pos hzpos, mul_comm]
  have hG0 : G 0 = 1 := by simp [hG]
  have hzδ : 1 ≤ z ^ δ := Real.one_le_rpow hz hδ.le
  have hint2 : ∫ s in (0 : ℝ)..Real.log z, |deriv G s| = z ^ δ - 1 := by
    have habs : ∀ s, |deriv G s| = δ * G s := by
      intro s
      rw [hderivG]
      exact abs_of_pos (mul_pos hδ (hGpos s))
    simp_rw [habs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hGd s)
      ((continuous_const.mul hGC.continuous).intervalIntegrable _ _), hGV, hG0]
  have hint1 : ∫ s in (0 : ℝ)..Real.log z, G s = (z ^ δ - 1) / δ := by
    have hF : ∀ s ∈ Set.uIcc 0 (Real.log z), HasDerivAt (fun s => G s / δ) (G s) s := by
      intro s _
      exact ((hGd s).div_const δ).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hGC.continuous.intervalIntegrable _ _), hGV, hG0]
    ring
  have h := PR.sum_vonMangoldt_div_C1_aux G hGC (Real.log z) hlogz
  rw [Real.exp_log hzpos, hint1, hint2, hGV,
    abs_of_pos (show (0 : ℝ) < z ^ δ by linarith)] at h
  have hS : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n / n * G (Real.log n)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ := by
    have h' := (abs_le.mp h).2
    have h3 : (z ^ δ - 1) / δ ≤ 1 / δ * z ^ δ := by
      rw [div_le_iff₀ hδ]
      have : 1 / δ * z ^ δ * δ = z ^ δ := by field_simp
      linarith
    nlinarith
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n hn => ?_) hS
  rw [Finset.mem_Icc] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
  have e : (n : ℝ) ^ (δ - 1) = G (Real.log n) / n := by
    simp only [hG]
    rw [Real.rpow_sub_one hnpos.ne', Real.rpow_def_of_pos hnpos, mul_comm]
  rw [e]
  ring

theorem sum_prime_log_rpow_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p * (p : ℝ) ^ (δ - 1)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * x ^ δ := by
  refine le_trans ?_ (sum_vonMangoldt_rpow_le hδ hx)
  have h1 : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p * (p : ℝ) ^ (δ - 1)
      = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p * (p : ℝ) ^ (δ - 1) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n _ _
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem mobiusF_factor_le {p : ℕ} (hp : p.Prime) :
    0 < (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ ∧ (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ ≤ 3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : 0 < (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := Real.rpow_pos_of_pos hp0 _
  have hq23 : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 2 / 3 := by
    apply rpow_le_of_inv_cube_le (by linarith) (by norm_num)
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    calc ((p : ℝ) ^ 3)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
      _ ≤ (2 / 3) ^ 4 := by norm_num
  have h1q : 0 < 1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := by linarith
  refine ⟨inv_pos.mpr h1q, ?_⟩
  rw [inv_le_comm₀ h1q (by norm_num)]
  linarith

end BHB.MTP.AQ
end
end Src_BHB_MainTP_AAQQAux1

section Src_BHB_MainTP_AAQQ

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def GA (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ := exp (-lam * v) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)

namespace AQ

theorem exp_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 10) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

theorem hasDerivAt_expNeg (lam : ℂ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => exp (-lam * (v : ℂ))) (-lam * exp (-lam * (v : ℂ))) v := by
  have h1 : HasDerivAt (fun v : ℝ => -lam * (v : ℂ)) (-lam) v := by
    have := ((hasDerivAt_id' v).ofReal_comp).const_mul (-lam)
    simpa using this
  exact (h1.cexp).congr_deriv (by ring)

theorem hasDerivAt_PolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((Ppoly ((V - v) / ly) : ℝ) : ℂ))
      ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (hasDerivAt_Ppoly ((V - v) / ly)).comp v h1
  have h3 := h2.ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_dPolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ))
      ((-(1 / ly ^ 2) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (hasDerivAt_dPpoly ((V - v) / ly)).comp v h1
  have h3 := ((h2.div_const ly).neg).ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring

def GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  -lam * exp (-lam * (v : ℂ)) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)

def GA2 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1 / ly ^ 2 : ℝ) : ℂ))

theorem hasDerivAt_GA (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (GA ly lam V) (GA1 ly lam V v) v := by
  have h := (hasDerivAt_expNeg lam v).mul (hasDerivAt_PolyC ly V v)
  exact h

theorem hasDerivAt_GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (GA1 ly lam V) (GA2 ly lam V v) v := by
  have h1 := ((hasDerivAt_expNeg lam v).const_mul (-lam)).mul (hasDerivAt_PolyC ly V v)
  have h2 := (hasDerivAt_expNeg lam v).mul (hasDerivAt_dPolyC ly V v)
  have h := h1.add h2
  have e : GA1 ly lam V = (fun v : ℝ => -lam * exp (-lam * (v : ℂ)) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold GA2
  push_cast
  ring

theorem deriv_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (GA ly lam V) = GA1 ly lam V :=
  funext fun v => (hasDerivAt_GA ly lam V v).deriv

theorem deriv_GA1 (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (GA1 ly lam V) = GA2 ly lam V :=
  funext fun v => (hasDerivAt_GA1 ly lam V v).deriv

theorem contDiff_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : ContDiff ℝ 2 (GA ly lam V) := by
  have h1 : ContDiff ℝ 2 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 2 (fun v : ℝ => exp (-lam * (v : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul h1)
  have h3 : ContDiff ℝ 2 (fun v : ℝ => ((Ppoly ((V - v) / ly) : ℝ) : ℂ)) :=
    h1.comp (contDiff_Ppoly.comp ((contDiff_const.sub contDiff_id).div_const ly))
  exact h2.mul h3

theorem norm_expNeg_le {ly : ℝ} {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ ly) : ‖exp (-lam * (v : ℂ))‖ ≤ 10 / 9 := by
  rw [Complex.norm_exp]
  refine le_trans (Real.exp_le_exp.mpr ?_) exp_tenth_le
  have h1 : (-lam * (v : ℂ)).re ≤ ‖-lam * (v : ℂ)‖ := Complex.re_le_norm _
  have h2 : ‖-lam * (v : ℂ)‖ = ‖lam‖ * v := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]
  have h3 : ‖lam‖ * v ≤ ‖lam‖ * ly := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  linarith

end AQ

open AQ in

theorem AAn_eq {y : ℝ} (hy : 1 < y) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    AAn y lam n
      = ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
          (((μ a : ℝ) / a : ℝ) : ℂ) * GA (Real.log y) lam (Real.log (y / n)) (Real.log a) := by
  have _ := hny
  unfold AAn
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have e1 : (a : ℂ) ^ (-1 - lam) = (a : ℂ)⁻¹ * exp (-lam * ((Real.log a : ℝ) : ℂ)) := by
    rw [show (-1 - lam : ℂ) = -1 + -lam by ring, Complex.cpow_add _ _ haC, Complex.cpow_neg_one,
      Complex.cpow_def_of_ne_zero haC, Complex.natCast_log]
    congr 2
    ring
  have e2 : Pm y (n * a) = Ppoly ((Real.log (y / n) - Real.log a) / Real.log y) := by
    unfold Pm
    congr 2
    rw [Nat.cast_mul, ← div_div, Real.log_div (div_pos hy0 hn0).ne' ha0.ne']
  unfold GA
  rw [e1, e2]
  push_cast
  ring

open AQ in

theorem GA_facts {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) :
    ContDiff ℝ 2 (GA ly lam V) ∧ GA ly lam V V = 0 ∧ -(deriv (GA ly lam V) 0) = AAm ly lam V ∧
    ‖deriv (GA ly lam V) 0‖ ≤ 2 / ly ∧
    ∀ v ∈ Set.Icc 0 V, ‖deriv (deriv (GA ly lam V)) v‖ ≤ 2 / ly ^ 2 := by
  have hlamn : ‖lam‖ ≤ (1 / 10) / ly := by
    rw [le_div_iff₀ hly]
    exact hlam
  have hx : ∀ v ∈ Set.Icc 0 V, 0 ≤ (V - v) / ly ∧ (V - v) / ly ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (by linarith [hv.2]) hly.le, ?_⟩
    rw [div_le_one hly]
    linarith [hv.1, hV.2]
  have e0 : GA1 ly lam V 0 = -(AAm ly lam V) := by
    unfold GA1 AAm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast
    ring
  refine ⟨contDiff_GA ly lam V, ?_, ?_, ?_, ?_⟩
  · unfold GA
    rw [sub_self, zero_div, Ppoly_zero]
    simp
  · rw [deriv_GA, e0, neg_neg]
  · rw [deriv_GA, e0, norm_neg]
    obtain ⟨hx0, hx1⟩ := hx 0 ⟨le_rfl, hV.1⟩
    rw [sub_zero] at hx0 hx1
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    unfold AAm
    have h1 : ‖((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 2) / ly := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 hly.le)]
      exact div_le_div_of_nonneg_right hd1 hly.le
    have h2 : ‖lam * ((Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ (1 / 10) / ly := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      calc ‖lam‖ * Ppoly (V / ly) ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
        _ ≤ (1 / 10) / ly := by rw [mul_one]; exact hlamn
    refine (norm_add_le _ _).trans ?_
    have : (3 / 2) / ly + (1 / 10) / ly ≤ 2 / ly := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hly.le
    linarith
  · intro v hv
    rw [deriv_GA, deriv_GA1]
    obtain ⟨hx0, hx1⟩ := hx v hv
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    unfold GA2
    have hE := norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have hly2 : 0 < ly ^ 2 := by positivity
    have h1 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)‖ ≤ (1 / 100) / ly ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      have : ‖lam‖ ^ 2 ≤ ((1 / 10) / ly) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * Ppoly ((V - v) / ly) ≤ ((1 / 10) / ly) ^ 2 * 1 :=
            mul_le_mul this hP1 hP0 (by positivity)
        _ = (1 / 100) / ly ^ 2 := by rw [mul_one, div_pow]; norm_num
    have h2 : ‖2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 10) / ly ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd0 hly.le)]
      have h3 : dPpoly ((V - v) / ly) / ly ≤ (3 / 2) / ly :=
        div_le_div_of_nonneg_right hd1 hly.le
      have h4 : ‖(2 : ℂ)‖ * ‖lam‖ ≤ 2 * ((1 / 10) / ly) := by
        rw [Complex.norm_ofNat]
        linarith
      calc ‖(2 : ℂ)‖ * ‖lam‖ * (dPpoly ((V - v) / ly) / ly)
          ≤ 2 * ((1 / 10) / ly) * ((3 / 2) / ly) :=
            mul_le_mul h4 h3 (div_nonneg hd0 hly.le) (by positivity)
        _ = (3 / 10) / ly ^ 2 := by ring
    have h3 : ‖((1 / ly ^ 2 : ℝ) : ℂ)‖ = 1 / ly ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (131 / 100) / ly ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [h3]
      have : (1 / 100) / ly ^ 2 + (3 / 10) / ly ^ 2 + 1 / ly ^ 2 = (131 / 100) / ly ^ 2 := by
        ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (10 / 9) * ((131 / 100) / ly ^ 2) :=
          mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ 2 / ly ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hly2.le

open AQ in

theorem AAn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖AAn y lam n - (((n : ℝ) / φ n : ℝ) : ℂ) * AAm (Real.log y) lam (Real.log (y / n))‖
      ≤ C * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := mobius_moment_cplx hM
  refine ⟨2 * A, by positivity, ?_⟩
  intro y hy lam hlam n hn hny
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log (by positivity)
      (div_le_self hy0.le (by exact_mod_cast hn))⟩
  obtain ⟨hG, hGV, hG0, hG0n, hG2⟩ := GA_facts hly hlam hV
  have key := hA n hn (y / n) hz (GA (Real.log y) lam (Real.log (y / n))) hG
    (2 / Real.log y ^ 2) hG2
  rw [← AAn_eq (by linarith) lam hn hny, hGV, zero_mul, add_zero, hG0] at key
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hzr : (y / n) ^ (-(1 / 32) : ℝ) = ((n : ℝ) / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [hzr, mul_comm (AAm _ _ _)] at key
  refine key.trans ?_
  have hr : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h1 : ‖deriv (GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
      ≤ 2 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := mul_le_mul_of_nonneg_right hG0n hr
  calc A * mobiusF (1 / 32) n
        * (‖deriv (GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
          + 2 / Real.log y ^ 2)
      ≤ A * mobiusF (1 / 32) n
        * (2 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) + 2 / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hF.le)
    _ = 2 * A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by ring

theorem moebius_mul_prod_tau (τ : ℕ → ℂ) {q : ℕ} (hq : Squarefree q) :
    (μ q : ℂ) * ∏ p ∈ q.primeFactors, τ p
      = ∑ q₁ ∈ q.divisors, (μ (q / q₁) : ℂ) * ∏ p ∈ q₁.primeFactors, (1 - τ p) := by
  classical
  have hmu : ∀ m : ℕ, Squarefree m → (μ m : ℂ) = ∏ p ∈ m.primeFactors, (-1 : ℂ) := by
    intro m hm
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hm]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    norm_num
  have hq0 : q ≠ 0 := hq.ne_zero
  have hL : (μ q : ℂ) * ∏ p ∈ q.primeFactors, τ p
      = ∏ p ∈ q.primeFactors, ((1 - τ p) + (-1)) := by
    rw [hmu q hq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  rw [hL, Finset.prod_add]
  symm
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1 hd.2
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hq0⟩
    calc ∏ p ∈ S, p ∣ ∏ p ∈ q.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
      _ = q := Nat.prod_primeFactors_of_squarefree hq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd hd.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hdq : d * (q / d) = q := Nat.mul_div_cancel' hd.1
    have hsq' : Squarefree (d * (q / d)) := by rw [hdq]; exact hq
    obtain ⟨hcop, -, hsq⟩ := Nat.squarefree_mul_iff.mp hsq'
    have hpf : (q / d).primeFactors = q.primeFactors \ d.primeFactors := by
      conv_rhs => rw [← hdq]
      rw [hcop.primeFactors_mul, Finset.union_sdiff_cancel_left hcop.disjoint_primeFactors]
    rw [hmu _ hsq, hpf, mul_comm]

theorem QQn_eq_sum_LL {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    QQn y ε α ν β w n
      = ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ) := by
  classical
  have _ := hy
  have _ := hn
  set N := ⌊y / n⌋₊ with hN
  obtain ⟨Fq, hFq⟩ : ∃ Fq : ℕ → ℕ → ℂ, ∀ q₁ l, Fq q₁ l =
      if Squarefree q₁ ∧ Nat.Coprime q₁ n ∧ Nat.Coprime l (n * q₁) then
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((μ l : ℂ) / (l : ℂ) * (Pm y (n * q₁ * l) : ℂ)) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hR : ∑ q₁ ∈ (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
      = ∑ q₁ ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 (N / q₁), Fq q₁ l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have hfl : ⌊y / ((n : ℝ) * q₁)⌋₊ = N / q₁ := by
      rw [← div_div, Nat.floor_div_natCast]
    split_ifs with hc
    · unfold LLsum
      rw [hfl, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFq]
      by_cases hcl : Nat.Coprime l (n * q₁)
      · rw [if_pos hcl, if_pos ⟨hc.1, hc.2, hcl⟩]
        unfold Pm
        simp only [pow_zero, mul_one]
        push_cast
        ring
      · rw [if_neg hcl, if_neg (fun h => hcl h.2.2)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [hFq, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
  have hL : QQn y ε α ν β w n = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Fq d (k / d) := by
    unfold QQn
    rw [← hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : Nat.Coprime k n
    · rw [if_pos hc]
      by_cases hs : Squarefree k
      · rw [moebius_mul_prod_tau (taup ε α ν β w) hs, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hk0 : k ≠ 0 := (Nat.mem_divisors.mp hd).2
        have hdk' : d * (k / d) = k := Nat.mul_div_cancel' hdk
        have hsq' : Squarefree (d * (k / d)) := by rw [hdk']; exact hs
        obtain ⟨hcop, hsd, -⟩ := Nat.squarefree_mul_iff.mp hsq'
        have hdn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left hdk hc
        have hen : Nat.Coprime (k / d) n :=
          Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdk) hc
        rw [hFq, if_pos ⟨hsd, hdn, Nat.Coprime.mul_right hen hcop.symm⟩]
        have hnk : n * d * (k / d) = n * k := by rw [mul_assoc, hdk']
        rw [hnk]
        have hkC : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by rw [← Nat.cast_mul, hdk']
        have hd0 : (d : ℂ) ≠ 0 := by
          have : d ≠ 0 := fun h => hk0 (by rw [h] at hdk; exact Nat.eq_zero_of_zero_dvd hdk)
          exact_mod_cast this
        have he0 : ((k / d : ℕ) : ℂ) ≠ 0 := by
          have : k / d ≠ 0 := fun h => hk0 (by rw [← hdk', h, mul_zero])
          exact_mod_cast this
        rw [hkC]
        field_simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul,
          zero_div, zero_mul]
        refine (Finset.sum_eq_zero fun d hd => ?_).symm
        rw [hFq]
        split_ifs with hcond
        · have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hmu0 : μ (k / d) = 0 := by
            apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            intro hse
            apply hs
            rw [← hdk']
            exact Nat.squarefree_mul_iff.mpr
              ⟨(Nat.Coprime.coprime_mul_left_right hcond.2.2).symm, hcond.1, hse⟩
          rw [hmu0, Int.cast_zero, zero_div, zero_mul, mul_zero]
        · rfl
    · rw [if_neg hc]
      refine (Finset.sum_eq_zero fun d hd => ?_).symm
      rw [hFq, if_neg]
      intro hcond
      apply hc
      have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [← hdk']
      exact Nat.Coprime.mul_left hcond.2.1 (Nat.Coprime.coprime_mul_right_right hcond.2.2)
  rw [hL, hR]
  exact AQ.sum_Icc_sum_divisors N Fq

theorem sum_delta_le (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ z : ℝ), 1 ≤ ly → 0 < ρ →
    ρ * ly ≤ 1 / 100 → 1 ≤ z → Real.log z ≤ ly → ∀ dl : ℕ → ℝ,
    (∀ p : ℕ, p.Prime → Real.log p ≤ ly → 0 ≤ dl p ∧ dl p ≤ K * ρ * Real.log p) →
    ∑ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q / (q : ℝ) ≤ C ∧
    ∑ q ∈ (Finset.Icc 2 ⌊z⌋₊).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q * (q : ℝ) ^ ((1 / 32 : ℝ) - 1)
      ≤ C * ρ * z ^ (1 / 32 : ℝ) := by
  classical
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_div_le
  obtain ⟨K', hK'0, hKK'⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ K ≤ K' := ⟨|K|, abs_nonneg K, le_abs_self K⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4) := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    rw [hB']
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (3 * K' * (1 + A) / 100) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hKB : 0 ≤ 3 * K' * B' := by positivity
  refine ⟨E * (1 + 3 * K' * B'), by positivity, ?_⟩
  intro ly ρ z hly hρ hρly hz hzl dl hdl
  set N := ⌊z⌋₊ with hN
  have hz0 : 0 < z := by linarith
  have hρ1 : ρ ≤ 1 / 100 := by nlinarith
  have hNz : (N : ℝ) ≤ z := Nat.floor_le hz0.le
  have hpN : ∀ p : ℕ, p.Prime → p ≤ N → Real.log p ≤ ly := by
    intro p hp hpN'
    have h1 : (p : ℝ) ≤ z := (Nat.cast_le.mpr hpN').trans hNz
    exact (Real.log_le_log (by exact_mod_cast hp.pos) h1).trans hzl
  have hdl' : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ dl p ∧ dl p ≤ K' * ρ * Real.log p := by
    intro p hp hpN'
    obtain ⟨h0, h1⟩ := hdl p hp (hpN p hp hpN')
    refine ⟨h0, h1.trans ?_⟩
    have : 0 ≤ ρ * Real.log p := mul_nonneg hρ.le (Real.log_natCast_nonneg p)
    calc K * ρ * Real.log p = K * (ρ * Real.log p) := by ring
      _ ≤ K' * (ρ * Real.log p) := mul_le_mul_of_nonneg_right hKK' this
      _ = K' * ρ * Real.log p := by ring

  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ p, f p = (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ p, a p = dl p * f p / p := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ a p := by
    intro p hp hpN'
    have := (AQ.mobiusF_factor_le hp).1
    rw [ha, hf]
    exact div_nonneg (mul_nonneg (hdl' p hp hpN').1 this.le) (Nat.cast_nonneg p)
  have hale : ∀ p : ℕ, p.Prime → p ≤ N → a p ≤ 3 * K' * ρ * (Real.log p / p) := by
    intro p hp hpN'
    obtain ⟨hf0, hf3⟩ := AQ.mobiusF_factor_le hp
    obtain ⟨-, hd1⟩ := hdl' p hp hpN'
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hKl : 0 ≤ K' * ρ * Real.log p :=
      mul_nonneg (mul_nonneg hK'0 hρ.le) (Real.log_natCast_nonneg p)
    rw [ha, hf]
    calc dl p * (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ / p ≤ (K' * ρ * Real.log p) * 3 / p :=
          div_le_div_of_nonneg_right (mul_le_mul hd1 hf3 hf0.le hKl) hp0.le
      _ = 3 * K' * ρ * (Real.log p / p) := by ring

  have hsum_a : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p ≤ 3 * K' * (1 + A) / 100 := by
    have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 3 * K' * ρ * (Real.log p / p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      exact hale p hp.2 hp.1.2
    rw [← Finset.mul_sum] at h1
    have h2 := hA z hz
    have h3 : ρ * Real.log z ≤ 1 / 100 :=
      (mul_le_mul_of_nonneg_left hzl hρ.le).trans hρly
    have h4 : ρ * A ≤ A / 100 := by nlinarith
    have h5 : ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p ≤ (1 + A) / 100 := by
      calc ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p
          ≤ ρ * (Real.log z + A) := mul_le_mul_of_nonneg_left h2 hρ.le
        _ ≤ (1 + A) / 100 := by nlinarith
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p
        ≤ 3 * K' * ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p := h1
      _ = 3 * K' * (ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p) := by ring
      _ ≤ 3 * K' * ((1 + A) / 100) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 3 * K' * (1 + A) / 100 := by ring

  have hS1 : ∑ q ∈ (Finset.Icc 1 N).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q / (q : ℝ)
      = ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsq := (Finset.mem_filter.mp hq).2
    unfold mobiusF
    rw [TA.cast_eq_prod_of_squarefree hsq, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [ha, hf]
  have hSa : ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p ≤ E := by
    refine (AQ.sum_sqfree_prod_le_exp N ha0).trans ?_
    rw [hE]
    exact Real.exp_le_exp.mpr hsum_a
  refine ⟨?_, ?_⟩
  · rw [hS1]
    refine hSa.trans ?_
    have : E * 1 ≤ E * (1 + 3 * K' * B') := mul_le_mul_of_nonneg_left (by linarith) hE0.le
    linarith

  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ p, c p =
      if p.Prime ∧ p ≤ N then a p * (p : ℝ) ^ (1 / 32 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ p, 0 ≤ c p := by
    intro p
    rw [hc]
    split_ifs with h
    · exact mul_nonneg (ha0 p h.1 h.2) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    · exact le_rfl
  have hS2 : ∑ q ∈ (Finset.Icc 2 N).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q * (q : ℝ) ^ ((1 / 32 : ℝ) - 1)
      = ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ q.primeFactors, c p := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨-, hqN⟩, hsq⟩ := hq
    unfold mobiusF
    rw [TA.cast_eq_prod_of_squarefree hsq,
      ← Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN' : p ≤ N := (Nat.le_of_mem_primeFactors hp).trans hqN
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [hc, if_pos ⟨hpp, hpN'⟩, ha, hf, Real.rpow_sub_one hp0]
    ring
  have hprod_c : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      ∏ p ∈ d.primeFactors, c p = (∏ p ∈ d.primeFactors, a p) * (d : ℝ) ^ (1 / 32 : ℝ) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨-, hdN⟩, hsq⟩ := hd
    rw [TA.cast_eq_prod_of_squarefree hsq,
      ← Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN' : p ≤ N := (Nat.le_of_mem_primeFactors hp).trans hdN
    rw [hc, if_pos ⟨hpp, hpN'⟩]
  have hinner : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
        ≤ 3 * K' * ρ * B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ)) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdN⟩, -⟩ := hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hNd1 : 1 ≤ N / d := (Nat.one_le_div_iff hd1).mpr hdN
    have hx1 : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hNd1
    have h1 : ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
        ≤ ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime,
            3 * K' * ρ * (Real.log e * (e : ℝ) ^ ((1 / 32 : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at he
      obtain ⟨⟨-, heN⟩, hep⟩ := he
      have heN' : e ≤ N := heN.trans (Nat.div_le_self N d)
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast hep.ne_zero
      rw [hc, if_pos ⟨hep, heN'⟩]
      have hr : 0 ≤ (e : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg e) _
      calc a e * (e : ℝ) ^ (1 / 32 : ℝ)
          ≤ 3 * K' * ρ * (Real.log e / e) * (e : ℝ) ^ (1 / 32 : ℝ) :=
            mul_le_mul_of_nonneg_right (hale e hep heN') hr
        _ = 3 * K' * ρ * (Real.log e * (e : ℝ) ^ ((1 / 32 : ℝ) - 1)) := by
            rw [Real.rpow_sub_one he0]
            ring
    rw [← Finset.mul_sum] at h1
    have h2 := AQ.sum_prime_log_rpow_le (δ := 1 / 32) (by norm_num) hx1
    rw [Nat.floor_natCast, ← hB'] at h2
    have h3 : ((N / d : ℕ) : ℝ) ^ (1 / 32 : ℝ) ≤ z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ) := by
      rw [← Real.div_rpow hz0.le hd0.le]
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
      calc ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
        _ ≤ z / d := div_le_div_of_nonneg_right hNz hd0.le
    have hKρ : 0 ≤ 3 * K' * ρ := by positivity
    calc ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
        ≤ 3 * K' * ρ * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime,
            Real.log e * (e : ℝ) ^ ((1 / 32 : ℝ) - 1) := h1
      _ ≤ 3 * K' * ρ * (B' * ((N / d : ℕ) : ℝ) ^ (1 / 32 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hKρ
      _ ≤ 3 * K' * ρ * (B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB'0) hKρ
      _ = 3 * K' * ρ * B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ)) := by ring
  have hzr : 0 ≤ z ^ (1 / 32 : ℝ) := Real.rpow_nonneg hz0.le _
  rw [hS2]
  refine (AQ.sum_sqfree_ge_two_le hc0 N).trans ?_
  calc ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
        * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
        * (3 * K' * ρ * B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ))) :=
        Finset.sum_le_sum fun d hd =>
          mul_le_mul_of_nonneg_left (hinner d hd) (Finset.prod_nonneg fun p _ => hc0 p)
    _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
          3 * K' * ρ * B' * z ^ (1 / 32 : ℝ) * ∏ p ∈ d.primeFactors, a p := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hprod_c d hd]
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hd0 : (0 : ℝ) < (d : ℝ) ^ (1 / 32 : ℝ) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hd1) _
        field_simp
    _ = 3 * K' * ρ * B' * z ^ (1 / 32 : ℝ)
          * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, a p := by
        rw [Finset.mul_sum]
    _ ≤ 3 * K' * ρ * B' * z ^ (1 / 32 : ℝ) * E :=
        mul_le_mul_of_nonneg_left hSa (by positivity)
    _ ≤ E * (1 + 3 * K' * B') * ρ * z ^ (1 / 32 : ℝ) := by
        have h1 : 0 ≤ E * ρ * z ^ (1 / 32 : ℝ) := by positivity
        nlinarith

theorem QQn_main_eq {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)
      = (((n : ℝ) / φ n : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ)
          * ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
              (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
                * ((dPpoly ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
  obtain ⟨⟨hq1, -⟩, hsq, hcop⟩ := hq₁
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq1
  have hφn : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn
  have hφq : (0 : ℝ) < φ q₁ := by exact_mod_cast Nat.totient_pos.mpr hq1
  have htot : ((φ (n * q₁) : ℕ) : ℝ) = (φ n : ℝ) * φ q₁ := by
    rw [Nat.totient_mul hcop.symm, Nat.cast_mul]
  have hprod : ∏ p ∈ q₁.primeFactors, ((p : ℂ) - 1) = ((φ q₁ : ℝ) : ℂ) := by
    rw [TA.totient_cast_of_squarefree hsq, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ => by push_cast; ring
  have hlog : Real.log (y / ((n : ℝ) * q₁)) = Real.log (y / n) - Real.log q₁ := by
    rw [← div_div, Real.log_div (div_pos hy0 hn0).ne' hq0.ne']
  rw [Finset.prod_div_distrib, hprod, hlog, htot]
  have hφnC : ((φ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφn.ne'
  have hφqC : ((φ q₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφq.ne'
  have hqC : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hlyC : ((Real.log y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  push_cast
  field_simp

namespace AQ

theorem sum_sqfree_Icc_one {M : Type*} [AddCommMonoid M] (g : ℕ → M) {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, g q
      = g 1 + ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, g q := by
  have h : (Finset.Icc 1 N).filter Squarefree = insert 1 ((Finset.Icc 2 N).filter Squarefree) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hq : q = 1
      · exact Or.inl hq
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        exact ⟨⟨le_rfl, hN⟩, squarefree_one⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [h, Finset.sum_insert]
  simp

theorem Ppoly_C2_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Ppoly x| + |deriv Ppoly x| + |deriv (deriv Ppoly) x| ≤ 4 := by
  intro x hx
  obtain ⟨h0, h1⟩ := Ppoly_mem hx.1 hx.2
  obtain ⟨h2, h3⟩ := dPpoly_mem hx.1 hx.2
  have e2 : |deriv (deriv Ppoly) x| = 1 := by
    rw [deriv_Ppoly, deriv_dPpoly]
    norm_num
  rw [e2, deriv_Ppoly, abs_of_nonneg h0, abs_of_nonneg h2]
  linarith

theorem hasDerivAt_dPolyF (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) ((1 / ly : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := ((hasDerivAt_dPpoly ((V - v) / ly)).comp v h1).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast
  ring

theorem contDiff_dPolyF (ly V : ℝ) :
    ContDiff ℝ 1 (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 1 dPpoly := by
    unfold dPpoly
    exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _
  exact h1.comp (h2.comp ((contDiff_const.sub contDiff_id).div_const ly))

theorem varpi_nonneg (n : ℕ) : 0 ≤ varpi n := by
  unfold varpi
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

end AQ

namespace AQ

theorem term_le {A y LL M : ℝ} {n q₁ : ℕ} (D : ℂ) (dl : ℝ) (hD : ‖D‖ = dl) (hy0 : 0 < y)
    (hly : 0 < Real.log y) (hn : 1 ≤ n) (hq1 : 1 ≤ q₁) (hcop : Nat.Coprime q₁ n)
    (hLL : |LL - M| ≤ A * 4 * mobiusF (1 / 32) (n * q₁)
      * (((n : ℝ) * q₁ / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) :
    ‖D / (q₁ : ℂ) * (LL : ℂ) - D / (q₁ : ℂ) * (M : ℂ)‖
      ≤ 4 * |A| * mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
            * (dl * mobiusF (1 / 32) q₁ * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
          + 1 / Real.log y ^ 2 * (dl * mobiusF (1 / 32) q₁ / (q₁ : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq1
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hFq0 : 0 < mobiusF (1 / 32) q₁ := mobiusF_pos (by norm_num) q₁
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hFmul : mobiusF (1 / 32) (n * q₁) = mobiusF (1 / 32) n * mobiusF (1 / 32) q₁ := by
    simp only [mobiusF_eq_pprod]
    exact pprod_mul_of_coprime _ hcop.symm
  have hpow : ((n : ℝ) * q₁ / y) ^ (1 / 32 : ℝ)
      = ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) := by
    rw [show (n : ℝ) * q₁ / y = (n / y) * q₁ by ring,
      Real.mul_rpow (div_nonneg hn0.le hy0.le) hq0.le]
  rw [hFmul, hpow] at hLL
  have hqs : (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1) = (q₁ : ℝ) ^ (1 / 32 : ℝ) / q₁ :=
    Real.rpow_sub_one hq0.ne' _
  have hqs0 : 0 ≤ (q₁ : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_nonneg hq0.le _
  have hdl0 : 0 ≤ dl := hD ▸ norm_nonneg D
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_div,
    Complex.norm_natCast, hD, hqs]
  have hX0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) / Real.log y
      + 1 / Real.log y ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg hr0 hqs0) hly.le)
      (div_nonneg zero_le_one (pow_nonneg hly.le 2))
  have hAA : A * 4 * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁)
      ≤ |A| * 4 * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) (by norm_num))
      (mul_nonneg hFn0.le hFq0.le)
  have hLL' := hLL.trans (mul_le_mul_of_nonneg_right hAA hX0)
  calc dl / (q₁ : ℝ) * |LL - M|
      ≤ dl / (q₁ : ℝ) * (|A| * 4 * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁)
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) / Real.log y
            + 1 / Real.log y ^ 2)) :=
        mul_le_mul_of_nonneg_left hLL' (div_nonneg hdl0 hq0.le)
    _ = _ := by ring

theorem err1_sum_le {S : Finset ℕ} {e : ℕ → ℂ} {t0 t1 : ℕ → ℝ} {K r ly Cd ρ ζ : ℝ}
    (he : ∀ q ∈ S, ‖e q‖ ≤ K * (r / ly * t1 q + 1 / ly ^ 2 * t0 q))
    (h1 : ∑ q ∈ S, t1 q ≤ 1 + Cd * ρ * ζ) (h0 : ∑ q ∈ S, t0 q ≤ Cd)
    (hrz : r * ζ = 1) (hρl : ρ / ly ≤ 1 / ly ^ 2) (hK : 0 ≤ K) (hCd : 0 ≤ Cd)
    (hrl : 0 ≤ r / ly) (hly2 : 0 ≤ 1 / ly ^ 2) :
    ‖∑ q ∈ S, e q‖ ≤ K * (1 + 2 * Cd) * (r / ly + 1 / ly ^ 2) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc K * (r / ly * ∑ q ∈ S, t1 q + 1 / ly ^ 2 * ∑ q ∈ S, t0 q)
      ≤ K * (r / ly * (1 + Cd * ρ * ζ) + 1 / ly ^ 2 * Cd) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hrl)
          (mul_le_mul_of_nonneg_left h0 hly2)) hK
    _ = K * (r / ly + Cd * (ρ / ly) * (r * ζ) + Cd * (1 / ly ^ 2)) := by ring
    _ = K * (r / ly + Cd * (ρ / ly) + Cd * (1 / ly ^ 2)) := by rw [hrz, mul_one]
    _ ≤ K * (r / ly + Cd * (1 / ly ^ 2) + Cd * (1 / ly ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have := mul_le_mul_of_nonneg_left hρl hCd
        linarith
    _ ≤ K * (1 + 2 * Cd) * (r / ly + 1 / ly ^ 2) := by
        nlinarith [mul_nonneg hK hly2, mul_nonneg hK (mul_nonneg hCd hrl)]

theorem err2_le {c l B V : ℝ} {X : ℂ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hB : 0 ≤ B)
    (hVl : V * l ≤ 1) (hX : ‖X‖ ≤ B * (3 / 2 + V * l)) :
    ‖(c : ℂ) * (l : ℂ) * X‖ ≤ 5 / 2 * B * (c * l) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hl]
  have hcl : 0 ≤ c * l := mul_nonneg hc hl
  calc c * l * ‖X‖ ≤ c * l * (B * (3 / 2 + V * l)) := mul_le_mul_of_nonneg_left hX hcl
    _ ≤ c * l * (B * (5 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hcl
        apply mul_le_mul_of_nonneg_left _ hB
        linarith
    _ = 5 / 2 * B * (c * l) := by ring

theorem final_le {Q X Y Z W c l Qm : ℂ} {a b R1 R2 : ℝ}
    (hQ : Q = X) (hY : Y = c * l * Z) (hQm : Qm = l * W)
    (h1 : ‖X - Y‖ ≤ a * R1) (h2 : ‖c * l * (Z - W)‖ ≤ b * R2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) :
    ‖Q - c * Qm‖ ≤ (a + b) * (R1 + R2) := by
  have e : Q - c * Qm = (X - Y) + c * l * (Z - W) := by
    rw [hQ, hY, hQm]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_nonneg ha hR2, mul_nonneg hb hR1]

end AQ

theorem QQn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ C * (mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
          + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨4 * |A| * (1 + 2 * Cd) + 5 / 2 * Cp, 3, by positivity, ?_⟩
  intro y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny

  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 1 ≤ y := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) h'
  have hly : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV0 : 0 ≤ Real.log (y / n) := Real.log_nonneg hz
  have hVly : Real.log (y / n) ≤ Real.log y :=
    Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
  have hN1 : 1 ≤ ⌊y / n⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hρl : ρ / Real.log y ≤ 1 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hly (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hρly hly.le]
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hrz : ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn0.le hy0.le) hz0.le, div_mul_div_comm, mul_comm (n : ℝ) y,
      div_self (by positivity), Real.one_rpow]
  have hly2 : 0 ≤ 1 / Real.log y ^ 2 := div_nonneg zero_le_one (pow_nonneg hly.le 2)
  have hrl : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := div_nonneg hr0 hly.le
  have hc0 : 0 ≤ (n : ℝ) / φ n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hly.le
  have hvar := AQ.varpi_nonneg n

  have hdl : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      0 ≤ ‖1 - taup ε α ν β w p‖ ∧ ‖1 - taup ε α ν β w p‖ ≤ Kd * ρ * Real.log p := by
    intro p hp hpl
    exact ⟨norm_nonneg _, hKd ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly)
      ε α ν β w hε hα hν hβ hw⟩
  obtain ⟨hT0, hT1⟩ := hCd (Real.log y) ρ (y / n) hly1 hρ hρly hz hVly
    (fun p => ‖1 - taup ε α ν β w p‖) hdl
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Squarefree := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hS0 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q / (q : ℝ) ≤ Cd := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans hT0
    exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
      (mobiusF_pos (by norm_num) q).le) (Nat.cast_nonneg q)
  have hS1 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q
        * (q : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 1 + Cd * ρ * (y / n) ^ (1 / 32 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans ?_
    · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
        (mobiusF_pos (by norm_num) q).le) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    · rw [AQ.sum_sqfree_Icc_one _ hN1]
      simp only [Nat.primeFactors_one, Finset.prod_empty, mobiusF_one, Nat.cast_one,
        Real.one_rpow, mul_one]
      linarith

  have hterm : ∀ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      ‖(∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ 4 * |A| * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
            + 1 / Real.log y ^ 2
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  / (q₁ : ℝ))) := by
    intro q₁ hq₁
    rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
    obtain ⟨⟨hq1, hqN⟩, -, hcop⟩ := hq₁
    have hq1' : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hkk1 : (1 : ℝ) ≤ (n : ℝ) * q₁ := by nlinarith
    have hkky : (n : ℝ) * q₁ ≤ y := by
      have h1 : (q₁ : ℝ) ≤ y / n := (Nat.cast_le.mpr hqN).trans (Nat.floor_le hz0.le)
      rw [le_div_iff₀ hn0] at h1
      linarith
    have hLL := (hA Ppoly 4 contDiff_Ppoly Ppoly_zero AQ.Ppoly_C2_bound y hy2 ((n : ℝ) * q₁)
      hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    rw [deriv_Ppoly] at hLL
    exact AQ.term_le _ _ (norm_prod _ _) hy0 hly hn hq1 hcop hLL
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl (mul_nonneg (by positivity) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1

  have hP := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn (Real.log (y / n))
    ⟨hV0, hVly⟩ (fun v : ℝ => ((dPpoly ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    (AQ.contDiff_dPolyF _ _) (3 / 2) (1 / Real.log y)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      obtain ⟨h0, h1⟩ := dPpoly_mem hx0 hx1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
    (by
      intro v _
      rw [(AQ.hasDerivAt_dPolyF _ _ v).deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hl0])
  rw [Real.exp_log hz0] at hP
  simp only [sub_zero] at hP
  have hVl : Real.log (y / n) * (1 / Real.log y) ≤ 1 := by
    rw [mul_one_div, div_le_one hly]
    exact hVly
  have hE2 := AQ.err2_le hc0 hl0 (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)) hVl hP
  have hE1' := hE1.trans_eq (show 4 * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = 4 * |A| * (1 + 2 * Cd) * (mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) by ring)
  have hE2' := hE2.trans_eq (show 5 / 2 * (Cp * ρ * (1 + varpi n)) * ((n : ℝ) / φ n * (1 / Real.log y))
      = 5 / 2 * Cp * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) by ring)
  exact AQ.final_le (Qm := QQm (Real.log y) ε α ν β w (Real.log (y / n)))
    (QQn_eq_sum_LL hy1 ε α ν β w hn) (QQn_main_eq hy1 ε α ν β w hn) rfl
    hE1' hE2' (by positivity) (by positivity) (mul_nonneg hFn0.le (add_nonneg hrl hly2))
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)

end BHB.MTP
end
end Src_BHB_MainTP_AAQQ

section Src_BHB_MainTP_SqfreeW

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem prod_eq_sum_divisors_sub_one (t : ℕ → ℂ) {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, t p = ∑ m ∈ n.divisors, ∏ p ∈ m.primeFactors, (t p - 1) := by
  have h1 : ∏ p ∈ n.primeFactors, t p = ∏ p ∈ n.primeFactors, (1 + (t p - 1)) :=
    Finset.prod_congr rfl fun p _ => by ring
  rw [h1, Finset.prod_one_add]
  have hn0 : n ≠ 0 := hn.ne_zero
  refine Finset.sum_nbij' (fun S => ∏ p ∈ S, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hn0⟩
    calc ∏ p ∈ S, p ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1 hd.2
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hd.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)]

theorem sum_sqfree_prod_gt_one_le {a : ℕ → ℝ} (ha : ∀ p : ℕ, 0 ≤ a p) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ m.primeFactors, a p
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := (sum_sqfree_prod_le ha N).trans (prod_primes_le_exp ha N)
  have h1 : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, a p
      = 1 + ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ m.primeFactors, a p := by
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert (by simp), Finset.sum_filter]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [TA.moebius_sq_of_squarefree hd, one_mul]
      · rw [TA.moebius_sq_of_not_squarefree hd, zero_mul]
  linarith

namespace SF

theorem sum_Icc_sum_divisors {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, F d (k / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), F d e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk1, hkN⟩, hdk, hk0⟩ := h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have hdk' : d ≤ k := Nat.le_of_dvd (by omega) hdk
    exact ⟨⟨hd0, hdk'.trans hkN⟩, Nat.div_pos hdk' hd0, Nat.div_le_div_right hkN⟩
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdN⟩, he1, heN⟩ := h
    refine ⟨⟨Nat.mul_pos hd1 he1, ?_⟩, Dvd.intro _ rfl, (Nat.mul_pos hd1 he1).ne'⟩
    calc d * e ≤ d * (N / d) := Nat.mul_le_mul_left _ heN
      _ ≤ N := Nat.mul_div_le N d
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left e h.1.1]
  · rintro ⟨k, d⟩ h
    rfl

theorem sum_weight_eq_cw (t : ℕ → ℂ) (G : ℝ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((SQ.cw n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
      = ∑ m ∈ Finset.Icc 1 N, ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) *
          ∑ e ∈ (Finset.Icc 1 (N / m)).filter (fun e => Nat.Coprime e m),
            ((SQ.cw e : ℝ) : ℂ) * G (Real.log m + Real.log e) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℂ, F = fun m e : ℕ => ((SQ.cw (m * e) : ℝ) : ℂ) *
      (∏ p ∈ m.primeFactors, (t p - 1)) * G (Real.log ((m * e : ℕ) : ℝ)) := ⟨_, rfl⟩
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      ((SQ.cw n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ m ∈ n.divisors, F m (n / m) := by
    intro n _
    simp only [hF]
    by_cases hsq : Squarefree n
    · rw [prod_eq_sum_divisors_sub_one t hsq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
    · rw [SQ.cw_eq_zero hsq, Complex.ofReal_zero, zero_mul, zero_mul]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), SQ.cw_eq_zero hsq,
        Complex.ofReal_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl h1, sum_Icc_sum_divisors]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm0 : (m : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hm).1
    exact Nat.cast_ne_zero.mpr (by omega)
  have he0 : (e : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.mp he).1
    exact Nat.cast_ne_zero.mpr (by omega)
  simp only [hF]
  split_ifs with hc
  · rw [SQ.cw_mul_of_coprime hc.symm, Nat.cast_mul, Real.log_mul hm0 he0]
    push_cast
    ring
  · have hns : ¬ Squarefree (m * e) := fun h => hc (Nat.squarefree_mul_iff.mp h).1.symm
    rw [SQ.cw_eq_zero hns, Complex.ofReal_zero, zero_mul, zero_mul]

theorem exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  linarith

theorem log_div_le {p : ℕ} (hp : p.Prime) :
    Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  rw [le_div_iff₀ hl2, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  nlinarith

end SF

theorem sum_tprime_le (K₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ →
    ρ * ly ≤ 1 / 100 → ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) → ∀ V ∈ Set.Icc 0 ly,
    ∑ m ∈ (Finset.Icc 2 ⌊Real.exp V⌋₊).filter Squarefree,
        (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) ≤ C * ρ := by
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_sq_div_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |K₀| * (A / Real.log 2) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * Real.exp D, by positivity, fun ly ρ hly hρ hρly t ht V hV => ?_⟩
  set N := ⌊Real.exp V⌋₊ with hN
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly
    linarith
  set a : ℕ → ℝ := fun p => |K₀| * ρ * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) with ha_def
  have ha : ∀ p : ℕ, 0 ≤ a p := by
    intro p
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hden : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · have : (1 : ℝ) ≤ p := by exact_mod_cast hp
        exact mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hρ.le) (div_nonneg hlog hden)

  have hterm : ∀ m ∈ (Finset.Icc 2 N).filter Squarefree,
      (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) ≤ ∏ p ∈ m.primeFactors, a p := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm2, hmN⟩, hsq⟩ := hm
    have hmV : Real.log m ≤ V := (CX.log_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)).2
    rw [TA.totient_cast_of_squarefree hsq, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
    · have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      exact div_nonneg (norm_nonneg _) (by linarith)
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpm : (p : ℝ) ≤ m := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hlogp : Real.log p ≤ ly := (Real.log_le_log hp0 hpm).trans (hmV.trans hV.2)
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have h1 := ht p hpp hlogp
      have h2 : K₀ * ρ * Real.log p / p ≤ |K₀| * ρ * Real.log p / p := by
        refine div_le_div_of_nonneg_right ?_ hp0.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self K₀) hρ.le) hlog0
      calc ‖t p - 1‖ / ((p : ℝ) - 1) ≤ (|K₀| * ρ * Real.log p / p) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right (h1.trans h2) hp1.le
        _ = a p := by
            rw [ha_def]
            field_simp

  have hsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p ≤ D * ρ := by
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            |K₀| * ρ * (Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (SF.log_div_le (Finset.mem_filter.mp hp).2) (mul_nonneg (abs_nonneg _) hρ.le)
      _ = |K₀| * ρ * ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) / Real.log 2) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ |K₀| * ρ * (A / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hA N) hl2.le)
            (mul_nonneg (abs_nonneg _) hρ.le)
      _ = D * ρ := by rw [hD]; ring
  have hDρ : D * ρ ≤ D := by nlinarith
  calc ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ)
      ≤ ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ m.primeFactors, a p :=
        Finset.sum_le_sum hterm
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) - 1 :=
        sum_sqfree_prod_gt_one_le ha N
    _ ≤ Real.exp (D * ρ) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1
    _ ≤ D * ρ * Real.exp (D * ρ) := SF.exp_sub_one_le _
    _ ≤ D * ρ * Real.exp D :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDρ) (mul_nonneg hD0 hρ.le)
    _ = D * Real.exp D * ρ := by ring

theorem sum_sqfree_weight (K₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ →
    ρ * ly ≤ 1 / 100 → ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) →
    ∀ V ∈ Set.Icc 0 ly, ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ M₀ M₁ : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖G v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv G v‖ ≤ M₁) →
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊,
            (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
          - ∫ v in (0 : ℝ)..V, G v‖ ≤ C * (M₀ + V * M₁) := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := sum_sqfree_C1_cplx
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_sum_sqfree_coprime_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := sum_tprime_le K₀
  refine ⟨A₁ + C₁ * A₂, by positivity, fun ly ρ hly hρ hρly t ht V hV G hG M₀ M₁ h0 h1 => ?_⟩
  have hV0 : 0 ≤ V := hV.1
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV0⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV0⟩)
  have hρ1 : ρ ≤ 1 / 100 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly
    linarith
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hmain := hA₁ G hG V hV0 M₀ M₁ h0 h1
  have htp := hC₁ ly ρ hly hρ hρly t ht V hV
  set N := ⌊Real.exp V⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (Real.one_le_exp hV0)

  set I : ℕ → ℂ := fun m => ∑ e ∈ (Finset.Icc 1 (N / m)).filter (fun e => Nat.Coprime e m),
    ((SQ.cw e : ℝ) : ℂ) * G (Real.log m + Real.log e) with hI
  have hI1 : I 1 = ∑ k ∈ Finset.Icc 1 N, ((SQ.cw k : ℝ) : ℂ) * G (Real.log k) := by
    simp [hI]
  have hIm : ∀ m ∈ Finset.Icc 2 N, ‖I m‖ ≤ A₂ * (1 + V) * M₀ := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
    have hmV : Real.log m ≤ V := (CX.log_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)).2
    have hfl : ⌊Real.exp (V - Real.log m)⌋₊ = N / m := by
      rw [Real.exp_sub, Real.exp_log hm0, Nat.floor_div_natCast]
    have h := hA₂ m (fun s => G (Real.log m + s)) (V - Real.log m) (by linarith) M₀
      (fun s hs => h0 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hfl] at h
    refine le_trans h ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA₂0) hM₀

  have hdec : ∑ n ∈ Finset.Icc 1 N,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
      = I 1 + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m := by
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h : ∑ n ∈ Finset.Icc 1 N,
          ((SQ.cw n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ m ∈ Finset.Icc 1 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m :=
      SF.sum_weight_eq_cw t G N
    have hcw1 : SQ.cw 1 = 1 := by simp [SQ.cw]
    calc ∑ n ∈ Finset.Icc 1 N,
          (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ m ∈ Finset.Icc 1 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m := h
      _ = I 1 + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m := by
        rw [hins, Finset.sum_insert (by simp), hcw1, Nat.primeFactors_one, Finset.prod_empty,
          Complex.ofReal_one, one_mul, one_mul]

  have hrest : ‖∑ m ∈ Finset.Icc 2 N,
      ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖
      ≤ C₁ * ρ * (A₂ * (1 + V) * M₀) := by
    calc ‖∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖
        ≤ ∑ m ∈ Finset.Icc 2 N,
          ‖((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 2 N, (if Squarefree m then
            (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) else 0) * (A₂ * (1 + V) * M₀) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (SQ.cw_nonneg m),
            norm_prod]
          split_ifs with hsq
          · have hcw : SQ.cw m = 1 / (φ m : ℝ) := by
              unfold SQ.cw
              rw [TA.moebius_sq_of_squarefree hsq]
            rw [hcw, one_div_mul_eq_div]
            refine mul_le_mul_of_nonneg_left (hIm m hm) (div_nonneg ?_ (by positivity))
            exact Finset.prod_nonneg fun p _ => norm_nonneg _
          · rw [SQ.cw_eq_zero hsq, zero_mul, zero_mul, zero_mul]
      _ = (∑ m ∈ (Finset.Icc 2 N).filter Squarefree,
            (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ)) * (A₂ * (1 + V) * M₀) := by
          rw [← Finset.sum_mul, Finset.sum_filter]
      _ ≤ C₁ * ρ * (A₂ * (1 + V) * M₀) :=
          mul_le_mul_of_nonneg_right htp (by positivity)
  rw [hdec]
  have hmain' : ‖I 1 - ∫ v in (0 : ℝ)..V, G v‖ ≤ A₁ * (M₀ + V * M₁) := by
    rw [hI1]
    exact hmain
  have hVM : 0 ≤ V * M₁ := mul_nonneg hV0 hM₁
  have hρ1V : ρ * (1 + V) ≤ 1 := by linarith
  have hfin : C₁ * ρ * (A₂ * (1 + V) * M₀) ≤ C₁ * A₂ * M₀ := by
    have h2 : C₁ * ρ * (A₂ * (1 + V) * M₀) = C₁ * A₂ * M₀ * (ρ * (1 + V)) := by ring
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) hρ1V
  calc ‖I 1 + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m
        - ∫ v in (0 : ℝ)..V, G v‖
      = ‖(I 1 - ∫ v in (0 : ℝ)..V, G v) + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖ := by
        congr 1
        ring
    _ ≤ A₁ * (M₀ + V * M₁) + C₁ * ρ * (A₂ * (1 + V) * M₀) :=
        (norm_add_le _ _).trans (add_le_add hmain' hrest)
    _ ≤ A₁ * (M₀ + V * M₁) + C₁ * A₂ * M₀ := by linarith
    _ ≤ (A₁ + C₁ * A₂) * (M₀ + V * M₁) := by
        nlinarith [mul_nonneg (mul_nonneg hC₁0 hA₂0) hVM]

end BHB.MTP
end
end Src_BHB_MainTP_SqfreeW
