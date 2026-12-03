/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer032
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Taper78PrimeIntegrals

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.L0c (ly : ℝ) (lam : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly lam V * (((1 / ly : ℝ) : ℂ) * ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.Lfun (ly : ℝ) (lam : ℂ) (D : ℝ → ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly lam V *
    (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.G1 (ly : ℝ) (ε α ν w : ℂ) : ℂ :=
  (Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (Yker α ν w)) / (ε * (ε + α) * (ε + ν))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.PhiN (ly : ℝ) (ε ν : ℂ) : ℂ := Taper78.BHB.MTP.Lfun ly ε (fun v => exp (-ν * v))
end BHB.MTP

namespace Taper78.BHB.MTP.LR2
theorem hasDerivAt_SPpoly (x : ℝ) : HasDerivAt SPpoly (BHB.Ppoly x ^ 2) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul (1.78^2/3:ℝ)).sub
    ((hasDerivAt_pow 4 x).const_mul (1.78*0.78/2:ℝ))).add
    ((hasDerivAt_pow 5 x).const_mul (0.78^2/5:ℝ))
  exact h.congr_deriv (by norm_num [BHB.Ppoly,LowBand.taper78]; ring)
theorem SPpoly_zero : SPpoly 0=0 := by norm_num [SPpoly]
theorem SPpoly_one : SPpoly 1=36271/75000 := by norm_num [SPpoly]
end Taper78.BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.inner_one {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * 1)
      = ((ly * Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ) := by
  simp only [mul_one]
  rw [integral_ofReal_eq (F := fun v => -ly * Taper78.BHB.Ppoly ((V - v) / ly))
    (f := fun v => Taper78.BHB.MT.dPpoly ((V - v) / ly))
    (fun v => ((hasDerivAt_comp_sub_div ly V v (Taper78.BHB.MT.hasDerivAt_Ppoly _)).const_mul (-ly)).congr_deriv
      (by field_simp))
    (by unfold Taper78.BHB.MT.dPpoly; fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Taper78.BHB.MT.Ppoly_zero]
  ring
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.inner_id {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (v : ℂ))
      = ((ly ^ 2 * Taper78.BHB.MT.PPpoly (V / ly) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v => -ly * v * Taper78.BHB.Ppoly ((V - v) / ly) - ly ^ 2 * Taper78.BHB.MT.PPpoly ((V - v) / ly))
      (Taper78.BHB.MT.dPpoly ((V - v) / ly) * v) v := by
    intro v
    have h1 := ((hasDerivAt_id' v).const_mul (-ly)).mul
      (hasDerivAt_comp_sub_div ly V v (Taper78.BHB.MT.hasDerivAt_Ppoly ((V - v) / ly)))
    have h2 := (hasDerivAt_comp_sub_div ly V v (Taper78.BHB.MT.hasDerivAt_PPpoly ((V - v) / ly))).const_mul (ly ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  rw [integral_ofReal_eq hd (by unfold Taper78.BHB.MT.dPpoly; fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_zero]
  ring
end BHB.MTP.LR2
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.L0c_eq {ly : ℝ} (hly : 0 < ly) (lam : ℂ) : Taper78.BHB.MTP.L0c ly lam = (3007 / 2500 : ℂ) / ly + lam / 2 := by
  have hly0 : ly ≠ 0 := hly.ne'
  have e : Taper78.BHB.MTP.L0c ly lam = ∫ V in (0 : ℝ)..ly,
      (((Taper78.BHB.MT.dPpoly (V / ly) ^ 2 / ly ^ 2 : ℝ) : ℂ)
        + lam * ((Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)) := by
    unfold Taper78.BHB.MTP.L0c
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only [Taper78.BHB.MTP.AAm]
    push_cast
    ring
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => -Taper78.BHB.MT.dPpoly (V / ly) ^ 3 / (3 * 1.56 * ly))
      (Taper78.BHB.MT.dPpoly (V / ly) ^ 2 / ly ^ 2) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_dPpoly (V / ly))).pow 3).neg.div_const
      (3 * 1.56 * ly)).congr_deriv ?_
    norm_num
    field_simp <;> ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => Taper78.BHB.Ppoly (V / ly) ^ 2 / 2)
      (Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.dPpoly (V / ly) / ly) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Taper78.BHB.MT.dPpoly; fun_prop)
    (by unfold Taper78.BHB.Ppoly Taper78.BHB.MT.dPpoly LowBand.taper78; fun_prop)]
  rw [div_self hly0, zero_div, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.Ppoly_zero]
  unfold Taper78.BHB.MT.dPpoly
  push_cast
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_one {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun _ => 1) = 1 / 2 + lam * ly * (36271 / 75000 : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Taper78.BHB.MTP.Lfun ly lam (fun _ => 1) = ∫ V in (0 : ℝ)..ly,
      (((Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.Ppoly (V / ly) / ly : ℝ) : ℂ)
        + lam * ((Taper78.BHB.Ppoly (V / ly) ^ 2 : ℝ) : ℂ)) := by
    unfold Taper78.BHB.MTP.Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [Taper78.BHB.MTP.LR2.inner_one hly0 V]
    simp only [Taper78.BHB.MTP.AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => Taper78.BHB.Ppoly (V / ly) ^ 2 / 2)
      (Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.Ppoly (V / ly) / ly) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly * Taper78.BHB.MTP.LR2.SPpoly (V / ly)) (Taper78.BHB.Ppoly (V / ly) ^ 2) V := by
    intro V
    refine ((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly))).const_mul
      ly).congr_deriv ?_
    field_simp
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Taper78.BHB.Ppoly Taper78.BHB.MT.dPpoly LowBand.taper78; fun_prop)
    (by unfold Taper78.BHB.Ppoly LowBand.taper78; fun_prop)]
  rw [div_self hly0, zero_div, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MTP.LR2.SPpoly_one, Taper78.BHB.MTP.LR2.SPpoly_zero]
  push_cast
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_id {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => (v : ℂ)) = ly * (10979 / 75000 : ℂ) + lam * ly ^ 2 * (3969 / 20000 : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Taper78.BHB.MTP.Lfun ly lam (fun v => (v : ℂ)) = ∫ V in (0 : ℝ)..ly,
      (((Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly) : ℝ) : ℂ)
        + lam * ((ly * Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly) : ℝ) : ℂ)) := by
    unfold Taper78.BHB.MTP.Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [Taper78.BHB.MTP.LR2.inner_id hly0 V]
    simp only [Taper78.BHB.MTP.AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt
      (fun V => ly * (Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly) - Taper78.BHB.MTP.LR2.SPpoly (V / ly)))
      (Taper78.BHB.MT.dPpoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly)) V := by
    intro V
    refine ((((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly))).mul
      (LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_PPpoly (V / ly)))).sub
      (LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly)))).const_mul ly).congr_deriv ?_
    field_simp
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly ^ 2 * Taper78.BHB.MT.PPpoly (V / ly) ^ 2 / 2)
      (ly * Taper78.BHB.Ppoly (V / ly) * Taper78.BHB.MT.PPpoly (V / ly)) V := by
    intro V
    refine ((((LR2.hasDerivAt_comp_div ly V (Taper78.BHB.MT.hasDerivAt_PPpoly (V / ly))).pow 2).const_mul
      (ly ^ 2)).div_const 2).congr_deriv ?_
    norm_num
    field_simp
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Taper78.BHB.MT.PPpoly Taper78.BHB.MT.dPpoly; fun_prop)
    (by unfold Taper78.BHB.Ppoly Taper78.BHB.MT.PPpoly LowBand.taper78; fun_prop)]
  rw [div_self hly0, zero_div, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_one, Taper78.BHB.MT.PPpoly_zero, Taper78.BHB.MTP.LR2.SPpoly_one,
    Taper78.BHB.MTP.LR2.SPpoly_zero]
  push_cast
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.PhiN_zero {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    Taper78.BHB.MTP.PhiN ly ε 0 = 1 / 2 + ε * ly * (36271 / 75000 : ℂ) := by
  have e : Taper78.BHB.MTP.PhiN ly ε 0 = Taper78.BHB.MTP.Lfun ly ε (fun _ => 1) := by
    unfold Taper78.BHB.MTP.PhiN
    congr 1
    funext v
    simp
  rw [e, Taper78.BHB.MTP.Lfun_one hly]
end BHB.MTP
end
end Src_Taper78PrimeIntegrals

section Src_Taper78PrimeLeading

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace Taper78.BHB.MTP
theorem contDiff_AAm (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (AAm ly lam) := by
  have h₁ : ContDiff ℝ 1 (fun V : ℝ => MT.dPpoly (V/ly)/ly) := by unfold MT.dPpoly; fun_prop
  have h₂ : ContDiff ℝ 1 (fun V : ℝ => BHB.Ppoly (V/ly)) := by unfold BHB.Ppoly LowBand.taper78; fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))
end Taper78.BHB.MTP
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_dPpoly : Continuous Taper78.BHB.MT.dPpoly := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_dP_mul (ly V : ℝ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v) := by
  have h1 : Continuous (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LR1.continuous_dPpoly.comp (by fun_prop))
  exact h1.mul hD
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_inner (ly : ℝ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v) := by
  have hf : Continuous (Function.uncurry (fun (V : ℝ) (v : ℝ) =>
      ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((Taper78.BHB.MT.dPpoly ((p.1 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LR1.continuous_dPpoly.comp (by fun_prop))
    exact h1.mul (hD.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_id
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_Lfun_integrand (ly : ℝ) (lam : ℂ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun V : ℝ => Taper78.BHB.MTP.AAm ly lam V *
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)) :=
  (Taper78.BHB.MTP.contDiff_AAm ly lam).continuous.mul (continuous_const.mul (Taper78.BHB.MTP.LR1.continuous_inner ly hD))
end BHB.MTP.LR1
namespace BHB.MTP.LR1
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR1.continuous_L0c_integrand (ly : ℝ) (lam : ℂ) :
    Continuous (fun V : ℝ => Taper78.BHB.MTP.AAm ly lam V *
      (((1 / ly : ℝ) : ℂ) * ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ))) := by
  refine (Taper78.BHB.MTP.contDiff_AAm ly lam).continuous.mul (continuous_const.mul
    (Complex.continuous_ofReal.comp ?_))
  exact Taper78.BHB.MTP.LR1.continuous_dPpoly.comp (continuous_id.div_const ly)
end BHB.MTP.LR1
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.SSlead_eq_Lfun (ly : ℝ) (ε α ν β w : ℂ) :
    Taper78.BHB.MTP.SSlead ly ε α ν β w = Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (Dker ε α ν β w) := by
  have h1 := Taper78.BHB.MTP.LR1.continuous_L0c_integrand ly (ε + w)
  have h2 := Taper78.BHB.MTP.LR1.continuous_Lfun_integrand ly (ε + w) (continuous_Dker ε α ν β w)
  unfold Taper78.BHB.MTP.SSlead Taper78.BHB.MTP.L0c Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun V _ => ?_
  simp only [Taper78.BHB.MTP.QQm]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_add (ly : ℝ) (lam : ℂ) {D₁ D₂ : ℝ → ℂ} (h1 : Continuous D₁) (h2 : Continuous D₂) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => D₁ v + D₂ v) = Taper78.BHB.MTP.Lfun ly lam D₁ + Taper78.BHB.MTP.Lfun ly lam D₂ := by
  have c1 := Taper78.BHB.MTP.LR1.continuous_Lfun_integrand ly lam h1
  have c2 := Taper78.BHB.MTP.LR1.continuous_Lfun_integrand ly lam h2
  unfold Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (D₁ v + D₂ v))
      = (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
        + ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    rw [← intervalIntegral.integral_add
      ((Taper78.BHB.MTP.LR1.continuous_dP_mul ly V h1).intervalIntegrable _ _)
      ((Taper78.BHB.MTP.LR1.continuous_dP_mul ly V h2).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_const_mul (ly : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => c * D v) = c * Taper78.BHB.MTP.Lfun ly lam D := by
  unfold Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.Lfun_congr {ly : ℝ} (hly : 0 ≤ ly) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h : ∀ v ∈ Set.Icc 0 ly, D₁ v = D₂ v) : Taper78.BHB.MTP.Lfun ly lam D₁ = Taper78.BHB.MTP.Lfun ly lam D₂ := by
  unfold Taper78.BHB.MTP.Lfun
  refine intervalIntegral.integral_congr fun V hV => ?_
  rw [Set.uIcc_of_le hly] at hV
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
      = ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hV.1] at hv
    rw [h v ⟨hv.1, hv.2.trans hV.2⟩]
  rw [hi]
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.SSlead_affine (ly : ℝ) (ε α ν β w : ℂ) :
    Taper78.BHB.MTP.SSlead ly ε α ν β w
      = (Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (DkerA ε α w)) + β * Taper78.BHB.MTP.Lfun ly (ε + w) (DkerB ε α ν w) := by
  have hD : Dker ε α ν β w = fun v => DkerA ε α w v + β * DkerB ε α ν w v :=
    funext fun v => Dker_affine ε α ν β w v
  have hB : Continuous (fun v => β * DkerB ε α ν w v) :=
    continuous_const.mul (LR1.continuous_DkerB ε α ν w)
  rw [Taper78.BHB.MTP.SSlead_eq_Lfun, hD, Taper78.BHB.MTP.Lfun_add ly (ε + w) (LR1.continuous_DkerA ε α w) hB, Taper78.BHB.MTP.Lfun_const_mul]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_beta_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖)
    {α ν w : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    cc ρ 1 (fun β => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β w) = -Taper78.BHB.MTP.G1 ly ε α ν w := by
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have hεα : ε + α ≠ 0 := by
    intro h
    have h' : ε = -α := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg] at hε
    linarith
  have hεν_norm : ρ < ‖ε + ν‖ := by
    have h1 : ‖ε‖ ≤ ‖ε + ν‖ + ‖ν‖ := by
      calc ‖ε‖ = ‖(ε + ν) - ν‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖ε + ν‖ + ‖ν‖ := norm_sub_le _ _
    linarith
  have hεν : ε + ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hεν_norm
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (DkerA ε α w) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = Taper78.BHB.MTP.Lfun ly (ε + w) (DkerB ε α ν w) := ⟨_, rfl⟩
  have e1 : (fun β => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β w)
      = fun β => ((ε + ν) / (ε * (ε + α))) * ((A + β * B) / (ε + ν + β)) := by
    funext β
    rw [Taper78.BHB.MTP.SSlead_affine, ← hA, ← hB]
    unfold Zl
    simp only [div_eq_mul_inv, mul_inv]
    ring

  have e2 : A - (ε + ν) * B = Taper78.BHB.MTP.L0c ly (ε + w) + Taper78.BHB.MTP.Lfun ly (ε + w) (Yker α ν w) := by
    have hBc : Continuous (fun v => (-(ε + ν)) * DkerB ε α ν w v) :=
      continuous_const.mul (LR1.continuous_DkerB ε α ν w)
    have h := Taper78.BHB.MTP.Lfun_add ly (ε + w) (LR1.continuous_DkerA ε α w) hBc
    rw [Taper78.BHB.MTP.Lfun_const_mul] at h
    have h2 : Taper78.BHB.MTP.Lfun ly (ε + w) (fun v => DkerA ε α w v + -(ε + ν) * DkerB ε α ν w v)
        = Taper78.BHB.MTP.Lfun ly (ε + w) (Yker α ν w) :=
      Taper78.BHB.MTP.Lfun_congr hly.le (ε + w) fun v hv => by
        rw [← DkerA_sub_DkerB ε α ν w hεν hv.1]
        ring
    rw [← h2, h, hA, hB]
    ring
  rw [e1, cc_one_affine_div hρ hεν_norm]
  unfold Taper78.BHB.MTP.G1
  rw [← e2]
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.Lfun_smul (ly : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Taper78.BHB.MTP.Lfun ly lam (fun v => c * D v) = c * Taper78.BHB.MTP.Lfun ly lam D := by
  unfold Taper78.BHB.MTP.Lfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.Lfun_congr' {ly : ℝ} (hly : 0 ≤ ly) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h : ∀ v ∈ Set.Icc 0 ly, D₁ v = D₂ v) : Taper78.BHB.MTP.Lfun ly lam D₁ = Taper78.BHB.MTP.Lfun ly lam D₂ := by
  unfold Taper78.BHB.MTP.Lfun
  refine intervalIntegral.integral_congr fun V hV => ?_
  rw [Set.uIcc_of_le hly] at hV
  have hi : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
      = ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hV.1] at hv
    rw [h v ⟨hv.1, hv.2.trans hV.2⟩]
  rw [hi]
end BHB.MTP.LR2
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.G1_nu_zero {ly : ℝ} (hly : 0 < ly) (ε α w : ℂ) :
    Taper78.BHB.MTP.G1 ly ε α 0 w
      = ((3007 / 2500 : ℂ) / ly + (ε + w) / 2 + (α - w) * (1 / 2 + (ε + w) * ly * (36271 / 75000 : ℂ)))
          / (ε * (ε + α) * ε) := by
  have hY : Yker α 0 w = fun _ => (α - w) * 1 :=
    funext fun v => by rw [Yker_nu_zero]; ring
  unfold Taper78.BHB.MTP.G1
  rw [hY, Taper78.BHB.MTP.LR2.Lfun_smul, Taper78.BHB.MTP.Lfun_one hly, Taper78.BHB.MTP.L0c_eq hly, add_zero]
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.G1_w_zero {ly : ℝ} (hly : 0 < ly) (ε α ν : ℂ) :
    Taper78.BHB.MTP.G1 ly ε α ν 0
      = ((3007 / 2500 : ℂ) / ly + ε / 2 + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) := by
  have hY : Taper78.BHB.MTP.Lfun ly (ε + 0) (Yker α ν 0) = (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν := by
    rw [Taper78.BHB.MTP.LR2.Lfun_congr' hly.le (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * v))
      (fun v hv => Yker_w_zero α ν hv.1), Taper78.BHB.MTP.LR2.Lfun_smul, add_zero]
    rfl
  unfold Taper78.BHB.MTP.G1
  rw [hY, Taper78.BHB.MTP.L0c_eq hly, add_zero]
end BHB.MTP
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.continuous_dP_param (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((Taper78.BHB.MT.dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * exp (-p.1.1 * p.2)) := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.continuous_dP_param' (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((Taper78.BHB.MT.dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1.1 * p.2))) := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.continuous_AAm' (ly : ℝ) (lam : ℂ) : Continuous (Taper78.BHB.MTP.AAm ly lam) := by
  unfold Taper78.BHB.MTP.AAm Taper78.BHB.Ppoly Taper78.BHB.MT.dPpoly LowBand.taper78
  fun_prop
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.hasDerivAt_inner (ly V : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
      (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))) z := by
  refine hasDerivAt_integral_param
    (f := fun z v => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
    (f' := fun z v => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))
    ?_ ?_ ?_ 0 V z
  · show Continuous (fun p : ℂ × ℝ => ((Taper78.BHB.MT.dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * exp (-p.1 * p.2))
    unfold Taper78.BHB.MT.dPpoly
    fun_prop
  · show Continuous (fun p : ℂ × ℝ =>
      ((Taper78.BHB.MT.dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1 * p.2)))
    unfold Taper78.BHB.MT.dPpoly
    fun_prop
  · intro z v
    have h1 : HasDerivAt (fun z : ℂ => -z * (v : ℂ)) (-1 * (v : ℂ)) z :=
      ((hasDerivAt_id' z).neg).mul_const (v : ℂ)
    have h := (h1.cexp).const_mul (((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ))
    exact h.congr_deriv (by ring)
end BHB.MTP.LR2
namespace BHB.MTP.LR2
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LR2.hasDerivAt_PhiN (ly : ℝ) (ε z : ℂ) :
    HasDerivAt (Taper78.BHB.MTP.PhiN ly ε) (∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))) z := by
  have hJ : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..p.2, ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * exp (-p.1 * v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (v : ℝ) => ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * exp (-p.1 * v))
      (Taper78.BHB.MTP.LR2.continuous_dP_param ly) continuous_snd
  have hJ' : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..p.2, ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-p.1 * v))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (v : ℝ) =>
        ((Taper78.BHB.MT.dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-p.1 * v)))
      (Taper78.BHB.MTP.LR2.continuous_dP_param' ly) continuous_snd
  have e : Taper78.BHB.MTP.PhiN ly ε = fun z => ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v)) := rfl
  rw [e]
  refine hasDerivAt_integral_param
    (f := fun z V => Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v)))
    (f' := fun z V => Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))))
    ?_ ?_ ?_ 0 ly z
  · exact ((Taper78.BHB.MTP.LR2.continuous_AAm' ly ε).comp continuous_snd).mul (continuous_const.mul hJ)
  · exact ((Taper78.BHB.MTP.LR2.continuous_AAm' ly ε).comp continuous_snd).mul (continuous_const.mul hJ')
  · intro z V
    exact ((Taper78.BHB.MTP.LR2.hasDerivAt_inner ly V z).const_mul _).const_mul _
end BHB.MTP.LR2
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.differentiable_PhiN (ly : ℝ) (ε : ℂ) : Differentiable ℂ (Taper78.BHB.MTP.PhiN ly ε) :=
  fun z => (Taper78.BHB.MTP.LR2.hasDerivAt_PhiN ly ε z).differentiableAt
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.deriv_PhiN_zero {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    deriv (Taper78.BHB.MTP.PhiN ly ε) 0 = -(ly * (10979 / 75000 : ℂ) + ε * ly ^ 2 * (3969 / 20000 : ℂ)) := by
  rw [(Taper78.BHB.MTP.LR2.hasDerivAt_PhiN ly ε 0).deriv]
  have e : (∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-0 * v))))
      = Taper78.BHB.MTP.Lfun ly ε (fun v => (-1) * (v : ℂ)) := by
    unfold Taper78.BHB.MTP.Lfun
    have h : ∀ v : ℝ, -(v : ℂ) * exp (-0 * v) = (-1) * (v : ℂ) := by
      intro v
      simp
    simp only [h]
  rw [e, Taper78.BHB.MTP.LR2.Lfun_smul, Taper78.BHB.MTP.Lfun_id hly]
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_G1_alpha_sq {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 2 (fun α => Taper78.BHB.MTP.G1 ly ε α 0 0)
      = (((3007 / 2500 : ℂ) / ly + ε / 2) / ε ^ 2 - (1 / 2 + ε * ly * (36271 / 75000 : ℂ)) / ε) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have e : (fun α => Taper78.BHB.MTP.G1 ly ε α 0 0) = fun α =>
      (((3007 / 2500 : ℂ) / ly + ε / 2) + α * (1 / 2 + ε * ly * (36271 / 75000 : ℂ))) / (ε * (ε + α) * ε) := by
    funext α
    rw [Taper78.BHB.MTP.G1_nu_zero hly]
    simp only [add_zero, sub_zero]
  rw [e, cc_two_slice hρ hε']
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_G1_alpha_nu {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0))
      = (((3007 / 2500 : ℂ) / ly + ε / 2) / ε ^ 2
          - (ly * (10979 / 75000 : ℂ) + ε * ly ^ 2 * (3969 / 20000 : ℂ))) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  obtain ⟨b₀, hb₀⟩ : ∃ b : ℂ, b = (3007 / 2500 : ℂ) / ly + ε / 2 := ⟨_, rfl⟩
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ b : ℂ, b = Taper78.BHB.MTP.PhiN ly ε 0 := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ b : ℂ, b = deriv (Taper78.BHB.MTP.PhiN ly ε) 0 := ⟨_, rfl⟩
  have hd : HasDerivAt (Taper78.BHB.MTP.PhiN ly ε) Φ₁ 0 := hΦ₁ ▸ (Taper78.BHB.MTP.differentiable_PhiN ly ε 0).hasDerivAt
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0)
      = (ε ^ 3)⁻¹ * (((-b₀ - ε * Φ₀) + α * (ε * Φ₁ - Φ₀)) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0)
        = fun ν => (b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) :=
      funext fun ν => by rw [hb₀]; exact Taper78.BHB.MTP.G1_w_zero hly ε α ν
    have hu : HasDerivAt (fun ν => b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν)
        (-1 * Taper78.BHB.MTP.PhiN ly ε 0 + (α - 0) * Φ₁) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_sub α).mul hd).const_add b₀
    have hden : HasDerivAt (fun ν => ε * (ε + α) * (ε + ν)) (ε * (ε + α) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_add ε).const_mul (ε * (ε + α))
    have hden0 : ε * (ε + α) * (ε + 0) ≠ 0 := by
      rw [add_zero]
      exact mul_ne_zero (mul_ne_zero hε0 hεα) hε0
    have hq : HasDerivAt (fun ν => (b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (((-1 * Taper78.BHB.MTP.PhiN ly ε 0 + (α - 0) * Φ₁) * (ε * (ε + α) * (ε + 0))
          - (b₀ + (α - 0) * Taper78.BHB.MTP.PhiN ly ε 0) * (ε * (ε + α) * 1)) / (ε * (ε + α) * (ε + 0)) ^ 2) 0 :=
      hu.div hden hden0
    have hdiff : DifferentiableOn ℂ
        (fun ν => (b₀ + (α - ν) * Taper78.BHB.MTP.PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (Metric.closedBall 0 ρ) := by
      intro ν hν
      have hν' : ‖ν‖ ≤ ρ := by simpa using hν
      have h1 : ε + ν ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hν'
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.div
      · exact (differentiableAt_const _).add
          (((differentiableAt_const _).sub differentiableAt_id).mul (Taper78.BHB.MTP.differentiable_PhiN ly ε ν))
      · fun_prop
      · exact mul_ne_zero (mul_ne_zero hε0 hεα) h1
    rw [e, cc_one_eq_deriv hρ hdiff, hq.deriv, ← hΦ₀]
    simp only [sub_zero, add_zero, mul_one]
    field_simp
    ring
  have hΦ₀v : Φ₀ = 1 / 2 + ε * ly * (36271 / 75000 : ℂ) := by rw [hΦ₀, Taper78.BHB.MTP.PhiN_zero hly]
  have hΦ₁v : Φ₁ = -(ly * (10979 / 75000 : ℂ) + ε * ly ^ 2 * (3969 / 20000 : ℂ)) := by
    rw [hΦ₁, Taper78.BHB.MTP.deriv_PhiN_zero hly]
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε', hΦ₁v, hb₀]
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.cc_G1_alpha_w {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w)) = 2 * ly * (36271 / 75000 : ℂ) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w)
      = (ly * (36271 / 75000 : ℂ) / ε ^ 2) * ((-ε + α * 1) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w) = fun w =>
        ((3007 / 2500 : ℂ) / ly + ε / 2 + α * (1 / 2 + ε * ly * (36271 / 75000 : ℂ))) / (ε * (ε + α) * ε)
          + w * (ly * (36271 / 75000 : ℂ) * (α - ε) / (ε * (ε + α) * ε)
            + w * (-(ly * (36271 / 75000 : ℂ)) / (ε * (ε + α) * ε))) := by
      funext w
      rw [Taper78.BHB.MTP.G1_nu_zero hly]
      ring
    rw [e, LR2.cc_one_quad hρ]
    field_simp
    ring
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε']
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.DDc_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β w) = Taper78.BHB.MTP.Xi ly ε := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => Zl ε α 0 β * Taper78.BHB.MTP.SSlead ly ε α 0 β 0))
      = cc ρ 2 (fun α => -1 * Taper78.BHB.MTP.G1 ly ε α 0 0) :=
    cc_congr hρ.le 2 fun α hα => by
      rw [Taper78.BHB.MTP.cc_beta_Glead hly hρ hε hα.le h0 h0]
      ring
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => Zl ε α ν β * Taper78.BHB.MTP.SSlead ly ε α ν β 0)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun ν => Taper78.BHB.MTP.G1 ly ε α ν 0)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun ν hν => by
        rw [Taper78.BHB.MTP.cc_beta_Glead hly hρ hε hα.le hν.le h0]
        ring
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => Zl ε α 0 β * Taper78.BHB.MTP.SSlead ly ε α 0 β w)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun w => Taper78.BHB.MTP.G1 ly ε α 0 w)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun w hw => by
        rw [Taper78.BHB.MTP.cc_beta_Glead hly hρ hε hα.le h0 hw.le]
        ring
  unfold DDc
  rw [e1, e2, e3, cc_const_mul, cc_const_mul, cc_const_mul, Taper78.BHB.MTP.cc_G1_alpha_sq hly hρ hε,
    Taper78.BHB.MTP.cc_G1_alpha_nu hly hρ hε, Taper78.BHB.MTP.cc_G1_alpha_w hly hρ hε]
  unfold Taper78.BHB.MTP.Xi
  have hly0 : (ly : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  field_simp
  ring
end BHB.MTP
end
end Src_Taper78PrimeLeading

section Src_Taper78PrimeContour

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.continuous_Ppoly : Continuous Taper78.BHB.Ppoly := by
  unfold Taper78.BHB.Ppoly LowBand.taper78
  fun_prop
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.continuous_dPpoly : Continuous Taper78.BHB.MT.dPpoly := by
  unfold Taper78.BHB.MT.dPpoly
  fun_prop
end BHB.MTP.LB
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.continuous_QQm_joint (ly : ℝ) :
    Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      Taper78.BHB.MTP.QQm ly x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by
  have hf : Continuous (Function.uncurry (fun (x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) (v : ℝ) =>
      ((Taper78.BHB.MT.dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v)) := by
    have hg1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ => (p.1.2 - p.2) / ly) := by
      fun_prop
    have h1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((Taper78.BHB.MT.dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LB.continuous_dPpoly.comp hg1)
    have hg : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((p.1.1, p.2) : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ)) := by
      fun_prop

    have h2 := continuous_Dker_joint.comp hg
    exact h1.mul h2
  have hI : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      ∫ v in (0 : ℝ)..x.2, ((Taper78.BHB.MT.dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_snd
  have hg0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => x.2 / ly) := by fun_prop
  have h0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((Taper78.BHB.MT.dPpoly (x.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LB.continuous_dPpoly.comp hg0)
  exact continuous_const.mul (h0.add hI)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.continuous_SSlead (ly : ℝ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => Taper78.BHB.MTP.SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hA : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      Taper78.BHB.MTP.AAm ly (p.1.1 + p.1.2.2.2.2) p.2) := by
    have hg : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.2 / ly) := by fun_prop
    have h1 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
        ((Taper78.BHB.MT.dPpoly (p.2 / ly) / ly : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Taper78.BHB.MTP.LB.continuous_dPpoly.comp hg).div_const ly)
    have h2 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((Taper78.BHB.Ppoly (p.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Taper78.BHB.MTP.LB.continuous_Ppoly.comp hg)
    have h3 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.1.1 + p.1.2.2.2.2) := by
      fun_prop
    exact h1.add (h3.mul h2)
  have hf : Continuous (Function.uncurry (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (V : ℝ) =>
      Taper78.BHB.MTP.AAm ly (x.1 + x.2.2.2.2) V * Taper78.BHB.MTP.QQm ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 V)) :=
    hA.mul (Taper78.BHB.MTP.continuous_QQm_joint ly)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 ly
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.continuousOn_Glead_kernel {ρ : ℝ} (hρ : 0 < ρ) (ly L₀ : ℝ) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
        exp (x.1 * (L₀ : ℂ)) * (Zl x.1 x.2.1 x.2.2.1 x.2.2.2.1
          * Taper78.BHB.MTP.SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      (sqBdy (4 * ρ) ×ˢ polyD ρ) := by
  have hS : Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ =>
      Taper78.BHB.MTP.SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := Taper78.BHB.MTP.continuous_SSlead ly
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
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.JJlead_eq (κ θ T : ℝ) :
    Taper78.BHB.MTP.JJlead κ θ T = fun α ν β w => ((κ : ℂ) * (2 * π * I)⁻¹) * sqInt (4 * rhoT T) (fun ε =>
      exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β w)) := by
  funext α ν β w
  unfold Taper78.BHB.MTP.JJlead
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.polyCont_JJlead (κ θ : ℝ) {T : ℝ} (hT : 1 < T) : PolyCont (rhoT T) (Taper78.BHB.MTP.JJlead κ θ T) := by
  have hρ := rhoT_pos hT
  rw [Taper78.BHB.MTP.JJlead_eq]
  exact (polyCont_sqInt (by positivity)
    (Taper78.BHB.MTP.continuousOn_Glead_kernel hρ (Real.log (ymol θ T)) (L0 T))).const_mul _
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.DDc_JJlead (κ : ℝ) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 1 < T) :
    DDc (rhoT T) (Taper78.BHB.MTP.JJlead κ θ T) = (κ : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ) := by
  have hρ := rhoT_pos hT
  have hr : (0 : ℝ) < 4 * rhoT T := by positivity
  have hly : 0 < Real.log (ymol θ T) := by
    rw [log_ymol (by linarith) θ]
    exact mul_pos hθ (Real.log_pos hT)
  rw [Taper78.BHB.MTP.JJlead_eq, DDc_const_mul,
    DDc_sqInt hρ hr.le (Taper78.BHB.MTP.continuousOn_Glead_kernel hρ (Real.log (ymol θ T)) (L0 T))]
  have e : sqInt (4 * rhoT T) (fun ε => DDc (rhoT T) (fun α ν β w =>
        exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β w)))
      = sqInt (4 * rhoT T) (fun ε => exp (ε * (L0 T : ℝ)) * Taper78.BHB.MTP.Xi (Real.log (ymol θ T)) ε) := by
    apply sqInt_congr hr.le
    intro ε hε
    have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
    rw [DDc_const_mul, Taper78.BHB.MTP.DDc_Glead hly hρ (by linarith)]
  rw [e, mul_assoc, Taper78.BHB.MTP.sqInt_exp_Xi hr hly.ne']
end BHB.MTP
end
end Src_Taper78PrimeContour

section Src_Taper78PrimeBounds

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.dPpoly_sub_div (ly V v : ℝ) : Taper78.BHB.MT.dPpoly ((V - v) / ly) = Taper78.BHB.MT.dPpoly (V / ly) + 1.56*v / ly := by
  unfold Taper78.BHB.MT.dPpoly
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.dPpoly_add_div (ly V : ℝ) : Taper78.BHB.MT.dPpoly (V / ly) + 1.56*V / ly = 1.78 := by
  unfold Taper78.BHB.MT.dPpoly
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_dPpoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => Taper78.BHB.MT.dPpoly (V / ly)) (-(1.56 / ly)) V := by
  have h := (Taper78.BHB.MT.hasDerivAt_dPpoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_Ppoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => Taper78.BHB.Ppoly (V / ly)) (Taper78.BHB.MT.dPpoly (V / ly) / ly) V := by
  have h := (Taper78.BHB.MT.hasDerivAt_Ppoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_AAm_aux (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.AAm ly lam)
      (((-1.56 / ly ^ 2 : ℝ) : ℂ) + lam * ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => Taper78.BHB.MT.dPpoly (V / ly) / ly) (-1.56 / ly ^ 2) V :=
    ((Taper78.BHB.MTP.LB.hasDerivAt_dPpoly_div ly V).div_const ly).congr_deriv (by ring)
  have h2 := Taper78.BHB.MTP.LB.hasDerivAt_Ppoly_div ly V
  have hfun : Taper78.BHB.MTP.AAm ly lam = fun V : ℝ =>
      ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul lam)
end BHB.MTP.LB
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.hasDerivAt_AAm (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.AAm ly lam) (((-1.56 / ly ^ 2 : ℝ) : ℂ) + lam * ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)) V :=
  Taper78.BHB.MTP.LB.hasDerivAt_AAm_aux ly lam V
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖Taper78.BHB.MTP.AAm ly lam V‖ ≤ 3 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  obtain ⟨hp0, hp1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  have h1 : ‖((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 2 / ly := by
    rw [Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    exact div_le_div_of_nonneg_right hd1 hly0.le
  have h2 : ‖lam * ((Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ 1 / ly := by
    rw [norm_mul, Complex.norm_of_nonneg hp0]
    calc ‖lam‖ * Taper78.BHB.Ppoly (V / ly) ≤ 1 / ly * 1 :=
          mul_le_mul hlam' hp1 hp0 (by positivity)
      _ = 1 / ly := mul_one _
  have h3 : (2 : ℝ) / ly + 1 / ly ≤ 3 / ly := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hly0.le
  unfold Taper78.BHB.MTP.AAm
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_deriv_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖deriv (Taper78.BHB.MTP.AAm ly lam) V‖ ≤ 4 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  rw [(Taper78.BHB.MTP.hasDerivAt_AAm ly lam V).deriv]
  have h1 : ‖((-1.56 / ly ^ 2 : ℝ) : ℂ)‖ ≤ 1.56 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1.56 / ly ^ 2)]
  have h2 : ‖lam * ((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 2 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    calc ‖lam‖ * (Taper78.BHB.MT.dPpoly (V / ly) / ly) ≤ 1 / ly * (2 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right hd1 hly0.le)
            (div_nonneg hd0 hly0.le) (by positivity)
      _ = 2 / ly ^ 2 := by
          field_simp
  have h3 : (1.56 : ℝ) / ly ^ 2 + 2 / ly ^ 2 ≤ 4 / ly ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)
end BHB.MTP
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.QQm_eq (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    Taper78.BHB.MTP.QQm ly ε α ν β w V = ((1 / ly : ℝ) : ℂ) * (((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
      + ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) := by
  have hD := continuous_Dker ε α ν β w
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hi1 : IntervalIntegrable
      (fun v : ℝ => ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v) volume 0 V :=
    (continuous_const.mul hD).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun v : ℝ => ((1.56 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) volume 0 V :=
    (continuous_const.mul hD1).intervalIntegrable _ _
  have hint : (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
      = ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
        + ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v := by
    calc (∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
        = ∫ v in (0 : ℝ)..V, (((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            + ((1.56 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          show ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            = ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
              + ((1.56 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)
          rw [Taper78.BHB.MTP.LB.dPpoly_sub_div]
          push_cast
          ring
      _ = _ := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  unfold Taper78.BHB.MTP.QQm
  rw [hint]
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V := by
  have hD := continuous_Dker ε α ν β w
  have hI0 := hasDerivAt_primitive_Dker ε α ν β w V
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hI1 : HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v)
      ((V : ℂ) * Dker ε α ν β w V) V :=
    (hD1.integral_hasStrictDerivAt 0 V).hasDerivAt
  have hP : HasDerivAt (fun V : ℝ => ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)) ((-(1.56 / ly) : ℝ) : ℂ) V :=
    (Taper78.BHB.MTP.LB.hasDerivAt_dPpoly_div ly V).ofReal_comp
  have hfun : Taper78.BHB.MTP.QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
      + ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) :=
    funext fun V => Taper78.BHB.MTP.LB.QQm_eq ly ε α ν β w V
  rw [hfun]
  have h := ((hP.fun_add (hP.fun_mul hI0)).fun_add
    (hI1.const_mul ((1.56 / ly : ℝ) : ℂ))).const_mul ((1 / ly : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have h32 : ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ) = 1.78 - ((1.56*V / ly : ℝ) : ℂ) := by
    have e : Taper78.BHB.MT.dPpoly (V / ly) = 1.78 - 1.56*V / ly := by linarith [Taper78.BHB.MTP.LB.dPpoly_add_div ly V]
    rw [e]
    push_cast
    ring
  rw [h32]
  push_cast
  ring
end BHB.MTP.LB
namespace BHB.MTP.LB
open BHB.MT
theorem _root_.Taper78.BHB.MTP.LB.norm_integral_dP_Dker_le {ρ ly : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 40 * ρ * V := by
  have h : ‖∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 2 * (20 * ρ) * |V - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    have hy0 : 0 ≤ (V - v) / ly := div_nonneg (by linarith [hv.2]) hly.le
    have hy1 : (V - v) / ly ≤ 1 := (div_le_one hly).2 (by linarith [hv.1, hV.2])
    obtain ⟨he0, he1⟩ := Taper78.BHB.MT.dPpoly_mem hy0 hy1
    have hDv : ‖Dker ε α ν β w v‖ ≤ 20 * ρ :=
      norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
    rw [norm_mul, Complex.norm_of_nonneg he0]
    exact mul_le_mul he1 hDv (norm_nonneg _) (by norm_num)
  rw [sub_zero, abs_of_nonneg hV.1] at h
  linarith
end BHB.MTP.LB
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.contDiff_QQm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (Taper78.BHB.MTP.QQm ly ε α ν β w) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun V => (Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux ly ε α ν β w V).differentiableAt, ?_⟩
  have hd : deriv (Taper78.BHB.MTP.QQm ly ε α ν β w)
      = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) :=
    funext fun V => (Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux ly ε α ν β w V).deriv
  rw [hd]
  exact continuous_const.mul ((continuous_const.add
    (continuous_const.mul (continuous_Dker ε α ν β w))).sub
    (continuous_const.mul (LB.continuous_primitive_Dker ε α ν β w)))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.hasDerivAt_QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V :=
  Taper78.BHB.MTP.LB.hasDerivAt_QQm_aux ly ε α ν β w V
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) : ‖Taper78.BHB.MTP.QQm ly ε α ν β w V‖ ≤ 2 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  have hint := Taper78.BHB.MTP.LB.norm_integral_dP_Dker_le hly0 hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hsum : ‖((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
      + ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hd0]
    have hx : ρ*V ≤ (1/100)*(V/ly) := by
      have hu := mul_le_mul_of_nonneg_right ((le_div_iff₀ hly0).mpr hρly) hV.1
      linarith only [hu,show (1/100:ℝ)/ly*V=(1/100)*(V/ly) by ring]
    unfold Taper78.BHB.MT.dPpoly at hint ⊢
    nlinarith only [hint,hx,hx0]
  unfold Taper78.BHB.MTP.QQm
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly)]
  calc 1 / ly * ‖((Taper78.BHB.MT.dPpoly (V / ly) : ℝ) : ℂ)
        + ∫ v in (0 : ℝ)..V, ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 1 / ly * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / ly := by ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_deriv_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (Taper78.BHB.MTP.QQm ly ε α ν β w) V‖ ≤ 3 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / ly := by positivity
  have hI0 := LB.norm_primitive_Dker_le hρ hρly hε hα hν hβ hw hV
  have hDV : ‖Dker ε α ν β w V‖ ≤ 20 * ρ := norm_Dker_le hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ 1 / 100 * (1 / ly) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hly0]
    exact hρly
  rw [(Taper78.BHB.MTP.hasDerivAt_QQm ly ε α ν β w V).deriv]
  have h1 : ‖((-1.56 / ly : ℝ) : ℂ)‖ = 1.56 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have h2 : ‖(1.78 : ℂ) * Dker ε α ν β w V‖ ≤ 1.78 * (20 * ρ) := by
    have e : ‖(1.78 : ℂ)‖ = 1.78 := by
      rw [show (1.78 : ℂ) = ((1.78 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_left hDV (by norm_num)
  have h3 : ‖((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1.56 / ly * (20 * ρ * V) := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hI0 (by positivity)
  have h4 : 1.56 / ly * (20 * ρ * V) ≤ 1.56 / ly * (20 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum : ‖((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
      - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 3 * (1 / ly) := by
    refine (norm_sub_le _ _).trans ?_
    have h12 := norm_add_le ((-1.56 / ly : ℝ) : ℂ) ((1.78 : ℂ) * Dker ε α ν β w V)
    refine (add_le_add (h12.trans (add_le_add h1.le h2)) (h3.trans h4)).trans ?_
    rw [show 1.56/ly = 1.56*(1/ly) by ring]
    linarith only [hρ',ht0]
  rw [norm_mul, Complex.norm_of_nonneg ht0]
  calc 1 / ly * ‖((-1.56 / ly : ℝ) : ℂ) + (1.78 : ℂ) * Dker ε α ν β w V
        - ((1.56 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1 / ly * (3 * (1 / ly)) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 3 / ly ^ 2 := by ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.SSlead_eq_integral_reflect (ly : ℝ) (ε α ν β w : ℂ) :
    Taper78.BHB.MTP.SSlead ly ε α ν β w
      = ∫ u in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly (ε + w) (ly - u) * Taper78.BHB.MTP.QQm ly ε α ν β w (ly - u) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly)
    (fun V : ℝ => Taper78.BHB.MTP.AAm ly (ε + w) V * Taper78.BHB.MTP.QQm ly ε α ν β w V) ly
  rw [sub_self, sub_zero] at h
  exact h.symm
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.norm_SSlead_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) : ‖Taper78.BHB.MTP.SSlead ly ε α ν β w‖ ≤ 6 / ly := by
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
    linarith
  have h : ‖∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly (ε + w) V * Taper78.BHB.MTP.QQm ly ε α ν β w V‖
      ≤ 3 / ly * (2 / ly) * |ly - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun V hV => ?_
    rw [Set.uIoc_of_le hly0.le] at hV
    have hV' : V ∈ Set.Icc 0 ly := ⟨hV.1.le, hV.2⟩
    rw [norm_mul]
    exact mul_le_mul (Taper78.BHB.MTP.norm_AAm_le hly hlam hV') (Taper78.BHB.MTP.norm_QQm_le hly hρ hρly hε hα hν hβ hw hV')
      (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_pos hly0] at h
  unfold Taper78.BHB.MTP.SSlead
  refine h.trans (le_of_eq ?_)
  field_simp
  norm_num
end BHB.MTP
end
end Src_Taper78PrimeBounds

section Src_Taper78PrimeMain

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

#retaper
  BHB.MTP.AAn.eq_1
  BHB.MTP.DG.sum_A
  BHB.MTP.DG.sum_B
  BHB.MTP.QQn.eq_1
  BHB.MTP.SS_diag
  BHB.MTP.MainP_eq_DDc
  BHB.MTP.MainPsh_eq
  BHB.MTP.polyCont_MainPsh
  BHB.MTP.SK.Gk
  BHB.MTP.SK.abs_bcoef_le_one
  BHB.MTP.SK.continuousOn_Gk
  BHB.MTP.SK.sqInt_Gk
  BHB.MTP.SK.sum_Gk
  BHB.MTP.SN.Gm
  BHB.MTP.SN.contDiff_Gm
  BHB.MTP.SN.hasDerivAt_Gm
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.sum_sqInt_eq_JJ (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T →
      ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((Taper78.BHB.bcoef θ T k₁ * Taper78.BHB.bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
        = ((T / (2 * π) : ℝ) : ℂ) * Taper78.BHB.MTP.JJ w.h θ T α ν β ww := by
  refine ⟨3, ?_⟩
  intro T hT α ν β ww hα hν hβ _
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρ32 : rhoT T ≤ 1 / 32 := by
    have hL : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    unfold rhoT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  have hGc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ContinuousOn (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * rhoT T)) := fun k₁ hk₁ k₂ hk₂ =>
    Taper78.BHB.MTP.SK.continuousOn_Gk hRH w hT0 hρ hρ32 hα hν hβ ww (SK.mem_Krange_real hk₁).1
      (SK.mem_Krange_real hk₂).1
  have hGc1 : ∀ k₁ ∈ Krange θ T, ContinuousOn
      (fun ε => ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε) (sqBdy (4 * rhoT T)) :=
    fun k₁ hk₁ => continuousOn_finsetSum _ (hGc k₁ hk₁)
  have hs1 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, sqInt (4 * rhoT T) (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) := by
    have a1 := sqInt_finset_sum hr (Krange θ T)
      (f := fun k₁ ε => ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε) hGc1
    refine a1.trans (Finset.sum_congr rfl fun k₁ hk₁ => ?_)
    exact sqInt_finset_sum hr (Krange θ T) (f := fun k₂ => Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂)
      (hGc k₁ hk₁)
  have hs2 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ((T / (2 * π) : ℝ) : ℂ) * sqInt (4 * rhoT T) (fun ε => Ht w.h (1 + ε)
          * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * Taper78.BHB.MTP.SS (ymol θ T) ε α ν β ww) := by
    rw [← sqInt_const_mul]
    congr 1
    funext ε
    exact Taper78.BHB.MTP.SK.sum_Gk w.h θ hT0 α ν β ww ε
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((Taper78.BHB.bcoef θ T k₁ * Taper78.BHB.bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
          Taper78.BHB.MTP.SK.sqInt_Gk w.h θ T α ν β ww k₁ k₂ (4 * rhoT T)
    _ = (2 * π * I)⁻¹ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          sqInt (4 * rhoT T) (Taper78.BHB.MTP.SK.Gk w.h θ T α ν β ww k₁ k₂) := by
        simp only [Finset.mul_sum]
    _ = ((T / (2 * π) : ℝ) : ℂ) * Taper78.BHB.MTP.JJ w.h θ T α ν β ww := by
        rw [← hs1, hs2]
        unfold Taper78.BHB.MTP.JJ
        ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.main_sum : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
          * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (Taper78.BHB.MTP.AAm (Real.log y) (ε + w) (Real.log (y / n))
              * Taper78.BHB.MTP.QQm (Real.log y) ε α ν β w (Real.log (y / n)))
        - Taper78.BHB.MTP.SSlead (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨C, hC0, hC⟩ := sum_sqfree_weight K₀
  refine ⟨C * 23, Real.exp 1, by positivity, fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy
  obtain ⟨ly, hlydef⟩ : ∃ ly : ℝ, ly = Real.log y := ⟨_, rfl⟩
  rw [← hlydef] at hly hρy ⊢
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    calc ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
      _ = 7 * (ρ * ly) := by ring
      _ ≤ 1 := by linarith
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := by
    intro p hp hpl
    exact hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have hV : ly ∈ Set.Icc 0 ly := ⟨hly0.le, le_rfl⟩
  have hmem : ∀ v ∈ Set.Icc 0 ly, ly - v ∈ Set.Icc 0 ly := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hG0 : ∀ v ∈ Set.Icc 0 ly, ‖Taper78.BHB.MTP.SN.Gm ly ε α ν β w v‖ ≤ 6 / ly ^ 2 := by
    intro v hv
    have h1 := Taper78.BHB.MTP.norm_AAm_le hly hlam (hmem v hv)
    have h2 := Taper78.BHB.MTP.norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    unfold Taper78.BHB.MTP.SN.Gm
    rw [norm_mul]
    calc ‖Taper78.BHB.MTP.AAm ly (ε + w) (ly - v)‖ * ‖Taper78.BHB.MTP.QQm ly ε α ν β w (ly - v)‖
        ≤ 3 / ly * (2 / ly) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 6 / ly ^ 2 := by
          field_simp
          norm_num
  have hG1 : ∀ v ∈ Set.Icc 0 ly, ‖deriv (Taper78.BHB.MTP.SN.Gm ly ε α ν β w) v‖ ≤ 17 / ly ^ 3 := by
    intro v hv
    have h1 := Taper78.BHB.MTP.norm_AAm_le hly hlam (hmem v hv)
    have h2 := Taper78.BHB.MTP.norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    have h3 := Taper78.BHB.MTP.norm_deriv_AAm_le hly hlam (hmem v hv)
    have h4 := Taper78.BHB.MTP.norm_deriv_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    rw [(Taper78.BHB.MTP.SN.hasDerivAt_Gm ly ε α ν β w v).deriv]
    calc ‖-(deriv (Taper78.BHB.MTP.AAm ly (ε + w)) (ly - v)) * Taper78.BHB.MTP.QQm ly ε α ν β w (ly - v)
          + Taper78.BHB.MTP.AAm ly (ε + w) (ly - v) * -(deriv (Taper78.BHB.MTP.QQm ly ε α ν β w) (ly - v))‖
        ≤ ‖deriv (Taper78.BHB.MTP.AAm ly (ε + w)) (ly - v)‖ * ‖Taper78.BHB.MTP.QQm ly ε α ν β w (ly - v)‖
          + ‖Taper78.BHB.MTP.AAm ly (ε + w) (ly - v)‖ * ‖deriv (Taper78.BHB.MTP.QQm ly ε α ν β w) (ly - v)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, norm_neg]
      _ ≤ 4 / ly ^ 2 * (2 / ly) + 3 / ly * (3 / ly ^ 2) :=
          add_le_add (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
            (mul_le_mul h1 h4 (norm_nonneg _) (by positivity))
      _ = 17 / ly ^ 3 := by
          field_simp
          norm_num
  have key := hC ly ρ hly hρ hρy (tfac ε α ν β) ht ly hV (Taper78.BHB.MTP.SN.Gm ly ε α ν β w)
    (Taper78.BHB.MTP.SN.contDiff_Gm ly ε α ν β w) (6 / ly ^ 2) (17 / ly ^ 3) hG0 hG1
  have hexp : Real.exp ly = y := by
    rw [hlydef, Real.exp_log hy0]
  have hint : ∫ v in (0 : ℝ)..ly, Taper78.BHB.MTP.SN.Gm ly ε α ν β w v = Taper78.BHB.MTP.SSlead ly ε α ν β w :=
    (Taper78.BHB.MTP.SSlead_eq_integral_reflect ly ε α ν β w).symm
  rw [hexp, hint] at key
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (Taper78.BHB.MTP.AAm ly (ε + w) (Real.log (y / n)) * Taper78.BHB.MTP.QQm ly ε α ν β w (Real.log (y / n)))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p) * Taper78.BHB.MTP.SN.Gm ly ε α ν β w (Real.log n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold Taper78.BHB.MTP.SN.Gm
    rw [Real.log_div hy0.ne' hn0.ne', ← hlydef]
  rw [hsum]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring
end BHB.MTP
#retaper
  BHB.MTP.AAn.eq_1
  BHB.MTP.DG.sum_A
  BHB.MTP.DG.sum_B
  BHB.MTP.QQn.eq_1
  BHB.MTP.SS_diag
  BHB.MTP.MainP_eq_DDc
  BHB.MTP.MainPsh_eq
  BHB.MTP.polyCont_MainPsh
  BHB.MTP.MainPsh_approx
  BHB.MTP.SK.Gk
  BHB.MTP.SK.abs_bcoef_le_one
  BHB.MTP.SK.continuousOn_Gk
  BHB.MTP.SK.sqInt_Gk
  BHB.MTP.SK.sum_Gk
  BHB.MTP.sum_sqInt_eq_JJ
  BHB.MTP.SN.Gm
  BHB.MTP.SN.contDiff_Gm
  BHB.MTP.SN.hasDerivAt_Gm
  BHB.MTP.SS_approx
  BHB.MTP.main_sum
  BHB.MTP.ZN.continuous_SSlead_eps
  BHB.MTP.ZN.differentiableAt_SS
  BHB.MTP.continuousOn_JJ_integrand
  BHB.MTP.continuousOn_JJlead_integrand
  BHB.MTP.integrand_diff_le
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.JJ_approx (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ‖Taper78.BHB.MTP.JJ w.h θ T α ν β ww - Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww‖ ≤ C / Real.log T := by
  obtain ⟨K, T₁, hK, hdiff⟩ := Taper78.BHB.MTP.integrand_diff_le hRH w hθ hθ'
  obtain ⟨T₂, hcont⟩ := Taper78.BHB.MTP.continuousOn_JJ_integrand hRH w θ
  refine ⟨K, max (max T₁ T₂) 2, hK, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hL : 0 < Real.log T := Real.log_pos hT3
  have hρ := rhoT_pos hT3
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  set f : ℂ → ℂ := fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
    * Taper78.BHB.MTP.SS (ymol θ T) ε α ν β ww with hf
  set g : ℂ → ℂ := fun ε => exp (ε * (L0 T : ℝ))
    * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β ww) with hg
  have hfc : ContinuousOn f (sqBdy (4 * rhoT T)) := hcont T hT2 α ν β ww hα hν hβ hww
  have hgc : ContinuousOn g (sqBdy (4 * rhoT T)) := Taper78.BHB.MTP.continuousOn_JJlead_integrand θ hT3 hα hν hβ
  have hgc' : ContinuousOn (fun ε => (w.kap1 : ℂ) * g ε) (sqBdy (4 * rhoT T)) :=
    continuousOn_const.mul hgc
  have e : Taper78.BHB.MTP.JJ w.h θ T α ν β ww - Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww
      = (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε) := by
    rw [sqInt_sub hr hfc hgc', sqInt_const_mul]
    unfold Taper78.BHB.MTP.JJ Taper78.BHB.MTP.JJlead
    ring
  rw [e, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [h2]
  have hb : ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖ ≤ 8 * (4 * rhoT T) * K :=
    norm_sqInt_le hr fun ε hε => hdiff T hT1 α ν β ww hα hν hβ hww ε hε
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  calc (2 * π)⁻¹ * ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖
      ≤ (2 * π)⁻¹ * (8 * (4 * rhoT T) * K) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hπ.le)
    _ = 16 / (50 * π) * (K / Real.log T) := by
        unfold rhoT
        field_simp
        ring
    _ ≤ 1 * (K / Real.log T) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hK hL.le)
        rw [div_le_one (by positivity)]
        nlinarith
    _ = K / Real.log T := one_mul _
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.MainP_near (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C₁ η C₂ T₀ : ℝ, 0 < η ∧ 0 ≤ C₂ ∧ ∀ T ≥ T₀, 1 < T ∧
      ‖Taper78.BHB.MainP w.h θ T - ((-2 : ℂ) * ((T / (2 * π) : ℝ) : ℂ))
          * ((w.kap1 : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ))‖
        ≤ 4 * (C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T)) / rhoT T ^ 3 := by
  obtain ⟨C₁, η, T₁, hη, h1⟩ := Taper78.BHB.MTP.MainPsh_approx hRH w hθ hθ'
  obtain ⟨C₂, T₂, hC₂, h2⟩ := Taper78.BHB.MTP.JJ_approx hRH w hθ hθ'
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
  set Lead : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => c * Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww with hLead
  set Err : ℂ → ℂ → ℂ → ℂ → ℂ := fun α ν β ww => Taper78.BHB.MTP.MainPsh w.h θ T α ν β ww - Lead α ν β ww
    with hErr
  have hcn : ‖c‖ = T / π := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    field_simp

  have hLeadc : PolyCont (rhoT T) Lead := (Taper78.BHB.MTP.polyCont_JJlead w.kap1 θ hT3).const_mul c
  have hMc : PolyCont (rhoT T) (Taper78.BHB.MTP.MainPsh w.h θ T) := Taper78.BHB.MTP.polyCont_MainPsh w θ hT0 (rhoT T)
  have hErrc : PolyCont (rhoT T) Err := hMc.sub hLeadc

  have hE : ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖Err α ν β ww‖ ≤ C₁ * T ^ (1 - η) + T / π * (C₂ / Real.log T) := by
    intro α ν β ww hα hν hβ hww
    have a1 := h1 T hT1 α ν β ww hα hν hβ hww
    have a2 := h2 T hT2 α ν β ww hα hν hβ hww
    have e : Err α ν β ww
        = (Taper78.BHB.MTP.MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * Taper78.BHB.MTP.JJ w.h θ T α ν β ww))
          + c * (Taper78.BHB.MTP.JJ w.h θ T α ν β ww - Taper78.BHB.MTP.JJlead w.kap1 θ T α ν β ww) := by
      rw [hErr, hLead, hc]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add a1 ?_)
    rw [norm_mul, hcn]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)

  have hsplit : Taper78.BHB.MTP.MainPsh w.h θ T = fun α ν β ww => Lead α ν β ww + Err α ν β ww := by
    funext α ν β ww
    rw [hErr]
    ring
  have hDD : Taper78.BHB.MainP w.h θ T = DDc (rhoT T) Lead + DDc (rhoT T) Err := by
    rw [Taper78.BHB.MTP.MainP_eq_DDc w θ hT0 hρ]
    conv_lhs => rw [hsplit]
    exact DDc_add hρ hLeadc hErrc
  have hLeadv : DDc (rhoT T) Lead
      = c * ((w.kap1 : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ)) := by
    rw [hLead, DDc_const_mul, Taper78.BHB.MTP.DDc_JJlead w.kap1 hθ hT3]
  rw [hDD, hLeadv, add_sub_cancel_left]
  exact norm_DDc_le hρ hE
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MainP_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |(Taper78.BHB.MainP w.h θ T).re - Taper78.BHB.cP θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C₁, η, C₂, T₁, hη, hC₂, h1⟩ := Taper78.BHB.MTP.MainP_near hRH w hθ hθ'
  obtain ⟨K, hK, hKb⟩ := Taper78.BHB.MTP.leadPoly_approx hθ (Real.log (2 * π))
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
    * ((w.kap1 : ℂ) * (Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T)) : ℂ)) with hX
  have hXre : X.re = -(T / π) * (w.kap1 * Taper78.BHB.MTP.leadPoly (L - Real.log (2 * π)) (θ * L)) := by
    have e : X = ((-2 * (T / (2 * π)) * (w.kap1 * Taper78.BHB.MTP.leadPoly (L0 T) (Real.log (ymol θ T))) : ℝ) : ℂ) := by
      rw [hX]
      push_cast
      ring
    have e2 : (-2 * (T / (2 * π)) : ℝ) = -(T / π) := by
      field_simp
    rw [e, Complex.ofReal_re, L0_eq hT0, log_ymol hT0 θ, e2]
  have hlead : |X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)| ≤ T / π * (|w.kap1| * (K * L ^ 2)) := by
    have e : X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)
        = -(T / π) * (w.kap1 * (Taper78.BHB.MTP.leadPoly (L - Real.log (2 * π)) (θ * L) - -(Taper78.BHB.cP θ) / 2 * L ^ 3)) := by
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
  have hre : |(Taper78.BHB.MainP w.h θ T).re - X.re|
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
  calc |(Taper78.BHB.MainP w.h θ T).re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)|
      ≤ |(Taper78.BHB.MainP w.h θ T).re - X.re| + |X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)| := by
        have e : (Taper78.BHB.MainP w.h θ T).re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)
            = ((Taper78.BHB.MainP w.h θ T).re - X.re) + (X.re - Taper78.BHB.cP θ * w.kap1 * T * L ^ 3 / (2 * π)) := by
          ring
        rw [e]
        exact abs_add_le _ _
    _ ≤ (500000 * C₁ * T ^ (1 - η) * L ^ 3 + T / π * (500000 * C₂ * L ^ 2))
          + T / π * (|w.kap1| * (K * L ^ 2)) := add_le_add hre hlead
    _ ≤ δ / 2 * T * L ^ 3 + δ / 2 * T * L ^ 3 := by linarith
    _ = δ * T * L ^ 3 := by ring
end BHB.MTP
end
end Src_Taper78PrimeMain

section Src_Kernel_PsiInput

noncomputable section
open LowBand ShortProbe.RealResidual

namespace Kernel

end Kernel
end
end Src_Kernel_PsiInput

section Src_Kernel_PsiPrincipal

noncomputable section
open Real ReflectedPrincipal PrincipalSmoothing PrimeLabelPrefix PrincipalBand
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

namespace Kernel

def plabel (_h L : ℝ) (p : ℕ) := Real.log p/L*wpsi (Real.log p/L)

end Kernel
end
end Src_Kernel_PsiPrincipal

section Src_Kernel_PsiLogBand

noncomputable section
open Real MeasureTheory ReflectedPrincipal PrincipalBand ReflectedLog ReflectedLogBand
open scoped BigOperators

namespace Kernel

def logPacket (F H : ℝ → ℝ) (L y l h σ : ℝ) : ℂ :=
  ∑ k ∈ below (exp (L*y)), ∑ p ∈ band L l h,
    (-(mollifier F L k*plabel h L p*Real.log ((k:ℝ)/p)/k)) •
      twist H (k*heightScale L/p) (σ*((p:ℝ)/k))

def unitPacket (H : ℝ → ℝ) (L l h : ℝ) : ℝ :=
  ∑ p ∈ band L l h, plabel h L p*Real.log p*(∑' n : ℕ, H (n/(heightScale L/p))*Real.log n)

def remaining (F H : ℝ → ℝ) (L y l h σ : ℝ) :=
  nonunit H (heightScale L) σ ((below (exp (L*y))).erase 1) (band L l h) (mollifier F L) (plabel h L)

private theorem unit_twist (H : ℝ → ℝ) (Y σ : ℝ) (hσ : σ=1 ∨ σ= -1) (p : ℕ) :
    twist H Y (σ*p) = ((∑' n : ℕ, H (n/Y)*Real.log n : ℝ) : ℂ) := by
  have he (n : ℕ) : BHB.e (n*(σ*p))=1 := by
    rcases hσ with rfl|rfl
    · simpa using BHB.e_natCast (n*p)
    · convert BHB.e_intCast (-(n*p:ℕ):ℤ) using 2
      push_cast
      ring
  unfold twist; simp_rw [he,Complex.real_smul,mul_one]
  exact (Complex.ofReal_tsum _).symm

theorem split (F H : ℝ → ℝ) {L y : ℝ} (hL : 0 ≤ L) (hy : 0 ≤ y) (l h σ : ℝ)
    (hσ : σ=1 ∨ σ= -1) : logPacket F H L y l h σ =
      (F 0*unitPacket H L l h : ℝ)-remaining F H L y l h σ := by
  classical
  have h₁ : 1 ∈ below (exp (L*y)) := by simp [below,Nat.le_floor_iff (exp_pos _).le,mul_nonneg hL hy]
  unfold logPacket
  rw [← Finset.add_sum_erase _ _ h₁]
  have he : ∑ p ∈ band L l h, (-(mollifier F L 1*plabel h L p*Real.log ((1:ℕ)/ (p:ℝ))/1)) •
      twist H ((1:ℕ)*heightScale L/p) (σ*((p:ℝ)/1)) = (F 0*unitPacket H L l h:ℝ) := by
    unfold unitPacket
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp [mollifier,unit_twist H _ σ hσ,one_div,Complex.real_smul,Real.log_inv]
    push_cast; ring
  simp only [Nat.cast_one] at he ⊢
  rw [he]
  simp only [neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,remaining,nonunit]

end Kernel
end
end Src_Kernel_PsiLogBand

section Src_Kernel_PsiGamma

noncomputable section
open MeasureTheory BHB BHB.Red PrincipalBand ReflectedPrincipal ReflectedLogBand ReflectedGamma
open scoped BigOperators Real

namespace Kernel

private def root (d p : ℕ) := Real.sqrt ((d:ℝ)*p)

end Kernel
end
end Src_Kernel_PsiGamma

section Src_Kernel_PsiMain

noncomputable section
open MeasureTheory BHB BHB.Arith PrincipalBand ReflectedLogBand ReflectedGamma ReflectedMain

namespace Kernel

end Kernel
end
end Src_Kernel_PsiMain

section Src_Kernel_PsiExplicit

noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit
open scoped ArithmeticFunction BigOperators Real

namespace Kernel

def sumRows (F : ℝ → ℝ) (T y l h : ℝ) (row : ℕ → ℕ → ℂ) := ∑ k ∈ Krange y T,
  ∑ p ∈ band (Real.log T) l h, ((mollifier F (Real.log T) k*plabel h (Real.log T) p:ℝ):ℂ)*row k p

end Kernel
end
end Src_Kernel_PsiExplicit

section Src_Kernel_PsiPoles

noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit
open scoped BigOperators Real

namespace Kernel

end Kernel
end
end Src_Kernel_PsiPoles

section Src_Kernel_PsiRemainder

noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedMain ReflectedExplicit ReflectedLogBand ReflectedRemainder
open scoped ArithmeticFunction BigOperators Real

namespace Kernel

end Kernel
end
end Src_Kernel_PsiRemainder

section Src_Kernel_PsiLinear

noncomputable section
open BHB BHB.Red PrincipalBand ReflectedGamma ReflectedExplicit ReflectedRemainder ReflectedLinear
open scoped ArithmeticFunction BigOperators Real

namespace Kernel

end Kernel
end
end Src_Kernel_PsiLinear

section Src_Kernel_PsiArithmetic

noncomputable section
open BHB BHB.Red BHB.Arith PrincipalBand ReflectedExplicit ReflectedLinear ReflectedArithmetic
open scoped ArithmeticFunction BigOperators Real

namespace Kernel

private def meanRow (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) :=
  ∑' m : ℕ, H (m/Y)*BHB.MT.kap2 m*rmean k (m*p)

private def side (H : ℝ → ℝ) (Y : ℝ) (k p : ℕ) (s : ℤ) : ℂ :=
  (meanRow H Y k p:ℂ)+devRow H Y k p s-(Real.log ((k:ℝ)/p):ℂ)*
    ReflectedLog.twist H Y ((s:ℝ)*((p:ℝ)/k))

def nonprincipal (w : Weight) (F : ℝ → ℝ) (T y l h : ℝ) :=
  sumRows F T y l h (fun k p => ((1/(k:ℝ):ℝ):ℂ)*(devRow (hside w.h 1) (Y T k p) k p 1+
    devRow (hside w.h (-1)) (Y T k p) k p (-1)))

end Kernel
end
end Src_Kernel_PsiArithmetic

section Src_Kernel_PsiHighPrime

noncomputable section
open Filter
open scoped BigOperators Real
open BHB.Arith HighPrime

namespace Kernel

def reflectedBand (h T : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ Real.sqrt T < (n:ℝ) ∧ (n:ℝ) ≤ T^h then
    Real.log n / Real.log T * wpsi (Real.log n / Real.log T)
  else 0

lemma reflectedBand_DB {h T : ℝ} (hh : h ≤ 1) (hT : 1 < T) :
    DB 2 1 (reflectedBand h T) := by
  intro n
  unfold reflectedBand
  split_ifs with hn
  · have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn.1.pos
    have hL := Real.log_pos hT
    have hlog := Real.log_natCast_nonneg n
    have hu : Real.log n/Real.log T ≤ 1 := by
      rw [div_le_one hL]
      have hle := Real.log_le_log hn₀ hn.2.2
      rw [Real.log_rpow (by linarith : 0 < T)] at hle
      nlinarith
    have hl := div_nonneg hlog hL.le
    calc
      _ ≤ 1 := abs_mul_wpsi_le ⟨hl, hu⟩
      _ ≤ 1*(1+Real.log n)^2*dtau 2 n := by
        have ha : 1 ≤ (1+Real.log n)^2 := by nlinarith [sq_nonneg (Real.log n)]
        simpa using one_le_mul_of_one_le_of_one_le ha (one_le_dtau (s:=2) (by decide) hn.1.ne_zero)
  · rw [abs_zero]
    positivity [dtau_nonneg 2 n]

theorem reflected_large_conductor {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hh : 0 < h) (hband : h ≤ 1-3*eps θ) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g r : ℕ), 1 ≤ g →
      LCB θ H T g (dconv (reflectedBand h T) (rd BHB.MT.kap2 g r))
        (C*(1+Real.log g)^2*Real.log T^c) := by
  obtain ⟨C,T₀,c,hC,hlarge⟩ := large_conductor_band hθ hθ' H hH 2
  refine ⟨C,max 2 T₀,c,hC,?_⟩
  intro T hT g r hg
  have hT₂ : 2 ≤ T := (le_max_left ..).trans hT
  have hT₁ : 1 < T := by linarith

  have hh1 : h ≤ 1 := by have he : 0 < eps θ := by unfold eps; linarith
                         linarith
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hlow : SuppGt (Real.sqrt T/g) (reflectedBand h T) := by
    intro n hn
    have hu := hn.trans (div_le_self (Real.sqrt_nonneg T) hg₁)
    simp [reflectedBand,not_lt.mpr hu]
  have hhigh : SuppLe (A0 θ T) (reflectedBand h T) := by
    intro n hn
    have hu : T^h < (n:ℝ) := (Real.rpow_le_rpow_of_exponent_le hT₁.le hband).trans_lt hn
    simp [reflectedBand,not_le.mpr hu]
  simpa only [mul_one] using hlarge T ((le_max_right ..).trans hT) g 1 ((1+Real.log g)^2)
    _ _ hg zero_le_one (sq_nonneg _) (reflectedBand_DB hh1 hT₁) (reduced_kap2_DB hg r) hlow hhigh

end Kernel
end
end Src_Kernel_PsiHighPrime

section Src_Kernel_PsiConvolution

noncomputable section
open BHB BHB.Arith PrincipalBand ReflectedExplicit ReflectedArithmetic ReflectedConvolution
open scoped BigOperators

namespace Kernel

private def spread (p : ℕ) (a : ℕ → ℝ) (u : ℕ) := if p ∣ u then a (u/p) else 0
private def mask (q : Finset ℕ) (z : ℕ → ℝ) (p : ℕ) := if p ∈ q then z p else 0

private lemma coeff_sum (q : Finset ℕ) (z a : ℕ → ℝ) (ha : a 0=0) (u : ℕ) :
    dconv (mask q z) a u = ∑ p ∈ q, z p*spread p a u := by
  classical
  rcases Nat.eq_zero_or_pos u with rfl|hu
  · simp [dconv,spread,ha]
  rw [Asm.dconv_eq_sum_divisors']
  have he : u.divisors.filter (fun p => p ∈ q)=q.filter (fun p => p ∣ u) := by
    ext p; simp [Nat.mem_divisors,hu.ne',and_comm]
  simp only [mask,spread,ite_mul,mul_ite,zero_mul,mul_zero,← Finset.sum_filter,he]

private lemma spread_sum (a : ℕ → ℝ) (f : ℕ → ℂ) {p : ℕ} (hp : 0 < p) {S : ℂ}
    (ha : HasSum (fun m : ℕ => (a m:ℂ)*f (m*p)) S) :
    HasSum (fun u : ℕ => (spread p a u:ℂ)*f u) S := by
  have hi : Function.Injective (fun m : ℕ => m*p) := fun _ _ he => Nat.eq_of_mul_eq_mul_right hp he
  apply (hi.hasSum_iff (fun u hu => ?_)).mp
  · apply ha.congr_fun
    intro m
    simp [Function.comp_def,spread,Nat.mul_div_cancel _ hp]
  · have hd : ¬p ∣ u := by
      rintro ⟨m,rfl⟩
      exact hu ⟨m,Nat.mul_comm ..⟩
    simp [spread,hd]

theorem convolution_sum (q : Finset ℕ) (z a : ℕ → ℝ) (f : ℕ → ℂ) (S : ℕ → ℂ)
    (ha : a 0=0) (hq : ∀ p ∈ q, 0 < p)
    (hs : ∀ p ∈ q, HasSum (fun m : ℕ => (a m:ℂ)*f (m*p)) (S p)) :
    HasSum (fun u : ℕ => (dconv (mask q z) a u:ℂ)*f u) (∑ p ∈ q, (z p:ℂ)*S p) := by
  have he := hasSum_sum (fun p (hp : p ∈ q) => (spread_sum a f (hq p hp) (hs p hp)).mul_left (z p:ℂ))
  apply he.congr_fun
  intro u
  rw [coeff_sum q z a ha,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _; push_cast; ring

theorem band_mask {T : ℝ} (hT : 0 < T) (h : ℝ) :
    mask (band (Real.log T) (1/2) h) (plabel h (Real.log T))=reflectedBand h T := by
  funext p
  have he (v : ℝ) : Real.exp (Real.log T*v)=T^v := (Real.rpow_def_of_pos hT v).symm
  have hpw (v : ℝ) : p ∈ PrimeLabelPrefix.primesAt (Real.log T) v ↔ p.Prime ∧ (p:ℝ) ≤ T^v := by
    simp only [PrimeLabelPrefix.primesAt,ReflectedPrincipal.below,Finset.mem_filter,Finset.mem_Ioc,he,
      Nat.le_floor_iff (Real.rpow_pos_of_pos hT _).le]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
  have hb : p ∈ band (Real.log T) (1/2) h ↔ p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h := by
    rw [band,Finset.mem_sdiff,hpw,hpw,Real.sqrt_eq_rpow]
    constructor
    · rintro ⟨⟨hpr,hhi⟩,hlo⟩
      exact ⟨hpr,lt_of_not_ge (fun hle => hlo ⟨hpr,hle⟩),hhi⟩
    · rintro ⟨hpr,hlo,hhi⟩
      exact ⟨⟨hpr,hhi⟩,fun he => hlo.not_ge he.2⟩
  unfold mask reflectedBand
  by_cases hm : p ∈ band (Real.log T) (1/2) h
  · rw [if_pos hm,if_pos (hb.mp hm)]; rfl
  · rw [if_neg hm,if_neg (fun he => hm (hb.mpr he))]

private lemma dev_rows (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 0 < k) (h : ℝ) (s : ℤ)
    (hs : s=1 ∨ s= -1) :
    ∑ p ∈ band (Real.log T) (1/2) h, (plabel h (Real.log T) p:ℂ)*
      devRow (hside w.h s) (Y T k p) k p s =
      Dev w.h T (dconv (reflectedBand h T) BHB.MT.kap2) k s := by
  let q := band (Real.log T) (1/2) h
  let f := fun u : ℕ => cdev k s u*(w.h ((s:ℝ)*(2*Real.pi*((u:ℝ)/k)/T)):ℂ)
  let S := fun p => devRow (hside w.h s) (Y T k p) k p s
  have hq (p : ℕ) (hp : p ∈ q) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hx : heightScale (Real.log T)=T/(2*Real.pi) := by rw [heightScale,Real.exp_log hT]
  have hS (p : ℕ) (hp : p ∈ q) : HasSum (fun m : ℕ => (BHB.MT.kap2 m:ℂ)*f (m*p)) (S p) := by
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hq p hp
    have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
    have hY : 0 < Y T k p := by dsimp [Y]; rw [hx]; positivity
    have hz := (weighted_G (adm_hside w hs) hY (fun n => cdev k s (n*p)) (fun n => Reduce.norm_cdev_le k s (n*p))).hasSum
    apply hz.congr_fun
    intro m
    have he : (m:ℝ)/Y T k p=2*Real.pi*(((m*p:ℕ):ℝ)/k)/T := by
      unfold Y; rw [hx]; push_cast; field_simp
    simp only [hside,he,Complex.ofReal_mul,f]; ring
  have he := (convolution_sum q (plabel h (Real.log T)) BHB.MT.kap2 f S (by simp [BHB.MT.kap2]) hq hS).tsum_eq
  dsimp only [q] at he
  rw [band_mask hT] at he
  exact he.symm

theorem nonprincipal_eq (w : Weight) (F : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (y h : ℝ) :
    nonprincipal w F T y (1/2) h =
      ∑ k ∈ Krange y T, ((mollifier F (Real.log T) k/k:ℝ):ℂ)*
        (Dev w.h T (dconv (reflectedBand h T) BHB.MT.kap2) k 1+
        Dev w.h T (dconv (reflectedBand h T) BHB.MT.kap2) k (-1)) := by
  unfold nonprincipal sumRows
  apply Finset.sum_congr rfl
  intro k hk
  have hk₁ := (Finset.mem_Icc.mp hk).1
  rw [← dev_rows w hT hk₁ h 1 (Or.inl rfl),← dev_rows w hT hk₁ h (-1) (Or.inr rfl),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  push_cast; ring

theorem norm_nonprincipal_le (w : Weight) (F : ℝ → ℝ) {T : ℝ} (hT : 1 < T) (y h : ℝ)
    (hFb : ∀ v ∈ Set.Icc 0 y, |F v| ≤ 1) :
    ‖nonprincipal w F T y (1/2) h‖ ≤ DevSum w.h y T (dconv (reflectedBand h T) BHB.MT.kap2) 1+
      DevSum w.h y T (dconv (reflectedBand h T) BHB.MT.kap2) (-1) := by
  have hT₀ := zero_lt_one.trans hT
  rw [nonprincipal_eq w F hT₀]
  unfold DevSum
  rw [← Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro k hk
  have hk₁ := (Finset.mem_Icc.mp hk).1
  have hkm : k ∈ ReflectedPrincipal.below (Real.exp (Real.log T*y)) :=
    Finset.mem_Ioc.mpr ⟨hk₁,by rw [← Real.rpow_def_of_pos hT₀]; exact (Finset.mem_Icc.mp hk).2⟩
  have hm : |mollifier F (Real.log T) k| ≤ 1 := by
    rw [mollifier,abs_mul]
    exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k))
      (abs_nonneg _) (hFb _ (ReflectedLogBand.log_mem (Real.log_pos hT) hkm))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),← mul_add]
  exact mul_le_mul (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) (norm_add_le ..) (norm_nonneg _) (by positivity)

theorem reduce_coeff (T h : ℝ) {g r : ℕ} (hg : 0 < g) (hr : 0 < r)
    (hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T) :
    rd (dconv (reflectedBand h T) BHB.MT.kap2) g r =
      dconv (reflectedBand h T) (rd BHB.MT.kap2 g r) := by
  let a := reflectedBand h T
  have hsupport (p : ℕ) (hp : a p ≠ 0) : p.Prime ∧ Real.sqrt T < p := by
    by_contra hn
    apply hp
    unfold a reflectedBand
    rw [if_neg (fun he => hn ⟨he.1,he.2.1⟩)]
  have hunit : rd a 1 (r*g)=a := by
    funext p
    unfold rd
    rw [one_mul]
    by_cases he : a p=0
    · simp [he]
    have hs := hsupport p he
    have hlt : r*g < p := by exact_mod_cast (show ((r*g:ℕ):ℝ) < p by simpa [Nat.mul_comm] using hgr.trans_lt hs.2)
    have hc := hs.1.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd (Nat.mul_pos hr hg) hd))
    rw [if_pos hc]
  have hz (d : ℕ) (hd : d ∈ g.divisors) (hd' : d≠1) (v : ℕ) : rd a d (r*(g/d)) v=0 := by
    have ha : a (d*v)=0 := by
      by_contra hn
      have hs := hsupport (d*v) hn
      have he := ((Nat.dvd_prime hs.1).mp (dvd_mul_right d v)).resolve_left hd'
      have hle : d ≤ g*r := (Nat.divisor_le hd).trans (Nat.le_mul_of_pos_right g hr)
      have hlt : g*r < d*v := by exact_mod_cast hgr.trans_lt hs.2
      omega
    simp [rd,ha]
  rw [rd_dconv a BHB.MT.kap2 hg r]
  funext m
  change (∑ d ∈ g.divisors, dconv (rd a d (r*(g/d))) (rd BHB.MT.kap2 (g/d) r) m)=_
  rw [Finset.sum_eq_single 1]
  · rw [Nat.div_one,hunit]
  · intro d hd hd'
    unfold dconv
    simp only [hz d hd hd',zero_mul,Finset.sum_const_zero]
  · intro hn
    exact (hn (Nat.one_mem_divisors.mpr hg.ne')).elim

theorem large_conductors {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2) (hh : 0 < h)
    (hband : h ≤ 1-3*eps y) {H : ℝ → ℝ} (hH : Adm H) : ∃ (C : ℝ) (c : ℕ), 0 < C ∧
      ∀ᶠ T : ℝ in Filter.atTop, LCU y H T (dconv (reflectedBand h T) BHB.MT.kap2)
        (C*Real.log T^c) := by
  obtain ⟨C,T₀,c,hC,he⟩ := reflected_large_conductor hy hy' hh hband H hH
  refine ⟨4*C,c+2,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop T₀,Filter.eventually_ge_atTop (Real.exp 1)] with T ht ht₁
  have hT₀ := (Real.exp_pos _).trans_le ht₁
  have hL := (Real.le_log_iff_exp_le hT₀).mpr ht₁
  have hT : 1 ≤ T := (Real.log_nonneg_iff hT₀).mp (by linarith)
  intro g r Q hg hr hQ hcap
  have hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T := by
    apply (show ((g*r:ℕ):ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast Nat.le_mul_of_pos_right (g*r) hQ).trans
    rw [Real.sqrt_eq_rpow]
    exact hcap.trans (Real.rpow_le_rpow_of_exponent_le hT hy'.le)
  rw [reduce_coeff T h hg hr hgr]
  have hraw := he T ht g r hg r Q hr hQ hcap
  have hgn := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT (by linarith : y ≤ 1)).trans_eq (Real.rpow_one T)))
  have hglog := Real.log_le_log (by exact_mod_cast hg) hgT
  have hfac : (1+Real.log g)^2 ≤ (2*Real.log T)^2 :=
    pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg g]) (by linarith) _
  have hw : 1 ≤ wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg))) (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  have h₁ : C*(1+Real.log g)^2*Real.log T^c ≤ 4*C*Real.log T^(c+2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC.le) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have h₂ := h₁.trans (le_mul_of_one_le_right (by positivity) hw)
  apply hraw.trans
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

end Kernel
end
end Src_Kernel_PsiConvolution

section Src_Kernel_PsiSmall

noncomputable section
open scoped BigOperators
open ArithmeticFunction ReflectedSmall

namespace Kernel

private theorem variation_on_dyad {X U V : ℝ} {a b : ℕ} (hX : 0 < X) (ha : X ≤ a)
    (hab : a < b) (hb : (b:ℝ) ≤ 2*X) (f f' : ℝ → ℝ)
    (hf : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ U)
    (hd : ∀ y ∈ Set.Icc (a:ℝ) b, HasDerivAt f (f' y) y)
    (hV : 0 ≤ V) (hv : ∀ y ∈ Set.Icc (a:ℝ) b, |f' y| ≤ V/X) :
    |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 2*U+V := by
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hv₀ := div_nonneg hV hX.le
  have hsum : (∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ V := by
    have hstep (i : ℕ) (hi : i ∈ Finset.Ioc a (b-1)) : |f ((i:ℝ)+1)-f i| ≤ V/X := by
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hsub := Set.Icc_subset_Icc hlo hup
      have he := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(i:ℝ)) (b:=(i:ℝ)+1)
        (fun y hy => (hd y (hsub hy)).hasDerivWithinAt)
        (fun y hy => (Real.norm_eq_abs _).trans_le (hv y (hsub (Set.Ico_subset_Icc_self hy))))
        ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
      simpa only [Real.norm_eq_abs,add_sub_cancel_left,mul_one] using he
    have hc : ((Finset.Ioc a (b-1)).card:ℝ) ≤ X := by
      rw [Nat.card_Ioc]
      have ha' : a ≤ b-1 := by omega
      rw [Nat.cast_sub ha']
      have hc' : ((b-1:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
      linarith
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc a (b-1), V/X := Finset.sum_le_sum hstep
      _ = ((Finset.Ioc a (b-1)).card:ℝ)*(V/X) := by simp
      _ ≤ X*(V/X) := mul_le_mul_of_nonneg_right hc hv₀
      _ = V := by field_simp
  linarith only [hsum,hf b ⟨by linarith,le_rfl⟩,hf ((a:ℝ)+1) ⟨by linarith,hab'⟩]

theorem reflected_prime_dyad (A d : ℕ) (hA : 0 < A) (H : ℝ → ℝ) (hH : BHB.Arith.Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ‖∑ n ∈ Finset.Ioc a b, (wpsi (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
          C*(X/Real.log X^A)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := prime_weighted_dyad A hA
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨8*K*C,X₀,by positivity,hX₀,?_⟩
  intro X hX q hq hqX χ hχ a b D v ha hab hb hD htop hv
  have hX₁ : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let f := fun y : ℝ => wpsi (Real.log y/D)*H (v*y)
  let f' := fun y : ℝ => (wpsi' (Real.log y/D)*(y⁻¹/D))*H (v*y)+wpsi (Real.log y/D)*(H' (v*y)*v)
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |f y| ≤ 2*U ∧ HasDerivAt f (f' y) y ∧ |f' y| ≤ (4*U)/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hlog := Real.log_nonneg (hX₁.le.trans hxy)
    have hu : Real.log y/D ≤ 1 := (div_le_one hDpos).mpr ((Real.log_le_log hypos hy.2).trans htop)
    have hmem : Real.log y/D ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hlog hDpos.le,hu⟩
    have ht : |wpsi (Real.log y/D)| ≤ 2 := abs_wpsi_le hmem
    have ht' : |wpsi' (Real.log y/D)| ≤ 2 := abs_wpsi'_le hmem
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₀ : |y⁻¹/D| ≤ 1/X := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hD).trans (by simpa only [one_div] using inv_anti₀ hXpos hxy)
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨(abs_mul ..).le.trans (mul_le_mul ht hH₀ (abs_nonneg _) (by norm_num)),?_,?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      have hl : HasDerivAt (fun t : ℝ => Real.log t/D) (y⁻¹/D) y :=
        (Real.hasDerivAt_log hypos.ne').div_const D
      have taper : HasDerivAt (fun t : ℝ => wpsi (Real.log t/D)) (wpsi' (Real.log y/D)*(y⁻¹/D)) y :=
        (hasDerivAt_wpsi _).comp y hl
      exact taper.mul ((hd (v*y)).comp y inner)
    · dsimp only [f']
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hv]
      have he : |wpsi' (Real.log y/D)| * |y⁻¹/D| * |H (v*y)| ≤ 2*(1/X)*U :=
        mul_le_mul (mul_le_mul ht' hd₀ (abs_nonneg _) (by norm_num)) hH₀ (abs_nonneg _) (by positivity)
      have hi : |wpsi (Real.log y/D)| * (|H' (v*y)| * v) ≤ 2*(U/X) :=
        mul_le_mul ht ((mul_le_mul_of_nonneg_right hdH hv).trans hd₁) (by positivity) (by norm_num)
      calc _ ≤ 2*(1/X)*U+2*(U/X) := add_le_add he hi
        _ = 4*U/X := by field_simp; ring
  have hvsum := variation_on_dyad hXpos ha hab hb f f' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) (by positivity) (fun y hy => (hpair y hy).2.2)
  have hm := hw X hX q hq hqX χ hχ a b (fun i => f i) ha hab hb
  push_cast at hm
  apply hm.trans
  calc
    _ ≤ (2*(2*U)+4*U)*(C*X/Real.log X^A) := by
      exact mul_le_mul_of_nonneg_right hvsum (by positivity [Real.log_nonneg hX₁.le])
    _ = _ := by dsimp [U]; ring

theorem small_conductor_series (A : ℕ) (hA : 0 < A) (H : ℝ → ℝ) (hH : BHB.Arith.Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        Summable (fun j : ℕ => (BHB.Arith.rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ Finset.Ioc a b, (wpsi (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(BHB.Arith.rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ Finset.Ioc a b, (wpsi (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*(1+Real.log g)^2*(X*Y)/Real.log X^A*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := reflected_prime_dyad A 6 hA H hH
  obtain ⟨K,hK,hk⟩ := BHB.Arith.DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ g r a b D Y hg ha hab hb hD ht hY
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := BHB.Arith.rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*(X/Real.log X^A)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^6) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ Finset.Ioc a b,
        (wpsi (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ a b D (j/(X*Y)) ha hab hb hD ht (by positivity)
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^2) z (sq_nonneg _) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)

end Kernel
end
end Src_Kernel_PsiSmall
