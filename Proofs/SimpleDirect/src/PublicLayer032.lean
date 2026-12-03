/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer031
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Taper78FirstSumK

noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

namespace BHB.MT.SK
def _root_.Taper78.BHB.MT.SK.Wder (L₀ ly v : ℝ) : ℝ :=
  -v * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly + 1.56 * ((L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2) + 3 * Taper78.BHB.Ppoly (1 - v / ly)
    - (L₀ + 2 * v) * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly
end BHB.MT.SK

namespace BHB.MT.SK
theorem _root_.Taper78.BHB.MT.SK.hasDerivAt_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Taper78.BHB.MT.Wmain L₀ ly) (Taper78.BHB.MT.SK.Wder L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hdP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.dPpoly (1 - v / ly)) (-1.56 * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_dPpoly (1 - v / ly)).comp v hx
    exact this
  have hP : HasDerivAt (fun v : ℝ => Taper78.BHB.Ppoly (1 - v / ly)) (Taper78.BHB.MT.dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.PPpoly (1 - v / ly)) (Taper78.BHB.Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2))
      ((1 / (2 * ly) : ℝ) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => L₀ + 2 * v) (2 * 1) v :=
    ((hasDerivAt_id' v).const_mul 2).const_add L₀
  have h := ((hA.fun_mul hdP).fun_add (hB.fun_mul hP)).fun_sub (hPP.const_mul ly)
  have e : Taper78.BHB.MT.Wmain L₀ ly = fun v : ℝ =>
      (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2) * Taper78.BHB.MT.dPpoly (1 - v / ly)
        + (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) - ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
    funext v
    unfold Taper78.BHB.MT.Wmain
    field_simp
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MT.SK.Wder
  field_simp
  ring
end BHB.MT.SK

namespace BHB.MT.SK
theorem _root_.Taper78.BHB.MT.SK.Wmain_Wder_abs_le {θ L L₀ v : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 1 / θ ≤ L)
    (hL0 : 0 ≤ L₀) (hL0L : L₀ ≤ L) (hv0 : 0 ≤ v) (hv1 : v ≤ θ * L) :
    |Taper78.BHB.MT.Wmain L₀ (θ * L) v| ≤ (10 + 10 / θ + 1 / θ ^ 2) * L ∧
      |Taper78.BHB.MT.SK.Wder L₀ (θ * L) v| ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
  have hr0 : 0 < 1 / θ := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le hr0 hL
  obtain ⟨ly, hly⟩ : ∃ ly : ℝ, ly = θ * L := ⟨_, rfl⟩
  rw [← hly] at hv1 ⊢
  have hly0 : 0 < ly := by rw [hly]; positivity
  have hlyL : ly ≤ L := by rw [hly]; nlinarith
  have hvL : v ≤ L := le_trans hv1 hlyL

  have hq0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hq1 : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hD0, hD1⟩ := Taper78.BHB.MT.dPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hQ0, hQ1⟩ := Taper78.BHB.MT.PPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)

  have hLly : L / ly = 1 / θ := by
    rw [hly]
    field_simp
  have hLly2 : L ^ 2 / ly ^ 2 = 1 / θ ^ 2 := by
    rw [hly]
    field_simp
  have hL0ly : L₀ / ly ≤ 1 / θ := by
    rw [← hLly]
    exact div_le_div_of_nonneg_right hL0L hly0.le
  have hL0ly0 : 0 ≤ L₀ / ly := div_nonneg hL0 hly0.le

  have ha : |(L₀ ^ 2 - v ^ 2) / 2| ≤ L ^ 2 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hD : |Taper78.BHB.MT.dPpoly (1 - v / ly)| ≤ 2 := by
    rw [abs_of_nonneg hD0]
    exact hD1
  constructor
  ·
    have e : Taper78.BHB.MT.Wmain L₀ ly v = (L₀ ^ 2 - v ^ 2) / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly
        + (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) - ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
      unfold Taper78.BHB.MT.Wmain
      ring
    have t1 : |(L₀ ^ 2 - v ^ 2) / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly| ≤ 1 * (1 / θ) * L := by
      rw [abs_div, abs_mul, abs_of_pos hly0]
      calc |(L₀ ^ 2 - v ^ 2) / 2| * |Taper78.BHB.MT.dPpoly (1 - v / ly)| / ly
          ≤ L ^ 2 / 2 * (2) / ly := by
            apply div_le_div_of_nonneg_right _ hly0.le
            exact mul_le_mul ha hD (abs_nonneg _) (by positivity)
        _ = 1 * (L / ly) * L := by ring
        _ = 1 * (1 / θ) * L := by rw [hLly]
    have t2a : 0 ≤ (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) := mul_nonneg (by linarith) hP0
    have t2b : (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) ≤ 3 * L := by
      calc (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) ≤ (3 * L) * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by linarith)
        _ = 3 * L := by ring
    have t3a : 0 ≤ ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := mul_nonneg hly0.le hQ0
    have t3b : ly * Taper78.BHB.MT.PPpoly (1 - v / ly) ≤ L := by
      calc ly * Taper78.BHB.MT.PPpoly (1 - v / ly) ≤ L * 1 := mul_le_mul hlyL hQ1 hQ0 hLpos.le
        _ = L := by ring
    have hC : 1 * (1 / θ) * L + 3 * L + L ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := by
      have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
      have h2 : 1 * (1 / θ) + 3 + 1 ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
        have : 10 / θ = 10 * (1 / θ) := by ring
        rw [this]
        linarith
      calc 1 * (1 / θ) * L + 3 * L + L = (1 * (1 / θ) + 3 + 1) * L := by ring
        _ ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := mul_le_mul_of_nonneg_right h2 hLpos.le
    rw [e]
    have t1' := abs_le.mp t1
    rw [abs_le]
    constructor <;> linarith [t1'.1, t1'.2]
  ·
    have e : Taper78.BHB.MT.SK.Wder L₀ ly v = -(v / ly) * Taper78.BHB.MT.dPpoly (1 - v / ly) + 1.56 * ((L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2)
        + 3 * Taper78.BHB.Ppoly (1 - v / ly) - (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) := by
      unfold Taper78.BHB.MT.SK.Wder
      ring
    have t1a : 0 ≤ v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) := mul_nonneg hq0 hD0
    have t1b : v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ 2 := by
      calc v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ 1 * (2) := mul_le_mul hq1 hD1 hD0 zero_le_one
        _ = 2 := by ring
    have t2 : |(L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2| ≤ 1 / 2 * (1 / θ ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ly ^ 2)]
      calc |(L₀ ^ 2 - v ^ 2) / 2| / ly ^ 2 ≤ L ^ 2 / 2 / ly ^ 2 :=
            div_le_div_of_nonneg_right ha (by positivity)
        _ = 1 / 2 * (L ^ 2 / ly ^ 2) := by ring
        _ = 1 / 2 * (1 / θ ^ 2) := by rw [hLly2]
    have t4a : 0 ≤ (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) :=
      mul_nonneg (by linarith) hD0
    have t4b : (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ (1 / θ + 2) * (2) :=
      mul_le_mul (by linarith) hD1 hD0 (by linarith)
    have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
    have h10 : 10 / θ = 10 * (1 / θ) := by ring
    rw [e, h10]
    have t2' := abs_le.mp t2
    rw [abs_le]
    constructor <;> linarith [t2'.1, t2'.2]
end BHB.MT.SK

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.hasDerivAt_Wprim (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Taper78.BHB.MT.Wprim L₀ ly) (Taper78.BHB.MT.Wmain L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hP : HasDerivAt (fun v : ℝ => Taper78.BHB.Ppoly (1 - v / ly)) (Taper78.BHB.MT.dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.PPpoly (1 - v / ly)) (Taper78.BHB.Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2))
      ((-(1 / 2 : ℝ)) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => ly * (L₀ + v)) (ly * 1) v :=
    ((hasDerivAt_id' v).const_add L₀).const_mul ly
  have h := (hA.fun_mul hP).fun_sub (hB.fun_mul hPP)
  have e : Taper78.BHB.MT.Wprim L₀ ly = fun v : ℝ =>
      (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2) * Taper78.BHB.Ppoly (1 - v / ly)
        - ly * (L₀ + v) * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
    funext v
    unfold Taper78.BHB.MT.Wprim
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MT.Wmain
  field_simp
  ring
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.continuous_Wmain (L₀ ly : ℝ) : Continuous (Taper78.BHB.MT.Wmain L₀ ly) := by
  unfold Taper78.BHB.MT.Wmain Taper78.BHB.MT.dPpoly Taper78.BHB.Ppoly LowBand.taper78 Taper78.BHB.MT.PPpoly
  fun_prop
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.integral_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) :
    ∫ v in (0 : ℝ)..ly, Taper78.BHB.MT.Wmain L₀ ly v = L₀ ^ 2 / 2 + ly * L₀ * (63 / 100) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Taper78.BHB.MT.hasDerivAt_Wprim L₀ hly v)
    ((Taper78.BHB.MT.continuous_Wmain L₀ ly).intervalIntegrable _ _)]
  unfold Taper78.BHB.MT.Wprim
  rw [div_self hly, sub_self, zero_div, sub_zero, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_zero, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.PPpoly_one]
  ring
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.contDiff_Wmain (L₀ ly : ℝ) : ContDiff ℝ 1 (Taper78.BHB.MT.Wmain L₀ ly) := by
  unfold Taper78.BHB.MT.Wmain Taper78.BHB.MT.dPpoly Taper78.BHB.Ppoly Taper78.BHB.MT.PPpoly LowBand.taper78
  fun_prop
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Wmain_bound {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ v ∈ Set.Icc 0 (Real.log (ymol θ T)),
      |Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) v| ≤ C * Real.log T ∧
      |deriv (Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T))) v| ≤ C := by
  refine ⟨10 + 10 / θ + 1 / θ ^ 2, max (2 * π) (Real.exp (1 / θ)), fun T hT v hv => ?_⟩
  have hT2 : 2 * π ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hLpos : 0 < Real.log T := lt_of_lt_of_le (by positivity) hL
  have h2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L0 T := by
    unfold L0
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hL0L : L0 T ≤ Real.log T := by
    rw [L0_eq hT0]
    linarith
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  rw [hly] at hv ⊢
  have hne : θ * Real.log T ≠ 0 := (mul_pos hθ hLpos).ne'
  rw [(Taper78.BHB.MT.SK.hasDerivAt_Wmain (L0 T) hne v).deriv]
  exact Taper78.BHB.MT.SK.Wmain_Wder_abs_le hθ hθ1 hL hL0 hL0L hv.1 hv.2
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.sum_Wmain {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)
        - (L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (63 / 100))| ≤ C * Real.log T := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨C, T₁, hC⟩ := Taper78.BHB.MT.Wmain_bound hθ hθ1
  refine ⟨A * (|C| + |C|), max T₁ (Real.exp (1 / θ)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL0 : 0 < Real.log T := lt_of_lt_of_le (by positivity) hL
  have hb := hC T hT1
  have hK : Krange θ T = Finset.Icc 1 ⌊Real.exp (Real.log (ymol θ T))⌋₊ := by
    unfold Krange
    rw [exp_log_ymol hT0]
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [log_ymol hT0]
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left hL hθ.le
  have hlyL : Real.log (ymol θ T) ≤ Real.log T := by
    rw [log_ymol hT0]
    nlinarith
  set ly := Real.log (ymol θ T) with hly
  have key := hA (Taper78.BHB.MT.Wmain (L0 T) ly) (Taper78.BHB.MT.contDiff_Wmain _ _) ly (by linarith)
  rw [Taper78.BHB.MT.integral_Wmain (L0 T) (by linarith : ly ≠ 0)] at key
  rw [hK]
  refine le_trans key ?_
  have h1 : |Taper78.BHB.MT.Wmain (L0 T) ly ly| ≤ |C| * Real.log T :=
    le_trans (hb ly ⟨by linarith, le_rfl⟩).1
      (mul_le_mul_of_nonneg_right (le_abs_self C) hL0.le)
  have h2 : ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ |C| * Real.log T := by
    have hmono : ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ ∫ _s in (0 : ℝ)..ly, |C| := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (((Taper78.BHB.MT.contDiff_Wmain (L0 T) ly).continuous_deriv le_rfl).abs).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro s hs
        exact le_trans (hb s hs).2 (le_abs_self C)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ ly * |C| := hmono
      _ ≤ Real.log T * |C| := mul_le_mul_of_nonneg_right hlyL (abs_nonneg _)
      _ = |C| * Real.log T := mul_comm _ _
  calc A * (|Taper78.BHB.MT.Wmain (L0 T) ly ly| + ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s|)
      ≤ A * (|C| * Real.log T + |C| * Real.log T) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA0
    _ = A * (|C| + |C|) * Real.log T := by ring
end BHB.MT
end
end Src_Taper78FirstSumK

section Src_Taper78FirstMain

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.lead_diff {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (63 / 100)) - Taper78.BHB.c1 θ * Real.log T ^ 2|
      ≤ 8 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  obtain ⟨hc0, hc2⟩ := log_two_pi_mem
  rw [log_ymol hT0, L0_eq hT0]
  set L := Real.log T with hLdef
  set c := Real.log (2 * π) with hcdef
  unfold Taper78.BHB.c1
  have e : (L - c) ^ 2 / 2 + θ * L * (L - c) * (63 / 100) - (1 / 2 + 63 * θ / 100) * L ^ 2
      = c ^ 2 / 2 - c * L * (1 + 63 * θ / 100) := by ring
  rw [e, abs_le]
  have h1 : 0 ≤ c * L := mul_nonneg hc0 (by linarith)
  have h2 : c * L ≤ 2 * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
  have h3 : c ^ 2 ≤ 4 := by nlinarith
  have h4 : 0 ≤ c ^ 2 := sq_nonneg c
  have h5 : c * L * (1 + 63 * θ / 100) ≤ 2 * L * 2 := by
    apply mul_le_mul h2 (by linarith) (by positivity) (by linarith)
  have h6 : 0 ≤ c * L * (1 + 63 * θ / 100) := mul_nonneg h1 (by positivity)
  constructor <;> nlinarith
end BHB.MT

namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Main1_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Taper78.BHB.Main1 w.h θ T - ((Taper78.BHB.c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.Ik_asymp w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := sum_rho_le hθ hθ1
  obtain ⟨C₃, T₃, h3⟩ := Taper78.BHB.MT.sum_Wmain hθ hθ1
  refine ⟨(|C₁| * |C₂| + |w.kap1| * |C₃| + |w.kap1| * 8) / (2 * π),
    max (max T₁ T₂) (max T₃ (Real.exp 1)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp zero_le_one) hTe
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hTπ : 0 ≤ T / (2 * π) := by positivity
  rw [Taper78.BHB.MT.Main1_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set κ := w.kap1 with hκ
  set ly := Real.log (ymol θ T) with hly
  set L := Real.log T with hLdef
  set I0 := L0 T ^ 2 / 2 + ly * L0 T * (63 / 100) with hI0

  have hA : ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
    have hw := weight_mul_Xk T hk1
    have e1 : (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k
        = (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
          + κ * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by
      ring
    rw [e1, hw]
    ring
  have hsplit : (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k)
        - Taper78.BHB.c1 θ * κ * T * L ^ 2 / (2 * π)
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0)
        + κ * (T / (2 * π)) * (I0 - Taper78.BHB.c1 θ * L ^ 2) := by
    rw [hA]
    ring
  rw [hsplit]

  have hB1 : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
        * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
      ≤ |C₁| * |C₂| * (T / (2 * π)) * L := by
    have hterm : ∀ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
          * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
        ≤ |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
      have hw := weight_mul_Xk T hk1
      have ha0 : 0 ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) := by positivity
      have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
      have hρ : 0 ≤ rho θ T k := le_trans zero_le_one (one_le_rho hTone hk1)
      have hb := h1 T hT1 k hk
      have hb' : |Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k)|
          ≤ |C₁| * Xk T k * rho θ T k :=
        le_trans hb (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX) hρ)
      rw [abs_mul, abs_of_nonneg ha0]
      calc (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * |Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k)|
          ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * (|C₁| * Xk T k * rho θ T k) :=
            mul_le_mul_of_nonneg_left hb' ha0
        _ = |C₁| * rho θ T k * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by ring
        _ = |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
            rw [hw]
            ring
    have hsum := h2 T hT2
    have hC₁ : 0 ≤ |C₁| * (T / (2 * π)) := by positivity
    calc |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
        ≤ ∑ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange θ T, |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) :=
          Finset.sum_le_sum hterm
      _ = |C₁| * (T / (2 * π)) * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * rho θ T k := by
          rw [Finset.mul_sum]
      _ ≤ |C₁| * (T / (2 * π)) * (C₂ * L) := mul_le_mul_of_nonneg_left hsum hC₁
      _ ≤ |C₁| * (T / (2 * π)) * (|C₂| * L) := by
          apply mul_le_mul_of_nonneg_left _ hC₁
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ = |C₁| * |C₂| * (T / (2 * π)) * L := by ring

  have hB2 : |κ * (T / (2 * π))
        * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0)|
      ≤ |κ| * |C₃| * (T / (2 * π)) * L := by
    have hb := h3 T hT3
    have hb' : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |C₃| * L := le_trans hb (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π))
          * |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |κ| * (T / (2 * π)) * (|C₃| * L) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = |κ| * |C₃| * (T / (2 * π)) * L := by ring

  have hB3 : |κ * (T / (2 * π)) * (I0 - Taper78.BHB.c1 θ * L ^ 2)| ≤ |κ| * 8 * (T / (2 * π)) * L := by
    have hb := Taper78.BHB.MT.lead_diff hθ hθ1 hTe
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π)) * |I0 - Taper78.BHB.c1 θ * L ^ 2|
        ≤ |κ| * (T / (2 * π)) * (8 * L) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |κ| * 8 * (T / (2 * π)) * L := by ring
  have tri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ |a| + |b| + |c| := by
          have := abs_add_le a b
          linarith
  refine le_trans (tri _ _ _) ?_
  have hfin : (|C₁| * |C₂| + |κ| * |C₃| + |κ| * 8) / (2 * π) * T * L
      = |C₁| * |C₂| * (T / (2 * π)) * L + |κ| * |C₃| * (T / (2 * π)) * L
        + |κ| * 8 * (T / (2 * π)) * L := by
    field_simp
  rw [hfin]
  exact add_le_add (add_le_add hB1 hB2) hB3
end BHB.MT
#retaper BHB.Main1_asymp
end
end Src_Taper78FirstMain

section Src_ReflectedMoments

noncomputable section
open Filter ShortProbe ShortProbe.RealResidual ReflectedPrimeSquare

namespace ReflectedMoments

def shift : ℝ := 8*0.44238-centerU-0.59*centerY

theorem expand (a w u : ℂ) :
    MultiplicityProbe.sq (value a w+(u-(centerU:ℂ)-(0.59*centerY:ℝ))/8)=
      (1/64)*‖(106/25:ℂ)*w-u-(shift:ℂ)‖^2+0.398^2*‖a‖^2-
      (2*0.398*shift/8)*a.re+(2*0.398/8)*(a*(starRingEnd ℂ) ((106/25:ℂ)*w-u)).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [MultiplicityProbe.sq,value,shift,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.re_ofNat,Complex.im_ofNat,Complex.conj_re,
    Complex.conj_im,sub_zero]
  ring

end ReflectedMoments
end
end Src_ReflectedMoments

section Src_Taper78FirstMoment

noncomputable section
open Filter ShortProbe ShortProbe.RealResidual
#retaper BHB.Red.norm_deriv_mul_Bmol_le BHB.Red.summable_S1 BHB.Red.summable_S2

namespace ReflectedMoments

end ReflectedMoments
end
end Src_Taper78FirstMoment

section Src_GeneralDiagonal

noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.M2.GeneralDiagonal
open BHB.MT

structure Taper where
  val : ℝ → ℝ
  smooth : ContDiff ℝ 2 val
  atZero : val 0 = 0

variable (P : Taper)

def Q (r : ℕ) (x : ℝ) := P.val x*(1-x)^r
def differential (r : ℕ) (u : ℝ) :=
  -(deriv P.val (1-u))*u^r+P.val (1-u)*(r*u^(r-1))
def monomial (θ T : ℝ) (r₁ r₂ r₃ : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    LowBand.bcoefP P.val θ T k₁ * LowBand.bcoefP P.val θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁ * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
      * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃

theorem c1_differential (r : ℕ) : ContDiff ℝ 1 (differential P r) := by
  have h1 : ContDiff ℝ 1 P.val := P.smooth.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv P.val) := P.smooth.deriv'
  unfold differential
  fun_prop

theorem derivative_Q (r : ℕ) (x : ℝ) : HasDerivAt (Q P r) (-differential P r (1-x)) x := by
  have h := (P.smooth.differentiable (by norm_num) x).hasDerivAt.mul
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).pow r)
  apply h.congr_deriv
  simp only [differential,sub_sub_cancel,Pi.pow_apply,Pi.sub_apply]
  ring

theorem Q_zero (r : ℕ) : Q P r 0=0 := by simp [Q,P.atZero]

theorem c2_Q (r : ℕ) : ContDiff ℝ 2 (Q P r) := by
  have h := P.smooth
  unfold Q
  fun_prop

theorem derivative (r : ℕ) (x : ℝ) : deriv (Q P r) x = -differential P r (1-x) :=
  (derivative_Q P r x).deriv

theorem Qr_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, r ≤ 3 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Q P r x| + |deriv (Q P r) x| + |deriv (deriv (Q P r)) x| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := DG.exists_bound_Icc (Finset.range 4)
    (fun r x => |Q P r x| + |deriv (Q P r) x| + |deriv (deriv (Q P r)) x|) (fun r _ => by
      have h2 := c2_Q P r
      have h1 : ContDiff ℝ 1 (deriv (Q P r)) := h2.deriv'
      have c0 : Continuous (Q P r) := h2.continuous
      have c1 : Continuous (deriv (Q P r)) := h1.continuous
      have c2 : Continuous (deriv (deriv (Q P r))) := h1.continuous_deriv_one
      exact ((continuous_abs.comp c0).add (continuous_abs.comp c1)).add (continuous_abs.comp c2))
  refine ⟨B, hB0, fun r hr x hx => ?_⟩
  exact (le_abs_self _).trans (hB r (Finset.mem_range.mpr (by omega)) x hx)

theorem dF_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
    ContDiff ℝ 1 (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, |differential P r₁ u| ≤ B ∧
      |deriv (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) u| ≤ B := by
  have hcd : ∀ r₁ r₂ r₃ : ℕ, ContDiff ℝ 1 (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) :=
    fun r₁ r₂ r₃ => ((c1_differential P r₁).mul (c1_differential P r₂)).mul (contDiff_id.pow r₃)
  obtain ⟨B, hB0, hB⟩ := DG.exists_bound_Icc
    (Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4)
    (fun i u => |differential P i.1 u| + |deriv (fun u : ℝ => differential P i.1 u * differential P i.2.1 u * u ^ i.2.2) u|)
    (fun i _ => (continuous_abs.comp (c1_differential P i.1).continuous).add
      (continuous_abs.comp (hcd i.1 i.2.1 i.2.2).continuous_deriv_one))
  refine ⟨B, hB0, fun r₁ r₂ r₃ h1 h2 h3 => ⟨hcd r₁ r₂ r₃, fun u hu => ?_⟩⟩
  have hmem : (r₁, r₂, r₃) ∈ Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4 := by
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have h := (le_abs_self _).trans (hB (r₁, r₂, r₃) hmem u hu)
  have ha := abs_nonneg (differential P r₁ u)
  have hb := abs_nonneg (deriv (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) u)
  exact ⟨by linarith, by linarith⟩

theorem bcoef_mul_pow {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) (r : ℕ) :
    LowBand.bcoefP P.val θ T k * (Real.log k / Real.log (ymol θ T)) ^ r
      = (μ k : ℝ) * Q P r (Real.log (ymol θ T / k) / Real.log (ymol θ T)) := by
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have hly : 0 < Real.log (ymol θ T) := by
    rw [log_ymol (by linarith) θ]
    exact mul_pos hθ (Real.log_pos hT)
  have e : 1 - Real.log (ymol θ T / k) / Real.log (ymol θ T)
      = Real.log k / Real.log (ymol θ T) := by
    rw [Real.log_div hy.ne' hk0.ne', sub_div, div_self hly.ne']
    ring
  unfold LowBand.bcoefP Q
  rw [e]
  ring

theorem Smono_eq {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (r₁ r₂ r₃ : ℕ) :
    monomial P θ T r₁ r₂ r₃ = ∑ n ∈ Krange θ T,
      (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log d / Real.log (ymol θ T)) ^ r₃) n / (n : ℝ) ^ 2
        * LLsum (Q P r₁) (ymol θ T) n n 0 * LLsum (Q P r₂) (ymol θ T) n n 0 := by
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have h := gcd_sum_eq ⌊ymol θ T⌋₊
    (fun k => Q P r₁ (Real.log (ymol θ T / k) / Real.log (ymol θ T)))
    (fun k => Q P r₂ (Real.log (ymol θ T / k) / Real.log (ymol θ T)))
    (fun d => (Real.log d / Real.log (ymol θ T)) ^ r₃)
  have h1 : monomial P θ T r₁ r₂ r₃ = ∑ k₁ ∈ Finset.Icc 1 ⌊ymol θ T⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊ymol θ T⌋₊,
      (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * Q P r₁ (Real.log (ymol θ T / k₁) / Real.log (ymol θ T))
        * Q P r₂ (Real.log (ymol θ T / k₂) / Real.log (ymol θ T))
        * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃ := by
    unfold monomial
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have e1 := bcoef_mul_pow P hθ hT hk₁ r₁
    have e2 := bcoef_mul_pow P hθ hT hk₂ r₂
    linear_combination
      (LowBand.bcoefP P.val θ T k₂ * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
          * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃) * e1
      + ((μ k₁ : ℝ) * Q P r₁ (Real.log (ymol θ T / k₁) / Real.log (ymol θ T))
          * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃) * e2
  rw [h1, h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [Tsum_eq_LLsum (Q P r₁) hy.le hn1, Tsum_eq_LLsum (Q P r₂) hy.le hn1]

theorem LLsum_Qr {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y → ∀ r : ℕ, r ≤ 3 →
      |LLsum (Q P r) y n n 0 + (n : ℝ) / φ n * differential P r (Real.log n / Real.log y) / Real.log y|
        ≤ A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨B, hB0, hB⟩ := Qr_bound P
  refine ⟨|A| * B, by positivity, fun y hy n hn hny r hr => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h := (hA (Q P r) B (c2_Q P r) (Q_zero P r) (hB r hr) y hy n hn1 hny n hn).1
  have e : 1 - Real.log (y / n) / Real.log y = Real.log n / Real.log y := by
    rw [Real.log_div hy0.ne' hn0.ne', sub_div, div_self hly.ne']
    ring
  rw [derivative P, e] at h
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hE : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2 :=
    add_nonneg (div_nonneg (Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _) hly.le) (by positivity)
  have e2 : LLsum (Q P r) y n n 0 + n / φ n * differential P r (Real.log n / Real.log y) / Real.log y
      = LLsum (Q P r) y n n 0 - n / φ n * (-differential P r (Real.log n / Real.log y)) / Real.log y := by
    ring
  rw [e2]
  refine h.trans ?_
  have hAB : A * B ≤ |A| * B := mul_le_mul_of_nonneg_right (le_abs_self A) hB0
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hF.le) hE

theorem main_sum : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
    |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n
          * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
            * (Real.log n / Real.log y) ^ r₃)
        - Real.log y * ∫ u in (0 : ℝ)..1, differential P r₁ u * differential P r₂ u * u ^ r₃| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨B, hB0, hB⟩ := dF_bound P
  refine ⟨A * (B * B + B), fun y hy r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  obtain ⟨hcd, hbd⟩ := hB r₁ r₂ r₃ h1 h2 h3
  obtain ⟨-, hbd2⟩ := hB r₂ r₁ r₃ h2 h1 h3
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃ := ⟨_, rfl⟩
  rw [← hΨ] at hcd hbd
  have hΨa : ∀ u : ℝ, differential P r₁ u * differential P r₂ u * u ^ r₃ = Ψ u := fun u => by rw [hΨ]
  simp only [hΨa]
  have hGc : ContDiff ℝ 1 (fun v : ℝ => Ψ (v / Real.log y)) :=
    hcd.comp (contDiff_id.div_const _)
  have h := hA (fun v : ℝ => Ψ (v / Real.log y)) hGc (Real.log y) hly.le
  rw [Real.exp_log hy0] at h

  have hint : ∫ s in (0 : ℝ)..Real.log y, Ψ (s / Real.log y)
      = Real.log y * ∫ u in (0 : ℝ)..1, Ψ u := by
    have := intervalIntegral.integral_comp_div (a := 0) (b := Real.log y) (f := Ψ) hly.ne'
    rw [zero_div, div_self hly.ne', smul_eq_mul] at this
    exact this

  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG1 : |Ψ (Real.log y / Real.log y)| ≤ B * B := by
    rw [div_self hly.ne', hΨ]
    show |differential P r₁ 1 * differential P r₂ 1 * 1 ^ r₃| ≤ B * B
    rw [one_pow, mul_one, abs_mul]
    exact mul_le_mul (hbd 1 h1m).1 (hbd2 1 h1m).1 (abs_nonneg _) hB0

  have hdG : ∀ s : ℝ, deriv (fun v : ℝ => Ψ (v / Real.log y)) s
      = deriv Ψ (s / Real.log y) / Real.log y := by
    intro s
    have hΨd : HasDerivAt Ψ (deriv Ψ (s / Real.log y)) (s / Real.log y) :=
      (hcd.differentiable one_ne_zero _).hasDerivAt
    have hin : HasDerivAt (fun v : ℝ => v / Real.log y) (1 / Real.log y) s :=
      (hasDerivAt_id' s).div_const _
    have hc := hΨd.comp s hin
    have e : (fun v : ℝ => Ψ (v / Real.log y)) = Ψ ∘ fun v : ℝ => v / Real.log y := rfl
    rw [e, hc.deriv]
    ring
  have hint2 : ∫ s in (0 : ℝ)..Real.log y, |deriv (fun v : ℝ => Ψ (v / Real.log y)) s| ≤ B := by
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) (Real.log y),
        ‖|deriv (fun v : ℝ => Ψ (v / Real.log y)) s|‖ ≤ B / Real.log y := by
      intro s hs
      rw [Set.uIoc_of_le hly.le] at hs
      rw [Real.norm_eq_abs, abs_abs, hdG, abs_div, abs_of_pos hly]
      have hmem : s / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1.le hly.le, (div_le_one hly).mpr hs.2⟩
      exact div_le_div_of_nonneg_right (hbd _ hmem).2 hly.le
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hly, div_mul_cancel₀ _ hly.ne', Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn
  rw [hint] at h
  calc _ ≤ A * (|Ψ (Real.log y / Real.log y)|
          + ∫ s in (0 : ℝ)..Real.log y, |deriv (fun v : ℝ => Ψ (v / Real.log y)) s|) := h
    _ ≤ A * (B * B + B) := mul_le_mul_of_nonneg_left (add_le_add hG1 hint2) hA0

theorem term_sub_main_le {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2|
        ≤ C * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
          + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p) := by
  obtain ⟨A, hA0, hA⟩ := LLsum_Qr P hM
  obtain ⟨B, hB0, hB⟩ := dF_bound P
  refine ⟨3 * B ^ 2 + 2 * A * B + 2 * A ^ 2, fun y hy n hn hny r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := one_le_log hy
  have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
  have hw : Real.log n / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (by linarith),
      (div_le_one (by linarith)).mpr (Real.log_le_log hn0 hny)⟩
  have ht₁ := ((hB r₁ r₂ r₃ h1 h2 h3).2 _ hw).1
  have ht₂ := ((hB r₂ r₁ r₃ h2 h1 h3).2 _ hw).1
  have hT₁ := hA y (by linarith) n hn1 hny r₁ h1
  have hT₂ := hA y (by linarith) n hn1 hny r₂ h2
  obtain ⟨hρ, hψ⟩ := psi_approx (by linarith : (2 : ℝ) ≤ y) hn hny h3
  have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hx1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hn0.le hy0.le) ((div_le_one hy0).mpr hny) (by norm_num)
  have hσ : 0 ≤ ∑ d ∈ n.divisors, (d : ℝ) := Finset.sum_nonneg fun d _ => Nat.cast_nonneg d
  have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hT₁' : |LLsum (Q P r₁) y n n 0
      + (n : ℝ) / φ n * differential P r₁ (Real.log n / Real.log y) / Real.log y|
      ≤ A * mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := hT₁
  have core := DG.term_core (ψ := psiG (fun d => (Real.log d / Real.log y) ^ r₃) n)
    (w := (Real.log n / Real.log y) ^ r₃) (T₁ := LLsum (Q P r₁) y n n 0)
    (T₂ := LLsum (Q P r₂) y n n 0) hn0 hφ rfl (one_le_div_totient hn1)
    (one_le_mobiusF (by norm_num) n) hσ hly hA0 hB0 ht₁ ht₂ hx0 hx1 rfl hT₁ hT₂ hSp hρ hψ
  have etw : tw n / n = (∑ d ∈ n.divisors, (d : ℝ)) / n * ((n : ℝ) / φ n) ^ 2
      * mobiusF (1 / 32) n ^ 2 / n := by
    unfold tw
    rw [DG.sum_divisors_inv hn1]
  rw [etw]
  exact core

theorem Smono_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |monomial P θ T r₁ r₂ r₃
          - 1 / Real.log (ymol θ T) * ∫ u in (0 : ℝ)..1, differential P r₁ u * differential P r₂ u * u ^ r₃|
        ≤ C / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, hC⟩ := term_sub_main_le P hM
  obtain ⟨C₁, hC₁⟩ := sum_tw_rpow_le
  obtain ⟨C₂, hC₂⟩ := sum_tw_le
  obtain ⟨C₃, hC₃⟩ := sum_tw_additive_le
  obtain ⟨C₄, hC₄⟩ := main_sum P
  refine ⟨|C| * (|C₁| + 2 * |C₂| + 2 * |C₃|) + |C₄|, max 3 ((3 : ℝ) ^ (1 / θ)),
    fun T hT r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := by linarith
  have hy3 : 3 ≤ ymol θ T := by
    unfold ymol
    calc (3 : ℝ) = ((3 : ℝ) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
      _ ≤ T ^ θ := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hT) hθ.le
  rw [Smono_eq P hθ hT1]
  unfold Krange
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ymol θ T := ⟨_, rfl⟩
  rw [← hy] at hy3 ⊢
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := one_le_log hy3
  have hly0 : 0 < Real.log y := by linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ u in (0 : ℝ)..1, differential P r₁ u * differential P r₂ u * u ^ r₃ := ⟨_, rfl⟩
  rw [← hI]
  have hmain := hC₄ y hy2 r₁ r₂ r₃ h1 h2 h3
  rw [← hI] at hmain

  have hS₁ := hC₁ y hy2
  have hS₂ := hC₂ y hy2
  have hS₃ := hC₃ y hy2
  obtain ⟨S₁, hS₁d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * tw n / n * ∑ p ∈ n.primeFactors, Real.log p / p := ⟨_, rfl⟩
  rw [← hS₁d] at hS₁
  rw [← hS₂d] at hS₂
  rw [← hS₃d] at hS₃
  obtain ⟨Sm, hSmd⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n
      * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
        * (Real.log n / Real.log y) ^ r₃) := ⟨_, rfl⟩
  rw [← hSmd] at hmain

  have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      |(μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)|
        ≤ |C| * ((μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
          + (μ n : ℝ) ^ 2 * tw n / n / Real.log y ^ 3
          + (μ n : ℝ) ^ 2 * tw n / n * (∑ p ∈ n.primeFactors, Real.log p / p)
            / Real.log y ^ 3) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp (Finset.mem_Icc.mp hn).2
    by_cases hsq : Squarefree n
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul]
      refine (hC y hy3 n hsq hny r₁ r₂ r₃ h1 h2 h3).trans ?_
      have htw0 : 0 ≤ tw n / n := div_nonneg (DG.tw_nonneg n) hn0.le
      have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) :=
        Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
      have hE : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
          + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p := by positivity
      calc C * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
            + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p)
          ≤ |C| * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
            + 1 / Real.log y ^ 3
            + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) htw0) hE
        _ = _ := by ring
    · rw [TA.moebius_sq_of_not_squarefree hsq]
      simp
  have hsum : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)|
      ≤ |C| * (S₁ / Real.log y ^ 2 + S₂ / Real.log y ^ 3 + S₃ / Real.log y ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_div, ← hS₁d, ← hS₂d, ← hS₃d]

  have hdecomp : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
          * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)
        + Sm / Real.log y ^ 2 := by
    rw [hSmd, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hdecomp]

  have hl2 : 0 < Real.log y ^ 2 := by positivity
  have hl3 : 0 < Real.log y ^ 3 := by positivity
  have hb₁ : S₁ / Real.log y ^ 2 ≤ |C₁| / Real.log y ^ 2 :=
    div_le_div_of_nonneg_right (hS₁.trans (le_abs_self _)) hl2.le
  have h1ly : (1 + Real.log y) / Real.log y ^ 3 ≤ 2 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hl3 hl2]
    nlinarith [mul_pos hl2 hly0, mul_nonneg hl2.le (by linarith : (0 : ℝ) ≤ Real.log y - 1)]
  have hb₂ : S₂ / Real.log y ^ 3 ≤ 2 * |C₂| / Real.log y ^ 2 := by
    calc S₂ / Real.log y ^ 3 ≤ |C₂| * (1 + Real.log y) / Real.log y ^ 3 :=
          div_le_div_of_nonneg_right (hS₂.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
      _ = |C₂| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
      _ ≤ |C₂| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
      _ = 2 * |C₂| / Real.log y ^ 2 := by ring
  have hb₃ : S₃ / Real.log y ^ 3 ≤ 2 * |C₃| / Real.log y ^ 2 := by
    calc S₃ / Real.log y ^ 3 ≤ |C₃| * (1 + Real.log y) / Real.log y ^ 3 :=
          div_le_div_of_nonneg_right (hS₃.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
      _ = |C₃| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
      _ ≤ |C₃| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
      _ = 2 * |C₃| / Real.log y ^ 2 := by ring
  have hbm : |Sm / Real.log y ^ 2 - 1 / Real.log y * I| ≤ |C₄| / Real.log y ^ 2 := by
    have e : Sm / Real.log y ^ 2 - 1 / Real.log y * I = (Sm - Real.log y * I) / Real.log y ^ 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hl2]
    exact div_le_div_of_nonneg_right (hmain.trans (le_abs_self _)) hl2.le
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2) := ⟨_, rfl⟩
  rw [← hD] at hsum ⊢
  have hfin : |C| * (S₁ / Real.log y ^ 2 + S₂ / Real.log y ^ 3 + S₃ / Real.log y ^ 3)
      ≤ |C| * ((|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e : (|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2
        = |C₁| / Real.log y ^ 2 + 2 * |C₂| / Real.log y ^ 2 + 2 * |C₃| / Real.log y ^ 2 := by
      ring
    linarith
  have e1 : D + Sm / Real.log y ^ 2 - 1 / Real.log y * I
      = D + (Sm / Real.log y ^ 2 - 1 / Real.log y * I) := by ring
  have e2 : (|C| * (|C₁| + 2 * |C₂| + 2 * |C₃|) + |C₄|) / Real.log y ^ 2
      = |C| * ((|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2) + |C₄| / Real.log y ^ 2 := by
    ring
  rw [e1, e2]
  exact (abs_add_le _ _).trans (add_le_add (hsum.trans hfin) hbm)

end BHB.M2.GeneralDiagonal
end
end Src_GeneralDiagonal

section Src_ReflectedTaperDiagonal

noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.M2.Reflected78
open BHB.MT

def taper : GeneralDiagonal.Taper := ⟨LowBand.taper78,by unfold LowBand.taper78; fun_prop,by norm_num [LowBand.taper78]⟩
abbrev bcoef := LowBand.bcoefP LowBand.taper78
abbrev Smono := GeneralDiagonal.monomial taper
abbrev dF := GeneralDiagonal.differential taper
def dP (x : ℝ) := 1.78-1.56*x

theorem diff (x : ℝ) : deriv taper.val x=dP x := by
  have h := ((hasDerivAt_id' x).const_mul (1.78:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (0.78:ℝ))
  exact h.deriv.trans (by simp only [dP,Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring)

def Dsum (θ T : ℝ) (i j : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Real.log (qOf k₁ k₂) ^ i * Real.log (aOf k₁ k₂) ^ j

def kap (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then 3007 / 2500
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then -1 / 2
  else if i = 1 ∧ j = 1 then 36271 / 75000
  else 0

theorem Dsum_eq_Smono {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (i j : ℕ) :
    Dsum θ T i j = Real.log (ymol θ T) ^ (i + j)
      * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁)) := by
  have hly : Real.log (ymol θ T) ≠ 0 := (DL.ly_pos hθ hT).ne'
  have hL : Dsum θ T i j = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        Real.log (ymol θ T) ^ (i + j)
          * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
              * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁
              * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
              * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ (i - r₂ + (j - r₁)))) := by
    unfold Dsum
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    obtain ⟨eq, ea⟩ := log_qOf (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₂).1
    rw [eq, ea]
    exact DL.expand _ _ _ _ _ hly i j
  have hR : Real.log (ymol θ T) ^ (i + j)
      * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
      = ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          Real.log (ymol θ T) ^ (i + j)
            * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
              * (bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
                * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁
                * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
                * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ (i - r₂ + (j - r₁)))) := by
    unfold Smono GeneralDiagonal.monomial
    simp only [Finset.mul_sum,taper,bcoef]
  rw [hL, hR]
  exact DL.sum_comm4 _ _ _ _ _

theorem sum_choose_dF (j : ℕ) (hj : j ≤ 3) (u : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-u) ^ (j - r) * dF r u
      = if j = 0 then -dP (1 - u) else if j = 1 then LowBand.taper78 (1 - u) else 0 := by
  interval_cases j
  · simp [dF,GeneralDiagonal.differential,diff]
  · simp [Finset.sum_range_succ, dF, GeneralDiagonal.differential, diff]
    dsimp only [taper]
    ring
  · simp [Finset.sum_range_succ, dF, GeneralDiagonal.differential, diff, Nat.choose]
    dsimp only [taper]
    ring
  · simp [Finset.sum_range_succ, dF, GeneralDiagonal.differential, diff, Nat.choose]
    dsimp only [taper]
    ring

theorem integral_dP_sq : (∫ u in (0:ℝ)..1, (-dP (1-u))*(-dP (1-u))) = 3007/2500 := by
  have he (u : ℝ) : (-dP (1-u))*(-dP (1-u))=(121/2500) + (429/625)*u + (1521/625)*u^2 + (0)*u^3 + (0)*u^4 := by dsimp only [dP,LowBand.taper78]; ring
  simp only [he]
  rw [BHB.M2.DL.integral_poly4]; norm_num

theorem integral_dP_P : (∫ u in (0:ℝ)..1, (-dP (1-u))*(LowBand.taper78 (1-u))) = -1/2 := by
  have he (u : ℝ) : (-dP (1-u))*(LowBand.taper78 (1-u))=(-11/50) + (-3779/2500)*u + (1287/2500)*u^2 + (1521/1250)*u^3 + (0)*u^4 := by dsimp only [dP,LowBand.taper78]; ring
  simp only [he]
  rw [BHB.M2.DL.integral_poly4]; norm_num

theorem integral_P_sq : (∫ u in (0:ℝ)..1, (LowBand.taper78 (1-u))*(LowBand.taper78 (1-u))) = 36271/75000 := by
  have he (u : ℝ) : (LowBand.taper78 (1-u))*(LowBand.taper78 (1-u))=(1) + (-11/25)*u + (-3779/2500)*u^2 + (429/1250)*u^3 + (1521/2500)*u^4 := by dsimp only [dP,LowBand.taper78]; ring
  simp only [he]
  rw [BHB.M2.DL.integral_poly4]; norm_num

theorem sum_integral_eq (i j : ℕ) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = ∫ u in (0 : ℝ)..1,
          (∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) * (-u) ^ (i - r₂) * dF r₂ u)
            * ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) * (-u) ^ (j - r₁) * dF r₁ u := by
  have hc : ∀ r : ℕ, Continuous (dF r) := fun r => (GeneralDiagonal.c1_differential taper r).continuous
  simp only [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [neg_pow u, pow_add]
      ring
    · intro r₁ _
      exact Continuous.intervalIntegrable (by have := hc r₁; have := hc r₂; fun_prop) _ _
  · intro r₂ _
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_finsetSum _ fun r₁ _ => ?_
    have := hc r₁
    have := hc r₂
    fun_prop

theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [sum_integral_eq]
  simp only [sum_choose_dF i hi, sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap, ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap, ↓reduceIte]; first
        | exact integral_dP_sq
        | exact integral_dP_P
        | exact integral_P_sq
        | (simp only [mul_comm (LowBand.taper78 _)]; exact integral_dP_P))

theorem Dsum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T)|
        ≤ C * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := GeneralDiagonal.Smono_asymp taper hM hθ
  refine ⟨8 * C, max T₀ 2, fun T hT i j hij => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hly : 0 < Real.log (ymol θ T) := DL.ly_pos hθ hT1
  have hCly : 0 ≤ C / Real.log (ymol θ T) ^ 2 :=
    (abs_nonneg _).trans (h T hT0 0 0 0 (by norm_num) (by norm_num) (by norm_num))
  rw [Dsum_eq_Smono hθ hT1, ← sum_integral_dF i j hij]
  have hS := h T hT0
  generalize Real.log (ymol θ T) = ly at hly hCly hS ⊢
  have e : ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
      - (∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))) * ly ^ (i + j) / ly
      = ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))) := by
    have e1 : ∀ c S I : ℝ, c * (S - 1 / ly * I) = c * S - c * I / ly := by
      intro c S I
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg hly.le _)]
  have hsum : |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁)))|
      ≤ ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
    have h₂ : r₂ ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
    have h₁ : r₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, Nat.abs_cast,
      Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (hS r₁ r₂ (i - r₂ + (j - r₁)) (by omega) (by omega) (by omega)) (by positivity)
  have hcount : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2) ≤ 8 * (C / ly ^ 2) := by
    have e2 : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2)
        = (2 : ℝ) ^ (i + j) * (C / ly ^ 2) := by
      have s1 : ∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) = 2 ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      have s2 : ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [s1, s2, pow_add]
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hCly
    calc (2 : ℝ) ^ (i + j) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hij
      _ = 8 := by norm_num
  calc ly ^ (i + j) * |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁)))|
      ≤ ly ^ (i + j) * (8 * (C / ly ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcount) (pow_nonneg hly.le _)
    _ = 8 * C * ly ^ (i + j) / ly ^ 2 := by ring

def BrSum (θ T l : ℝ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Br l (Real.log (qOf k₁ k₂)) (Real.log (aOf k₁ k₂))

theorem BrSum_eq (θ T l : ℝ) :
    BrSum θ T l
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2 := by
  unfold BrSum Dsum
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Br_expand]
  ring

theorem kap_00 : kap 0 0 = 3007 / 2500 := by simp [kap]

theorem kap_10 : kap 1 0 = -1 / 2 := by simp [kap]

theorem kap_01 : kap 0 1 = -1 / 2 := by simp [kap]

theorem kap_11 : kap 1 1 = 36271 / 75000 := by simp [kap]

theorem kap_30 : kap 3 0 = 0 := by simp [kap]

theorem kap_03 : kap 0 3 = 0 := by simp [kap]

theorem kap_21 : kap 2 1 = 0 := by simp [kap]

theorem kap_12 : kap 1 2 = 0 := by simp [kap]

theorem BrSum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T)) + l ^ 2 / 2
          + l * Real.log (ymol θ T) * (36271 / 75000))|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * (3007 / 2500)
      + (|stj 0| + |-(2 * stj 1)|) * 1
      + |2 * stj 0 * (36271 / 75000)| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [BrSum_eq]
  generalize Real.log (ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * ly ^ (i + j) / ly| ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
    intro i j hij
    refine (hD i j hij).trans ?_
    have h1 : 0 ≤ ly ^ (i + j) / ly ^ 2 := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) h1
  have d00 := hCabs 0 0 (by norm_num)
  have d10 := hCabs 1 0 (by norm_num)
  have d01 := hCabs 0 1 (by norm_num)
  have d11 := hCabs 1 1 (by norm_num)
  have d30 := hCabs 3 0 (by norm_num)
  have d03 := hCabs 0 3 (by norm_num)
  have d21 := hCabs 2 1 (by norm_num)
  have d12 := hCabs 1 2 (by norm_num)
  rw [kap_00] at d00
  rw [kap_10] at d10
  rw [kap_01] at d01
  rw [kap_11] at d11
  rw [kap_30] at d30
  rw [kap_03] at d03
  rw [kap_21] at d21
  rw [kap_12] at d12
  have hC0 : 0 ≤ |C| := abs_nonneg C

  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * (36271 / 75000)| ≤ |2 * stj 0 * (36271 / 75000)| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |3007 / 2500 * ly ^ 1 / ly ^ 2| ≤ 3007 / 2500 * ly ^ 1 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e2 : |1 * ly ^ 2 / ly ^ 2| ≤ 1 * ly ^ 2 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))

  have b1 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r2 e1
  have b10 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r1 e2
  have b11 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2
        - (l ^ 3 * (3007 / 2500) / (3 * ly) + l ^ 2 / 2 + l * ly * (36271 / 75000))
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - 3007 / 2500 * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -1 / 2 * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -1 / 2 * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - 36271 / 75000 * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (3007 / 2500 * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (1 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * (36271 / 75000) * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring

end BHB.M2.Reflected78
end
end Src_ReflectedTaperDiagonal

section Src_Taper78Continuous

noncomputable section
set_option Elab.async false

def Taper78.BHB.cM (θ : ℝ) : ℝ := 1/2+36271*θ/75000+3007/(7500*θ)

#retaper
  BHB.M2.BrSum
  BHB.M2.M2pred
  BHB.M2.M2tr0
  BHB.M2.LD.H0_mul_BrSum
  BHB.M2.LD.integrable_term
  BHB.M2.M2pred_eq_integral
  BHB.M2.integrable_H0_BrSum
  BHB.M2.M2inf_sub_MM0_le
  BHB.M2.M2tr0_eq
  BHB.M2.M2tr0_integrand_eq
  BHB.M2.M2tr_eq
  BHB.M2.M2tr_sub_M2tr0_le
  BHB.M2.integrable_M2tr0
  BHB.M2.normSq_Ztr_le
  BHB.M2.M2inf_sub_M2pred_le
  BHB.M2.M2pred_eq_pairSum
  BHB.M2.norm_pairSum_le
  BHB.M2.pairSum
  BHB.M2.pairSum_sub

open MeasureTheory
open scoped BigOperators Real
namespace BHB.M2
open BHB.MT

theorem _root_.Taper78.BHB.M2.integral_main_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))
          - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  refine ⟨|C| * (3007 / (7500 * θ) + 1 / 2 + 36271 * θ / 75000), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  have i3 := (integrable_H0_log w hT0 3).const_mul ((3007 / 2500) / (3 * (θ * Real.log T)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * Real.log T * (36271 / 75000))
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (36271 / 75000)))
      = (3007 / 2500) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (36271 / 75000) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1) := by
    have s2 : (∫ t : ℝ, (3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
        = (∫ t : ℝ, (3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3))
          + ∫ t : ℝ, 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2) := integral_add i3 i2
    have s1 : (∫ t : ℝ, ((3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * Real.log T * (36271 / 75000) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1))
        = (∫ t : ℝ, (3007 / 2500) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + ∫ t : ℝ, θ * Real.log T * (36271 / 75000) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_add (i3.add i2) i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← s2, ← s1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (36271 / 75000))
      = (3007 / 2500) / (3 * (θ * Real.log T)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (36271 / 75000) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
    ring
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : Real.log T ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : (3007 / 2500) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (36271 / 75000) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = (3007 / 2500) / (3 * (θ * Real.log T))
          * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))
        + 1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))
        + θ * Real.log T * (36271 / 75000) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)) := by
    unfold Taper78.BHB.cM
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ (3007 / 2500) / (3 * (θ * Real.log T)) := by positivity
  have c1 : 0 ≤ θ * Real.log T * (36271 / 75000) := by positivity
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have b3 : |(3007 / 2500) / (3 * (θ * Real.log T))
        * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))|
      ≤ |C| * (3007 / (7500 * θ)) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc (3007 / 2500) / (3 * (θ * Real.log T))
          * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1)|
        ≤ (3007 / 2500) / (3 * (θ * Real.log T)) * (C * T * Real.log T ^ 3) :=
          mul_le_mul_of_nonneg_left m3 c3
      _ = C * (3007 / (7500 * θ) * (T * Real.log T ^ 2)) := by
          field_simp
          ring
      _ ≤ |C| * (3007 / (7500 * θ) * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (3007 / (7500 * θ)) * (T * Real.log T ^ 2) := by ring
  have b2 : |1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
          - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))|
      ≤ |C| * (1 / 2) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1)|
        ≤ 1 / 2 * (C * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left m2 (by norm_num)
      _ = C * (1 / 2 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (1 / 2 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (1 / 2) * (T * Real.log T ^ 2) := by ring
  have b1 : |θ * Real.log T * (36271 / 75000) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
          - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1))|
      ≤ |C| * (36271 * θ / 75000) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * Real.log T * (36271 / 75000) * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)|
        ≤ θ * Real.log T * (36271 / 75000) * (C * T * Real.log T ^ 1) :=
          mul_le_mul_of_nonneg_left m1 c1
      _ = C * (36271 * θ / 75000 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (36271 * θ / 75000 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (36271 * θ / 75000) * (T * Real.log T ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (3007 / (7500 * θ)) * (T * Real.log T ^ 2) + |C| * (1 / 2) * (T * Real.log T ^ 2)
          + |C| * (36271 * θ / 75000) * (T * Real.log T ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (3007 / (7500 * θ) + 1 / 2 + 36271 * θ / 75000) * T * Real.log T ^ 2 := by ring

theorem _root_.Taper78.BHB.M2.M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |Taper78.BHB.M2.M2pred w θ T - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BHB.M2.Reflected78.BrSum_asymp hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := Taper78.BHB.M2.integral_main_le w hθ hθ1
  obtain ⟨C₃, T₃, h₃⟩ := integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  have hly0 : 0 ≤ Real.log (ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := Taper78.BHB.M2.integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul ((3007 / 2500) / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * (36271 / 75000))
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [Taper78.BHB.M2.M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π))))
        - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))
          - Taper78.BHB.cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000))|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * Taper78.BHB.M2.BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (3007 / 2500) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (36271 / 75000)))|
        ≤ ∫ t : ℝ, |C₁| * (|H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2) := integral_const_mul _ _
      _ ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have d2 : |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) := by
    have : C₃ * T * Real.log T ^ 2 ≤ |C₃| * (T * Real.log T ^ 2) := by
      calc C₃ * T * Real.log T ^ 2 = C₃ * (T * Real.log T ^ 2) := by ring
        _ ≤ |C₃| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
    calc |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * (|C₃| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| * |C₃| * (T * Real.log T ^ 2) := by ring
  have d3 : C₂ * T * Real.log T ^ 2 ≤ |C₂| * (T * Real.log T ^ 2) := by
    calc C₂ * T * Real.log T ^ 2 = C₂ * (T * Real.log T ^ 2) := by ring
      _ ≤ |C₂| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
  calc _ ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) + |C₂| * (T * Real.log T ^ 2) :=
        add_le_add (d1.trans d2) (a2.trans d3)
    _ = (|C₁| * |C₃| + |C₂|) * T * Real.log T ^ 2 := by ring

end BHB.M2

#retaper BHB.M2.M2inf_asymp_O BHB.M2inf_asymp
end
end Src_Taper78Continuous

section Src_Taper78PrimeTarget

noncomputable section
open Filter ShortProbe ShortProbe.RealResidual
namespace Taper78.BHB
def cP (θ : ℝ) := -(1/6-63*θ/100-3969*θ^2/10000+36271*θ/75000+3007/(10000*θ))
def c2 (θ : ℝ) := 1/3+63*θ/100+3969*θ^2/10000+3007/(30000*θ)
theorem cM_add_cP {θ : ℝ} (hθ : θ ≠ 0) : cM θ+cP θ=c2 θ := by
  unfold cM cP c2
  field_simp
  ring
end Taper78.BHB

namespace ReflectedMoments

end ReflectedMoments
end
end Src_Taper78PrimeTarget

section Src_Taper78Residue

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace Taper78.BHB.MTP
def Xi (ly : ℝ) (ε : ℂ) : ℂ :=
 (9021/2500:ℂ)/(ly*ε^5)+1/(2*ε^4)-(10979/75000:ℂ)*ly/ε^3-(3969/20000:ℂ)*ly^2/ε^2
def leadPoly (L ly : ℝ) : ℝ :=
 3007*L^4/(20000*ly)+L^3/12-10979*ly*L^2/150000-3969*ly^2*L/20000
def LR2.SPpoly (x : ℝ) : ℝ := (1.78^2/3)*x^3-(1.78*0.78/2)*x^4+(0.78^2/5)*x^5
end Taper78.BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.leadPoly_diag {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    Taper78.BHB.MTP.leadPoly L (θ * L) = -(Taper78.BHB.cP θ) / 2 * L ^ 3 := by
  unfold Taper78.BHB.MTP.leadPoly Taper78.BHB.cP
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.sqInt_exp_Xi {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * Taper78.BHB.MTP.Xi ly ε) = (Taper78.BHB.MTP.leadPoly L₀ ly : ℂ) := by
  have hc := fun n : ℕ => SQ.continuousOn_exp_div_pow_sqBdy hr (L₀ : ℂ) n
  have e : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * Taper78.BHB.MTP.Xi ly ε)
      = fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
        + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
        - (10979 / 75000 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))
        - (3969 / 20000 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)) := by
    funext ε
    unfold Taper78.BHB.MTP.Xi
    rw [mul_comm ε (L₀ : ℂ)]
    ring
  have h1 : ContinuousOn (fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (4 + 1))
  have h2 : ContinuousOn (fun ε : ℂ => (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (3 + 1))
  have h3 : ContinuousOn (fun ε : ℂ => (10979 / 75000 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (2 + 1))
  have h4 : ContinuousOn (fun ε : ℂ => (3969 / 20000 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (1 + 1))
  have h12 : ContinuousOn (fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))) (sqBdy r) := h1.add h2
  have h123 : ContinuousOn (fun ε : ℂ => (9021 / 2500 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
      - (10979 / 75000 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))) (sqBdy r) := h12.sub h3
  rw [e, sqInt_sub hr.le h123 h4, sqInt_sub hr.le h12 h3,
    sqInt_add hr.le h1 h2, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hly' : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  unfold Taper78.BHB.MTP.leadPoly
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring
end BHB.MTP
namespace BHB.MTP
open BHB.MT
theorem _root_.Taper78.BHB.MTP.leadPoly_approx {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    |Taper78.BHB.MTP.leadPoly (L - c) (θ * L) - -(Taper78.BHB.cP θ) / 2 * L ^ 3| ≤ K * L ^ 2 := by
  set a2 : ℝ := -(4 * c * 3007 / (20000 * θ)) - 3 * c / 12 + 21958 * θ * c / 150000 + 3969 * θ ^ 2 * c / 20000
    with ha2
  set a1 : ℝ := 6 * c ^ 2 * 3007 / (20000 * θ) + 3 * c ^ 2 / 12 - 10979 * θ * c ^ 2 / 150000 with ha1
  set a0 : ℝ := -(4 * c ^ 3 * 3007 / (20000 * θ)) - c ^ 3 / 12 with ha0
  set am : ℝ := c ^ 4 * 3007 / (20000 * θ) with ham
  refine ⟨|a2| + |a1| + |a0| + |am|, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have e : Taper78.BHB.MTP.leadPoly (L - c) (θ * L) - -(Taper78.BHB.cP θ) / 2 * L ^ 3 = a2 * L ^ 2 + a1 * L + a0 + am / L := by
    rw [← Taper78.BHB.MTP.leadPoly_diag hθ.ne' hL0.ne']
    unfold Taper78.BHB.MTP.leadPoly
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
end BHB.MTP
end
end Src_Taper78Residue

section Src_Taper78PrimeDefs

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.MainPsh (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((Taper78.BHB.bcoef θ T k₁ * Taper78.BHB.bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
    (((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
      ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.Pm (y : ℝ) (k : ℕ) : ℝ := Taper78.BHB.Ppoly (Real.log (y / k) / Real.log y)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.SS (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (((μ k₁ : ℝ) * Taper78.BHB.MTP.Pm y k₁ * ((μ k₂ : ℝ) * Taper78.BHB.MTP.Pm y k₂) : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.AAn (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * (a : ℂ) ^ (-1 - lam) * (Taper78.BHB.MTP.Pm y (n * a) : ℂ)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.QQn (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) * (Taper78.BHB.MTP.Pm y (n * q) : ℂ)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.AAm (ly : ℝ) (lam : ℂ) (V : ℝ) : ℂ := (Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) + lam * (Taper78.BHB.Ppoly (V / ly) : ℝ)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) : ℂ :=
  (1 / ly : ℝ) * ((Taper78.BHB.MT.dPpoly (V / ly) : ℝ)
    + ∫ v in (0 : ℝ)..V, (Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.SSlead (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, Taper78.BHB.MTP.AAm ly (ε + w) V * Taper78.BHB.MTP.QQm ly ε α ν β w V
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.JJ (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * Taper78.BHB.MTP.SS (ymol θ T) ε α ν β w)
end BHB.MTP
namespace BHB.MTP
open BHB.MT
def _root_.Taper78.BHB.MTP.JJlead (κ θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (κ : ℂ) * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * Taper78.BHB.MTP.SSlead (Real.log (ymol θ T)) ε α ν β w)))
end BHB.MTP
end
end Src_Taper78PrimeDefs

section Src_Taper78PrimeMobius

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
set_option Elab.async false

namespace BHB.MTP
open AQ
open BHB.MT
def _root_.Taper78.BHB.MTP.GA (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ := exp (-lam * v) * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
end BHB.MTP
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_PolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ))
      ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (Taper78.BHB.MT.hasDerivAt_Ppoly ((V - v) / ly)).comp v h1
  have h3 := h2.ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_dPolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ))
      ((-(1.56 / ly ^ 2) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (Taper78.BHB.MT.hasDerivAt_dPpoly ((V - v) / ly)).comp v h1
  have h3 := ((h2.div_const ly).neg).ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
def _root_.Taper78.BHB.MTP.AQ.GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  -lam * exp (-lam * (v : ℂ)) * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
def _root_.Taper78.BHB.MTP.AQ.GA2 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1.56 / ly ^ 2 : ℝ) : ℂ))
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_GA (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.GA ly lam V) (Taper78.BHB.MTP.AQ.GA1 ly lam V v) v := by
  have h := (hasDerivAt_expNeg lam v).mul (Taper78.BHB.MTP.AQ.hasDerivAt_PolyC ly V v)
  exact h
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (Taper78.BHB.MTP.AQ.GA1 ly lam V) (Taper78.BHB.MTP.AQ.GA2 ly lam V v) v := by
  have h1 := ((hasDerivAt_expNeg lam v).const_mul (-lam)).mul (Taper78.BHB.MTP.AQ.hasDerivAt_PolyC ly V v)
  have h2 := (hasDerivAt_expNeg lam v).mul (Taper78.BHB.MTP.AQ.hasDerivAt_dPolyC ly V v)
  have h := h1.add h2
  have e : Taper78.BHB.MTP.AQ.GA1 ly lam V = (fun v : ℝ => -lam * exp (-lam * (v : ℂ)) * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MTP.AQ.GA2
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.deriv_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (Taper78.BHB.MTP.GA ly lam V) = Taper78.BHB.MTP.AQ.GA1 ly lam V :=
  funext fun v => (Taper78.BHB.MTP.AQ.hasDerivAt_GA ly lam V v).deriv
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.deriv_GA1 (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (Taper78.BHB.MTP.AQ.GA1 ly lam V) = Taper78.BHB.MTP.AQ.GA2 ly lam V :=
  funext fun v => (Taper78.BHB.MTP.AQ.hasDerivAt_GA1 ly lam V v).deriv
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.contDiff_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : ContDiff ℝ 2 (Taper78.BHB.MTP.GA ly lam V) := by
  have h1 : ContDiff ℝ 2 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 2 (fun v : ℝ => exp (-lam * (v : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul h1)
  have h3 : ContDiff ℝ 2 (fun v : ℝ => ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)) :=
    h1.comp (Taper78.BHB.MT.contDiff_Ppoly.comp ((contDiff_const.sub contDiff_id).div_const ly))
  exact h2.mul h3
end BHB.MTP.AQ
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AAn_eq {y : ℝ} (hy : 1 < y) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    Taper78.BHB.MTP.AAn y lam n
      = ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
          (((μ a : ℝ) / a : ℝ) : ℂ) * Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n)) (Real.log a) := by
  have _ := hny
  unfold Taper78.BHB.MTP.AAn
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
  have e2 : Taper78.BHB.MTP.Pm y (n * a) = Taper78.BHB.Ppoly ((Real.log (y / n) - Real.log a) / Real.log y) := by
    unfold Taper78.BHB.MTP.Pm
    congr 2
    rw [Nat.cast_mul, ← div_div, Real.log_div (div_pos hy0 hn0).ne' ha0.ne']
  unfold Taper78.BHB.MTP.GA
  rw [e1, e2]
  push_cast
  ring
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.GA_facts {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) :
    ContDiff ℝ 2 (Taper78.BHB.MTP.GA ly lam V) ∧ Taper78.BHB.MTP.GA ly lam V V = 0 ∧ -(deriv (Taper78.BHB.MTP.GA ly lam V) 0) = Taper78.BHB.MTP.AAm ly lam V ∧
    ‖deriv (Taper78.BHB.MTP.GA ly lam V) 0‖ ≤ 3 / ly ∧
    ∀ v ∈ Set.Icc 0 V, ‖deriv (deriv (Taper78.BHB.MTP.GA ly lam V)) v‖ ≤ 3 / ly ^ 2 := by
  have hlamn : ‖lam‖ ≤ (1 / 10) / ly := by
    rw [le_div_iff₀ hly]
    exact hlam
  have hx : ∀ v ∈ Set.Icc 0 V, 0 ≤ (V - v) / ly ∧ (V - v) / ly ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (by linarith [hv.2]) hly.le, ?_⟩
    rw [div_le_one hly]
    linarith [hv.1, hV.2]
  have e0 : Taper78.BHB.MTP.AQ.GA1 ly lam V 0 = -(Taper78.BHB.MTP.AAm ly lam V) := by
    unfold Taper78.BHB.MTP.AQ.GA1 Taper78.BHB.MTP.AAm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast
    ring
  refine ⟨Taper78.BHB.MTP.AQ.contDiff_GA ly lam V, ?_, ?_, ?_, ?_⟩
  · unfold Taper78.BHB.MTP.GA
    rw [sub_self, zero_div, Taper78.BHB.MT.Ppoly_zero]
    simp
  · rw [Taper78.BHB.MTP.AQ.deriv_GA, e0, neg_neg]
  · rw [Taper78.BHB.MTP.AQ.deriv_GA, e0, norm_neg]
    obtain ⟨hx0, hx1⟩ := hx 0 ⟨le_rfl, hV.1⟩
    rw [sub_zero] at hx0 hx1
    obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
    unfold Taper78.BHB.MTP.AAm
    have h1 : ‖((Taper78.BHB.MT.dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ (2) / ly := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 hly.le)]
      exact div_le_div_of_nonneg_right hd1 hly.le
    have h2 : ‖lam * ((Taper78.BHB.Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ (1 / 10) / ly := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      calc ‖lam‖ * Taper78.BHB.Ppoly (V / ly) ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
        _ ≤ (1 / 10) / ly := by rw [mul_one]; exact hlamn
    refine (norm_add_le _ _).trans ?_
    have : (2) / ly + (1 / 10) / ly ≤ 3 / ly := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hly.le
    linarith
  · intro v hv
    rw [Taper78.BHB.MTP.AQ.deriv_GA, Taper78.BHB.MTP.AQ.deriv_GA1]
    obtain ⟨hx0, hx1⟩ := hx v hv
    obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
    unfold Taper78.BHB.MTP.AQ.GA2
    have hE := norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have hly2 : 0 < ly ^ 2 := by positivity
    have h1 : ‖lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)‖ ≤ (1 / 100) / ly ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      have : ‖lam‖ ^ 2 ≤ ((1 / 10) / ly) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * Taper78.BHB.Ppoly ((V - v) / ly) ≤ ((1 / 10) / ly) ^ 2 * 1 :=
            mul_le_mul this hP1 hP0 (by positivity)
        _ = (1 / 100) / ly ^ 2 := by rw [mul_one, div_pow]; norm_num
    have h2 : ‖2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)‖ ≤ (4 / 10) / ly ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd0 hly.le)]
      have h3 : Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly ≤ (2) / ly :=
        div_le_div_of_nonneg_right hd1 hly.le
      have h4 : ‖(2 : ℂ)‖ * ‖lam‖ ≤ 2 * ((1 / 10) / ly) := by
        rw [Complex.norm_ofNat]
        linarith
      calc ‖(2 : ℂ)‖ * ‖lam‖ * (Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly)
          ≤ 2 * ((1 / 10) / ly) * ((2) / ly) :=
            mul_le_mul h4 h3 (div_nonneg hd0 hly.le) (by positivity)
        _ = (4 / 10) / ly ^ 2 := by ring
    have h3 : ‖((1.56 / ly ^ 2 : ℝ) : ℂ)‖ = 1.56 / ly ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : ‖lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1.56 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (197 / 100) / ly ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [h3]
      have : (1 / 100) / ly ^ 2 + (4 / 10) / ly ^ 2 + 1.56 / ly ^ 2 = (197 / 100) / ly ^ 2 := by
        ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖lam ^ 2 * ((Taper78.BHB.Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((Taper78.BHB.MT.dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1.56 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (10 / 9) * ((197 / 100) / ly ^ 2) :=
          mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ 3 / ly ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hly2.le
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AAn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖Taper78.BHB.MTP.AAn y lam n - (((n : ℝ) / φ n : ℝ) : ℂ) * Taper78.BHB.MTP.AAm (Real.log y) lam (Real.log (y / n))‖
      ≤ C * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := mobius_moment_cplx hM
  refine ⟨3 * A, by positivity, ?_⟩
  intro y hy lam hlam n hn hny
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log (by positivity)
      (div_le_self hy0.le (by exact_mod_cast hn))⟩
  obtain ⟨hG, hGV, hG0, hG0n, hG2⟩ := Taper78.BHB.MTP.GA_facts hly hlam hV
  have key := hA n hn (y / n) hz (Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n))) hG
    (3 / Real.log y ^ 2) hG2
  rw [← Taper78.BHB.MTP.AAn_eq (by linarith) lam hn hny, hGV, zero_mul, add_zero, hG0] at key
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hzr : (y / n) ^ (-(1 / 32) : ℝ) = ((n : ℝ) / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [hzr, mul_comm (Taper78.BHB.MTP.AAm _ _ _)] at key
  refine key.trans ?_
  have hr : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h1 : ‖deriv (Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
      ≤ 3 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := mul_le_mul_of_nonneg_right hG0n hr
  calc A * mobiusF (1 / 32) n
        * (‖deriv (Taper78.BHB.MTP.GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
          + 3 / Real.log y ^ 2)
      ≤ A * mobiusF (1 / 32) n
        * (3 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) + 3 / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hF.le)
    _ = 3 * A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by ring
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.QQn_eq_sum_LL {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Taper78.BHB.MTP.QQn y ε α ν β w n
      = ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Taper78.BHB.Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ) := by
  classical
  have _ := hy
  have _ := hn
  set N := ⌊y / n⌋₊ with hN
  obtain ⟨Fq, hFq⟩ : ∃ Fq : ℕ → ℕ → ℂ, ∀ q₁ l, Fq q₁ l =
      if Squarefree q₁ ∧ Nat.Coprime q₁ n ∧ Nat.Coprime l (n * q₁) then
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((μ l : ℂ) / (l : ℂ) * (Taper78.BHB.MTP.Pm y (n * q₁ * l) : ℂ)) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hR : ∑ q₁ ∈ (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Taper78.BHB.Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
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
        unfold Taper78.BHB.MTP.Pm
        simp only [pow_zero, mul_one]
        push_cast
        ring
      · rw [if_neg hcl, if_neg (fun h => hcl h.2.2)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [hFq, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
  have hL : Taper78.BHB.MTP.QQn y ε α ν β w n = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Fq d (k / d) := by
    unfold Taper78.BHB.MTP.QQn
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
end BHB.MTP
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.QQn_main_eq {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * Taper78.BHB.MT.dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)
      = (((n : ℝ) / φ n : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ)
          * ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
              (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
                * ((Taper78.BHB.MT.dPpoly ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ) := by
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
end BHB.MTP
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.Ppoly_C2_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Taper78.BHB.Ppoly x| + |deriv Taper78.BHB.Ppoly x| + |deriv (deriv Taper78.BHB.Ppoly) x| ≤ 4 := by
  intro x hx
  obtain ⟨hP,_⟩ := Taper78.BHB.MT.Ppoly_mem hx.1 hx.2
  obtain ⟨hd,_⟩ := Taper78.BHB.MT.dPpoly_mem hx.1 hx.2
  rw [Taper78.BHB.MT.deriv_Ppoly,Taper78.BHB.MT.deriv_dPpoly,abs_of_nonneg hP,abs_of_nonneg hd]
  norm_num [Taper78.BHB.Ppoly,LowBand.taper78,Taper78.BHB.MT.dPpoly]
  nlinarith [hx.2, sq_nonneg x]
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.hasDerivAt_dPolyF (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ)) ((1.56 / ly : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := ((Taper78.BHB.MT.hasDerivAt_dPpoly ((V - v) / ly)).comp v h1).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast
  ring
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.contDiff_dPolyF (ly V : ℝ) :
    ContDiff ℝ 1 (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((V - v) / ly) : ℝ) : ℂ)) := by
  have h : ContDiff ℝ 1 (fun v : ℝ => (1.78:ℝ)-1.56*((V-v)/ly)) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp h
end BHB.MTP.AQ
namespace BHB.MTP.AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.AQ.err2_le {c l B V : ℝ} {X : ℂ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hB : 0 ≤ B)
    (hVl : V * l ≤ 1) (hX : ‖X‖ ≤ B * (2 + V * (1.56*l))) :
    ‖(c : ℂ) * (l : ℂ) * X‖ ≤ 4 * B * (c * l) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hl]
  have hcl : 0 ≤ c * l := mul_nonneg hc hl
  calc c * l * ‖X‖ ≤ c * l * (B * (2 + V * (1.56*l))) := mul_le_mul_of_nonneg_left hX hcl
    _ ≤ c * l * (B * (4)) := by
        apply mul_le_mul_of_nonneg_left _ hcl
        apply mul_le_mul_of_nonneg_left _ hB
        nlinarith
    _ = 4 * B * (c * l) := by ring
end BHB.MTP.AQ
namespace BHB.MTP
open AQ
open BHB.MT
theorem _root_.Taper78.BHB.MTP.QQn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖Taper78.BHB.MTP.QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * Taper78.BHB.MTP.QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ C * (mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
          + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨4 * |A| * (1 + 2 * Cd) + 4 * Cp, 3, by positivity, ?_⟩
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
            * ((LLsum Taper78.BHB.Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * Taper78.BHB.MT.dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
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
    have hLL := (hA Taper78.BHB.Ppoly 4 Taper78.BHB.MT.contDiff_Ppoly Taper78.BHB.MT.Ppoly_zero Taper78.BHB.MTP.AQ.Ppoly_C2_bound y hy2 ((n : ℝ) * q₁)
      hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    rw [Taper78.BHB.MT.deriv_Ppoly] at hLL
    exact AQ.term_le _ _ (norm_prod _ _) hy0 hly hn hq1 hcop hLL
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl (mul_nonneg (by positivity) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1

  have hP := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn (Real.log (y / n))
    ⟨hV0, hVly⟩ (fun v : ℝ => ((Taper78.BHB.MT.dPpoly ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    (Taper78.BHB.MTP.AQ.contDiff_dPolyF _ _) (2) (1.56 / Real.log y)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      obtain ⟨h0, h1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
    (by
      intro v _
      rw [(Taper78.BHB.MTP.AQ.hasDerivAt_dPolyF _ _ v).deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)])
  rw [Real.exp_log hz0] at hP
  simp only [sub_zero] at hP
  have hVl : Real.log (y / n) * (1 / Real.log y) ≤ 1 := by
    rw [mul_one_div, div_le_one hly]
    exact hVly
  rw [show (1.56:ℝ)/Real.log y = 1.56*(1/Real.log y) by ring] at hP
  have hE2 := Taper78.BHB.MTP.AQ.err2_le hc0 hl0 (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)) hVl hP
  have hE1' := hE1.trans_eq (show 4 * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = 4 * |A| * (1 + 2 * Cd) * (mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) by ring)
  have hE2' := hE2.trans_eq (show 4 * (Cp * ρ * (1 + varpi n)) * ((n : ℝ) / φ n * (1 / Real.log y))
      = 4 * Cp * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) by ring)
  exact AQ.final_le (Qm := Taper78.BHB.MTP.QQm (Real.log y) ε α ν β w (Real.log (y / n)))
    (Taper78.BHB.MTP.QQn_eq_sum_LL hy1 ε α ν β w hn) (Taper78.BHB.MTP.QQn_main_eq hy1 ε α ν β w hn) rfl
    hE1' hE2' (by positivity) (by positivity) (mul_nonneg hFn0.le (add_nonneg hrl hly2))
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)
end BHB.MTP
end
end Src_Taper78PrimeMobius
