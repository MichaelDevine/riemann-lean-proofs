/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer034
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_D9_Short_Reduction

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

theorem norm_PoleV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV D w T‖ ≤ C * T ^ (1/2 + θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := sums_k'
  obtain ⟨Cp, Tp, hCp, hTp2, hp⟩ := sums_v D 1 one_pos
  refine ⟨54 * (CH * Cp * Ck), max (max TH Tp) 3, fun T hT => ?_⟩
  have hTH : TH ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTp : Tp ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  obtain ⟨hH1, hH2⟩ := hH T hTH
  obtain ⟨hk1, hk2⟩ := hk T hT2
  obtain ⟨hp1, -, hp3⟩ := hp T hTp

  have hCHT : 0 ≤ CH / T := (norm_nonneg _).trans hH1
  have hCH : 0 ≤ CH := by
    by_contra hneg
    push Not at hneg
    have := div_neg_of_neg_of_pos hneg hT0
    linarith
  have hCk : 0 ≤ Ck := by
    have h0 : 0 ≤ Ck * T ^ θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 θ)
    linarith

  have hS : ‖PoleV D w T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |bcoefP taper78 θ T k| * dco (Xtr T) m
        + |D.v T p| * (|bcoefP taper78 θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT2 hp).1
    have hcc : |cc D T k m p| = |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |bcoefP taper78 θ T k| * dco (Xtr T) m
            + |D.v T p| * (|bcoefP taper78 θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
  rw [SplitAux.triple_two] at hS

  have hl := S1Aux.log_two_Xtr_le hT2
  have hl0 := S1Aux.log_two_Xtr_nonneg hT1
  have hX0 := Xtr_pos hT0
  have hd1 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 6 * Xtr T * Real.log T := by
    refine (sum_dco_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hd2 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m ≤ 12 * Real.log T ^ 2 := by
    refine (sum_dco_div_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hdn1 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m :=
    Finset.sum_nonneg fun m _ => dco_nonneg _ m
  have hdn2 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m :=
    Finset.sum_nonneg fun m _ => div_nonneg (dco_nonneg _ m) (Nat.cast_nonneg _)
  have hbn1 : 0 ≤ ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.h * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.h ≤ T ^ (1 / 2 : ℝ) * T ^ θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [θ_pos])
    calc T ^ D.h * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV D w T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring

end ShortRed

namespace GData
variable (D : GData)

theorem reduction_short (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1/2 - θ) / 8 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hη1 : η < 1 / 4 := by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθh : θ + D.h < 1 := by
    calc θ + D.h < 1 / 2 + 1 / 2 := add_lt_add ShortRed.θ_lt hD
      _ = 1 := by norm_num
  have hU5 : 3/4 + (θ + D.h)/2 - 2 < 1 - η := by
    have h1 : (θ + D.h) / 2 < 1 := by rw [div_lt_one two_pos]; exact hθh.trans one_lt_two
    generalize (θ + D.h) / 2 = X at h1 ⊢
    linarith
  obtain ⟨C1, T1, h1⟩ := ShortRed.norm_PoleV_le D w hD
  obtain ⟨C2, T2, h2⟩ := ShortRed.norm_GoffV_le D w hD
  obtain ⟨C3, T3, h3⟩ := ShortRed.norm_J0V_le D w hD
  obtain ⟨C4, T4, h4⟩ := ShortRed.norm_JneV_sub_LsumV_le D w hD
  obtain ⟨C5, T5, h5⟩ := ShortRed.norm_Zp_le D hRH w
  obtain ⟨C6, T6, h6⟩ := ShortRed.norm_ZE_le D hRH w
  obtain ⟨T7, h7⟩ := ShortRed.PsV_eq D w hD
  obtain ⟨T8, h8⟩ := ShortRed.ReflV_eq D w
  obtain ⟨U1, u1⟩ := eventually_rpow_log_le (a := 1/2 + θ) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 1
  obtain ⟨U2, u2⟩ := eventually_rpow_log_le (a := 1/4) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 3
  obtain ⟨U3, u3⟩ := eventually_rpow_log_le (a := 1/2 + θ) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 2
  obtain ⟨U4, u4⟩ := eventually_rpow_log_le (a := 7/8 + θ/4) (c := 1 - η)
    (by rw [hη]; norm_num [θ, ShortProbe.RealResidual.lengthExponent]) 2
  obtain ⟨U5, u5⟩ := eventually_rpow_log_le (a := 3/4 + (θ + D.h)/2 - 2) (c := 1 - η) hU5 1
  have ev : ∀ᶠ T in atTop, 2 ≤ T ∧ ‖ShortRed.PoleV D w T‖ ≤ C1 * T ^ (1/2 + θ) * Real.log T ∧
      ‖ShortRed.GoffV D w T‖ ≤ C2 * T ^ (1/4 : ℝ) * Real.log T ^ 3 ∧
      ‖ShortRed.J0V D w T‖ ≤ C3 * T ^ (1/2 + θ) * Real.log T ^ 2 ∧
      ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ C4 * T ^ (7/8 + θ/4) * Real.log T ^ 2 ∧
      ‖ShortRed.Zp D w T‖ ≤ C5 * T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T ∧ ‖ShortRed.ZE D w T‖ ≤ C6 ∧
      ShortRed.PsV D w T = ShortRed.ReflV D w T + D.Forw w T ∧
      ShortRed.ReflV D w T = ShortRed.J0V D w T + ShortRed.JneV D w T ∧
      T ^ (1/2 + θ) * Real.log T ^ 1 ≤ T ^ (1 - η) ∧ T ^ (1/4 : ℝ) * Real.log T ^ 3 ≤ T ^ (1 - η) ∧
      T ^ (1/2 + θ) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧ T ^ (7/8 + θ/4) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧
      T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T ^ 1 ≤ T ^ (1 - η) := by
    refine (eventually_ge_atTop 2).and ?_
    refine (eventually_atTop.mpr ⟨T1, h1⟩).and ?_
    refine (eventually_atTop.mpr ⟨T2, h2⟩).and ?_
    refine (eventually_atTop.mpr ⟨T3, h3⟩).and ?_
    refine (eventually_atTop.mpr ⟨T4, h4⟩).and ?_
    refine (eventually_atTop.mpr ⟨T5, h5⟩).and ?_
    refine (eventually_atTop.mpr ⟨T6, h6⟩).and ?_
    refine (eventually_atTop.mpr ⟨T7, h7⟩).and ?_
    refine (eventually_atTop.mpr ⟨T8, h8⟩).and ?_
    refine (eventually_atTop.mpr ⟨U1, u1⟩).and ?_
    refine (eventually_atTop.mpr ⟨U2, u2⟩).and ?_
    refine (eventually_atTop.mpr ⟨U3, u3⟩).and ?_
    refine (eventually_atTop.mpr ⟨U4, u4⟩).and ?_
    exact eventually_atTop.mpr ⟨U5, u5⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ev
  refine ⟨|C1| + |C2| + |C3| + |C4| + |C5| + |C6|, η, T₀, hηpos, fun T hT => ?_⟩
  obtain ⟨hT2, e1, e2, e3, e4, e5, e6, q7, q8, v1, v2, v3, v4, v5⟩ := hT₀ T hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hR : 1 ≤ T ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
  rw [pow_one] at v1 v5
  have hid : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      -ShortRed.PoleV D w T - ShortRed.GoffV D w T + ShortRed.J0V D w T
        + (ShortRed.JneV D w T - ShortRed.LsumV D w T) + ShortRed.Zp D w T + ShortRed.ZE D w T := by
    rw [ShortRed.ZV_split D hRH w hT2, ShortRed.ZD_eq D hRH w hT2, q7, ShortRed.GamV_eq D w hT2, q8,
      ← ShortRed.LsumV_eq_LinVp D w hT2]
    ring
  rw [hid]
  refine (norm_six_le _ _ _ _ _ _).trans ?_
  have b1 : ‖ShortRed.PoleV D w T‖ ≤ |C1| * T ^ (1 - η) := by
    rw [mul_assoc] at e1; exact e1.trans (mul_le_abs_mul (by positivity) v1)
  have b2 : ‖ShortRed.GoffV D w T‖ ≤ |C2| * T ^ (1 - η) := by
    rw [mul_assoc] at e2; exact e2.trans (mul_le_abs_mul (by positivity) v2)
  have b3 : ‖ShortRed.J0V D w T‖ ≤ |C3| * T ^ (1 - η) := by
    rw [mul_assoc] at e3; exact e3.trans (mul_le_abs_mul (by positivity) v3)
  have b4 : ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ |C4| * T ^ (1 - η) := by
    rw [mul_assoc] at e4; exact e4.trans (mul_le_abs_mul (by positivity) v4)
  have b5 : ‖ShortRed.Zp D w T‖ ≤ |C5| * T ^ (1 - η) := by
    rw [mul_assoc] at e5; exact e5.trans (mul_le_abs_mul (by positivity) v5)
  have b6 : ‖ShortRed.ZE D w T‖ ≤ |C6| * T ^ (1 - η) := by
    refine e6.trans ((le_abs_self C6).trans ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) hR
  have hsum : (|C1| + |C2| + |C3| + |C4| + |C5| + |C6|) * T ^ (1 - η) = |C1| * T ^ (1 - η) +
      |C2| * T ^ (1 - η) + |C3| * T ^ (1 - η) + |C4| * T ^ (1 - η) + |C5| * T ^ (1 - η) +
      |C6| * T ^ (1 - η) := by ring
  rw [hsum]
  linarith

end GData

end D9
end
end Src_D9_Short_Reduction

section Src_D9_Short_Arith

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace S2

theorem mem_S (D : GData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h :=
  BHB.Arith.Asm.mem_Krange (D.hS T hT hn)

theorem v_zero (D : GData) {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by
    have := (mem_S D hT h).1
    omega

theorem v_eq_zero_of_gt (D : GData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) {n : ℕ}
    (hn : T ^ a < (n : ℝ)) : D.v T n = 0 :=
  D.hv T n fun hm => by
    have h1 := (mem_S D hT hm).2
    have h2 : T ^ D.h ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    linarith

theorem acoefV_zero_right (k M : ℕ) : acoefV k 0 M = 0 := by
  unfold acoefV
  refine Finset.sum_eq_zero fun n _ => ?_
  simp

theorem AV_eq_sum_divisors (D : GData) (T : ℝ) (k u : ℕ) :
    D.AV T k u = ∑ d ∈ u.divisors, D.v T d * acoefV k d (u / d) := by
  unfold GData.AV
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_pos (dvd_zero p), Nat.zero_div]
    unfold acoefV
    rw [Nat.divisors_zero, Finset.sum_empty, mul_zero]
  · rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨hp.2, hu.ne'⟩
    · intro d hd hnot
      rw [D.hv T d, zero_mul]
      intro hS
      exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.dvd_of_mem_divisors hd⟩)

theorem tsum_shift {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) (n : ℕ) :
    Summable (fun u : ℕ => (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) ∧
      ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
        ∑' u : ℕ, (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u : ℕ, (BHB.Arith.Asm.shiftSeq 0 (acoefV k 0) u : ℂ) * W u = 0 := by
      intro u
      unfold BHB.Arith.Asm.shiftSeq
      split_ifs <;> simp [acoefV_zero_right]
    refine ⟨?_, ?_⟩
    · simp only [h0]
      exact summable_zero
    · simp only [h0, acoefV_zero_right, Complex.ofReal_zero, zero_mul, tsum_zero]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hDB := BHB.Arith.Asm.DB_shiftSeq (by norm_num) (by positivity)
      (LowBand.ArithAux.DB_acoefV hk hn) hn
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine ⟨?_, BHB.Arith.Asm.tsum_shiftSeq hn (acoefV k n) W⟩
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * ‖W u‖
        ≤ |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|BHB.Arith.Asm.shiftSeq n (acoefV k n) u| / (1 + 1 / (k * T) * u) ^ 2) := by ring

theorem reindex (D : GData) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) :
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
      ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
  calc ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n)
      = ∑ n ∈ D.S T, ∑' u : ℕ,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(tsum_shift hT hk W hW n).2, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ n ∈ D.S T,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun n _ => (tsum_shift hT hk W hW n).1.mul_left _).symm
    _ = ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
        refine tsum_congr fun u => ?_
        unfold GData.AV
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold BHB.Arith.Asm.shiftSeq
        split_ifs <;> push_cast <;> ring

def atom1 (D : GData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n / Mf

def atom2 (D : GData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n * Real.log n / (Mf * Real.log T)

theorem DB_atom1 (D : GData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom1 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom1
    rw [v_zero D hT2, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := D.hM.2 T hT2 n
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    unfold atom1
    rw [abs_div, abs_of_pos hMf0, div_le_iff₀ hMf0]
    nlinarith

theorem DB_atom2 (D : GData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom2 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom2
    rw [v_zero D hT2, zero_mul, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 : |D.v T n| ≤ Mf := by linarith [D.hM.2 T hT2 n]
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    have hL := LowBand.ArithAux.one_le_log hT
    have hpos : 0 < Mf * Real.log T := by positivity
    unfold atom2
    rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos hpos, div_le_iff₀ hpos]
    have h3 : |D.v T n| * Real.log n ≤ Mf * Real.log n := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Mf * Real.log n * 1 ≤ Mf * Real.log n * Real.log T :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hMf0.le h2)
    nlinarith

theorem SuppLe_atom1 (D : GData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom1 D T Mf) := by
  intro n hn
  unfold atom1
  rw [v_eq_zero_of_gt D hT ha hn, zero_div]

theorem SuppLe_atom2 (D : GData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom2 D T Mf) := by
  intro n hn
  unfold atom2
  rw [v_eq_zero_of_gt D hT ha hn, zero_mul, zero_div]

theorem AV_eq (D : GData) (T : ℝ) {Mf : ℝ} (hMf : Mf ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hT : 1 < T) :
    (fun u => D.AV T k u) = fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
      + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
      - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u) := by
  funext u
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [LowBand.ArithAux.seqA_zero_eq]
  rw [LowBand.ArithAux.sum_lin, AV_eq_sum_divisors D T k u]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [LowBand.ArithAux.acoefV_eq hk0 hd0]
  unfold atom1 atom2
  field_simp
  ring

def E1 (w : BHB.Weight) (D : GData) (T Mf : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) k s‖

def Esum (w : BHB.Weight) (D : GData) (T Mf : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))

theorem Esum_nonneg (w : BHB.Weight) (D : GData) {T : ℝ} (hT : 1 ≤ T) (Mf : ℝ) (k : ℕ) :
    0 ≤ Esum w D T Mf k := by
  have hL := Real.log_nonneg hT
  unfold Esum E1
  positivity

theorem sum_Esum (w : BHB.Weight) (D : GData) (θ' T Mf : ℝ) :
    ∑ k ∈ Krange θ' T, Esum w D T Mf k
      = BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) 1
        + (BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) (-1)) := by
  unfold BHB.Arith.DevSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Esum E1
  ring

theorem norm_inner_le (w : BHB.Weight) (D : GData) {MP Mf : ℝ}
    (hMP : ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ MP) (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) {k : ℕ}
    (hk : k ∈ Krange θ T) :
    ‖((bcoefP taper78 θ T k / k : ℝ) : ℂ) * (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ MP * Mf * Esum w D T Mf k := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ1 : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  obtain ⟨hlk0, hlkT⟩ := BHB.Arith.Asm.log_le_log_T hT1.le hθ1 hk
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hF1 := DB_atom1 D hMf hT
  have hF2 := DB_atom2 D hMf hT
  have hS1 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 1) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) le_rfl
  have hS2 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom2 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF2 (by simp) (by simp) (by norm_num)
  have hS3 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) (by norm_num)
  have hfun := AV_eq D T hMf0.ne' hk1 hT1
  have hDBa : BHB.Arith.DB 7 (|Mf| * (1 + |Real.log T| * 1 + |(-Real.log k)| * 1)) (D.AV T k) := by
    refine LowBand.ArithAux.DB_congr
      (((hS1.add (hS2.smul (Real.log T))).add (hS3.smul (-Real.log k))).smul Mf) fun n => ?_
    have := congrFun hfun n
    rw [this]
    ring
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ‖BHB.Arith.Dev w.h T (D.AV T k) k s‖ ≤ Mf * E1 w D T Mf k s := by
    intro s hs
    have e : BHB.Arith.Dev w.h T (D.AV T k) k s
        = BHB.Arith.Dev w.h T (fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
          + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
          - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u)) k s := by
      rw [← hfun]
    rw [e, LowBand.ArithAux.Dev_lin3 w hS1 hS2 hS3 hk1 hT0 hs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hMf0]
    refine mul_le_mul_of_nonneg_left ?_ hMf0.le
    unfold E1
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlk0]
      exact mul_le_mul_of_nonneg_right hlkT (norm_nonneg _)
  rw [BHB.Arith.Asm.tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hb : |bcoefP taper78 θ T k / k| ≤ MP * (1 / (k : ℝ)) := by
    rw [abs_div, abs_of_pos hk0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_b_le dataU hMP hT1 hk) (by positivity)
  have h1 := hdev 1 (Or.inl rfl)
  have h2 := hdev (-1) (Or.inr rfl)
  have h3 : ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1)) := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  unfold Esum
  calc |bcoefP taper78 θ T k / k| *
        ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ (MP * (1 / (k : ℝ))) * (Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) :=
        mul_le_mul hb h3 (norm_nonneg _) (le_trans (abs_nonneg _) hb)
    _ = MP * Mf * (1 / (k : ℝ) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) := by ring

end S2

namespace GData
variable (D : GData)

theorem LinVp_eq_LinV (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.LinVp w T = D.LinV w T := by
  unfold GData.LinVp GData.LinV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wtwo_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring

theorem dev_short (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T := by
  obtain ⟨MP, hMP1, hMP⟩ := dataU.exists_MP
  have hMP' : ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ MP := fun x hx => (hMP x hx).1
  set Mf : ℝ := D.M + 1 with hMfdef
  have hMf : D.M + 1 ≤ Mf := le_rfl
  have hθ0 : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ12 : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  set θs : ℝ := max θ D.h with hθsdef
  have hθs0 : 0 < θs := lt_of_lt_of_le hθ0 (le_max_left _ _)
  have hθs1 : θs < 1 / 2 := max_lt hθ12 hD
  obtain ⟨C₁, T₁, hC₁⟩ := BHB.Arith.DevSum_seqA_le w hθs0 hθs1
  refine ⟨MP * Mf * (6 * |C₁|), max T₁ 3, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₁ : T ≥ T₁ := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 := LowBand.ArithAux.one_le_log hT3
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hMP0 : (0 : ℝ) < MP := by linarith
  have hF1 := S2.DB_atom1 D hMf hT3
  have hF2 := S2.DB_atom2 D hMf hT3
  have hsF1 := S2.SuppLe_atom1 D hT2 (le_max_right θ D.h) Mf
  have hsF2 := S2.SuppLe_atom2 D hT2 (le_max_right θ D.h) Mf
  have hC₁T : C₁ * T / Real.log T ≤ |C₁| * T / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hT0.le) hL0.le
  have hA : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 1) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 1 s hF1 hsF1 (by simp) (by simp) le_rfl hs).trans hC₁T
  have hB : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom2 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF2 hsF2 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hC : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF1 hsF1 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hsub : Krange θ T ⊆ Krange θs T := by
    intro k hk
    unfold Krange at hk ⊢
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨hk.1, le_trans hk.2 (Nat.floor_le_floor ?_)⟩
    unfold ymol
    exact Real.rpow_le_rpow_of_exponent_le hT1.le (le_max_left _ _)
  have hdiff : D.LinV w T - D.MainV w T
      = ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) := by
    unfold GData.LinV GData.MainV
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hA1 := hA 1 (Or.inl rfl)
  have hA2 := hA (-1) (Or.inr rfl)
  have hB1 := mul_le_mul_of_nonneg_left (hB 1 (Or.inl rfl)) hL0.le
  have hB2 := mul_le_mul_of_nonneg_left (hB (-1) (Or.inr rfl)) hL0.le
  have hC1 := mul_le_mul_of_nonneg_left (hC 1 (Or.inl rfl)) hL0.le
  have hC2 := mul_le_mul_of_nonneg_left (hC (-1) (Or.inr rfl)) hL0.le
  have hK : |C₁| * T / Real.log T ≤ |C₁| * T := by
    rw [div_le_iff₀ hL0]
    exact le_mul_of_one_le_right (by positivity) hL1
  have hKL : Real.log T * (|C₁| * T / Real.log T) = |C₁| * T := by field_simp
  calc ∑ k ∈ Krange θ T, ‖((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ ∑ k ∈ Krange θ T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum fun k hk => S2.norm_inner_le w D hMP' hMf hT3 hk
    _ ≤ ∑ k ∈ Krange θs T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          mul_nonneg (by positivity) (S2.Esum_nonneg w D hT1.le Mf k)
    _ = MP * Mf * (∑ k ∈ Krange θs T, S2.Esum w D T Mf k) := by rw [Finset.mul_sum]
    _ ≤ MP * Mf * (6 * |C₁| * T) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [S2.sum_Esum]
        nlinarith
    _ = MP * Mf * (6 * |C₁|) * T := by ring

end GData

end D9
end
end Src_D9_Short_Arith

section Src_D9_Main_SumK

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace M1

theorem dataU_θ : dataU.θ = θ := rfl
theorem dataU_b (T : ℝ) (k : ℕ) : dataU.b T k = bcoefP taper78 θ T k := rfl

theorem MainV_eq_perp (D : GData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.MainV w T =
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
      ∑' M : ℕ, (acoefV k n M : ℂ) * wmean w.h T ((M:ℝ) * n / k) (rmean k (M * n)) := by
  unfold GData.MainV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wmean_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring

theorem MainV_eq_Iper (D : GData) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) : D.MainV w T =
    ((∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
      Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k) : ℝ) : ℂ) := by
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  rw [MainV_eq_perp D w hT1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (S2.mem_S D hT hn).1
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 0 < k := (BHB.Arith.Asm.mem_Krange hk).1
  rw [Complex.ofReal_mul]
  by_cases hsq : Squarefree k
  · rw [LowBand.PerKAux.tsum_eq_Iper w hT0 hk1 hn0 hsq]
  · have hb : bcoefP taper78 θ T k = 0 := b_eq_zero_of_not_squarefree dataU hsq
    rw [hb]
    simp

theorem sum_comp_kred_le {n : ℕ} (hn : 0 < n) (N : ℕ) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ k ∈ Finset.Icc 1 N, g (kred k n) ≤ (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 N, g K := by
  have hmaps : ∀ k ∈ Finset.Icc 1 N, kred k n ∈ Finset.Icc 1 N := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    obtain ⟨h1, h2⟩ := LowBand.SumKAux.kred_bounds (p := n) hk.1
    exact ⟨h1, h2.trans hk.2⟩
  calc ∑ k ∈ Finset.Icc 1 N, g (kred k n)
      = ∑ K ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N with kred k n = K, g (kred k n) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ K ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) * g K := by
        refine Finset.sum_le_sum fun K _ => ?_
        calc ∑ k ∈ Finset.Icc 1 N with kred k n = K, g (kred k n)
            = ∑ k ∈ Finset.Icc 1 N with kred k n = K, g K :=
              Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          _ = (((Finset.Icc 1 N).filter (fun k => kred k n = K)).card : ℝ) * g K := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n.divisors.card : ℝ) * g K := by
              refine mul_le_mul_of_nonneg_right ?_ (hg K)
              have hcard : ((Finset.Icc 1 N).filter (fun k => kred k n = K)).card ≤ n.divisors.card := by
                refine Finset.card_le_card_of_injOn (fun k => Nat.gcd k n) ?_ ?_
                · intro k _
                  exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn.ne'⟩
                · intro k₁ hk₁ k₂ hk₂ he
                  have e₁ : kred k₁ n = K := (Finset.mem_filter.mp hk₁).2
                  have e₂ : kred k₂ n = K := (Finset.mem_filter.mp hk₂).2
                  have he' : Nat.gcd k₁ n = Nat.gcd k₂ n := he
                  unfold kred at e₁ e₂
                  calc k₁ = k₁ / Nat.gcd k₁ n * Nat.gcd k₁ n :=
                        (Nat.div_mul_cancel (Nat.gcd_dvd_left k₁ n)).symm
                    _ = k₂ / Nat.gcd k₂ n * Nat.gcd k₂ n := by rw [e₁, he', ← e₂]
                    _ = k₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left k₂ n)
              exact_mod_cast hcard
    _ = (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 N, g K := by rw [Finset.mul_sum]

theorem sum_kred_le {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 0 < n) (hτ : n.divisors.card ≤ 4) :
    ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ 8 * (1 + Real.log T) ^ 4 := by
  have hθ : (0 : ℝ) ≤ θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hθ1 : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hKr : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
  rw [hKr]
  have hg : ∀ m : ℕ, 0 ≤ BHB.Arith.dtau 2 m / (Nat.totient m : ℝ) := fun m =>
    div_nonneg (BHB.Arith.dtau_nonneg 2 m) (Nat.cast_nonneg _)
  have hlog : Real.log (⌊T ^ θ⌋₊ : ℝ) ≤ Real.log T :=
    LowBand.SumKAux.log_natFloor_le hθ hθ1 hT
  have hlogN : 0 ≤ Real.log (⌊T ^ θ⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hS := BHB.Arith.sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
  rw [show (2:ℕ) ^ 2 = 4 by norm_num] at hS
  have hτR : (n.divisors.card : ℝ) ≤ 4 := by exact_mod_cast hτ
  have hS0 : 0 ≤ ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
    Finset.sum_nonneg fun K _ => hg K
  calc ∑ k ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        sum_comp_kred_le hn _ (fun m => BHB.Arith.dtau 2 m / (Nat.totient m : ℝ)) hg
    _ ≤ 4 * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        mul_le_mul_of_nonneg_right hτR hS0
    _ ≤ 4 * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K ^ 2 / K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK =>
          LowBand.SumKAux.dtau_div_totient_le (Finset.mem_Icc.mp hK).1) (by norm_num)
    _ ≤ 4 * (1 + Real.log (⌊T ^ θ⌋₊ : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 4 * (1 + Real.log T) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num)
    _ ≤ 8 * (1 + Real.log T) ^ 4 := by
        have : 0 ≤ (1 + Real.log T) ^ 4 := pow_nonneg (by linarith [Real.log_nonneg hT]) 4
        linarith

theorem two_pi_mul_le {h : ℝ} (hh : 0 < h) (hh₁ : h < 1) {T : ℝ} (hT : 1 ≤ T)
    (hT8 : (8 : ℝ) ^ (1 / (1 - h)) ≤ T) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ T ^ h) :
    2 * π * x ≤ T ∧ x ≤ T := by
  have hT0 : 0 < T := by linarith
  have h1h : 0 < 1 - h := by linarith
  have h8 : (8 : ℝ) ≤ T ^ (1 - h) := by
    have e : ((8 : ℝ) ^ (1 / (1 - h))) ^ (1 - h) = 8 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1h.ne', Real.rpow_one]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) hT8 h1h.le
  have hsplit : T ^ (1 - h) * T ^ h = T := by
    rw [← Real.rpow_add hT0, sub_add_cancel, Real.rpow_one]
  have hTh0 : 0 ≤ T ^ h := Real.rpow_nonneg hT0.le _
  have hπ := Real.pi_le_four
  have hxT : 8 * x ≤ T := by
    calc 8 * x ≤ T ^ (1 - h) * T ^ h := mul_le_mul h8 hx hx0 (by linarith)
      _ = T := hsplit
  constructor <;> nlinarith [Real.pi_pos]

theorem per_n_le (D : GData) (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ n ∈ D.S T,
      |∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k)
        - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n|
        ≤ C * (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
  obtain ⟨MP, hMP1, hMP⟩ := dataU.exists_MP
  have hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |dataU.P x| ≤ MP := fun x hx => (hMP x hx).1
  obtain ⟨C, hC⟩ := Iper_approx w β hβ
  refine ⟨4 * MP * |C| * 8, max ((8 : ℝ) ^ (1 / (1 - D.h))) 2, fun T hT n hn => ?_⟩
  have hT2 : (2:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT8 : (8 : ℝ) ^ (1 / (1 - D.h)) ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  obtain ⟨hn1, hnT⟩ := S2.mem_S D hT2 hn
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨h2πn, hnT'⟩ := two_pi_mul_le D.hh D.hh₁ hT1.le hT8 hn0.le hnT
  have hlogn : Real.log n ≤ Real.log T := Real.log_le_log hn0 hnT'
  have hdiff : (∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
        (Real.log n - Real.log k)) - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n
      = ∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k * (Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k) - w.kap1 * (k * T / (2 * π * n)) / (Nat.totient (kred k n) : ℝ) *
            Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k)) := by
    unfold Phi
    simp only [dataU_θ, dataU_b]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ) < k by linarith).ne'
    have hn0' : (n:ℝ) ≠ 0 := hn0.ne'
    rw [mul_sub]
    congr 1
    field_simp
  rw [hdiff]
  have hsumg := sum_kred_le hT1.le (n := n) (by omega) (D.hτ T n hn)
  have hMP0 : 0 ≤ MP := by linarith
  have hE0 : 0 ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) := by
    have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
    positivity
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Krange θ T, 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)) :=
        Finset.sum_le_sum fun k hk =>
          LowBand.SumKAux.term_le w dataU β hC hPb hT1 hn1' h2πn hlogn hk
    _ = 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (8 * (1 + Real.log T) ^ 4) := mul_le_mul_of_nonneg_left hsumg hE0
    _ = 4 * MP * |C| * 8 * (1 + Real.log T) ^ 9 * ((T / n) ^ (1 - δ) + 1) := by ring
    _ ≤ 4 * MP * |C| * 8 * (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
        have h910 : (1 + Real.log T) ^ 9 ≤ (1 + Real.log T) ^ 10 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have hc0 : 0 ≤ 4 * MP * |C| * 8 := by positivity
        have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h910 hc0) (by linarith)

theorem sum_n_le (D : GData) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) ≤ C * T ^ (1 - η) := by
  have hM0 : 0 ≤ D.M := D.hM.1
  have hs := D.hh
  have hs' := D.hh₁
  have hδ0 : (0:ℝ) < δ := by norm_num
  have hδ1 : δ ≤ 1 := by norm_num
  have hq : 0 < δ * (1 - D.h) := mul_pos hδ0 (by linarith)
  have hac : 1 - δ * (1 - D.h) < 1 - δ * (1 - D.h) / 2 := by linarith
  have hsa : D.h ≤ 1 - δ * (1 - D.h) := by
    have : δ * (1 - D.h) ≤ 1 * (1 - D.h) := mul_le_mul_of_nonneg_right hδ1 (by linarith)
    linarith
  obtain ⟨U, hU⟩ := LowBand.SumKAux.eventually_rpow_log_le hac 11
  refine ⟨2 * D.M * 2 ^ 11, δ * (1 - D.h) / 2, max U 3, by linarith, fun T hT => ?_⟩
  have hTU : T ≥ U := le_trans (le_max_left _ _) hT
  have hT3 : (3:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : (2:ℝ) ≤ T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := LowBand.ArithAux.one_le_log hT3
  have hNT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T ^ D.h := Nat.floor_le (Real.rpow_nonneg hT0.le _)
  have hSsub : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := D.hS T hT2
  have hXnn : ∀ n : ℕ, 0 ≤ (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
    intro n
    have := Real.rpow_nonneg (div_nonneg hT0.le (Nat.cast_nonneg n)) (1 - δ)
    exact mul_nonneg (pow_nonneg (by linarith) 10) (by linarith)
  have step1 : ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := by
    calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))
        ≤ ∑ n ∈ D.S T, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right (D.hM.2 T hT2 n) (hXnn n)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun n _ _ =>
            mul_nonneg hM0 (hXnn n)
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊,
      (T / n) ^ (1 - δ) ≤ T ^ (1 - δ * (1 - D.h)) * (1 / (n:ℝ)) := by
    intro n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n:ℝ) ≤ ⌊T ^ D.h⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hn0 : (0:ℝ) < n := by linarith
    have e1 : (T / n) ^ (1 - δ) = T ^ (1 - δ) * (n:ℝ) ^ δ * (1 / n) := by
      rw [Real.div_rpow hT0.le hn0.le, Real.rpow_sub hn0, Real.rpow_one]
      field_simp
    have h2 : (n:ℝ) ^ δ ≤ T ^ (D.h * δ) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hn0.le (hnN.trans hNT) hδ0.le
    have e3 : T ^ (1 - δ) * T ^ (D.h * δ) = T ^ (1 - δ * (1 - D.h)) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    rw [e1, ← e3]
    have h4 : 0 ≤ T ^ (1 - δ) := Real.rpow_nonneg hT0.le _
    have h5 : 0 ≤ 1 / (n:ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) h5
  have hTa : 0 ≤ T ^ (1 - δ * (1 - D.h)) := Real.rpow_nonneg hT0.le _
  have hlogN : Real.log (⌊T ^ D.h⌋₊ : ℝ) ≤ Real.log T :=
    LowBand.SumKAux.log_natFloor_le hs.le hs'.le hT1.le
  have step2 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
      ≤ T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T) := by
    calc ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, T ^ (1 - δ * (1 - D.h)) * (1 / (n:ℝ)) :=
          Finset.sum_le_sum hpt
      _ = T ^ (1 - δ * (1 - D.h)) * ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, 1 / (n:ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left
            ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans (by linarith)) hTa
  have step3 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (1:ℝ) ≤ T ^ (1 - δ * (1 - D.h)) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hNT.trans (Real.rpow_le_rpow_of_exponent_le hT1.le hsa)
  have hlog11 := hU T hTU
  have hpow : (1 + Real.log T) ^ 11 ≤ 2 ^ 11 * Real.log T ^ 11 := by
    calc (1 + Real.log T) ^ 11 ≤ (2 * Real.log T) ^ 11 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 11
      _ = 2 ^ 11 * Real.log T ^ 11 := by ring
  have hL10 : 0 ≤ (1 + Real.log T) ^ 10 := pow_nonneg (by linarith) 10
  calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := step1
    _ = D.M * (1 + Real.log T) ^ 10 * (∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
          + ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (1:ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ D.M * (1 + Real.log T) ^ 10 * (T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T)
          + T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (mul_nonneg hM0 hL10)
    _ = 2 * D.M * ((1 + Real.log T) ^ 10 * (1 + Real.log T) * T ^ (1 - δ * (1 - D.h)))
          - D.M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.h)) * Real.log T := by ring
    _ ≤ 2 * D.M * ((1 + Real.log T) ^ 11 * T ^ (1 - δ * (1 - D.h))) := by
        have : 0 ≤ D.M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.h)) * Real.log T :=
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hL10) hTa) (by linarith)
        have e : (1 + Real.log T) ^ 10 * (1 + Real.log T) = (1 + Real.log T) ^ 11 := by ring
        rw [e]
        linarith
    _ ≤ 2 * D.M * (2 ^ 11 * Real.log T ^ 11 * T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hTa) (by linarith)
    _ = 2 * D.M * 2 ^ 11 * (T ^ (1 - δ * (1 - D.h)) * Real.log T ^ 11) := by ring
    _ ≤ 2 * D.M * 2 ^ 11 * T ^ (1 - δ * (1 - D.h) / 2) :=
        mul_le_mul_of_nonneg_left hlog11 (by positivity)

end M1

namespace GData
variable (D : GData)

theorem MainV_approx_Phi (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨C₂, T₂, h₂⟩ := M1.per_n_le D w β hβ
  obtain ⟨C₃, η, T₃, hη, h₃⟩ := M1.sum_n_le D
  refine ⟨|C₂| * C₃, η, max T₂ (max T₃ 2), hη, fun T hT => ?_⟩
  have hT₂ : T ≥ T₂ := le_trans (le_max_left _ _) hT
  have hT₃ : T ≥ T₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT2 : (2:ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT1 : (1:ℝ) ≤ T := by linarith
  rw [M1.MainV_eq_Iper D w hT2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold GData.PhiSum
  have hsplit : (∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
      - w.kap1 * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * Phi dataU β T n
      = ∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit]
  have hC₂ : ∀ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n)| ≤
      |C₂| * (|D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))) := by
    intro n hn
    rw [abs_mul]
    have hX : 0 ≤ (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
      have hL : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
      have hTn : 0 ≤ T / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
      have := Real.rpow_nonneg hTn (1 - δ)
      positivity
    calc |D.v T n| * |(∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
          Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
            - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n|
        ≤ |D.v T n| * (C₂ * (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          mul_le_mul_of_nonneg_left (h₂ T hT₂ n hn) (abs_nonneg _)
      _ ≤ |D.v T n| * (|C₂| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))) := by
          rw [mul_assoc C₂]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hX) (abs_nonneg _)
      _ = _ := by ring
  calc |∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n)|
      ≤ ∑ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange θ T, bcoefP taper78 θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi dataU β T n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ D.S T, |C₂| * (|D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1))) :=
        Finset.sum_le_sum hC₂
    _ = |C₂| * ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |C₂| * (C₃ * T ^ (1 - η)) := mul_le_mul_of_nonneg_left (h₃ T hT₃) (abs_nonneg _)
    _ = |C₂| * C₃ * T ^ (1 - η) := by ring

end GData

end D9
end
end Src_D9_Main_SumK

section Src_D9_Main_ClassLemmas

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ClassAux
open LowBand.ClassesAux

def V1 (D : Data) (β : Betas) (T a u : ℝ) : ℝ :=
  ptaper D.P D.θ a * (Qpoly β.β₀ β.β₁ (Real.log T - Real.log (2 * π) - u)
    + u * (Real.log T - Real.log (2 * π) - u + β.βL))

def Vl (D : Data) (β : Betas) (T a u : ℝ) (ℓ : ℕ) : ℝ :=
  -ptaper D.P D.θ (a + Real.log ℓ / Real.log T) *
    (-Real.log ℓ * (Real.log ℓ + Real.log T - Real.log (2 * π) - u) + Real.log ℓ ^ 2 / 2
      - β.β₁ * Real.log ℓ + Real.log ℓ ^ 2 * ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) / ((ℓ : ℝ) - 1)

def Vll (D : Data) (T a : ℝ) (ℓ₁ ℓ₂ : ℕ) : ℝ :=
  Real.log ℓ₁ * Real.log ℓ₂ / (((ℓ₁ : ℝ) - 1) * ((ℓ₂ : ℝ) - 1)) *
    ptaper D.P D.θ (a + (Real.log ℓ₁ + Real.log ℓ₂) / Real.log T)

def row (D : Data) (β : Betas) (T a u z : ℝ) (e₁ e₂ : ℕ) : ℝ :=
  V1 D β T a u + ∑ ℓ ∈ ((primesUpTo z).erase e₁).erase e₂, Vl D β T a u ℓ
    + (1 / 2) * ∑ ℓ₁ ∈ ((primesUpTo z).erase e₁).erase e₂,
        ∑ ℓ₂ ∈ (((primesUpTo (z / ℓ₁)).erase e₁).erase e₂).erase ℓ₁, Vll D T a ℓ₁ ℓ₂

end ClassAux

end D9
end
end Src_D9_Main_ClassLemmas

section Src_D9_Main_ClassSplit

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ClassAux
open LowBand.ClassesAux

end ClassAux

end D9
end
end Src_D9_Main_ClassSplit

section Src_D9_Main_Classes

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ClassAux
open LowBand.ClassesAux

end ClassAux


end D9
end
end Src_D9_Main_Classes

section Src_D9_Main_Pieces

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace M3

theorem θ_pos : (0 : ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_lt : θ < 1 / 2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem dco_eq_log {X : ℝ} (hX : 0 < X) {m : ℕ} (hm : (m : ℝ) ≤ X) : dco X m = Real.log m := by
  unfold dco
  rw [vcut_of_abs_le_one, mul_one]
  rw [abs_of_nonneg (by positivity), div_le_one hX]
  exact hm

theorem mem_Mrange {X : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ 2 * X) : m ∈ Mrange X := by
  unfold Mrange
  exact Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm⟩

theorem sum_Mrange_eq {X : ℝ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hnX : (n : ℝ) ≤ 2 * X)
    (g : ℕ → ℝ) :
    ∑ m ∈ Mrange X, (if m * k = n then g m else 0) = if k ∣ n then g (n / k) else 0 := by
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    have hiff : ∀ m : ℕ, m * k = n ↔ m = n / k := by
      intro m
      constructor
      · intro h
        rw [← h, Nat.mul_div_cancel _ hk]
      · intro h
        rw [h, Nat.div_mul_cancel hkn]
    have hc : ∀ m ∈ Mrange X, (if m * k = n then g m else 0) = (if m = n / k then g m else 0) := by
      intro m _
      by_cases h : m * k = n
      · rw [if_pos h, if_pos ((hiff m).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hiff m).mpr h'))]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (Mrange X) (n / k) g, if_pos]
    refine mem_Mrange (Nat.div_pos (Nat.le_of_dvd hn hkn) hk) ?_
    calc ((n / k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n k
      _ ≤ 2 * X := hnX
  · rw [if_neg hkn]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro h
    exact hkn ⟨m, by rw [← h, mul_comm]⟩

end M3

end D9
end
end Src_D9_Main_Pieces

section Src_D9_Mertens2

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace MertensAux

theorem θ_pos : (0:ℝ) < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_le_one : θ ≤ 1 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT

def TS (Φ : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo (T ^ θ), ∑ q ∈ primesUpTo (T ^ (θ - xs T p)),
    Real.log p / p * (Real.log q / q) * Φ (xs T p) (xs T q)

def TI (Φ : ℝ → ℝ → ℝ) : ℝ := ∫ u in (0:ℝ)..θ, ∫ v in (0:ℝ)..(θ - u), Φ u v

inductive Sep : (ℝ → ℝ → ℝ) → Prop
  | prod {α β : ℝ → ℝ} : ContDiff ℝ 1 α → ContDiff ℝ 1 β → Sep fun u v => α u * β v
  | add {Φ Ψ : ℝ → ℝ → ℝ} : Sep Φ → Sep Ψ → Sep fun u v => Φ u v + Ψ u v

theorem Sep.congr {Φ Ψ : ℝ → ℝ → ℝ} (h : Sep Φ) (e : ∀ u v, Φ u v = Ψ u v) : Sep Ψ := by
  have : Φ = Ψ := funext fun u => funext fun v => e u v
  exact this ▸ h

theorem Sep.left {α : ℝ → ℝ} (hα : ContDiff ℝ 1 α) : Sep fun u _ => α u :=
  Sep.congr (Sep.prod hα (contDiff_const (c := (1:ℝ)))) fun u v => by simp

theorem Sep.right {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) : Sep fun _ v => β v :=
  Sep.congr (Sep.prod (contDiff_const (c := (1:ℝ))) hβ) fun u v => by simp

theorem Sep.mul {Φ Ψ : ℝ → ℝ → ℝ} (h₁ : Sep Φ) (h₂ : Sep Ψ) : Sep fun u v => Φ u v * Ψ u v := by
  induction h₁ with
  | @prod α β hα hβ =>
    induction h₂ with
    | @prod α' β' hα' hβ' =>
      exact Sep.congr (Sep.prod (hα.mul hα') (hβ.mul hβ')) fun u v => by dsimp only; ring
    | @add Φ₁ Φ₂ _ _ ih₁ ih₂ =>
      exact Sep.congr (Sep.add ih₁ ih₂) fun u v => by dsimp only; ring
  | @add Φ₁ Φ₂ _ _ ih₁ ih₂ =>
    exact Sep.congr (Sep.add ih₁ ih₂) fun u v => by dsimp only; ring

theorem Sep.const (c : ℝ) : Sep fun _ _ => c := Sep.left (contDiff_const (c := c))

theorem Sep.neg {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) : Sep fun u v => -Φ u v :=
  Sep.congr ((Sep.const (-1)).mul h) fun u v => by ring

theorem Sep.sub {Φ Ψ : ℝ → ℝ → ℝ} (h₁ : Sep Φ) (h₂ : Sep Ψ) : Sep fun u v => Φ u v - Ψ u v :=
  Sep.congr (h₁.add h₂.neg) fun u v => by ring

theorem Sep.div_const {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) (c : ℝ) : Sep fun u v => Φ u v / c :=
  Sep.congr (h.mul (Sep.const c⁻¹)) fun u v => by ring

theorem Sep.pow {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) (n : ℕ) : Sep fun u v => Φ u v ^ n := by
  induction n with
  | zero => exact Sep.congr (Sep.const 1) fun u v => by simp
  | succ n ih => exact Sep.congr (ih.mul h) fun u v => by ring

theorem Sep.cont {Φ : ℝ → ℝ → ℝ} (h : Sep Φ) : Continuous (Function.uncurry Φ) := by
  induction h with
  | prod hα hβ => exact (hα.continuous.comp continuous_fst).mul (hβ.continuous.comp continuous_snd)
  | add _ _ h₁ h₂ => exact h₁.add h₂

macro "sep_tac" : tactic => `(tactic| repeat (first
  | apply Sep.left | apply Sep.right | apply Sep.sub | apply Sep.add | apply Sep.mul
  | apply Sep.neg | apply Sep.div_const | apply Sep.pow | fun_prop))

end MertensAux


end D9
end
end Src_D9_Mertens2

section Src_D9_Diagonal

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace DiagAux

theorem amgm_pt {η : ℝ} (hη : 0 < η) (a b : ℝ) : a * b ≤ η * a ^ 2 + b ^ 2 / (4 * η) := by
  have h : 0 ≤ (2 * η * a - b) ^ 2 / (4 * η) := by positivity
  have e : η * a ^ 2 + b ^ 2 / (4 * η) - a * b = (2 * η * a - b) ^ 2 / (4 * η) := by
    field_simp
    ring
  linarith

end DiagAux

theorem cross_amgm {wt : Zeta23.zetaZeroConfig.carrier → ℝ} (hwt : ∀ z, 0 ≤ wt z)
    {f g : Zeta23.zetaZeroConfig.carrier → ℂ} {A B η : ℝ} (hη : 0 < η)
    (hA : HasSum (fun z => wt z * ‖f z‖ ^ 2) A) (hB : HasSum (fun z => wt z * ‖g z‖ ^ 2) B) :
    ∃ v : ℝ, HasSum (fun z => wt z * (f z * (starRingEnd ℂ) (g z)).re) v ∧ |v| ≤ η * A + B / (4 * η) := by
  have hpt : ∀ z, |wt z * (f z * (starRingEnd ℂ) (g z)).re| ≤
      wt z * (η * ‖f z‖ ^ 2 + ‖g z‖ ^ 2 / (4 * η)) := by
    intro z
    rw [abs_mul, abs_of_nonneg (hwt z)]
    apply mul_le_mul_of_nonneg_left _ (hwt z)
    calc |(f z * (starRingEnd ℂ) (g z)).re| ≤ ‖f z * (starRingEnd ℂ) (g z)‖ := Complex.abs_re_le_norm _
      _ = ‖f z‖ * ‖g z‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ _ := DiagAux.amgm_pt hη _ _
  have hS : HasSum (fun z => wt z * (η * ‖f z‖ ^ 2 + ‖g z‖ ^ 2 / (4 * η))) (η * A + B / (4 * η)) := by
    refine ((hA.mul_left η).add (hB.div_const (4 * η))).congr_fun fun z => ?_
    ring
  have hsum : Summable (fun z => wt z * (f z * (starRingEnd ℂ) (g z)).re) :=
    Summable.of_norm_bounded hS.summable (fun z => by rw [Real.norm_eq_abs]; exact hpt z)
  refine ⟨_, hsum.hasSum, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := hasSum_le (fun z => neg_le_of_abs_le (hpt z)) hS.neg hsum.hasSum
    linarith
  · exact hasSum_le (fun z => le_of_abs_le (hpt z)) hsum.hasSum hS

namespace DiagAux

end DiagAux

end D9
end
end Src_D9_Diagonal

section Src_D9_Long_Rows

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

def sumRowsG (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (row : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Krange y T, ∑ n ∈ S, ((PrincipalBand.mollifier F (Real.log T) k * c n : ℝ) : ℂ) * row k n

def recipRow (w : BHB.Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  ((T : ℂ) * w.k 0) * (((∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)

theorem bcoefP_eq_mollifier {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    bcoefP taper78 θ T k = PrincipalBand.mollifier (PrincipalBand.taper (39/50)) (Real.log T) k := by
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk
  have ht₀ : 0 < T := by linarith
  have ht : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hθ : θ ≠ 0 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  have hid : Real.log (ymol θ T / k) / Real.log (ymol θ T) = 1 - Real.log k / Real.log T / θ := by
    rw [ymol, Real.log_div (Real.rpow_pos_of_pos ht₀ _).ne' hk₁.ne', Real.log_rpow ht₀]
    field_simp
  rw [PrincipalBand.mollifier, bcoefP, hid, PrincipalBand.taper, taper78]
  congr 1
  simp only [PrincipalBand.theta, θ, ShortProbe.RealResidual.lengthExponent]
  ring

namespace L1

abbrev Fm : ℝ → ℝ := PrincipalBand.taper (39/50)

theorem abs_mollifier_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |PrincipalBand.mollifier Fm (Real.log T) k| ≤ 1 := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp hk₂
    rwa [ymol] at h
  have h₀ : 0 ≤ Real.log k / Real.log T := div_nonneg (Real.log_natCast_nonneg k) hL.le
  have h₁ : Real.log k / Real.log T ≤ PrincipalBand.theta := by
    rw [div_le_iff₀ hL]
    have h := Real.log_le_log hk₀ hkT
    rw [Real.log_rpow hT₀] at h
    have he : PrincipalBand.theta = θ := by
      norm_num [PrincipalBand.theta, θ, ShortProbe.RealResidual.lengthExponent]
    rw [he]; linarith
  rw [PrincipalBand.mollifier, abs_mul]
  exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)) (abs_nonneg _)
    (PrincipalBand.taper_bound (by constructor <;> norm_num) _ ⟨h₀, h₁⟩)

theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |bcoefP taper78 θ T k| ≤ 1 := by
  rw [bcoefP_eq_mollifier hT (Finset.mem_Icc.mp hk).1]
  exact abs_mollifier_le hT hk

theorem sumRowsG_add (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n + r₂ k n) = sumRowsG F T y S c r₁ + sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_add, Finset.sum_add_distrib]

theorem sumRowsG_sub (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n - r₂ k n) = sumRowsG F T y S c r₁ - sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_sub, Finset.sum_sub_distrib]

theorem sumRowsG_neg (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => -r k n) = -sumRowsG F T y S c r := by
  simp only [sumRowsG, mul_neg, Finset.sum_neg_distrib]

theorem sumRowsG_congr (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) {r₁ r₂ : ℕ → ℕ → ℂ}
    (h : ∀ k ∈ Krange y T, ∀ n ∈ S, r₁ k n = r₂ k n) :
    sumRowsG F T y S c r₁ = sumRowsG F T y S c r₂ :=
  Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => by rw [h k hk n hn]

theorem norm_sumRowsG_le (D : GData) {T : ℝ} (hT : 2 ≤ T) (r : ℕ → ℕ → ℂ) {g : ℕ → ℕ → ℝ}
    (hr : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ g k n) :
    ‖sumRowsG Fm T θ (D.S T) (D.v T) r‖ ≤ D.M * ∑ k ∈ Krange θ T, ∑ n ∈ D.S T, g k n := by
  have hT₁ : 1 < T := by linarith
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hm := abs_mollifier_le hT₁ hk
  have hv := D.hM.2 T hT n
  have hc : |PrincipalBand.mollifier Fm (Real.log T) k| * |D.v T n| ≤ D.M :=
    (mul_le_mul hm hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul hc (hr k hk n hn) (norm_nonneg _) D.hM.1

theorem sum_inv_S_le (D : GData) {T : ℝ} (hT : 2 ≤ T) :
    ∑ n ∈ D.S T, (1:ℝ) / n ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by
  have hS : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := by
    have h := D.hS T hT
    simpa only [Krange, ymol] using h
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
    (BHB.Arith.sum_Icc_one_div_le_one_add_log _)

theorem card_Krange_le {T : ℝ} (hT : 0 < T) : ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  simp only [Krange, ymol, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_pos_of_pos hT _).le

theorem n_le_rpow (D : GData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : (n:ℝ) ≤ T ^ D.h := by
  have h := (Finset.mem_Icc.mp (D.hS T hT hn)).2
  have h' := (Nat.le_floor_iff (by unfold ymol; positivity)).mp h
  rwa [ymol] at h'

theorem one_le_n (D : GData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n :=
  (Finset.mem_Icc.mp (D.hS T hT hn)).1

theorem k_lt_n {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : k ∈ Krange θ T) (hn : T ^ θ < (n:ℝ)) : k < n := by
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp (Finset.mem_Icc.mp hk).2
    rwa [ymol] at h
  exact_mod_cast hkT.trans_lt hn

theorem log_floor_le (D : GData) {T : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ Real.log T) :
    1 + Real.log ⌊T ^ D.h⌋₊ ≤ 2 * Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hMT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T := (Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hT D.hh₁.le).trans_eq (Real.rpow_one T))
  by_cases hm : ⌊T ^ D.h⌋₊ = 0
  · rw [hm, Nat.cast_zero, Real.log_zero]; linarith
  · have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hMT
    linarith

theorem band_boundG (D : GData) {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) (r : ℕ → ℕ → ℂ)
    (hr : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ B / n) :
    ‖sumRowsG Fm T θ (D.S T) (D.v T) r‖ ≤ T ^ θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
  have hT₀ : 0 < T := by linarith
  apply (norm_sumRowsG_le D hT r hr).trans
  have hin : ∀ k ∈ Krange θ T, ∑ n ∈ D.S T, B / (n:ℝ) ≤ B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
    intro k _
    simp_rw [div_eq_mul_one_div B]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_S_le D hT) hB
  have hlog : 0 ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊]
  calc D.M * ∑ k ∈ Krange θ T, ∑ n ∈ D.S T, B / (n:ℝ)
      ≤ D.M * ∑ _k ∈ Krange θ T, B * (1 + Real.log ⌊T ^ D.h⌋₊) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hin) D.hM.1
    _ = D.M * ((Krange θ T).card * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.M * (T ^ θ * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        gcongr
        · exact D.hM.1
        · exact card_Krange_le hT₀
    _ = _ := by ring

theorem sumRowsG_recip (w : BHB.Weight) {T : ℝ} (hT : 1 < T) (D : GData) :
    sumRowsG Fm T θ (D.S T) (D.v T) (recipRow w T) = D.Forw w T := by
  let A : ℂ := (T : ℂ) * w.k 0
  let f : ℕ → ℕ → ℕ → ℝ := fun k m n => if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0
  have hterm : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T,
      ((PrincipalBand.mollifier Fm (Real.log T) k * D.v T n : ℝ) : ℂ) * recipRow w T k n =
        A * ((D.v T n / n * ∑ m ∈ Mrange (Xtr T),
          (if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0) : ℝ) : ℂ) := by
    intro k hk n _
    have hb := bcoefP_eq_mollifier hT (Finset.mem_Icc.mp hk).1
    have hs : (∑ m ∈ Mrange (Xtr T),
        (if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)) =
        bcoefP taper78 θ T k * ∑ m ∈ Mrange (Xtr T), f k m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      split_ifs <;> ring
    rw [hs, ← hb]
    unfold recipRow
    simp only [f]
    push_cast
    ring
  unfold GData.Forw
  rw [sumRowsG, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => hterm k hk n hn]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  unfold forwCoef
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

end L1

end D9
end
end Src_D9_Long_Rows

section Src_D9_Long_Explicit

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace L1

def kernel (w : BHB.Weight) (T : ℝ) (m k p n : ℕ) : ℂ :=
  ((1/Real.sqrt ((m:ℝ)*k*(n*p:ℕ)):ℝ):ℂ)*((T:ℂ)*w.k (T*Real.log ((m:ℝ)*k/(n*p:ℕ))))

theorem summable_kernel (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {m k p : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hp : 0 < p) : Summable (fun n : ℕ => (Λ n:ℂ) * kernel w T m k p n) := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  apply summable_of_ne_finset_zero (s:=Finset.range (⌊(m:ℝ)*k*Real.exp (w.kappa/T)⌋₊+1))
  intro n hn
  rw [Finset.mem_range,not_lt] at hn
  have he : (m:ℝ)*k*Real.exp (w.kappa/T) < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
    (by exact_mod_cast hn.trans (Nat.le_mul_of_pos_right n hp))
  have hnp : (0:ℝ) < (n*p:ℕ) := lt_trans (by positivity) he
  have hz : w.k (T*Real.log ((m:ℝ)*k/(n*p:ℕ)))=0 := by
    apply PO.bump_log_eq_zero (Bump.ofWeight w) hT (by positivity) (Or.inl ?_)
    rw [div_lt_iff₀ hnp,Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _),mul_comm]
    exact he
  simp only [kernel,hz,mul_zero]

theorem m_sum (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    ∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m:ℂ)*∑' n : ℕ, (Λ n:ℂ)*kernel w T m k p n =
      ReflectedExplicit.poissonRow w T k p := by
  have hT₀ := zero_lt_one.trans_le hT
  have hX := Xtr_pos hT₀
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  apply PO.sum_tsum_poisson_split
  · intro m hm
    exact summable_kernel w hT₀ (Finset.mem_Icc.mp hm).1 hk hp
  · intro n hn
    have hn₀ : 0 < n := Nat.pos_of_ne_zero (fun he => by subst n; simp at hn)
    exact S1main_inner w hT hk (Nat.mul_pos hn₀ hp)
  · refine ⟨⌊2*Real.exp (w.kappa/T)*(k*Xtr T)⌋₊,fun n hn j => ?_⟩
    have he : 2*Real.exp (w.kappa/T)*(k*Xtr T) < (n*p:ℕ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast hn.trans_le (Nat.le_mul_of_pos_right n hp))
    have hz : Iex w.k T (Real.log (((n*p:ℕ):ℝ)/k)) (((n*p:ℕ):ℝ)/(k*Xtr T))
        (2*Real.pi*j*(n*p:ℕ)/(k*T))=0 := by
      apply Iex_eq_zero (Bump.ofWeight w) hT₀ ?_ _ _
      exact (le_div_iff₀ (by positivity)).mpr he.le
    unfold Iterm1; rw [hz,mul_zero]

theorem recip_vanish (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {k m n ℓ : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 0 < n) (hgap : w.kappa * ((n:ℝ) + 1) < T) (hℓ : 0 < ℓ) (hne : m * k * ℓ ≠ n) :
    Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) = 0 := by
  have hi := FejerPrimeMoments.integer_gap hn (Nat.mul_pos (Nat.mul_pos hm hk) hℓ) hne.symm
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm hk
  have hl' : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hid : Real.log ℓ + Real.log ((m:ℝ) * k / n) = Real.log (m * k * ℓ : ℕ) - Real.log n := by
    push_cast
    rw [Real.log_mul hmk.ne' hl'.ne', Real.log_div hmk.ne' hn'.ne']; ring
  rw [Fpk, TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
  rw [abs_mul, abs_of_pos hT, hid, abs_sub_comm]
  have hg : w.kappa < T / ((n:ℝ) + 1) := (lt_div_iff₀ (by positivity)).mpr hgap
  exact hg.trans_le (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi hT.le)

theorem recip_m (w : BHB.Weight) {T : ℝ} (hT : 0 < T) {k m n : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 0 < n) (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    HasSum (fun ℓ : ℕ => ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)))
      (((T : ℂ) * w.k 0) *
        (((if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)) := by
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : ∀ ℓ : ℕ, m * k * ℓ ≠ n → ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)) = 0 := by
    intro ℓ hne
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · rw [recip_vanish w hT hk hm hn hgap hℓ hne]; simp
  by_cases hd : m * k ∣ n
  · obtain ⟨ℓ, hℓ⟩ := hd
    have hℓ₀ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · omega
      · exact h
    have hl' : 0 < (ℓ:ℝ) := by exact_mod_cast hℓ₀
    have hnr : (n:ℝ) = (m:ℝ) * k * ℓ := by exact_mod_cast hℓ
    have hdiv : n / (m * k) = ℓ := by rw [hℓ, Nat.mul_div_cancel_left _ (Nat.mul_pos hm hk)]
    rw [if_pos ⟨ℓ, hℓ⟩, hdiv]
    have hF : Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) = (T:ℂ) * w.k 0 := by
      have h0 : Real.log ℓ + Real.log ((m:ℝ) * k / n) = 0 := by
        rw [hnr, Real.log_div hmk.ne' (by positivity), Real.log_mul hmk.ne' hl'.ne']; ring
      rw [Fpk, h0, mul_zero]
    have hsq : Real.sqrt ((m:ℝ) * k * n) * Real.sqrt ℓ = n := by
      rw [← Real.sqrt_mul (by positivity), show (m:ℝ) * k * n * ℓ = n * n by rw [hnr]; ring,
        Real.sqrt_mul_self hn'.le]
    have hval : ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) * ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) =
        ((dco (Xtr T) m * Λ ℓ / n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, hsq]
    have hs := hasSum_single (f := fun ℓ : ℕ => ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))) ℓ
      (fun ℓ' hne => hz ℓ' (fun he => hne (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hk)
        (he.trans hℓ))))
    convert hs using 1
    rw [hF]
    linear_combination (-((T:ℂ) * w.k 0)) * hval
  · rw [if_neg hd, zero_div, Complex.ofReal_zero, mul_zero]
    have hall : (fun ℓ : ℕ => ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))) = fun _ => 0 :=
      funext fun ℓ => hz ℓ (fun he => hd ⟨ℓ, he.symm⟩)
    rw [hall]
    exact hasSum_zero

theorem side_rowG (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    ∑ m ∈ Mrange (Xtr T), ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      Pside w T ((m:ℝ) * k / n) = ReflectedExplicit.poissonRow w T k n + recipRow w T k n := by
  have hT₀ := zero_lt_one.trans_le hT
  rw [← m_sum w hT hk hn]
  unfold recipRow
  rw [Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (Finset.mem_Icc.mp hm).1
  have hmk : 0 < (m:ℝ) * k := by exact_mod_cast Nat.mul_pos hm' hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr := recip_m w hT₀ hk hm' hn hgap
  have hd := (summable_kernel w hT₀ hm' hk hn).mul_left (dco (Xtr T) m : ℂ)
  have hterm : ∀ ℓ : ℕ, ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
      (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * (Fpk w T ((m:ℝ) * k / n) (Real.log ℓ) +
        Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ))) =
      (dco (Xtr T) m : ℂ) * ((Λ ℓ : ℂ) * kernel w T m k n ℓ) +
      ((dco (Xtr T) m / Real.sqrt ((m:ℝ) * k * n) : ℝ) : ℂ) *
        (((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    have hl₀ : (0:ℝ) < ℓ := by exact_mod_cast hℓ
    have harg : -Real.log ℓ + Real.log ((m:ℝ)*k/n) = Real.log ((m:ℝ)*k/(ℓ*n:ℕ)) := by
      push_cast
      rw [Real.log_div hmk.ne' hn'.ne', Real.log_div hmk.ne' (mul_pos hl₀ hn').ne',
        Real.log_mul hl₀.ne' hn'.ne']
      ring
    have hk2 : Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ) =
        (T:ℂ) * w.k (T * Real.log ((m:ℝ)*k/(ℓ*n:ℕ))) := by
      rw [Fpk, harg]
    rw [hk2]
    simp only [kernel, Nat.cast_mul]
    rw [show (m:ℝ)*k*(ℓ*n) = ((m:ℝ)*k*n)*ℓ by ring, Real.sqrt_mul (mul_pos hmk hn').le]
    push_cast; ring
  unfold Pside
  conv_lhs => rw [← tsum_mul_left]
  rw [tsum_congr hterm, (hd.hasSum.add hr).tsum_eq, tsum_mul_left]

end L1

theorem zero_rowG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hgap : w.kappa * ((n : ℝ) + 1) < T) :
    -ReflectedExplicit.zeroRow w T k n = ReflectedExplicit.poissonRow w T k n + recipRow w T k n
      - ReflectedExplicit.poleRow w T k n - ReflectedExplicit.gammaRow w T k n := by
  rw [← L1.side_rowG w hT hk hn hgap]
  unfold ReflectedExplicit.zeroRow ReflectedExplicit.poleRow ReflectedExplicit.gammaRow
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : 0 < (m:ℝ)*k := by exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hm).1 hk
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Kx_eq hRH w (zero_lt_one.trans_le hT) (div_pos hmk hp'), Real.sqrt_div hmk.le,
    Real.sqrt_mul hmk.le]
  have hs : (Real.sqrt ((m:ℝ)*k):ℂ)^2 = (m:ℂ)*k := by exact_mod_cast Real.sq_sqrt hmk.le
  have ht : (Real.sqrt (n:ℝ):ℂ)^2 = (n:ℂ) := by exact_mod_cast Real.sq_sqrt hp'.le
  have h₁ : (Real.sqrt ((m:ℝ)*k):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hmk).ne'
  have h₂ : (Real.sqrt (n:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp').ne'
  push_cast
  rw [← hs, ← ht]
  field_simp
  ring

theorem trace_identityG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) (D : GData) :
    zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) =
      sumRowsG (PrincipalBand.taper (39/50)) T θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) := by
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  let K := Krange θ T
  let P := D.S T
  let Dm := Mrange (Xtr T)
  let S := K ×ˢ (P ×ˢ Dm)
  let a := bcoefP taper78 θ T
  let b := D.v T
  let c := dco (Xtr T)
  let coef (i : ℕ × ℕ × ℕ) := ((a i.1*b i.2.1*c i.2.2 : ℝ):ℂ)
  let atom (i : ℕ × ℕ × ℕ) (s : ℂ) := ((i.2.2*i.1:ℕ):ℂ)^(-s)*(starRingEnd ℂ) ((i.2.1:ℂ)^(-s))
  have hfun : (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) =
      fun s => ∑ i ∈ S, coef i*atom i s := by
    funext s
    unfold Dtr BmolP GData.V dirPoly
    simp only [map_sum,map_mul,Complex.conj_ofReal]
    change (∑ m ∈ Dm, (c m:ℂ)*(m:ℂ)^(-s))*(∑ k ∈ K,(a k:ℂ)*(k:ℂ)^(-s))*
      (∑ p ∈ P,(b p:ℂ)*(starRingEnd ℂ) ((p:ℂ)^(-s)))=_
    rw [mul_assoc,mul_comm,Finset.sum_mul_sum,Finset.sum_mul]
    dsimp only [S]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [coef,atom]
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    push_cast; ring
  have hpos (i : ℕ × ℕ × ℕ) (hi : i ∈ S) : 1 ≤ i.2.2*i.1 ∧ 1 ≤ i.2.1 := by
    obtain ⟨hk,hp,hm⟩ := Finset.mem_product.mp hi |>.imp_right Finset.mem_product.mp
    exact ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp (D.hS T hT hp)).1⟩
  rw [hfun,S1Aux.zsum_finset_sum w.h T S coef atom (fun i hi =>
    (zsum_cpow_mul_conj hRH w hT₀ (hpos i hi).1 (hpos i hi).2).1)]
  dsimp only [S]
  rw [Finset.sum_product]
  unfold sumRowsG
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  unfold ReflectedExplicit.zeroRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hi : (k,p,m) ∈ S := Finset.mem_product.mpr ⟨hk,Finset.mem_product.mpr ⟨hp,hm⟩⟩
  dsimp only [atom]
  rw [(zsum_cpow_mul_conj hRH w hT₀ (hpos _ hi).1 (hpos _ hi).2).2,
    ← bcoefP_eq_mollifier hT₁ (Finset.mem_Icc.mp hk).1]
  dsimp only [coef,a,b,c]
  push_cast; ring

end D9
end
end Src_D9_Long_Explicit

section Src_D9_Long_Reduction

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace L1

theorem θ_lt_half : θ < 1/2 := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
theorem θ_pos : 0 < θ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

theorem norm5 (a b c d e : ℂ) : ‖a + b + c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a + b + c - d) e
  have h2 := norm_sub_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

theorem zv_add_zd (hRH : RiemannHypothesis) (w : BHB.Weight) (D : GData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖D.ZV w T +
      zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))‖ ≤ C * T := by
  obtain ⟨C,hC,hc⟩ := ReflectedDerivative.perturbation hRH w
  obtain ⟨Bz,hBz⟩ := norm_deriv_zeta_le
  refine ⟨C * (4 * D.M), ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  have hM := D.hM.1
  have hMT : 0 ≤ 4 * D.M * T := mul_nonneg (mul_nonneg (by norm_num) hM) hT₀.le
  let V : ℂ → ℂ := fun s => BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)
  have hv : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ 4 * D.M * T := by
    intro ρ
    have hb := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le zero_le_one (subset_refl (Krange θ T))
      (bcoefP taper78 θ T) (fun k hk => abs_bcoef_le hT₁ hk) (ρ:ℂ).im
    have hvv := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le hM (D.hS T hT)
      (D.v T) (fun n _ => D.hM.2 T hT n) (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at hb hvv
    change ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (dirPoly (D.S T) (D.v T) ρ)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    unfold BmolP dirPoly
    apply (mul_le_mul hb hvv (norm_nonneg _) (by positivity)).trans
    have hex : T ^ (θ/2) * T ^ (D.h/2) ≤ T := by
      rw [← Real.rpow_add hT₀]
      have h₁ := D.hh₁
      have h₂ := θ_lt_half
      exact (Real.rpow_le_rpow_of_exponent_le hT₁.le (show θ/2 + D.h/2 ≤ 1 by linarith)).trans_eq
        (Real.rpow_one T)
    calc 2 * 1 * T ^ (θ/2) * (2 * D.M * T ^ (D.h/2)) = 4 * D.M * (T ^ (θ/2) * T ^ (D.h/2)) := by ring
      _ ≤ 4 * D.M * T := mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num) hM)
  have hs : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (deriv riemannZeta ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => deriv riemannZeta s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := Bz * (4 * D.M * T)) 1
    intro ρ
    have h := hBz (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at h
    rw [mul_assoc, norm_mul, pow_one]
    exact (mul_le_mul h (hv ρ) (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)
  have hd : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (Dtr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (4 * D.M * T)) 0
    intro ρ
    rw [mul_assoc, norm_mul, pow_zero, mul_one]
    exact mul_le_mul (S1Aux.norm_Dtr_le _ (S1Aux.zero_re hRH ρ)) (hv ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  have heq : D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) =
      zsum w.h T (fun s => (deriv riemannZeta s + Dtr (Xtr T) s) * V s) := by
    unfold GData.ZV Zcross zsum
    rw [← hs.tsum_add hd]
    exact tsum_congr fun ρ => by simp only [V]; ring
  rw [heq]
  exact (hc hT hMT V hv).trans_eq (by ring)

theorem gap_eventually (w : BHB.Weight) (D : GData) :
    ∀ᶠ T in atTop, ∀ n ∈ D.S T, w.kappa * ((n:ℝ) + 1) < T := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr D.hh₁)).eventually_gt_atTop (2*w.kappa)] with T hT hg
  intro n hn
  have hT₀ : 0 < T := by linarith
  have ht := Real.one_le_rpow (by linarith : (1:ℝ) ≤ T) D.hh.le
  have hp' := n_le_rpow D hT hn
  have h₁ : w.kappa*((n:ℝ)+1) ≤ T^D.h*(2*w.kappa) := by
    nlinarith only [mul_le_mul_of_nonneg_left hp' w.kappa_pos.le, mul_le_mul_of_nonneg_left ht w.kappa_pos.le]
  apply h₁.trans_lt ((mul_lt_mul_of_pos_left hg (Real.rpow_pos_of_pos hT₀ _)).trans_eq ?_)
  rw [← Real.rpow_add hT₀, add_sub_cancel, Real.rpow_one]

theorem zero_mode_boundG (w : BHB.Weight) (D : GData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)‖ ≤ C * T := by
  obtain ⟨C,T₀,hC,hZ⟩ := ReflectedPackets.zero_mode w
  refine ⟨98*C*D.M, ?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop 3 (sub_pos.mpr θ_lt_half)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, eventually_ge_atTop T₀, eventually_ge_atTop (2:ℝ),
    hslow, hlow] with T hsc ht hT2 hslow hlow
  obtain ⟨hL,_,_,hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hX := Xtr_pos hT₀
  have hM := D.hM.1
  let B := C*(Xtr T/T)*(1+Real.log (4*Xtr T))^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he := band_boundG D hT2 hB (ReflectedRemainder.zeroMode w T) (by
    intro k hk n hn
    have hz := hZ T ht k n (Finset.mem_Icc.mp hk).1 (k_lt_n hT₀ hk (hlow n hn)).le
    let f := fun ℓ : ℕ => (Λ ℓ:ℂ)*Iterm1 w T k (ℓ*n) 0
    have hf (ℓ : ℕ) : ‖f ℓ‖=(Λ ℓ:ℝ)*‖Iterm1 w T k (ℓ*n) 0‖ := by
      simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have H (N : Finset ℕ) : (∑ ℓ ∈ N, ‖f ℓ‖) ≤ B/n := by
      simp_rw [hf]
      exact (hz N).trans_eq (by dsimp [B]; ring)
    exact (norm_tsum_le_tsum_norm (summable_of_sum_le (fun ℓ => norm_nonneg (f ℓ)) H)).trans
      (Real.tsum_le_of_sum_le (fun ℓ => norm_nonneg (f ℓ)) H))
  have hxl : Xtr T/T=T^(1/2:ℝ) := by
    calc
      _ = T^(3/2:ℝ)/T^(1:ℝ) := by rw [Real.rpow_one,Xtr]
      _ = _ := by rw [← Real.rpow_sub hT₀]; norm_num
  have hlog₀ : 0 ≤ 1+Real.log (4*Xtr T) := by
    have h := Real.log_nonneg (show 1 ≤ 4*Xtr T by linarith [one_le_Xtr hT]); linarith
  have hlog : 1+Real.log (4*Xtr T) ≤ 7*L := by
    rw [Xtr,Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hT₀ _).ne',Real.log_rpow hT₀]
    dsimp only [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hMlog := log_floor_le D hT hL
  have hs : L^3 ≤ T^(1/2-θ) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,
      Real.rpow_ofNat,abs_of_nonneg (show 0 ≤ (Real.log T)^3 by positivity),L] using hslow
  have hpow : T^θ*T^(1/2:ℝ)*T^(1/2-θ)=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show θ+1/2+(1/2-θ)=1 by ring,Real.rpow_one]
  have hq := pow_le_pow_left₀ hlog₀ hlog 2
  apply he.trans
  dsimp only [B]; rw [hxl]
  have hθp : 0 < T ^ θ := Real.rpow_pos_of_pos hT₀ _
  have hhp : 0 < T ^ (1/2:ℝ) := Real.rpow_pos_of_pos hT₀ _
  calc T ^ θ * D.M * (C * T ^ (1/2:ℝ) * (1 + Real.log (4 * Xtr T)) ^ 2) * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ θ * D.M * (C * T ^ (1/2:ℝ) * (7 * L) ^ 2) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
          (mul_nonneg hθp.le hM)) hMlog (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (98*C*D.M*(T^θ*T^(1/2:ℝ)))*L^3 := by ring
    _ ≤ (98*C*D.M*(T^θ*T^(1/2:ℝ)))*T^(1/2-θ) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = 98*C*D.M*T := by rw [mul_assoc (98*C*D.M), hpow]

theorem linear_boundG (w : BHB.Weight) (D : GData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
        sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T)‖ ≤ C * T := by
  let ε := (1/2-θ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [θ_lt_half]
  have hε' : ε ≤ 1/2 := by dsimp [ε]; linarith [θ_pos]
  obtain ⟨C,T₀,hC,hE⟩ := ReflectedLinear.row_error w hε hε'
  refine ⟨4*C*D.M, ?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop 3 hε).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, eventually_ge_atTop T₀, eventually_ge_atTop (2:ℝ),
    hslow, hlow] with T hsc ht hT2 hslow hlow
  obtain ⟨hL,hMX,_,hT₀⟩ := hsc
  let L := Real.log T
  let B := 2*C*T^(1/2+ε)*L^2
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hM := D.hM.1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hx : 2*T^D.h ≤ T := by
    rw [PrincipalBand.heightScale,Real.exp_log hT₀] at hMX
    have he := (le_div_iff₀ (by positivity)).mp hMX
    nlinarith only [he,mul_le_mul_of_nonneg_left Real.pi_gt_three.le (Real.rpow_pos_of_pos hT₀ D.h).le,
      (Real.rpow_pos_of_pos hT₀ D.h).le]
  have he := band_boundG D hT2 hB
    (fun k n => ReflectedRemainder.otherModes w T k n - ReflectedLinear.linearRow w T k n) (by
    intro k hk n hn
    have hk₁ := (Finset.mem_Icc.mp hk).1
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk₁
    have hkp := (k_lt_n hT₀ hk (hlow n hn)).le
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hk₁.trans hkp
    have hpM := n_le_rpow D hT2 hn
    have hS : 2 ≤ (k:ℝ)*T/n := (le_div_iff₀ hp').mpr (by
      nlinarith only [hx,hpM,mul_le_mul_of_nonneg_right hk' hT₀.le])
    let S := (k:ℝ)*T/n
    have hs₀ : 0 < S := by dsimp [S]; positivity
    have hsT : S ≤ T := (div_le_iff₀ hp').mpr (by
      have hh : (k:ℝ) ≤ n := by exact_mod_cast hkp
      nlinarith only [mul_le_mul_of_nonneg_right hh hT₀.le])
    have hlog := Real.log_le_log hs₀ hsT
    have hS₀ : 0 ≤ Real.log S := Real.log_nonneg (by dsimp only [S]; linarith)
    have hpT : (n:ℝ) ≤ T := by linarith [Real.rpow_pos_of_pos hT₀ D.h]
    have hz := hE T ht k n hk₁ hkp hpT hS
    change ‖_‖ ≤ C/k*T^(-(1/2):ℝ)*(1+L)*S^(1+ε)*Real.log S at hz
    have hSp : S^(1+ε) ≤ S*T^ε := by rw [Real.rpow_add hs₀,Real.rpow_one]; gcongr
    have hfac : T^(-(1/2):ℝ)*T*T^ε=T^(1/2+ε) := by
      calc
        _ = T^(-(1/2):ℝ)*T^(1:ℝ)*T^ε := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀]; congr 1; ring
    apply hz.trans
    apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (show 1+L ≤ 2*L by dsimp [L]; linarith)
      (by positivity : 0 ≤ C/k*T^(-(1/2):ℝ))) hSp (by positivity) (by positivity)) hlog hS₀
        (by positivity)).trans_eq
    dsimp only [B,S]; rw [← hfac]; field_simp; ring)
  rw [← sumRowsG_sub]
  apply he.trans
  have hMlog := log_floor_le D hT hL
  have hs : L^3 ≤ T^ε := by
    simpa only [Real.norm_eq_abs,Real.rpow_ofNat,abs_of_nonneg (show 0 ≤ (Real.log T)^3 by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,L] using hslow
  have hpow : T^θ*T^(1/2+ε)*T^ε=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show θ+(1/2+ε)+ε=1 by dsimp [ε]; ring,Real.rpow_one]
  have hθp : 0 < T ^ θ := Real.rpow_pos_of_pos hT₀ _
  apply (mul_le_mul_of_nonneg_left hMlog (mul_nonneg (mul_nonneg hθp.le hM) hB)).trans
  calc
    _ = (4*C*D.M*(T^θ*T^(1/2+ε)))*L^3 := by dsimp [B]; ring
    _ ≤ (4*C*D.M*(T^θ*T^(1/2+ε)))*T^ε :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = _ := by rw [mul_assoc (4*C*D.M),hpow]

theorem pole_boundG (w : BHB.Weight) (D : GData) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)‖ ≤ C * T * Real.log T := by
  obtain ⟨Dc, T₀, hD⟩ := norm_Hc_le w
  refine ⟨36 * D.M * |Dc|, ?_⟩
  have h₁ := (isLittleO_log_rpow_atTop (sub_pos.mpr θ_lt_half)).bound zero_lt_one
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, h₁, h₂, eventually_ge_atTop T₀,
    eventually_ge_atTop (2:ℝ)] with T hsc h₁ h₂ ht hT2
  obtain ⟨hL, _, _, hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT1 : 1 ≤ T := by linarith
  have hM := D.hM.1
  have hp (a : ℝ) := Real.rpow_pos_of_pos hT₀ a
  have hL₁ : L ≤ T ^ (1/2 - θ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL₀.le, abs_of_pos (hp _), one_mul, L] using h₁
  have hL₂ : L ≤ T ^ (1/2:ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL₀.le, abs_of_pos (hp _), one_mul, L] using h₂
  let N := ⌊2 * Xtr T⌋₊
  have hN : (N:ℝ) ≤ 2 * T ^ (3/2:ℝ) := Nat.floor_le (by unfold Xtr; positivity)
  have hNlog : 1 + Real.log N ≤ 4 * L := by
    by_cases hn : N = 0
    · rw [hn, Nat.cast_zero, Real.log_zero]; dsimp [L]; linarith
    · have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hN
      rw [Real.log_mul (by norm_num) (hp _).ne', Real.log_rpow hT₀] at h
      dsimp [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hdco : ∀ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 3 * L :=
    fun m hm => (dco_le_log_two_mul (Xtr_pos hT₀).le hm).trans (S1Aux.log_two_Xtr_le hT2)
  have hDc : ‖Hc w (Complex.I / (2 * T))‖ ≤ |Dc| / T ∧ ‖Hc w (-Complex.I / (2 * T))‖ ≤ |Dc| / T := by
    have hd := div_le_div_of_nonneg_right (le_abs_self Dc) hT₀.le
    exact ⟨(hD T ht).1.trans hd, (hD T ht).2.trans hd⟩
  let B := 3 * L * (|Dc| / T) * (N + T * (1 + Real.log N))
  have hB : 0 ≤ B := by
    have : 0 ≤ 1 + Real.log N := by positivity [Real.log_natCast_nonneg N]
    dsimp [B]; positivity
  have hrow : ∀ k ∈ Krange θ T, ∀ n ∈ D.S T, ‖ReflectedExplicit.poleRow w T k n‖ ≤ B / n := by
    intro k hk n hn
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast one_le_n D hT2 hn
    have hn0 : (0:ℝ) < n := by linarith
    have hnT : (n:ℝ) ≤ T := (n_le_rpow D hT2 hn).trans
      ((Real.rpow_le_rpow_of_exponent_le hT1 D.hh₁.le).trans_eq (Real.rpow_one T))
    have hterm : ∀ m ∈ Mrange (Xtr T), ‖(dco (Xtr T) m : ℂ) * (Hc w (Complex.I/(2*T))/(n:ℂ) +
        Hc w (-Complex.I/(2*T))/((m:ℂ)*k))‖ ≤ 3 * L * ((|Dc| / T) * ((1 + T * (1/(m:ℝ))) / n)) := by
      intro m hm
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg _ _)]
      apply mul_le_mul (hdco m hm) _ (norm_nonneg _) (by positivity)
      apply (norm_add_le _ _).trans
      rw [norm_div, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have e1 : ‖Hc w (Complex.I/(2*T))‖ / n ≤ |Dc| / T * (1/n) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hDc.1 hn0.le
      have e2 : ‖Hc w (-Complex.I/(2*T))‖ / (m * k) ≤ |Dc| / T * (T * (1/m) / n) := by
        have hmk : (m:ℝ) ≤ m * k := le_mul_of_one_le_right (by linarith) hk1
        calc ‖Hc w (-Complex.I/(2*T))‖ / (m * k) ≤ (|Dc| / T) / m :=
              div_le_div₀ (by positivity) hDc.2 (by linarith) hmk
          _ ≤ |Dc| / T * (T * (1/m) / n) := by
              rw [div_eq_mul_one_div (|Dc| / T)]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ hn0]
              calc 1 / (m:ℝ) * n ≤ 1 / m * T := mul_le_mul_of_nonneg_left hnT (by positivity)
                _ = T * (1 / m) := by ring
      calc ‖Hc w (Complex.I/(2*T))‖ / n + ‖Hc w (-Complex.I/(2*T))‖ / (m * k)
          ≤ |Dc| / T * (1/n) + |Dc| / T * (T * (1/m) / n) := add_le_add e1 e2
        _ = |Dc| / T * ((1 + T * (1/(m:ℝ))) / n) := by ring
    unfold ReflectedExplicit.poleRow
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum hterm).trans
    have hsum1 : (∑ m ∈ Mrange (Xtr T), (1:ℝ)) = N := by simp [Mrange, N]
    have hsum2 : (∑ m ∈ Mrange (Xtr T), 1/(m:ℝ)) ≤ 1 + Real.log N :=
      BHB.Arith.sum_Icc_one_div_le_one_add_log N
    have hre : ∀ m : ℕ, 3 * L * ((|Dc| / T) * ((1 + T * (1/(m:ℝ))) / n)) =
        (3 * L * (|Dc| / T) / n) * (1 + T * (1/(m:ℝ))) := fun m => by ring
    simp_rw [hre]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
    calc 3 * L * (|Dc| / T) / n * (N + T * ∑ m ∈ Mrange (Xtr T), 1/(m:ℝ))
        ≤ 3 * L * (|Dc| / T) / n * (N + T * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hsum2 hT₀.le])
            (by positivity)
      _ = B / n := by dsimp only [B]; ring
  apply (band_boundG D hT2 hB _ hrow).trans
  have hMlog := log_floor_le D hT1 hL
  have hB' : B ≤ 18 * |Dc| * L * T ^ (1/2:ℝ) := by
    have h32 : T ^ (3/2:ℝ) = T * T ^ (1/2:ℝ) := by
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hT₀, Real.rpow_one]
    have hin : (N:ℝ) + T * (1 + Real.log N) ≤ T * (6 * T ^ (1/2:ℝ)) := by
      have := mul_le_mul_of_nonneg_left hNlog hT₀.le
      nlinarith [mul_le_mul_of_nonneg_left hL₂ hT₀.le]
    dsimp only [B]
    calc 3 * L * (|Dc| / T) * (N + T * (1 + Real.log N)) ≤ 3 * L * (|Dc| / T) * (T * (6 * T ^ (1/2:ℝ))) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 18 * |Dc| * L * T ^ (1/2:ℝ) := by field_simp; ring
  have hθp : 0 < T ^ θ := hp θ
  have hpow : T ^ θ * T ^ (1/2:ℝ) * T ^ (1/2 - θ) = T := by
    rw [← Real.rpow_add hT₀, ← Real.rpow_add hT₀, show θ + 1/2 + (1/2 - θ) = 1 by ring, Real.rpow_one]
  calc T ^ θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ θ * D.M * (18 * |Dc| * L * T ^ (1/2:ℝ)) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB' (mul_nonneg hθp.le hM)) hMlog
          (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (36 * D.M * |Dc| * L * (T ^ θ * T ^ (1/2:ℝ))) * L := by ring
    _ ≤ (36 * D.M * |Dc| * L * (T ^ θ * T ^ (1/2:ℝ))) * T ^ (1/2 - θ) :=
        mul_le_mul_of_nonneg_left hL₁ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
          (abs_nonneg _)) hL₀.le) (by positivity))
    _ = 36 * D.M * |Dc| * T * L := by rw [mul_assoc (36 * D.M * |Dc| * L), hpow]; ring

theorem offSum_eq (w : BHB.Weight) (T : ℝ) (q : Finset ℕ) (a : ℕ → ℕ → ℕ → ℝ) :
    ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ q a = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      ∑ p ∈ q, if m*k=p then (0:ℂ) else (a k m p/Real.sqrt (((m*k:ℕ):ℝ)*p)) • Gam w T (((m*k:ℕ):ℝ)/p) :=
  rfl

theorem gamma_split (w : BHB.Weight) (D : GData) {T : ℝ} (hT : 1 < T) :
    sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) = D.Gdiag w T +
      ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
        (fun k m n => bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n) := by
  have hlhs : sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) =
      ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
        ((if m * k = n then Gam w T 1 *
            ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ) else 0) +
         (if m*k=n then (0:ℂ) else ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n) /
            Real.sqrt (((m*k:ℕ):ℝ)*n)) • Gam w T (((m*k:ℕ):ℝ)/n))) := by
    unfold sumRowsG ReflectedExplicit.gammaRow
    refine Finset.sum_congr rfl fun k hk => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
    rw [← bcoefP_eq_mollifier hT (Finset.mem_Icc.mp hk).1]
    have hmk : (0:ℝ) < (m:ℝ) * k := by
      exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1
    split_ifs with he
    · have hn' : (n:ℝ) = (m:ℝ) * k := by exact_mod_cast he.symm
      have h1 : (m:ℝ) * k / n = 1 := by rw [hn']; exact div_self hmk.ne'
      have h2 : Real.sqrt ((m:ℝ) * k * n) = n := by rw [hn']; exact Real.sqrt_mul_self hmk.le
      rw [h1, h2, add_zero]
      push_cast; ring
    · rw [zero_add, Complex.real_smul]
      push_cast; ring
  have hdiag : D.Gdiag w T = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
      (if m * k = n then Gam w T 1 * ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ)
        else 0) := by
    have hn : ∀ n : ℕ, D.v T n / n * diagCoef T n = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
        (if m * k = n then bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      intro n
      unfold diagCoef
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    have hswap : (∑ n ∈ D.S T, D.v T n / n * diagCoef T n) = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
        ∑ n ∈ D.S T, (if m * k = n then bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      rw [Finset.sum_congr rfl fun n _ => hn n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    unfold GData.Gdiag
    rw [hswap, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hlhs, hdiag, offSum_eq]
  simp only [Finset.sum_add_distrib]

theorem gamma_off_boundG (w : BHB.Weight) (D : GData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
      (fun k m n => bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n)‖ ≤ C * T * Real.log T := by
  obtain ⟨Dg,hD,hE⟩ := ReflectedGamma.off_sum w
  refine ⟨3*D.M*Dg*(16+144), ?_⟩
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr D.hh₁)).eventually_gt_atTop (2*w.kappa)
  have hslow := (isLittleO_log_rpow_atTop (sub_pos.mpr D.hh₁)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, hpow, hslow, eventually_ge_atTop (2:ℝ)]
    with T hsc hgap hslow hT
  obtain ⟨hL,hMX,hXT,hT₀⟩ := hsc
  have hM := D.hM.1
  let h := D.h
  let L := Real.log T
  let K := ⌊ymol θ T⌋₊
  let N := ⌊2*Xtr T⌋₊
  let M := ⌊T^h⌋₊
  let q := D.S T
  have hT₁ : 1 ≤ T := by linarith
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have ht : 1 ≤ T^h := Real.one_le_rpow hT₁ D.hh.le
  have hMt : (M:ℝ) ≤ T^h := Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le
  have hMT := hMt.trans (hMX.trans hXT)
  have hKT : (K:ℝ) ≤ T := (Nat.floor_le (by unfold ymol; positivity)).trans (by
    unfold ymol
    exact (Real.rpow_le_rpow_of_exponent_le hT₁
      (by norm_num [θ, ShortProbe.RealResidual.lengthExponent])).trans_eq (Real.rpow_one T))
  have hmul : T^h*T^(1-h)=T := by rw [← Real.rpow_add hT₀,add_sub_cancel,Real.rpow_one]
  have hg : w.kappa*(M+1)<T := by
    apply lt_of_le_of_lt (show w.kappa*(M+1) ≤ (T^h)*(2*w.kappa) by
      nlinarith only [mul_le_mul_of_nonneg_left hMt w.kappa_pos.le,mul_le_mul_of_nonneg_left ht w.kappa_pos.le])
    exact (mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hT₀ _)).trans_eq hmul
  have hpq : q ⊆ Finset.Icc 1 M := by simpa only [Krange, ymol] using D.hS T hT
  have ha : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ q,
      |bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n| ≤ 3*L*D.M := by
    intro k hk m hm n _
    rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
    have hb := abs_bcoef_le (by linarith) hk
    have hd := (dco_le_log_two_mul (Xtr_pos hT₀).le hm).trans (S1Aux.log_two_Xtr_le hT)
    have hv := D.hM.2 T hT n
    calc |bcoefP taper78 θ T k| * dco (Xtr T) m * |D.v T n| ≤ 1 * (3*L) * D.M :=
          mul_le_mul (mul_le_mul hb hd (dco_nonneg _ _) zero_le_one) hv (abs_nonneg _) (by positivity)
      _ = 3*L*D.M := by ring
  have hsum := hE T (3*L*D.M) K N M q _ hT (mul_nonneg (by positivity) hM) hg hpq ha
  have hN : (N:ℝ) ≤ 4*T^2 := by
    apply (Nat.floor_le (mul_nonneg (by norm_num) (Xtr_pos hT₀).le)).trans
    have hX : Xtr T ≤ T^2 := by
      rw [Xtr,← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
    nlinarith only [hX,sq_nonneg T]
  have hNs : Real.sqrt N ≤ 2*T := by
    apply (Real.sqrt_le_iff).mpr; exact ⟨by positivity,by nlinarith only [hN]⟩
  have hroot : Real.sqrt K*Real.sqrt M ≤ T := (mul_le_mul (Real.sqrt_le_sqrt hKT) (Real.sqrt_le_sqrt hMT)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hT₀.le)
  have hf : 8*Real.sqrt K*Real.sqrt N*Real.sqrt M/T ≤ 16*T := by
    rw [div_le_iff₀ hT₀]
    have hz := mul_le_mul hroot hNs (Real.sqrt_nonneg _) hT₀.le
    nlinarith only [hz]
  have hKlog : Real.log K ≤ L := by
    by_cases hk : K=0
    · rw [hk,Nat.cast_zero,Real.log_zero]; exact hL₀.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk) hKT
  have hLt : L ≤ T^(1-h) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hL₀.le,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,L]
      using hslow
  have hn : 18*(2*(M:ℝ))^2/T*(1+Real.log K) ≤ 144*T := by
    have hM2 : (M:ℝ)^2/T ≤ M := (div_le_iff₀ hT₀).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hMT (Nat.cast_nonneg (α:=ℝ) M)])
    have hML : (M:ℝ)*L ≤ T := (mul_le_mul hMt hLt hL₀.le (Real.rpow_pos_of_pos hT₀ _).le).trans_eq hmul
    calc
      _ = 72*((M:ℝ)^2/T)*(1+Real.log K) := by ring
      _ ≤ 72*M*(2*L) := mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by norm_num))
        (by dsimp [L] at *; linarith) (by positivity [Real.log_natCast_nonneg K]) (by positivity)
      _ ≤ _ := by nlinarith only [hML]
  exact hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add hf hn)
    (mul_nonneg (mul_nonneg (by positivity) hM) hD)).trans_eq (by ring))

theorem linear_rows (w : BHB.Weight) (D : GData) {T : ℝ} (hT : 2 ≤ T) :
    sumRowsG Fm T θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T) = D.LinVp w T := by
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 < T := by linarith
  unfold sumRowsG GData.LinVp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := one_le_n D hT hn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := (Finset.mem_Icc.mp hk).1
  rw [ReflectedArithmetic.divisor_row w hT₀ hk0 hn0, ← bcoefP_eq_mollifier hT₁ hk0]
  have hc : ∀ M : ℕ, ((BHB.MT.kap2 M - Real.log ((k:ℝ)/n) * Real.log M : ℝ) : ℂ) = (acoefV k n M : ℂ) := by
    intro M; rw [acoefV, ReflectedPackets.linear_coefficient hk0 hn0 M]
  simp_rw [hc]
  push_cast; ring

end L1

namespace GData
variable (D : GData)

theorem reduction_long (hRH : RiemannHypothesis) (w : BHB.Weight)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T * Real.log T := by
  obtain ⟨C₁, h₁⟩ := L1.zv_add_zd hRH w D
  obtain ⟨C₂, h₂⟩ := L1.zero_mode_boundG w D hlow
  obtain ⟨C₃, h₃⟩ := L1.linear_boundG w D hlow
  obtain ⟨C₄, h₄⟩ := L1.pole_boundG w D
  obtain ⟨C₅, h₅⟩ := L1.gamma_off_boundG w D
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄| + |C₅|, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄, h₅, L1.gap_eventually w D, eventually_ge_atTop (Real.exp 1)]
    with T h₁ h₂ h₃ h₄ h₅ hgap hT
  have hT₀ : 0 < T := (Real.exp_pos 1).trans_le hT
  have hL : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT₀).mpr hT
  have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hT1 : 1 < T := by linarith
  have hZD := trace_identityG hRH w hT2 D
  have hrows : -sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) =
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) +
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (recipRow w T) -
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T) -
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) := by
    rw [← L1.sumRowsG_neg, L1.sumRowsG_congr L1.Fm T θ (D.S T) (D.v T) (fun k hk n hn =>
      zero_rowG hRH w hT1.le (Finset.mem_Icc.mp hk).1 (L1.one_le_n D hT2 hn) (hgap n hn)),
      L1.sumRowsG_sub, L1.sumRowsG_sub, L1.sumRowsG_add]
  have hpois : sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) =
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T) +
      sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) :=
    L1.sumRowsG_add L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      (ReflectedRemainder.otherModes w T)
  have hrec := L1.sumRowsG_recip w hT1 D
  have hgam := L1.gamma_split w D hT1
  have hlin := L1.linear_rows w D hT2
  have key : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      (D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)))
      + sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      + (sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
          sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T))
      - sumRowsG L1.Fm T θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)
      - ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
          (fun k m n => bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n) := by
    linear_combination (-1:ℂ) * hZD + hrows + hpois + hrec - hgam + hlin
  rw [key]
  set L := Real.log T
  have e (C : ℝ) : C * T ≤ |C| * T * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hT₀.le).trans
      (le_mul_of_one_le_right (mul_nonneg (abs_nonneg C) hT₀.le) hL)
  have e' (C : ℝ) : C * T * L ≤ |C| * T * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hT₀.le) (by linarith)
  refine (L1.norm5 _ _ _ _ _).trans ?_
  have := add_le_add (add_le_add (add_le_add (add_le_add ((h₁).trans (e C₁)) ((h₂).trans (e C₂)))
    ((h₃).trans (e C₃))) ((h₄).trans (e' C₄))) ((h₅).trans (e' C₅))
  linarith

end GData

end D9
end
end Src_D9_Long_Reduction
