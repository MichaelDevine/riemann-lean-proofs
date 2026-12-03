/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer042
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPD_Short_Reduction

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : NData)

theorem norm_PoleV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV D w T‖ ≤ C * T ^ (1/2 + D.L.θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := (sums_k' D)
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
    have h0 : 0 ≤ Ck * T ^ D.L.θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 D.L.θ)
    linarith

  have hS : ‖PoleV D w T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m
        + |D.v T p| * (|bcoefP D.L.P D.L.θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT2 hp).1
    have hcc : |cc D T k m p| = |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m
            + |D.v T p| * (|bcoefP D.L.P D.L.θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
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
  have hbn1 : 0 ≤ ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.h * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.h ≤ T ^ (1 / 2 : ℝ) * T ^ D.L.θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.L.hθ])
    calc T ^ D.h * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV D w T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + D.L.θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring

end ShortRed

namespace NData
variable (D : NData)

theorem reduction_short (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1/2 - D.L.θ) / 8 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; linarith [D.L.hθ, D.L.hθ']
  have hη1 : η < 1 / 4 := by rw [hη]; linarith [D.L.hθ, D.L.hθ']
  have hθh : D.L.θ + D.h < 1 := by
    calc D.L.θ + D.h < 1 / 2 + 1 / 2 := add_lt_add D.L.hθ' hD
      _ = 1 := by norm_num
  have hU5 : 3/4 + (D.L.θ + D.h)/2 - 2 < 1 - η := by
    have h1 : (D.L.θ + D.h) / 2 < 1 := by rw [div_lt_one two_pos]; exact hθh.trans one_lt_two
    generalize (D.L.θ + D.h) / 2 = X at h1 ⊢
    linarith
  obtain ⟨C1, T1, h1⟩ := ShortRed.norm_PoleV_le D w hD
  obtain ⟨C2, T2, h2⟩ := ShortRed.norm_GoffV_le D w hD
  obtain ⟨C3, T3, h3⟩ := ShortRed.norm_J0V_le D w hD
  obtain ⟨C4, T4, h4⟩ := ShortRed.norm_JneV_sub_LsumV_le D w hD
  obtain ⟨C5, T5, h5⟩ := ShortRed.norm_Zp_le D hRH w
  obtain ⟨C6, T6, h6⟩ := ShortRed.norm_ZE_le D hRH w
  obtain ⟨T7, h7⟩ := ShortRed.PsV_eq D w hD
  obtain ⟨T8, h8⟩ := ShortRed.ReflV_eq D w
  obtain ⟨U1, u1⟩ := eventually_rpow_log_le (a := 1/2 + D.L.θ) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 1
  obtain ⟨U2, u2⟩ := eventually_rpow_log_le (a := 1/4) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 3
  obtain ⟨U3, u3⟩ := eventually_rpow_log_le (a := 1/2 + D.L.θ) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 2
  obtain ⟨U4, u4⟩ := eventually_rpow_log_le (a := 7/8 + D.L.θ/4) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 2
  obtain ⟨U5, u5⟩ := eventually_rpow_log_le (a := 3/4 + (D.L.θ + D.h)/2 - 2) (c := 1 - η) hU5 1
  have ev : ∀ᶠ T in atTop, 2 ≤ T ∧ ‖ShortRed.PoleV D w T‖ ≤ C1 * T ^ (1/2 + D.L.θ) * Real.log T ∧
      ‖ShortRed.GoffV D w T‖ ≤ C2 * T ^ (1/4 : ℝ) * Real.log T ^ 3 ∧
      ‖ShortRed.J0V D w T‖ ≤ C3 * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 ∧
      ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ C4 * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 ∧
      ‖ShortRed.Zp D w T‖ ≤ C5 * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T ∧ ‖ShortRed.ZE D w T‖ ≤ C6 ∧
      ShortRed.PsV D w T = ShortRed.ReflV D w T + D.Forw w T ∧
      ShortRed.ReflV D w T = ShortRed.J0V D w T + ShortRed.JneV D w T ∧
      T ^ (1/2 + D.L.θ) * Real.log T ^ 1 ≤ T ^ (1 - η) ∧ T ^ (1/4 : ℝ) * Real.log T ^ 3 ≤ T ^ (1 - η) ∧
      T ^ (1/2 + D.L.θ) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧ T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧
      T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T ^ 1 ≤ T ^ (1 - η) := by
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

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Reduction

section Src_Distinct67_WPD_Short_Main

namespace Distinct67.WPD.NData

example : ∀ (D : NData) (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2),
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) :=
  fun D => reduction_short D

example : ∀ (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T), D.LinVp w T = D.LinV w T :=
  fun D => LinVp_eq_LinV D

example : ∀ (D : NData) (w : BHB.Weight) (hD : D.h < 1 / 2),
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T :=
  fun D => dev_short D

end Distinct67.WPD.NData
end Src_Distinct67_WPD_Short_Main

section Src_Distinct67_WPD_LongRed_Rows

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

def sumRowsG (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (row : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Krange y T, ∑ n ∈ S, ((PrincipalBand.mollifier F (Real.log T) k * c n : ℝ) : ℂ) * row k n

def recipRow (w : BHB.Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  ((T : ℂ) * w.k 0) * (((∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)

def Fm (L : LowBand.Data) (t : ℝ) : ℝ := L.P (1 - t / L.θ)

theorem bcoefP_eq_mollifier (L : LowBand.Data) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    bcoefP L.P L.θ T k = PrincipalBand.mollifier (Fm L) (Real.log T) k := by
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk
  have ht₀ : 0 < T := by linarith
  have ht : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hθ : L.θ ≠ 0 := L.hθ.ne'
  have hid : Real.log (ymol L.θ T / k) / Real.log (ymol L.θ T) = 1 - Real.log k / Real.log T / L.θ := by
    rw [ymol, Real.log_div (Real.rpow_pos_of_pos ht₀ _).ne' hk₁.ne', Real.log_rpow ht₀]
    field_simp
  rw [PrincipalBand.mollifier, bcoefP, hid, Fm]

namespace L1

theorem Fm_bound (D : NData) : ∀ u ∈ Set.Icc 0 D.L.θ, |Fm D.L u| ≤ 1 := by
  intro u hu
  have hθ := D.L.hθ
  apply D.hPb
  constructor
  · have : u / D.L.θ ≤ 1 := (div_le_one hθ).mpr hu.2
    linarith
  · have : 0 ≤ u / D.L.θ := div_nonneg hu.1 hθ.le
    linarith

theorem abs_mollifier_le (D : NData) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) :
    |PrincipalBand.mollifier (Fm D.L) (Real.log T) k| ≤ 1 := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
  have hkT : (k:ℝ) ≤ T ^ D.L.θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp hk₂
    rwa [ymol] at h
  have h₀ : 0 ≤ Real.log k / Real.log T := div_nonneg (Real.log_natCast_nonneg k) hL.le
  have h₁ : Real.log k / Real.log T ≤ D.L.θ := by
    rw [div_le_iff₀ hL]
    have h := Real.log_le_log hk₀ hkT
    rw [Real.log_rpow hT₀] at h
    linarith
  rw [PrincipalBand.mollifier, abs_mul]
  exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)) (abs_nonneg _)
    (Fm_bound D _ ⟨h₀, h₁⟩)

theorem abs_bcoef_le (D : NData) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) :
    |bcoefP D.L.P D.L.θ T k| ≤ 1 := by
  rw [bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1]
  exact abs_mollifier_le D hT hk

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

theorem norm_sumRowsG_le (D : NData) {T : ℝ} (hT : 2 ≤ T) (r : ℕ → ℕ → ℂ) {g : ℕ → ℕ → ℝ}
    (hr : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ g k n) :
    ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) r‖ ≤ D.M * ∑ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, g k n := by
  have hT₁ : 1 < T := by linarith
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hm := abs_mollifier_le D hT₁ hk
  have hv := D.hM.2 T hT n
  have hc : |PrincipalBand.mollifier (Fm D.L) (Real.log T) k| * |D.v T n| ≤ D.M :=
    (mul_le_mul hm hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul hc (hr k hk n hn) (norm_nonneg _) D.hM.1

theorem sum_inv_S_le (D : NData) {T : ℝ} (hT : 2 ≤ T) :
    ∑ n ∈ D.S T, (1:ℝ) / n ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by
  have hS : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := by
    have h := D.hS T hT
    simpa only [Krange, ymol] using h
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
    (BHB.Arith.sum_Icc_one_div_le_one_add_log _)

theorem card_Krange_le {θ T : ℝ} (hT : 0 < T) : ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  simp only [Krange, ymol, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_pos_of_pos hT _).le

theorem n_le_rpow (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : (n:ℝ) ≤ T ^ D.h := by
  have h := (Finset.mem_Icc.mp (D.hS T hT hn)).2
  have h' := (Nat.le_floor_iff (by unfold ymol; positivity)).mp h
  rwa [ymol] at h'

theorem one_le_n (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n :=
  (Finset.mem_Icc.mp (D.hS T hT hn)).1

theorem k_lt_n {θ T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : k ∈ Krange θ T) (hn : T ^ θ < (n:ℝ)) : k < n := by
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp (Finset.mem_Icc.mp hk).2
    rwa [ymol] at h
  exact_mod_cast hkT.trans_lt hn

theorem log_floor_le (D : NData) {T : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ Real.log T) :
    1 + Real.log ⌊T ^ D.h⌋₊ ≤ 2 * Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hMT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T := (Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hT D.hh₁.le).trans_eq (Real.rpow_one T))
  by_cases hm : ⌊T ^ D.h⌋₊ = 0
  · rw [hm, Nat.cast_zero, Real.log_zero]; linarith
  · have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hMT
    linarith

theorem band_boundG (D : NData) {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) (r : ℕ → ℕ → ℂ)
    (hr : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ B / n) :
    ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) r‖ ≤ T ^ D.L.θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
  have hT₀ : 0 < T := by linarith
  apply (norm_sumRowsG_le D hT r hr).trans
  have hin : ∀ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, B / (n:ℝ) ≤ B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
    intro k _
    simp_rw [div_eq_mul_one_div B]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_S_le D hT) hB
  have hlog : 0 ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊]
  calc D.M * ∑ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, B / (n:ℝ)
      ≤ D.M * ∑ _k ∈ Krange D.L.θ T, B * (1 + Real.log ⌊T ^ D.h⌋₊) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hin) D.hM.1
    _ = D.M * ((Krange D.L.θ T).card * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.M * (T ^ D.L.θ * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        gcongr
        · exact D.hM.1
        · exact card_Krange_le hT₀
    _ = _ := by ring

theorem sumRowsG_recip (w : BHB.Weight) {T : ℝ} (hT : 1 < T) (D : NData) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (recipRow w T) = D.Forw w T := by
  let A : ℂ := (T : ℂ) * w.k 0
  let f : ℕ → ℕ → ℕ → ℝ := fun k m n => if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0
  have hterm : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T,
      ((PrincipalBand.mollifier (Fm D.L) (Real.log T) k * D.v T n : ℝ) : ℂ) * recipRow w T k n =
        A * ((D.v T n / n * ∑ m ∈ Mrange (Xtr T),
          (if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0) : ℝ) : ℂ) := by
    intro k hk n _
    have hb := bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1
    have hs : (∑ m ∈ Mrange (Xtr T),
        (if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)) =
        bcoefP D.L.P D.L.θ T k * ∑ m ∈ Mrange (Xtr T), f k m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      split_ifs <;> ring
    rw [hs, ← hb]
    unfold recipRow
    simp only [f]
    push_cast
    ring
  unfold NData.Forw
  rw [sumRowsG, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => hterm k hk n hn]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  unfold forwCoef
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

end L1

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Rows

section Src_Distinct67_WPD_LongRed_Explicit

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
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

theorem trace_identityG (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) (D : NData) :
    zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) =
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) := by
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  let K := Krange D.L.θ T
  let P := D.S T
  let Dm := Mrange (Xtr T)
  let S := K ×ˢ (P ×ˢ Dm)
  let a := bcoefP D.L.P D.L.θ T
  let b := D.v T
  let c := dco (Xtr T)
  let coef (i : ℕ × ℕ × ℕ) := ((a i.1*b i.2.1*c i.2.2 : ℝ):ℂ)
  let atom (i : ℕ × ℕ × ℕ) (s : ℂ) := ((i.2.2*i.1:ℕ):ℂ)^(-s)*(starRingEnd ℂ) ((i.2.1:ℂ)^(-s))
  have hfun : (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) =
      fun s => ∑ i ∈ S, coef i*atom i s := by
    funext s
    unfold Dtr BmolP NData.V D9.dirPoly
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
    ← bcoefP_eq_mollifier D.L hT₁ (Finset.mem_Icc.mp hk).1]
  dsimp only [coef,a,b,c]
  push_cast; ring

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Explicit

section Src_Distinct67_WPD_LongRed_Reduction

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace L1

theorem norm5 (a b c d e : ℂ) : ‖a + b + c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a + b + c - d) e
  have h2 := norm_sub_le (a + b + c) d
  have h3 := norm_add_le (a + b) c
  have h4 := norm_add_le a b
  linarith

theorem zv_add_zd (hRH : RiemannHypothesis) (w : BHB.Weight) (D : NData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖D.ZV w T +
      zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))‖ ≤ C * T := by
  obtain ⟨C,hC,hc⟩ := ReflectedDerivative.perturbation hRH w
  obtain ⟨Bz,hBz⟩ := norm_deriv_zeta_le
  refine ⟨C * (4 * D.M), ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT
  have hT₁ : 1 < T := by linarith
  have hT₀ : 0 < T := by linarith
  have hM := D.hM.1
  have hMT : 0 ≤ 4 * D.M * T := mul_nonneg (mul_nonneg (by norm_num) hM) hT₀.le
  let V : ℂ → ℂ := fun s => BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)
  have hv : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ 4 * D.M * T := by
    intro ρ
    have hb := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le zero_le_one (subset_refl (Krange D.L.θ T))
      (bcoefP D.L.P D.L.θ T) (fun k hk => abs_bcoef_le D hT₁ hk) (ρ:ℂ).im
    have hvv := LowBand.BoundsAux.norm_sum_le_of_subset hT₀.le hM (D.hS T hT)
      (D.v T) (fun n _ => D.hM.2 T hT n) (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at hb hvv
    change ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D9.dirPoly (D.S T) (D.v T) ρ)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    unfold BmolP D9.dirPoly
    apply (mul_le_mul hb hvv (norm_nonneg _) (by positivity)).trans
    have hex : T ^ (D.L.θ/2) * T ^ (D.h/2) ≤ T := by
      rw [← Real.rpow_add hT₀]
      have h₁ := D.hh₁
      have h₂ := D.L.hθ'
      exact (Real.rpow_le_rpow_of_exponent_le hT₁.le (show D.L.θ/2 + D.h/2 ≤ 1 by linarith)).trans_eq
        (Real.rpow_one T)
    calc 2 * 1 * T ^ (D.L.θ/2) * (2 * D.M * T ^ (D.h/2)) = 4 * D.M * (T ^ (D.L.θ/2) * T ^ (D.h/2)) := by ring
      _ ≤ 4 * D.M * T := mul_le_mul_of_nonneg_left hex (mul_nonneg (by norm_num) hM)
  have hs : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (deriv riemannZeta ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => deriv riemannZeta s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := Bz * (4 * D.M * T)) 1
    intro ρ
    have h := hBz (ρ:ℂ).im
    rw [← zero_eq hRH ρ] at h
    rw [mul_assoc, norm_mul, pow_one]
    exact (mul_le_mul h (hv ρ) (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)
  have hd : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ:ℂ) *
      (Dtr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ:ℂ).im/T):ℂ)) := by
    apply summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (4 * D.M * T)) 0
    intro ρ
    rw [mul_assoc, norm_mul, pow_zero, mul_one]
    exact mul_le_mul (S1Aux.norm_Dtr_le _ (S1Aux.zero_re hRH ρ)) (hv ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  have heq : D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) =
      zsum w.h T (fun s => (deriv riemannZeta s + Dtr (Xtr T) s) * V s) := by
    unfold NData.ZV Zcross zsum
    rw [← hs.tsum_add hd]
    exact tsum_congr fun ρ => by simp only [V]; ring
  rw [heq]
  exact (hc hT hMT V hv).trans_eq (by ring)

theorem gap_eventually (w : BHB.Weight) (D : NData) :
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

theorem zero_mode_boundG (w : BHB.Weight) (D : NData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)‖ ≤ C * T := by
  obtain ⟨C,T₀,hC,hZ⟩ := ReflectedPackets.zero_mode w
  refine ⟨98*C*D.M, ?_⟩
  have hslow := (isLittleO_log_rpow_rpow_atTop 3 (sub_pos.mpr D.L.hθ')).bound zero_lt_one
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
  have hs : L^3 ≤ T^(1/2-D.L.θ) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hT₀ _),one_mul,
      Real.rpow_ofNat,abs_of_nonneg (show 0 ≤ (Real.log T)^3 by positivity),L] using hslow
  have hpow : T^D.L.θ*T^(1/2:ℝ)*T^(1/2-D.L.θ)=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show D.L.θ+1/2+(1/2-D.L.θ)=1 by ring,Real.rpow_one]
  have hq := pow_le_pow_left₀ hlog₀ hlog 2
  apply he.trans
  dsimp only [B]; rw [hxl]
  have hθp : 0 < T ^ D.L.θ := Real.rpow_pos_of_pos hT₀ _
  have hhp : 0 < T ^ (1/2:ℝ) := Real.rpow_pos_of_pos hT₀ _
  calc T ^ D.L.θ * D.M * (C * T ^ (1/2:ℝ) * (1 + Real.log (4 * Xtr T)) ^ 2) * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ D.L.θ * D.M * (C * T ^ (1/2:ℝ) * (7 * L) ^ 2) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
          (mul_nonneg hθp.le hM)) hMlog (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (98*C*D.M*(T^D.L.θ*T^(1/2:ℝ)))*L^3 := by ring
    _ ≤ (98*C*D.M*(T^D.L.θ*T^(1/2:ℝ)))*T^(1/2-D.L.θ) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = 98*C*D.M*T := by rw [mul_assoc (98*C*D.M), hpow]

theorem linear_boundG (w : BHB.Weight) (D : NData)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
        sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T)‖ ≤ C * T := by
  let ε := (1/2-D.L.θ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [D.L.hθ']
  have hε' : ε ≤ 1/2 := by dsimp [ε]; linarith [D.L.hθ]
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
  have hpow : T^D.L.θ*T^(1/2+ε)*T^ε=T := by
    rw [← Real.rpow_add hT₀,← Real.rpow_add hT₀,show D.L.θ+(1/2+ε)+ε=1 by dsimp [ε]; ring,Real.rpow_one]
  have hθp : 0 < T ^ D.L.θ := Real.rpow_pos_of_pos hT₀ _
  apply (mul_le_mul_of_nonneg_left hMlog (mul_nonneg (mul_nonneg hθp.le hM) hB)).trans
  calc
    _ = (4*C*D.M*(T^D.L.θ*T^(1/2+ε)))*L^3 := by dsimp [B]; ring
    _ ≤ (4*C*D.M*(T^D.L.θ*T^(1/2+ε)))*T^ε :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
    _ = _ := by rw [mul_assoc (4*C*D.M),hpow]

theorem pole_boundG (w : BHB.Weight) (D : NData) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)‖ ≤ C * T * Real.log T := by
  obtain ⟨Dc, T₀, hD⟩ := norm_Hc_le w
  refine ⟨36 * D.M * |Dc|, ?_⟩
  have h₁ := (isLittleO_log_rpow_atTop (sub_pos.mpr D.L.hθ')).bound zero_lt_one
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [ReflectedLogBand.scales D.hh₁, h₁, h₂, eventually_ge_atTop T₀,
    eventually_ge_atTop (2:ℝ)] with T hsc h₁ h₂ ht hT2
  obtain ⟨hL, _, _, hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT1 : 1 ≤ T := by linarith
  have hM := D.hM.1
  have hp (a : ℝ) := Real.rpow_pos_of_pos hT₀ a
  have hL₁ : L ≤ T ^ (1/2 - D.L.θ) := by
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
  have hrow : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖ReflectedExplicit.poleRow w T k n‖ ≤ B / n := by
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
  have hθp : 0 < T ^ D.L.θ := hp D.L.θ
  have hpow : T ^ D.L.θ * T ^ (1/2:ℝ) * T ^ (1/2 - D.L.θ) = T := by
    rw [← Real.rpow_add hT₀, ← Real.rpow_add hT₀, show D.L.θ + 1/2 + (1/2 - D.L.θ) = 1 by ring, Real.rpow_one]
  calc T ^ D.L.θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊)
      ≤ T ^ D.L.θ * D.M * (18 * |Dc| * L * T ^ (1/2:ℝ)) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB' (mul_nonneg hθp.le hM)) hMlog
          (by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊])
          (mul_nonneg (mul_nonneg hθp.le hM) (by positivity))
    _ = (36 * D.M * |Dc| * L * (T ^ D.L.θ * T ^ (1/2:ℝ))) * L := by ring
    _ ≤ (36 * D.M * |Dc| * L * (T ^ D.L.θ * T ^ (1/2:ℝ))) * T ^ (1/2 - D.L.θ) :=
        mul_le_mul_of_nonneg_left hL₁ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM)
          (abs_nonneg _)) hL₀.le) (by positivity))
    _ = 36 * D.M * |Dc| * T * L := by rw [mul_assoc (36 * D.M * |Dc| * L), hpow]; ring

theorem offSum_eq (w : BHB.Weight) (θ T : ℝ) (q : Finset ℕ) (a : ℕ → ℕ → ℕ → ℝ) :
    ReflectedGamma.offSum w T ⌊ymol θ T⌋₊ ⌊2 * Xtr T⌋₊ q a = ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      ∑ p ∈ q, if m*k=p then (0:ℂ) else (a k m p/Real.sqrt (((m*k:ℕ):ℝ)*p)) • Gam w T (((m*k:ℕ):ℝ)/p) :=
  rfl

theorem gamma_split (w : BHB.Weight) (D : NData) {T : ℝ} (hT : 1 < T) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) = D.Gdiag w T +
      ReflectedGamma.offSum w T ⌊ymol D.L.θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
        (fun k m n => bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n) := by
  have hlhs : sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) =
      ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
        ((if m * k = n then Gam w T 1 *
            ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ) else 0) +
         (if m*k=n then (0:ℂ) else ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n) /
            Real.sqrt (((m*k:ℕ):ℝ)*n)) • Gam w T (((m*k:ℕ):ℝ)/n))) := by
    unfold sumRowsG ReflectedExplicit.gammaRow
    refine Finset.sum_congr rfl fun k hk => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
    rw [← bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1]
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
  have hdiag : D.Gdiag w T = ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T), ∑ n ∈ D.S T,
      (if m * k = n then Gam w T 1 * ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n : ℝ) : ℂ)
        else 0) := by
    have hn : ∀ n : ℕ, D.v T n / n * diagCoef D.L T n = ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
        (if m * k = n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      intro n
      unfold diagCoef
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    have hswap : (∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n) = ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
        ∑ n ∈ D.S T, (if m * k = n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n / n else 0) := by
      rw [Finset.sum_congr rfl fun n _ => hn n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    unfold NData.Gdiag
    rw [hswap, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hlhs, hdiag, offSum_eq]
  simp only [Finset.sum_add_distrib]

theorem gamma_off_boundG (w : BHB.Weight) (D : NData) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ‖ReflectedGamma.offSum w T ⌊ymol D.L.θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
      (fun k m n => bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n)‖ ≤ C * T * Real.log T := by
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
  let K := ⌊ymol D.L.θ T⌋₊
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
      (by linarith [D.L.hθ, D.L.hθ'])).trans_eq (Real.rpow_one T))
  have hmul : T^h*T^(1-h)=T := by rw [← Real.rpow_add hT₀,add_sub_cancel,Real.rpow_one]
  have hg : w.kappa*(M+1)<T := by
    apply lt_of_le_of_lt (show w.kappa*(M+1) ≤ (T^h)*(2*w.kappa) by
      nlinarith only [mul_le_mul_of_nonneg_left hMt w.kappa_pos.le,mul_le_mul_of_nonneg_left ht w.kappa_pos.le])
    exact (mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hT₀ _)).trans_eq hmul
  have hpq : q ⊆ Finset.Icc 1 M := by simpa only [Krange, ymol] using D.hS T hT
  have ha : ∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ q,
      |bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n| ≤ 3*L*D.M := by
    intro k hk m hm n _
    rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
    have hb := abs_bcoef_le D (by linarith) hk
    have hd := (dco_le_log_two_mul (Xtr_pos hT₀).le hm).trans (S1Aux.log_two_Xtr_le hT)
    have hv := D.hM.2 T hT n
    calc |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T n| ≤ 1 * (3*L) * D.M :=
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

theorem linear_rows (w : BHB.Weight) (D : NData) {T : ℝ} (hT : 2 ≤ T) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T) = D.LinVp w T := by
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 < T := by linarith
  unfold sumRowsG NData.LinVp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := one_le_n D hT hn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := (Finset.mem_Icc.mp hk).1
  rw [ReflectedArithmetic.divisor_row w hT₀ hk0 hn0, ← bcoefP_eq_mollifier D.L hT₁ hk0]
  have hc : ∀ M : ℕ, ((BHB.MT.kap2 M - Real.log ((k:ℝ)/n) * Real.log M : ℝ) : ℂ) = (acoefV k n M : ℂ) := by
    intro M; rw [acoefV, ReflectedPackets.linear_coefficient hk0 hn0 M]
  simp_rw [hc]
  push_cast; ring

end L1

namespace NData
variable (D : NData)

theorem reduction_long (hRH : RiemannHypothesis) (w : BHB.Weight)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)) :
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
  have hrows : -sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.zeroRow w T) =
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) +
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (recipRow w T) -
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T) -
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.gammaRow w T) := by
    rw [← L1.sumRowsG_neg, L1.sumRowsG_congr (Fm D.L) T D.L.θ (D.S T) (D.v T) (fun k hk n hn =>
      zero_rowG hRH w hT1.le (Finset.mem_Icc.mp hk).1 (L1.one_le_n D hT2 hn) (hgap n hn)),
      L1.sumRowsG_sub, L1.sumRowsG_sub, L1.sumRowsG_add]
  have hpois : sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poissonRow w T) =
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T) +
      sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) :=
    L1.sumRowsG_add (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      (ReflectedRemainder.otherModes w T)
  have hrec := L1.sumRowsG_recip w hT1 D
  have hgam := L1.gamma_split w D hT1
  have hlin := L1.linear_rows w D hT2
  have key : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      (D.ZV w T + zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)))
      + sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.zeroMode w T)
      + (sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedRemainder.otherModes w T) -
          sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedLinear.linearRow w T))
      - sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (ReflectedExplicit.poleRow w T)
      - ReflectedGamma.offSum w T ⌊ymol D.L.θ T⌋₊ ⌊2 * Xtr T⌋₊ (D.S T)
          (fun k m n => bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n) := by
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

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Reduction

section Src_Distinct67_WPD_LongRed_Main

open Filter

namespace Distinct67.WPD.NData

example : ∀ (D : NData) (hRH : RiemannHypothesis) (w : BHB.Weight)
    (hlow : ∀ᶠ T in atTop, ∀ n ∈ D.S T, T ^ D.L.θ < (n : ℝ)),
    ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T * Real.log T :=
  fun D => reduction_long D

end Distinct67.WPD.NData
end Src_Distinct67_WPD_LongRed_Main

section Src_Distinct67_WPD_Principal_SumK

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace M1

theorem MainV_eq_perp (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.MainV w T =
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange D.L.θ T, ((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) *
      ∑' M : ℕ, (acoefV k n M : ℂ) * wmean w.h T ((M:ℝ) * n / k) (rmean k (M * n)) := by
  unfold NData.MainV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wmean_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring

theorem MainV_eq_Iper (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T) : D.MainV w T =
    ((∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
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
  · have hb : bcoefP D.L.P D.L.θ T k = 0 := b_eq_zero_of_not_squarefree D.L hsq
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

theorem sum_kred_le {θ T : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hT : 1 ≤ T) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hτ : (n.divisors.card : ℝ) ≤ B) :
    ∑ k ∈ Krange θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ B * (1 + Real.log T) ^ 4 := by
  have hKr : Krange θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
  rw [hKr]
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hτ
  have hg : ∀ m : ℕ, 0 ≤ BHB.Arith.dtau 2 m / (Nat.totient m : ℝ) := fun m =>
    div_nonneg (BHB.Arith.dtau_nonneg 2 m) (Nat.cast_nonneg _)
  have hlog : Real.log (⌊T ^ θ⌋₊ : ℝ) ≤ Real.log T :=
    LowBand.SumKAux.log_natFloor_le hθ hθ1 hT
  have hlogN : 0 ≤ Real.log (⌊T ^ θ⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hS := BHB.Arith.sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
  rw [show (2:ℕ) ^ 2 = 4 by norm_num] at hS
  have hS0 : 0 ≤ ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
    Finset.sum_nonneg fun K _ => hg K
  calc ∑ k ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)
      ≤ (n.divisors.card : ℝ) * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        sum_comp_kred_le hn _ (fun m => BHB.Arith.dtau 2 m / (Nat.totient m : ℝ)) hg
    _ ≤ B * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        mul_le_mul_of_nonneg_right hτ hS0
    _ ≤ B * ∑ K ∈ Finset.Icc 1 ⌊T ^ θ⌋₊, BHB.Arith.dtau 2 K ^ 2 / K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK =>
          LowBand.SumKAux.dtau_div_totient_le (Finset.mem_Icc.mp hK).1) hB0
    _ ≤ B * (1 + Real.log (⌊T ^ θ⌋₊ : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hS hB0
    _ ≤ B * (1 + Real.log T) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) hB0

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

theorem per_n_le (D : NData) (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) {c : ℕ} {Cτ : ℝ}
    (hτ : ∀ T, 2 ≤ T → ∀ n ∈ D.S T, (n.divisors.card : ℝ) ≤ Cτ * (1 + Real.log T) ^ c) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ n ∈ D.S T,
      |∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k)
        - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n|
        ≤ C * (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1) := by
  obtain ⟨MP, hMP1, hMP⟩ := D.L.exists_MP
  have hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ MP := fun x hx => (hMP x hx).1
  obtain ⟨C, hC⟩ := Iper_approx w β hβ
  refine ⟨4 * MP * |C| * |Cτ|, max ((8 : ℝ) ^ (1 / (1 - D.h))) 2, fun T hT n hn => ?_⟩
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
  have hdiff : (∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k * Iper w (kred k n) (k * T / (2 * π * n))
        (Real.log n - Real.log k)) - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n
      = ∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k * (Iper w (kred k n) (k * T / (2 * π * n))
          (Real.log n - Real.log k) - w.kap1 * (k * T / (2 * π * n)) / (Nat.totient (kred k n) : ℝ) *
            Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k)) := by
    unfold Phi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ) < k by linarith).ne'
    have hn0' : (n:ℝ) ≠ 0 := hn0.ne'
    rw [mul_sub]
    congr 1
    field_simp
  rw [hdiff]
  have hsumg := sum_kred_le (θ := D.L.θ) D.L.hθ.le (by linarith [D.L.hθ']) hT1.le (n := n) (by omega)
    (hτ T hT2 n hn)
  have hMP0 : 0 ≤ MP := by linarith
  have hE0 : 0 ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) := by
    have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
    positivity
  have hL1 : 1 ≤ 1 + Real.log T := by linarith
  have hX0 : 0 ≤ (T / n) ^ (1 - δ) + 1 := by
    have := Real.rpow_nonneg (div_nonneg hT0.le hn0.le) (1 - δ)
    linarith
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Krange D.L.θ T, 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ)) :=
        Finset.sum_le_sum fun k hk =>
          LowBand.SumKAux.term_le w D.L β hC hPb hT1 hn1' h2πn hlogn hk
    _ = 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          ∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 (kred k n) / (Nat.totient (kred k n) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (Cτ * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 4) := mul_le_mul_of_nonneg_left hsumg hE0
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / n) ^ (1 - δ) + 1)) *
          (|Cτ| * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 5) := by
        refine mul_le_mul_of_nonneg_left ?_ hE0
        have h45 : (1 + Real.log T) ^ 4 ≤ (1 + Real.log T) ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
        have hc0 : 0 ≤ (1 + Real.log T) ^ c := by positivity
        calc Cτ * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 4
            ≤ |Cτ| * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hc0) (by positivity)
          _ ≤ |Cτ| * (1 + Real.log T) ^ c * (1 + Real.log T) ^ 5 :=
              mul_le_mul_of_nonneg_left h45 (by positivity)
    _ = 4 * MP * |C| * |Cτ| * (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1) := by ring

theorem sum_n_le (D : NData) (e : ℕ) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) ≤ C * T ^ (1 - η) := by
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
  obtain ⟨U, hU⟩ := LowBand.SumKAux.eventually_rpow_log_le hac (e + 1)
  refine ⟨2 * D.M * 2 ^ (e + 1), δ * (1 - D.h) / 2, max U 3, by linarith, fun T hT => ?_⟩
  have hTU : T ≥ U := le_trans (le_max_left _ _) hT
  have hT3 : (3:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : (2:ℝ) ≤ T := by linarith
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := LowBand.ArithAux.one_le_log hT3
  have hNT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T ^ D.h := Nat.floor_le (Real.rpow_nonneg hT0.le _)
  have hSsub : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := D.hS T hT2
  have hXnn : ∀ n : ℕ, 0 ≤ (1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1) := by
    intro n
    have := Real.rpow_nonneg (div_nonneg hT0.le (Nat.cast_nonneg n)) (1 - δ)
    exact mul_nonneg (pow_nonneg (by linarith) e) (by linarith)
  have step1 : ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) := by
    calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1))
        ≤ ∑ n ∈ D.S T, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right (D.hM.2 T hT2 n) (hXnn n)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) :=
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
  have hpow : (1 + Real.log T) ^ (e + 1) ≤ 2 ^ (e + 1) * Real.log T ^ (e + 1) := by
    calc (1 + Real.log T) ^ (e + 1) ≤ (2 * Real.log T) ^ (e + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) (e + 1)
      _ = 2 ^ (e + 1) * Real.log T ^ (e + 1) := by ring
  have hLe : 0 ≤ (1 + Real.log T) ^ e := pow_nonneg (by linarith) e
  calc ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, D.M * ((1 + Real.log T) ^ e * ((T / n) ^ (1 - δ) + 1)) := step1
    _ = D.M * (1 + Real.log T) ^ e * (∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (T / n) ^ (1 - δ)
          + ∑ n ∈ Finset.Icc 1 ⌊T ^ D.h⌋₊, (1:ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ D.M * (1 + Real.log T) ^ e * (T ^ (1 - δ * (1 - D.h)) * (1 + Real.log T)
          + T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (mul_nonneg hM0 hLe)
    _ = 2 * D.M * ((1 + Real.log T) ^ e * (1 + Real.log T) * T ^ (1 - δ * (1 - D.h)))
          - D.M * (1 + Real.log T) ^ e * T ^ (1 - δ * (1 - D.h)) * Real.log T := by ring
    _ ≤ 2 * D.M * ((1 + Real.log T) ^ (e + 1) * T ^ (1 - δ * (1 - D.h))) := by
        have : 0 ≤ D.M * (1 + Real.log T) ^ e * T ^ (1 - δ * (1 - D.h)) * Real.log T :=
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hLe) hTa) (by linarith)
        have e : (1 + Real.log T) ^ e * (1 + Real.log T) = (1 + Real.log T) ^ (e + 1) := by ring
        rw [e]
        linarith
    _ ≤ 2 * D.M * (2 ^ (e + 1) * Real.log T ^ (e + 1) * T ^ (1 - δ * (1 - D.h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hTa) (by linarith)
    _ = 2 * D.M * 2 ^ (e + 1) * (T ^ (1 - δ * (1 - D.h)) * Real.log T ^ (e + 1)) := by ring
    _ ≤ 2 * D.M * 2 ^ (e + 1) * T ^ (1 - δ * (1 - D.h) / 2) :=
        mul_le_mul_of_nonneg_left hlog11 (by positivity)

end M1

namespace NData
variable (D : NData)

theorem MainV_approx_Phi (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨c, Cτ, hτ⟩ := D.hτ
  obtain ⟨C₂, T₂, h₂⟩ := M1.per_n_le D w β hβ hτ
  obtain ⟨C₃, η, T₃, hη, h₃⟩ := M1.sum_n_le D (10 + c)
  refine ⟨|C₂| * C₃, η, max T₂ (max T₃ 2), hη, fun T hT => ?_⟩
  have hT₂ : T ≥ T₂ := le_trans (le_max_left _ _) hT
  have hT₃ : T ≥ T₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT2 : (2:ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT1 : (1:ℝ) ≤ T := by linarith
  rw [M1.MainV_eq_Iper D w hT2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold NData.PhiSum
  have hsplit : (∑ n ∈ D.S T, D.v T n * ∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
      - w.kap1 * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n
      = ∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit]
  have hC₂ : ∀ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n)| ≤
      |C₂| * (|D.v T n| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1))) := by
    intro n hn
    rw [abs_mul]
    have hX : 0 ≤ (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1) := by
      have hL : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
      have hTn : 0 ≤ T / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
      have := Real.rpow_nonneg hTn (1 - δ)
      positivity
    calc |D.v T n| * |(∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
          Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
            - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n|
        ≤ |D.v T n| * (C₂ * (1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1)) :=
          mul_le_mul_of_nonneg_left (h₂ T hT₂ n hn) (abs_nonneg _)
      _ ≤ |D.v T n| * (|C₂| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1))) := by
          rw [mul_assoc C₂]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hX) (abs_nonneg _)
      _ = _ := by ring
  calc |∑ n ∈ D.S T, D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n)|
      ≤ ∑ n ∈ D.S T, |D.v T n * ((∑ k ∈ Krange D.L.θ T, bcoefP D.L.P D.L.θ T k / k *
        Iper w (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k))
          - w.kap1 * (T / (2 * π)) / n * Phi D.L β T n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ D.S T, |C₂| * (|D.v T n| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1))) :=
        Finset.sum_le_sum hC₂
    _ = |C₂| * ∑ n ∈ D.S T, |D.v T n| * ((1 + Real.log T) ^ (10 + c) * ((T / n) ^ (1 - δ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |C₂| * (C₃ * T ^ (1 - η)) := mul_le_mul_of_nonneg_left (h₃ T hT₃) (abs_nonneg _)
    _ = |C₂| * C₃ * T ^ (1 - η) := by ring

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_SumK

section Src_Distinct67_WPD_Principal_IdentAux

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Ident

theorem vm_log_conv {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, Real.log d * Λ (m / d) = Real.log m ^ 2 - varpi m := by
  have h1 : ∑ d ∈ m.divisors, Real.log d * Λ (m / d) =
      ∑ e ∈ m.divisors, Real.log (m / e : ℕ) * Λ e := by
    rw [← Nat.sum_div_divisors m (fun e => Real.log (m / e : ℕ) * Λ e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    rw [Nat.div_div_self hdm hm.ne']
  rw [h1, varpi, sq]
  have h2 : ∀ e ∈ m.divisors, Real.log (m / e : ℕ) * Λ e = Real.log m * Λ e - Λ e * Real.log e := by
    intro e he
    have hem : e ∣ m := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [Nat.cast_div hem (by exact_mod_cast he0.ne'),
      Real.log_div (by exact_mod_cast hm.ne') (by exact_mod_cast he0.ne')]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]

theorem kred_eq_one_iff {k n : ℕ} (hk : 0 < k) : kred k n = 1 ↔ k ∣ n := by
  unfold kred
  constructor
  · intro h
    have hg : Nat.gcd k n ∣ k := Nat.gcd_dvd_left k n
    have he : k = Nat.gcd k n := by
      have := Nat.div_mul_cancel hg
      rw [h, one_mul] at this
      exact this.symm
    rw [he]
    exact Nat.gcd_dvd_right k n
  · intro h
    rw [Nat.gcd_eq_left h, Nat.div_self hk]

theorem gcd_mul_kred (k n : ℕ) : Nat.gcd k n * kred k n = k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)

theorem card_sqfree_divisors_le {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter Squarefree).card ≤ 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun k => k.primeFactors) ?_ ?_
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk'.1
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hkn hn)
  · intro k₁ hk₁ k₂ hk₂ he
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    simp only at he
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, he]

theorem log_div_pred_le {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Real.log ℓ / ((ℓ : ℝ) - 1) ≤ 2 * (Λ ℓ / ℓ) := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime hℓ]
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have : 2 * (Real.log ℓ / ℓ) * ((ℓ : ℝ) - 1) = Real.log ℓ * (2 * ((ℓ : ℝ) - 1) / ℓ) := by
    field_simp
  rw [this]
  have h3 : 1 ≤ 2 * ((ℓ : ℝ) - 1) / ℓ := by
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

theorem sum_primes_log_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ ℓ ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log ℓ / ((ℓ : ℝ) - 1) ≤
      2 * (Real.log N + (Real.log 4 + 4)) := by
  have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at hM
  have hM' : ∑ n ∈ Finset.Ioc 0 N, Λ n / n ≤ Real.log N + (Real.log 4 + 4) := by
    have := (abs_le.mp hM).2
    linarith
  calc ∑ ℓ ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log ℓ / ((ℓ : ℝ) - 1)
      ≤ ∑ ℓ ∈ (Finset.Icc 1 N).filter Nat.Prime, 2 * (Λ ℓ / ℓ) :=
        Finset.sum_le_sum fun ℓ hℓ => log_div_pred_le (Finset.mem_filter.mp hℓ).2
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, 2 * (Λ n / n) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
        · intro ℓ hℓ
          have h := Finset.mem_filter.mp hℓ
          have h1 := Finset.mem_Icc.mp h.1
          exact Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩
        · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
          positivity
    _ = 2 * ∑ n ∈ Finset.Ioc 0 N, Λ n / n := by rw [Finset.mul_sum]
    _ ≤ 2 * (Real.log N + (Real.log 4 + 4)) := by linarith

theorem diagCoef_eq (L : LowBand.Data) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    diagCoef L T n = ∑ k ∈ Krange L.θ T, if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0 := by
  have hX : (T : ℝ) ≤ Xtr T := by
    unfold Xtr
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hX0 : 0 < Xtr T := by linarith
  unfold diagCoef
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (BHB.Arith.Asm.mem_Krange hk).1
  have h := D9.M3.sum_Mrange_eq (X := Xtr T) hk0 hn (by linarith)
    (fun m => L.b T k * dco (Xtr T) m)
  rw [h]
  split_ifs with hkn
  · rw [D9.M3.dco_eq_log hX0]
    calc ((n / k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n k
      _ ≤ Xtr T := hnT.trans hX
  · rfl

theorem forwCoef_eq (L : LowBand.Data) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    forwCoef L T n = ∑ k ∈ Krange L.θ T,
      if k ∣ n then L.b T k * (Real.log (n / k : ℕ) ^ 2 - varpi (n / k)) else 0 := by
  have hX : (T : ℝ) ≤ Xtr T := by
    unfold Xtr
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hX0 : 0 < Xtr T := by linarith
  unfold forwCoef
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (BHB.Arith.Asm.mem_Krange hk).1
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    obtain ⟨n', rfl⟩ := hkn
    have hn' : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with h | h
      · rw [h, mul_zero] at hn; omega
      · exact h
    have hdiv : k * n' / k = n' := Nat.mul_div_cancel_left n' hk0
    rw [hdiv, ← vm_log_conv hn', Finset.mul_sum]

    have hsub : n'.divisors ⊆ Mrange (Xtr T) := by
      intro m hm
      have hm1 := Nat.pos_of_mem_divisors hm
      have hmn : m ≤ n' := Nat.divisor_le hm
      refine D9.M3.mem_Mrange hm1 ?_
      have : (m : ℝ) ≤ k * n' := by
        have : m ≤ k * n' := hmn.trans (Nat.le_mul_of_pos_left n' hk0)
        exact_mod_cast this
      push_cast at hnT
      linarith
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ∣ n' := Nat.dvd_of_mem_divisors hm
      have hm1 := Nat.pos_of_mem_divisors hm
      rw [if_pos (by rw [mul_comm m k]; exact Nat.mul_dvd_mul_left k hmn)]
      have hq : k * n' / (m * k) = n' / m := by
        rw [mul_comm m k, Nat.mul_div_mul_left n' m hk0]
      rw [hq, D9.M3.dco_eq_log hX0]
      · ring
      · have : (m : ℝ) ≤ n' := by exact_mod_cast Nat.divisor_le hm
        have h2 : (n' : ℝ) ≤ k * n' := by
          have : n' ≤ k * n' := Nat.le_mul_of_pos_left n' hk0
          exact_mod_cast this
        push_cast at hnT
        linarith
    · intro m _ hm
      rw [if_neg]
      intro hd
      apply hm
      rw [mul_comm m k] at hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hk0 hd, hn'.ne'⟩
  · rw [if_neg hkn]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro hd
    exact hkn (Dvd.dvd.trans (Dvd.intro_left m rfl) hd)

end Ident

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_IdentAux

section Src_Distinct67_WPD_Principal_IdentTerm

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Ident

def term (β : Betas) (T : ℝ) (b : ℝ) (k n : ℕ) : ℝ :=
  b * Gdiv β (kred k n) (k * T / (2 * π * n)) (Real.log n - Real.log k) / (Nat.totient (kred k n) : ℝ)
    + (if k ∣ n then b * (-(Real.log T - Real.log (2 * π)) * Real.log (n / k : ℕ)
        + (Real.log (n / k : ℕ) ^ 2 - varpi (n / k))) else 0)
    - b * ckn T k n

def C0 (β : Betas) : ℝ :=
  Real.log (2 * π) + Real.log (2 * π) ^ 2 / 2 + |β.β₁| * (1 + Real.log (2 * π)) + |β.β₀| + |β.βL|

def C1 (β : Betas) : ℝ := |Real.log (2 * π) - β.β₁| + 1

theorem log_two_pi_pos : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])

theorem C0_nonneg (β : Betas) : 0 ≤ C0 β := by
  have := log_two_pi_pos
  unfold C0; positivity

theorem C1_nonneg (β : Betas) : 0 ≤ C1 β := by unfold C1; positivity

theorem log_Y {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Real.log (k * T / (2 * π * n)) = Real.log k + Real.log T - Real.log (2 * π) - Real.log n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2π : 0 < 2 * π := by positivity
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hk'.ne' hT.ne',
    Real.log_mul h2π.ne' hn'.ne']
  ring

theorem log_div_nat {n g : ℕ} (hg : g ∣ n) (hn : 0 < n) :
    Real.log (n / g : ℕ) = Real.log n - Real.log g := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  rw [Nat.cast_div hg (by exact_mod_cast hg0.ne'),
    Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hg0.ne')]

theorem term_one (β : Betas) {T : ℝ} (hT : 3 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnT : (n : ℝ) ≤ T) (hkn : k ∣ n) {b : ℝ} (hb : |b| ≤ 1) :
    |term β T b k n| ≤ C0 β * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hK : kred k n = 1 := (kred_eq_one_iff hk).mpr hkn
  have hg : Nat.gcd k n = k := Nat.gcd_eq_left hkn
  set L := Real.log T
  set c₀ := Real.log (2 * π)
  set lk := Real.log k
  set ln := Real.log n
  have hlk0 : 0 ≤ lk := Real.log_natCast_nonneg k
  have hlkn : lk ≤ ln := Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_of_dvd hn hkn)
  have hlnL : ln ≤ L := Real.log_le_log (by exact_mod_cast hn) hnT
  have hν : Real.log (n / k : ℕ) = ln - lk := log_div_nat hkn hn
  have hck : ckn T k n = (L - (ln - lk)) ^ 2 / 2 - varpi (n / k) := by
    simp only [ckn, hg, Nat.div_self hk, if_true]
    rw [hν]
  have hc₀ := log_two_pi_pos
  unfold term
  rw [hK, Gdiv_one, if_pos hkn, hck, hν, log_Y hT0 hk hn, Nat.totient_one, Nat.cast_one, div_one]
  simp only [Qpoly]
  have hid : b * ((lk + L - c₀ - ln) ^ 2 / 2 + β.β₁ * (lk + L - c₀ - ln) + β.β₀ +
      (ln - lk) * (lk + L - c₀ - ln + β.βL)) +
      b * (-(L - c₀) * (ln - lk) + ((ln - lk) ^ 2 - varpi (n / k))) -
      b * ((L - (ln - lk)) ^ 2 / 2 - varpi (n / k)) =
      b * (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀ + (ln - lk) * β.βL) := by
    ring
  rw [hid, abs_mul]
  have hν0 : 0 ≤ ln - lk := by linarith
  have hνL : ln - lk ≤ L := by linarith
  have hin : |-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀ + (ln - lk) * β.βL|
      ≤ C0 β * L := by
    have e1 : |-c₀ * (L - (ln - lk))| ≤ c₀ * L := by
      rw [abs_mul, abs_neg, abs_of_pos hc₀, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hc₀.le
    have e2 : |β.β₁ * (L - c₀ - (ln - lk))| ≤ |β.β₁| * (L + c₀) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith
    have e3 : |(ln - lk) * β.βL| ≤ L * |β.βL| := by
      rw [abs_mul, abs_of_nonneg hν0]
      exact mul_le_mul_of_nonneg_right hνL (abs_nonneg _)
    have e4 : c₀ ^ 2 / 2 ≤ c₀ ^ 2 / 2 * L := le_mul_of_one_le_right (by positivity) hL1
    have e5 : |β.β₀| ≤ |β.β₀| * L := le_mul_of_one_le_right (abs_nonneg _) hL1
    have e6 : |β.β₁| * c₀ ≤ |β.β₁| * c₀ * L := le_mul_of_one_le_right (by positivity) hL1
    calc _ ≤ |-c₀ * (L - (ln - lk))| + |c₀ ^ 2 / 2| + |β.β₁ * (L - c₀ - (ln - lk))| + |β.β₀|
          + |(ln - lk) * β.βL| := by
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk)) + β.β₀)
            ((ln - lk) * β.βL)
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2 + β.β₁ * (L - c₀ - (ln - lk))) β.β₀
          have := abs_add_le (-c₀ * (L - (ln - lk)) + c₀ ^ 2 / 2) (β.β₁ * (L - c₀ - (ln - lk)))
          have := abs_add_le (-c₀ * (L - (ln - lk))) (c₀ ^ 2 / 2)
          linarith
      _ ≤ C0 β * L := by
          rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ c₀ ^ 2 / 2)]
          unfold C0
          nlinarith [abs_nonneg β.β₁, abs_nonneg β.βL, abs_nonneg β.β₀]
  calc |b| * _ ≤ 1 * (C0 β * L) := mul_le_mul hb hin (abs_nonneg _) zero_le_one
    _ = C0 β * L := one_mul _

theorem log_le_pred (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Real.log ℓ ≤ (ℓ : ℝ) - 1 :=
  Real.log_le_sub_one_of_pos (by exact_mod_cast hℓ)

theorem term_prime (β : Betas) {T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hK : (kred k n).Prime) {b : ℝ} (hb : |b| ≤ 1) :
    |term β T b k n| ≤ C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) := by
  set ℓ := kred k n with hℓdef
  set g := Nat.gcd k n with hgdef
  have hkn : ¬ k ∣ n := by
    intro h
    have := (kred_eq_one_iff hk).mpr h
    rw [← hℓdef] at this
    exact hK.one_lt.ne' this
  have hgk : g * ℓ = k := gcd_mul_kred k n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hk
  have hgn : g ∣ n := Nat.gcd_dvd_right k n
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hK.two_le
  set D := (ℓ : ℝ) - 1 with hD
  have hD1 : 1 ≤ D := by linarith
  set lam := Real.log ℓ with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hlamD : lam ≤ D := log_le_pred ℓ hK.one_lt.le
  set c₀ := Real.log (2 * π)

  have hlk : Real.log k = Real.log g + lam := by
    rw [← hgk, Nat.cast_mul, Real.log_mul (by exact_mod_cast hg0.ne') (by exact_mod_cast hK.ne_zero)]
  have hν : Real.log (n / g : ℕ) = Real.log n - Real.log g := log_div_nat hgn hn
  have hck : ckn T k n = lam / D * (Real.log (n / g : ℕ) - Real.log T + lam / 2) := by
    simp only [ckn, ← hgdef]
    have hK' : k / g = ℓ := rfl
    rw [hK', if_neg hK.one_lt.ne', if_pos hK]
  have hφ : (Nat.totient ℓ : ℝ) = D := by
    rw [Nat.totient_prime hK, Nat.cast_sub hK.one_lt.le, Nat.cast_one]
  unfold term
  rw [← hℓdef, Gdiv_prime β hK, if_neg hkn, add_zero, hck, hφ, log_Y hT hk hn, hlk, hν]
  have hqq : (ℓ : ℝ) / ((ℓ : ℝ) - 1) = 1 + 1 / D := by
    rw [← hD]; field_simp; ring
  rw [hqq]
  have hD0 : D ≠ 0 := by linarith
  have hid : b * (-lam * (Real.log g + lam + Real.log T - c₀ - Real.log n) + lam ^ 2 / 2 - β.β₁ * lam
      + lam ^ 2 * (1 + 1 / D)) / D - b * (lam / D * (Real.log n - Real.log g - Real.log T + lam / 2)) =
      b * (lam * (c₀ - β.β₁) / D + lam / D * (lam / D)) := by
    field_simp
    ring
  rw [hid, abs_mul]
  have hq0 : 0 ≤ lam / D := div_nonneg hlam0 (by linarith)
  have hq1 : lam / D ≤ 1 := (div_le_one (by linarith)).mpr hlamD
  have hin : |lam * (c₀ - β.β₁) / D + lam / D * (lam / D)| ≤ C1 β * (lam / D) := by
    have e : lam * (c₀ - β.β₁) / D = (c₀ - β.β₁) * (lam / D) := by ring
    rw [e]
    calc |(c₀ - β.β₁) * (lam / D) + lam / D * (lam / D)|
        ≤ |(c₀ - β.β₁) * (lam / D)| + |lam / D * (lam / D)| := abs_add_le _ _
      _ = |c₀ - β.β₁| * (lam / D) + lam / D * (lam / D) := by
          rw [abs_mul, abs_of_nonneg hq0, abs_of_nonneg (mul_nonneg hq0 hq0)]
      _ ≤ |c₀ - β.β₁| * (lam / D) + 1 * (lam / D) := by nlinarith
      _ = C1 β * (lam / D) := by unfold C1; ring
  calc |b| * _ ≤ 1 * (C1 β * (lam / D)) := mul_le_mul hb hin (abs_nonneg _) zero_le_one
    _ = C1 β * (lam / D) := one_mul _

theorem term_two (β : Betas) (T : ℝ) {k n : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK1 : kred k n ≠ 1) (hKp : ¬ (kred k n).Prime) (h2 : (kred k n).primeFactors.card = 2) (b : ℝ) :
    term β T b k n = 0 := by
  set K := kred k n with hKdef
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)
  have hKsq : Squarefree K := hsq.squarefree_of_dvd hKdvd
  have hkn : ¬ k ∣ n := fun h => hK1 ((kred_eq_one_iff hk).mpr h)
  obtain ⟨ℓ₁, ℓ₂, hne, hpf⟩ := Finset.card_eq_two.mp h2
  have hK12 : K = ℓ₁ * ℓ₂ := by
    rw [← Nat.prod_primeFactors_of_squarefree hKsq, hpf, Finset.prod_pair hne]
  have h₁ : ℓ₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have h₂ : ℓ₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hck : ckn T k n = Real.log ℓ₁ / ((ℓ₁ : ℝ) - 1) * (Real.log ℓ₂ / ((ℓ₂ : ℝ) - 1)) := by
    simp only [ckn]
    have hK' : k / Nat.gcd k n = K := rfl
    rw [hK', if_neg hK1, if_neg hKp, if_pos ⟨hKsq, h2⟩, hpf, Finset.prod_pair hne]
  have hcop : Nat.Coprime ℓ₁ ℓ₂ := (Nat.coprime_primes h₁ h₂).mpr hne
  have hφ : (Nat.totient K : ℝ) = ((ℓ₁ : ℝ) - 1) * ((ℓ₂ : ℝ) - 1) := by
    rw [hK12, Nat.totient_mul hcop, Nat.totient_prime h₁, Nat.totient_prime h₂, Nat.cast_mul,
      Nat.cast_sub h₁.one_lt.le, Nat.cast_sub h₂.one_lt.le, Nat.cast_one]
  have hd1 : (ℓ₁ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ₁ := by exact_mod_cast h₁.two_le
    linarith
  have hd2 : (ℓ₂ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ₂ := by exact_mod_cast h₂.two_le
    linarith
  unfold term
  rw [← hKdef, hK12, Gdiv_two β h₁ h₂ hne, if_neg hkn, add_zero, hck, ← hK12, hφ]
  field_simp
  ring

theorem term_three (β : Betas) (T : ℝ) {k n : ℕ} (hk : 0 < k) (hsq : Squarefree k)
    (hK1 : kred k n ≠ 1) (hKp : ¬ (kred k n).Prime) (h2 : (kred k n).primeFactors.card ≠ 2) (b : ℝ) :
    term β T b k n = 0 := by
  set K := kred k n with hKdef
  have hKdvd : K ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)
  have hKsq : Squarefree K := hsq.squarefree_of_dvd hKdvd
  have hK0 : K ≠ 0 := hKsq.ne_zero
  have hkn : ¬ k ∣ n := fun h => hK1 ((kred_eq_one_iff hk).mpr h)
  have h3 : 3 ≤ K.primeFactors.card := by
    have hc0 : K.primeFactors.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
      rcases h with h | h
      · exact hK0 h
      · exact hK1 h
    have hc1 : K.primeFactors.card ≠ 1 := by
      intro h
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
      apply hKp
      have : K = p := by rw [← Nat.prod_primeFactors_of_squarefree hKsq, hp, Finset.prod_singleton]
      rw [this]
      exact Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    omega
  have hck : ckn T k n = 0 := by
    simp only [ckn]
    have hK' : k / Nat.gcd k n = K := rfl
    rw [hK', if_neg hK1, if_neg hKp, if_neg (fun h => h2 h.2)]
  unfold term
  rw [← hKdef, Gdiv_three β hKsq h3, if_neg hkn, add_zero, hck]
  simp

end Ident

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_IdentTerm
