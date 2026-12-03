/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The smoothed localizer inequality for mixed-orientation vectors.
   `loc_smooth_mixed` is `Distinct67.WPA.loc_smooth_aux` of Kristian Muri Knausgård's Lean development
   "A formal proof, assuming the Riemann hypothesis, that at least 85.669% of the zeros of the Riemann
   zeta function are distinct" (28 November 2026, Apache-2.0; module `PublicLayer039` of this archive),
   with one change: the vector at each zero is any complex vector whose entries have the absolute
   values of letter polynomials of length at most one, instead of the value or the conjugate value of
   such a polynomial. The proof is Knausgård's, copied with `(x i).eval L ψ T z` replaced by `v i T z`:
   it uses the vector only through `pointwise_lower`, `abs_locForm_le` and the two norm bounds
   `loc_sup` and `loc_mean_square`. The observation that the proof allows this is Carbon's.
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer040
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

variable {ν : ℕ}

set_option maxHeartbeats 2000000 in

/-- The smoothed localizer inequality for arbitrary vectors whose absolute values are those of
letter polynomials of length at most one. `loc_smooth_aux` is the case `v i = (x i).eval L ψ`. -/
theorem loc_smooth_mixed (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (ι : Type) [Fintype ι] (P : ι → MvPolynomial (Fin nL) ℝ) (hP : ∀ i, lpLenLE L (P i) 1)
    (v : ι → ℝ → ℂ → ℂ) (hv : ∀ i T (z : ℂ), ‖v i T z‖ = ‖lpEval L ψ T z (P i)‖)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0) :
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => v i T z) z) := by
  classical
  intro ε hε

  obtain ⟨K, hK, hErr⟩ := Mfull_err hRH
  obtain ⟨A₀, hA₀, hcnt⟩ := count_le
  obtain ⟨Cw, hCw, hcwev⟩ := sum_cw_le hRH w
  obtain ⟨B, hB0, hB⟩ := h_small' w
  obtain ⟨Ch, hCh, hhl⟩ := h_large w
  obtain ⟨Kd, hKd, hdy⟩ := dyadic_tail w hCh hhl

  choose Cs Ts hCs hTs using fun i => loc_sup L hL hψ hψ1 (P i) (hP i)
  choose Cm Tm hCm hTm using fun i => loc_mean_square hRH w L hL hψ hψ1 (P i) (hP i)
  set Cx := ∑ i, Cs i ^ 2
  set CX := ∑ i, Cm i
  have hCx : 0 ≤ Cx := by positivity
  have hCX : 0 ≤ CX := Finset.sum_nonneg fun i _ => hCm i
  have hevnorm : ∀ i T (z : ℂ), ‖v i T z‖ = ‖lpEval L ψ T z (P i)‖ := hv

  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set A := ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)
  set Hs := ∑ p, ∑ q, |H p q|
  set trH := H.trace
  have hBV : ∀ j, 0 ≤ (W j).bvNorm := fun j => (W j).bvNorm_nonneg
  have hcG : 0 ≤ cG := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := hBV j; have := hBV k; positivity
  have hHs : 0 ≤ Hs := by positivity
  have htr : 0 ≤ trH := hH.trace_nonneg
  set Mc := ∑ j, ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 * (2 * Real.log 4 + 16)) +
    μ * (W j).bvNorm * (W k).bvNorm)
  have hψi : 0 < ψ⁻¹ := inv_pos.mpr hψ
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hMc : 0 ≤ Mc := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := hBV j; have := hBV k; positivity
  set δ := (1 - ψ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  set T₀ := ∑ i, |Ts i| + ∑ i, |Tm i| + 5
  have hTs₀ : ∀ i, Ts i ≤ T₀ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |Ts i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |Tm i| := by positivity
    linarith [le_abs_self (Ts i)]
  have hTm₀ : ∀ i, Tm i ≤ T₀ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |Tm i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |Ts i| := by positivity
    linarith [le_abs_self (Tm i)]
  have hT₀5 : 5 ≤ T₀ := by
    have : 0 ≤ ∑ i, |Ts i| + ∑ i, |Tm i| := by positivity
    simp only [T₀]; linarith

  set N₂ := (2 * 2 + 5) * A₀ * Real.log (2 + 5)
  set c₀ := N₂ * (4 * B) * (Hs * Mc * Cx)
  set c₁ := 2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)
  set c₂ := K * (2 * π / ψ) ^ 2 * (2 + 2 / δ)
  set c₃ := B * (6 * A₀) + Cw
  set c₄ := trH * cG * Kd * Ch * CX
  have hN₂ : 0 ≤ N₂ := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2 + 5); positivity
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  set ε' := ε / (12 * π)
  have hε' : 0 < ε' := by positivity

  have ev0 := eventually_small (a := 0) (by norm_num) c₀ 0 hε'
  have ev1 := eventually_small (a := ψ - 1 / 2) (by linarith) (trH * A * Cx * (c₁ * c₃)) 0 hε'
  have ev2 := eventually_small (a := ψ + δ) (by rw [hδdef]; linarith) (trH * A * Cx * (c₂ * c₃)) 1 hε'
  have ev3 := Real.tendsto_log_atTop.eventually_ge_atTop (c₄ / ε')
  filter_upwards [eventually_ge_atTop T₀, hcwev, ev0, ev1, ev2, ev3] with T hT hcwT h0 h1 h2 h3
  have hT5 : 5 ≤ T := le_trans hT₀5 hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  obtain ⟨hL1, hϱ, hexp, hℓ, hNc⟩ := crude_T hψ hψ1.le hT5
  set Lg := Real.log T
  have hTψ2 : 1 ≤ T ^ (ψ / 2) := Real.one_le_rpow hT1.le (by positivity)
  have hsq : ∀ i (z : Zeta23.zetaZeroConfig.carrier), ‖v i T z‖ ^ 2 ≤ Cs i ^ 2 * T ^ ψ := by
    intro i z
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    rw [hevnorm]
    have h := hTs i T (le_trans (hTs₀ i) hT) (z : ℂ) hre
    have hp : (T ^ (ψ / 2)) ^ 2 = T ^ ψ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    calc ‖lpEval L ψ T (z : ℂ) (P i)‖ ^ 2 ≤ (Cs i * T ^ (ψ / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Cs i ^ 2 * T ^ ψ := by rw [mul_pow, hp]
  set X : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => ∑ i, ‖v i T z‖ ^ 2
  have hX0 : ∀ z, 0 ≤ X z := fun z => by positivity
  have hXb : ∀ z, X z ≤ Cx * T ^ ψ := fun z => by
    simp only [X, Cx, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hsq i z
  have hMo : ∀ (z : Zeta23.zetaZeroConfig.carrier) j k,
      ‖(Mo W ψ T z - (μ : ℂ) • ccStar W) j k‖ ≤ Mc * T ^ (ψ / 2) := by
    intro z j k
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    refine (norm_Mo_sub_le W hψ hT1 μ hre j k).trans ?_
    have hsqrt : Real.sqrt (T ^ ψ) = T ^ (ψ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
    rw [hsqrt]
    set c := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
    have hc : 0 ≤ c := by have := hBV j; have := hBV k; positivity
    have hterm : c * (1 + 2 / Lg * ((2 * Real.log 4 + 16) * T ^ (ψ / 2))) + μ * (W j).bvNorm * (W k).bvNorm ≤
        (c * (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm) * T ^ (ψ / 2) := by
      have h2L : 2 / Lg ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hμ0 : 0 ≤ (μ : ℝ) * (W j).bvNorm * (W k).bvNorm := by have := hBV j; have := hBV k; positivity
      have hA4 : 0 ≤ 2 * Real.log 4 + 16 := by positivity
      have : 2 / Lg * ((2 * Real.log 4 + 16) * T ^ (ψ / 2)) ≤ 2 * (2 * Real.log 4 + 16) * T ^ (ψ / 2) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this hc]
    refine hterm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hj := Finset.single_le_sum (f := fun j => ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
      (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun j _ =>
        Finset.sum_nonneg fun k _ => by have := hBV j; have := hBV k; positivity) (Finset.mem_univ j)
    have hk := Finset.single_le_sum (f := fun k => (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
      (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun k _ => by
        have := hBV j; have := hBV k; positivity) (Finset.mem_univ k)
    exact hk.trans hj
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z =>
    χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => v i T z) z
  have hfb : ∀ z, |f z| ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by
    intro z
    obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult z)
    have hlf := abs_locForm_le W ψ T μ H (fun i => v i T z) z (hMo z)
    simp only [f, abs_mul, abs_of_nonneg hχ0]
    have hl0 := abs_nonneg (locForm W ψ T μ H (fun i => v i T z) z)
    calc χ (Zeta23.zeroMult z) * |locForm W ψ T μ H (fun i => v i T z) z|
        ≤ 1 * |locForm W ψ T μ H (fun i => v i T z) z| := by gcongr
      _ ≤ Hs * (Mc * T ^ (ψ / 2)) * X z := by rw [one_mul]; exact hlf
      _ ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by gcongr; exact hXb z
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  have hsumm : Summable fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f z := by
    refine ((TMA.summable_cw hRH w hT0).mul_right (Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ))).of_norm_bounded
      fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcw0 z)]
    exact mul_le_mul_of_nonneg_left (hfb z) (hcw0 z)
  refine ⟨_, hsumm.hasSum, ?_⟩

  set G1 := trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)
  have hlamγ : ∀ γ : ℝ, lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Lg := fun γ => by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hfin : ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      -(c₀ + G1 + c₄ * T) ≤ ∑ z ∈ s, TMA.cw w.h T z * f z := by
    intro s
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)]
    set s₁ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)
    set s₂ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| < 2)

    have hlow : -c₀ ≤ ∑ z ∈ s₁, TMA.cw w.h T z * f z := by
      set Bcr := Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ)
      have hpt : ∀ z ∈ s₁, -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ TMA.cw w.h T z * f z := by
        intro z hz
        have hz2 := (Finset.mem_filter.mp hz).2
        have hx1 : |(z : ℂ).im / T| ≤ 1 := by rw [abs_div, abs_of_pos hT0, div_le_one hT0]; linarith
        have hcwz : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (4 * B / T ^ 2) := by
          unfold TMA.cw
          refine mul_le_mul_of_nonneg_left ((hB _ hx1).trans ?_) (Nat.cast_nonneg _)
          rw [div_pow, mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : ((z : ℂ).im) ^ 2 ≤ 4 := by nlinarith [sq_abs (z : ℂ).im, abs_nonneg (z : ℂ).im]
          nlinarith
        have h1 := neg_abs_le (f z)
        have h2 := hfb z
        have hB0' : 0 ≤ Bcr := by positivity
        calc -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ -(TMA.cw w.h T z * Bcr) := by
              nlinarith [hcw0 z]
          _ ≤ TMA.cw w.h T z * f z := by nlinarith [hcw0 z]
      have hcnt2 := hcnt 2 (by norm_num) s₁ fun z hz => (Finset.mem_filter.mp hz).2.le
      refine le_trans ?_ (Finset.sum_le_sum hpt)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
      have hTψ : T ^ (ψ / 2) * T ^ ψ ≤ T ^ 2 := by
        have a1 : T ^ (ψ / 2) ≤ T := by
          have := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith : ψ / 2 ≤ 1); rwa [Real.rpow_one] at this
        have a2 : T ^ ψ ≤ T := by
          have := Real.rpow_le_rpow_of_exponent_le hT1.le hψ1.le; rwa [Real.rpow_one] at this
        nlinarith [Real.rpow_nonneg hT0.le (ψ / 2), Real.rpow_nonneg hT0.le ψ]
      calc Bcr * (4 * B / T ^ 2) * ∑ z ∈ s₁, (Zeta23.zeroMult (z : ℂ) : ℝ)
          ≤ Bcr * (4 * B / T ^ 2) * N₂ := by
            exact mul_le_mul_of_nonneg_left hcnt2 (by positivity)
        _ = N₂ * (4 * B) * (Hs * Mc * Cx) * (T ^ (ψ / 2) * T ^ ψ / T ^ 2) := by simp only [Bcr]; ring
        _ ≤ N₂ * (4 * B) * (Hs * Mc * Cx) * 1 := by
            gcongr; rw [div_le_one (by positivity)]; exact hTψ
        _ = c₀ := by simp only [c₀]; ring

    have hpt2 : ∀ z ∈ s₂, -(trH * cG * (TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0)) +
        trH * A * (TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im))) ≤ TMA.cw w.h T z * f z := by
      intro z hz
      have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
      have hE : ∀ j k, ‖Emat W ψ T (lambdaGamma T (z : ℂ).im) z j k‖ ≤
          (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (z : ℂ).im := fun j k => by
        unfold Emat; rw [Matrix.of_apply]; exact hErr W j k hψ hT1 z hγ
      have h := pointwise_lower W hψ hT1 hK μ χ hχ hχμ H hH (fun i => v i T z) z hγ hE
      have h' := mul_le_mul_of_nonneg_left h (hcw0 z)
      simp only [f]
      refine le_trans (le_of_eq ?_) h'
      simp only [X]; ring
    have hhigh : -(trH * cG * (Kd * Ch * CX * T) + G1) ≤ ∑ z ∈ s₂, TMA.cw w.h T z * f z := by
      refine le_trans ?_ (Finset.sum_le_sum hpt2)
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, neg_le_neg_iff]

      have hii : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0) ≤ Kd * Ch * CX * T := by
        rw [← Finset.sum_filter_add_sum_filter_not s₂
          (fun z : Zeta23.zetaZeroConfig.carrier => 2 * π * T < |(z : ℂ).im|)]
        have hzero : ∑ z ∈ s₂.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 2 * π * T < |(z : ℂ).im|),
            TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have h1 := not_lt.mp (Finset.mem_filter.mp hz).2
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hlam : lambdaGamma T (z : ℂ).im ≤ 1 := by
            rw [hlamγ, div_le_one (by linarith)]
            apply Real.log_le_log (by positivity)
            rw [div_le_iff₀ (by positivity)]; linarith
          rw [max_eq_right (by linarith), mul_zero, mul_zero]
        rw [hzero, add_zero]
        have hmean : ∀ U ≥ T, ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
            (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
              ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * X z ≤ CX * U * Real.log U := by
          intro U hU S hS
          simp only [X, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [CX, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have := hTm i T (le_trans (hTm₀ i) hT) U hU S hS
          simp only [hevnorm] at *
          exact this
        have := hdy (T := T) (CQ := CX) (by linarith) hCX X hX0 hmean
          (s₂.filter (fun z : Zeta23.zetaZeroConfig.carrier => 2 * π * T < |(z : ℂ).im|))
          (fun z hz => (Finset.mem_filter.mp hz).2)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) this
        have h1 := (Finset.mem_filter.mp hz).2
        have hγ0 : 0 < |(z : ℂ).im| := by have := Real.pi_pos; nlinarith
        have hlam : 1 ≤ lambdaGamma T (z : ℂ).im := by
          rw [hlamγ, le_div_iff₀ (by linarith), one_mul]
          apply Real.log_le_log hT0
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [max_eq_left (by linarith), hlamγ]

      have hi : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
          Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
        set E₁ := 2 * Real.exp (ψ * Lg / 2) * (2 * π / (ψ * Lg)) ^ 2 + K * (2 * π / (ψ * Lg))
        set E₂ := K * (2 * π / (ψ * Lg)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Lg / (2 * π)))
        obtain ⟨hE₁', hE₂'⟩ := E_bounds (K := K) (δ := δ) hψ hψ1.le hT5 hK hδ
        have hE₁ : 0 ≤ E₁ := by positivity
        have hE₂ : 0 ≤ E₂ := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ψ * Lg / (2 * π) by
            have : 0 ≤ ψ * Lg / (2 * π) := by positivity
            linarith)
          positivity
        have hsplit : ∀ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
            Cx * T ^ ψ * (TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) := by
          intro z hz
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
          have he := errProf_split hK hψ hT1 hγ hδ hδ1
          have he0 := errProf_nonneg hK hψ hT1 hγ
          calc TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im)
              ≤ TMA.cw w.h T z * (Cx * T ^ ψ * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hXb z) he he0 (by positivity)) (hcw0 z)
            _ = _ := by ring
        refine (Finset.sum_le_sum hsplit).trans ?_
        rw [← Finset.mul_sum]
        have hS := sum_errProf_le w hB0 hB (by linarith) hδ hδ1 hE₁ hE₂
          (hcnt T hT0.le) (fun s => hcwT s) s₂ (fun z hz => not_lt.mp (Finset.mem_filter.mp hz).2)
        refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
        have hNc' : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg ≤ c₃ * T * Lg := by
          have := mul_le_mul_of_nonneg_left hNc (by positivity : (0 : ℝ) ≤ B * A₀)
          have e : c₃ * T * Lg = B * A₀ * (6 * T * Lg) + Cw * T * Lg := by simp only [c₃]; ring
          rw [e]
          have e2 : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) = B * A₀ * ((2 * T + 5) * Real.log (T + 5)) := by
            ring
          linarith
        have hN0 : 0 ≤ B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg := by
          have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
          have := Real.log_nonneg hT1.le
          positivity
        exact err_alg hT0 hCx hE₁ hE₂ hN0 hc₁ hc₂ (by linarith) hE₁' hE₂' hNc'
      have a1 := mul_le_mul_of_nonneg_left hii (by positivity : 0 ≤ trH * cG)
      have a2 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ trH * A)
      have e : trH * A * (Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)) = G1 := by
        simp only [G1]; ring
      rw [e] at a2
      exact add_le_add a1 a2
    have := add_le_add hlow hhigh
    have e : c₄ * T = trH * cG * (Kd * Ch * CX * T) := by simp only [c₄]; ring
    rw [e]
    linarith
  have hv : -(c₀ + G1 + c₄ * T) ≤ ∑' z : Zeta23.zetaZeroConfig.carrier, TMA.cw w.h T z * f z :=
    ge_of_tendsto hsumm.hasSum (Eventually.of_forall hfin)
  refine le_trans ?_ hv
  have h0' : c₀ ≤ ε' * T := by simpa using h0
  have h1' : trH * A * Cx * (c₁ * c₃) * T ^ (ψ - 1 / 2) ≤ ε' * T := by simpa using h1
  have h2' : trH * A * Cx * (c₂ * c₃) * T ^ (ψ + δ) * Lg ≤ ε' * T := by simpa using h2
  have hc4 : c₄ ≤ ε' * Lg := by rw [div_le_iff₀ hε'] at h3; linarith
  have hG1 : G1 ≤ 2 * (ε' * T * Lg) := by
    have a1 := mul_le_mul_of_nonneg_right h1' (by linarith : (0 : ℝ) ≤ Lg)
    have a2 := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ Lg)
    have e : G1 = trH * A * Cx * (c₁ * c₃) * T ^ (ψ - 1 / 2) * Lg +
        trH * A * Cx * (c₂ * c₃) * T ^ (ψ + δ) * Lg * Lg := by simp only [G1]; ring
    rw [e]; linarith
  exact final_arith hε hT0 hL1 h0' hG1 hc4


#print axioms loc_smooth_mixed
end WPA

end Distinct67
end
