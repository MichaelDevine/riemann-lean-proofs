/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The squarefree part of (mollifier) x (kernel polynomial) against a conjugated coefficient
   polynomial, under RH. Generalizes `squarefree_limit` (where the conjugated polynomial is `1`):
   for a right-hand coefficient family `a'` with the public condition `CondN`, the mean of
   `Re (ζ′ X_sf / log T · conj X_{a'})` over the zeros is the limit of the public main term
   `MM T coefSf a'`. Nothing here evaluates that main term. -/
import ShortForwardWords
noncomputable section
open MeasureTheory Filter Topology Distinct67
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- The public main term is homogeneous in its left argument. -/
theorem MM_div_left (T : ℝ) (y a : ℕ → ℝ) (M : ℝ) :
    WPD.MM T (fun k => y k / M) a = WPD.MM T y a / M := by
  unfold WPD.MM
  have e : ∀ k n : ℕ, y k / M * a n / n * WPD.ckn T k n = y k * a n / n * WPD.ckn T k n * M⁻¹ := by
    intro k n; ring
  simp_rw [e, tsum_mul_right]
  ring

/-- Mean of the squarefree part against a conjugated coefficient polynomial. -/
theorem squarefree_mixed_limit (rh : RiemannHypothesis) (w : BHB.Weight) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 ≤ R) (hθR : θ + R < 1 / 2) (b a : ℝ → ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1 - un T k / θ)
    (hbsq : ∀ᶠ T : ℝ in atTop, ∀ k, b T k ≠ 0 → Squarefree k)
    (hasq : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 → Squarefree m)
    (habd : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A * ∏ p ∈ m.primeFactors, un T p)
    {h : ℝ} (hh : 0 < h) (hh' : h < 1) (R' : ℕ) (M' : ℝ) (a' : ℝ → ℕ → ℝ)
    (hcond : ∀ᶠ T : ℝ in atTop, WPD.CondN h R' M' T (a' T))
    {c : ℝ} (hc : Tendsto (fun T => WPD.MM T (coefSf θ R T (b T) (a T)) (a' T)) atTop (𝓝 c)) :
    MomentLimit w.toHeightWeight (fun T z => (deriv riemannZeta z *
      (∑ n ∈ Krange (θ + R) T, ((coefSf θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) /
        (Real.log T : ℂ) * star (WPD.Xpoly (a' T) z)).re) c := by
  have hθR0 : 0 < θ + R := by linarith
  set M : ℝ := (θ + R) / θ * A * Real.exp 1 + 1 with hM
  have hM0 : 0 < M := by positivity
  set g := sfFamily θ R M b a with hg
  have key : ∀ᶠ T : ℝ in atTop, ∀ n, coefSf θ R T (b T) (a T) n =
      M * (WPD.molCoef Polynomial.X (θ + R) T n * g.w (Real.log T) n) := by
    filter_upwards [hb, hbsq, hasq, habd, eventually_gt_atTop (1:ℝ)] with T hbT hbsqT hasqT habdT hT n
    refine coefSf_eq_weighted (by linarith) b a hM0 n ?_
    refine (abs_coefSf_le hθ hR (by linarith) hT (b T) (a T) hA hbT hbsqT hasqT habdT n).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (abs_nonneg _)
  have hMM : ∀ᶠ T : ℝ in atTop,
      WPD.MM T (coefSf θ R T (b T) (a T)) (a' T) / M =
        WPD.MM T (FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T) (a' T) := by
    filter_upwards [key] with T hkey
    have hx : FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T =
        fun k => coefSf θ R T (b T) (a T) k / M := by
      funext k
      change WPD.molCoef Polynomial.X (θ + R) T k * g.w (Real.log T) k = _
      rw [hkey k]; field_simp
    rw [hx, MM_div_left]
  have hlim : Tendsto (fun T => WPD.MM T
      (FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T) (a' T)) atTop (𝓝 (c / M)) :=
    (hc.div_const M).congr' hMM
  have h0 := FortyBoxMixed.Distinct67.WPD.XuAux.momentLimit_of_condN g rh w Polynomial.X
    (by simp) hθR0 hθR hh hh' R' M' a' hcond hlim
  have h1 := h0.const_mul M
  rw [mul_div_cancel₀ c hM0.ne'] at h1
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ h1
  filter_upwards [key, eventually_gt_atTop (1:ℝ)] with T hkey hT z
  have hT0 : (0:ℝ) < T := by linarith
  have es : (∑ n ∈ Krange (θ + R) T, ((coefSf θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) =
      (M:ℂ) * FortyBoxMixed.Distinct67.Bmol g Polynomial.X (θ + R) T z := by
    unfold FortyBoxMixed.Distinct67.Bmol FortyBoxMixed.LowBand.BmolP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := BHB.Red.one_le_of_mem_Krange hn
    have hbc : FortyBoxMixed.LowBand.bcoefP g (fun x => Polynomial.eval x Polynomial.X) (θ + R) T n =
        WPD.molCoef Polynomial.X (θ + R) T n * g.w (Real.log T) n := by
      change LowBand.bcoefP (fun x => Polynomial.eval x Polynomial.X) (θ + R) T n *
        g.w (Real.log T) n = _
      congr 1
      unfold LowBand.bcoefP WPD.molCoef Ptilde
      rw [if_pos ⟨un_nonneg' hT n, un_le_of_mem hT hn⟩]
      simp only [Polynomial.eval_X]
      rw [taper_eq hθR0 hT hn1]
    rw [hbc, hkey n]
    push_cast
    ring
  rw [es, ← Complex.re_ofReal_mul]
  congr 1
  unfold FortyBoxMixed.Distinct67.detector
  ring

#print axioms squarefree_mixed_limit
end Frontier580
end
