/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Only monomial fixed-height cross providers are needed for the entire closure.
-/
import ClippedNativeRepresenter
import ClippedMarkedRow
import ClippedPhysicalGram

noncomputable section
open Polynomial
open scoped BigOperators Polynomial
namespace FortyBoxSpline
open FortyBoxClipped Distinct67

def taperGradient : ℝ[X] →ₗ[ℝ] Slope where
  toFun P := P.derivative.toContinuousMapOn Interval
  map_add' P Q := by
    ext x
    change (P+Q).derivative.eval (x:ℝ) = P.derivative.eval (x:ℝ) + Q.derivative.eval (x:ℝ)
    simp
  map_smul' c P := by
    ext x
    change (c • P).derivative.eval (x:ℝ) = c * P.derivative.eval (x:ℝ)
    simp [smul_eq_mul]

theorem gradient_monomial (n : ℕ) :
    taperGradient ((X:ℝ[X])^(n+1)) =
      ((n:ℝ)+1) • restrictUnit (fun x => x^n) (continuous_id.pow n) := by
  ext x
  change (((X:ℝ[X])^(n+1)).derivative.eval (x:ℝ)) = ((n:ℝ)+1)*(x:ℝ)^n
  simp [derivative_X_pow]

private theorem power_expansion (P : ℝ[X]) (hP : P.eval 0=0) :
    P = ∑ i ∈ Finset.range P.natDegree, P.coeff (i+1) • (X:ℝ[X])^(i+1) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_range_succ']
  have h0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero,hP]
  simp [h0,Polynomial.smul_eq_C_mul]

/-- Any spectral mark Y can be used. The only arithmetic hypotheses are its
actual fixed-monomial cross averages, for the one chosen height weight. -/
theorem polynomial_cross (w : TMA.HeightWeight) (Y : ℝ → ℂ → ℂ)
    (L : Slope →L[ℝ] ℝ) (θ : ℝ)
    (h : ∀ n : ℕ, MomentLimit w (fun T z => (detector ((X:ℝ[X])^(n+1)) θ T z *
      star (Y T z)).re) (((n:ℝ)+1)*L (restrictUnit (fun x => x^n) (continuous_id.pow n))))
    (P : ℝ[X]) (hP : P.eval 0 = 0) :
    MomentLimit w (fun T z => (detector P θ T z * star (Y T z)).re) (L (taperGradient P)) := by
  let S := Finset.range P.natDegree
  let a := fun i : ℕ => P.coeff (i+1)
  have expan : P = ∑ i ∈ S, a i • (X:ℝ[X])^(i+1) := power_expansion P hP
  have H := MomentLimit.sum S (fun i _ => (h i).const_mul (a i))
  have val : (∑ i ∈ S, a i*(((i:ℝ)+1)*
      L (restrictUnit (fun x => x^i) (continuous_id.pow i)))) = L (taperGradient P) := by
    conv_rhs => rw [expan]
    simp only [map_sum,map_smul,gradient_monomial,smul_eq_mul]
  rw [val] at H
  apply H.congr
  intro T z
  conv_rhs => rw [expan,WPC.detector_sum,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,Complex.re_ofReal_mul]

theorem polynomial_word (wt : TMA.HeightWeight) (Y : ℝ → ℂ → ℂ)
    (w : M40Ordinary.Word) (θ : ℝ)
    (h : ∀ n : ℕ, MomentLimit wt (fun T z => (detector ((X:ℝ[X])^(n+1)) θ T z *
      star (Y T z)).re) (M40Mixed.mixed [] (n+1) w : ℝ))
    (P : ℝ[X]) (hP : P.eval 0=0) :
    MomentLimit wt (fun T z => (detector P θ T z * star (Y T z)).re)
      (wordFunctional w (taperGradient P)) := by
  apply polynomial_cross wt Y (wordFunctional w) θ _ P hP
  intro n
  rw [functional_monomial]
  exact h n

/-- Marked detector rows use the same polynomial extension as ordinary words. -/
theorem polynomial_marked (wt : TMA.HeightWeight) (Y : ℝ → ℂ → ℂ)
    (r : Array ℕ × ℕ) (hr : r∈M40Witness.allDetectors.toList)
    (hne : r.1.isEmpty=false) (θ : ℚ)
    (h : ∀ n : ℕ, MomentLimit wt (fun T z => (detector ((X:ℝ[X])^(n+1)) θ T z *
      star (Y T z)).re) (FortyBoxGram.gram [] (n+1) r.1.toList r.2 θ : ℝ)) :
    ∃ L : Slope →L[ℝ] ℝ,
      (∀ d : M40Clipped.Direction, d∈M40Clipped.directions → L (residualSlope d)=0) ∧
      ∀ P : ℝ[X], P.eval 0=0 → MomentLimit wt
        (fun T z => (detector P θ T z * star (Y T z)).re) (L (taperGradient P)) := by
  obtain ⟨g,hg,hmono,hzero⟩ := physical_marked_row r hr hne θ
  let L := against (restrictUnit g hg)
  refine ⟨L, ?_, ?_⟩
  · intro d hd
    have inner : d.1≤20 := by
      have all : M40Clipped.directions.all (fun b => decide (b.1≤20)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d hd)
    exact (against_restrict _ _ _ _).trans (hzero _ _ inner)
  · intro P hP
    apply polynomial_cross wt Y L (θ:ℝ) _ P hP
    intro n
    have hn := h n
    rw [hmono] at hn
    simpa only [L,against_restrict] using hn

end FortyBoxSpline
end
