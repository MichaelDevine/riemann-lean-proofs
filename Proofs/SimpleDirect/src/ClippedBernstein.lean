/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Explicit Bernstein trial polynomials for the 95 residual slopes.
-/
import ClippedHighApprox

noncomputable section
open Polynomial Filter Topology
open scoped BigOperators Polynomial unitInterval
namespace FortyBoxSpline
open FortyBoxClipped

/-- All samples are at k/N. When u is a forty-box residual, every coefficient
is rational before the polynomial is considered as a real polynomial. -/
def bernPoly (N : ℕ) (u : Slope) : ℝ[X] :=
  ∑ k : Fin (N+1), bernsteinPolynomial ℝ N k * Polynomial.C (u (bernstein.z k))

theorem bernPoly_spec (N : ℕ) (u : Slope) :
    (bernPoly N u).toContinuousMapOn Interval = bernsteinApproximation N u := by
  ext x
  change (bernPoly N u).eval (x:ℝ) = (bernsteinApproximation N u) x
  simp [bernPoly,Polynomial.eval_finsetSum,bernsteinApproximation,bernstein,smul_eq_mul]

def highBernstein (N : ℕ) (u : Slope) : ℝ[X] := erasedPoly (bernPoly N u)

theorem highBernstein_orthogonal (N : ℕ) (u : Slope) (j : ℕ) (hj : j<23) :
    against (legSlope j) ((highBernstein N u).toContinuousMapOn Interval)=0 := by
  rw [highBernstein,erasedPoly_spec,eraseLow_orthogonal _ _ hj]

theorem highBernstein_tendsto (u : Slope) (hu : eraseLow u=u) :
    Tendsto (fun N => (highBernstein N u).toContinuousMapOn Interval) atTop (𝓝 u) := by
  have h := (eraseLow_cont.tendsto u).comp (bernsteinApproximation_uniform u)
  simpa only [Function.comp_def,highBernstein,erasedPoly_spec,bernPoly_spec,hu] using h

/-- A single explicit degree index works for every row in each finite trial. -/
theorem explicit_strict {n : ℕ} (score : (Fin n → Slope) → ℝ) (hc : Continuous score)
    (u : Fin n → Slope) (hu : ∀ i, eraseLow (u i)=u i) {target : ℝ} (ht : target<score u) :
    ∀ᶠ N : ℕ in atTop, target<score (asSlopes (fun i => highBernstein N (u i))) := by
  have h : Tendsto (fun N : ℕ => asSlopes (fun i => highBernstein N (u i))) atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr (fun i => highBernstein_tendsto _ (hu i))
  exact (tendsto_order.mp ((hc.tendsto u).comp h)).1 target ht

/-- Physical height limits of the explicit rational-sample polynomials alone
suffice, even when equality is requested at the limiting spline score. -/
theorem sharp_explicit {n : ℕ} (score : (Fin n → Slope) → ℝ) (hc : Continuous score)
    (u : Fin n → Slope) (hu : ∀ i, eraseLow (u i)=u i) (count simple : ℝ → ℝ)
    (hn : ∀ T, 0≤count T)
    (hp : ∀ N : ℕ, ∀ ε>0, ∃ T₀ : ℝ, ∀ T≥T₀,
      (score (asSlopes (fun i => highBernstein N (u i)))-ε)*count T ≤ simple T) :
    ∀ ε>0, ∃ T₀ : ℝ, ∀ T≥T₀, (score u-ε)*count T ≤ simple T := by
  intro ε hε
  obtain ⟨N,hN⟩ := (explicit_strict score hc u hu (target:=score u-ε/2) (by linarith)).exists
  obtain ⟨T₀,hT₀⟩ := hp N (ε/2) (by linarith)
  refine ⟨T₀,fun T hT => ?_⟩
  apply le_trans _ (hT₀ T hT)
  exact mul_le_mul_of_nonneg_right (by linarith only [hN]) (hn T)

end FortyBoxSpline
end
