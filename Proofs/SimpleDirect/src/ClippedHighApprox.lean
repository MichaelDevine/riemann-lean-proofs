/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Polynomial approximants preserving every one of the 23 vanishing low moments.
-/
import ClippedContinuousRows

noncomputable section
open Polynomial
open scoped BigOperators Polynomial
namespace FortyBoxSpline
open FortyBoxClipped

def legPoly (j : ℕ) : ℝ[X] :=
  ((List.range (j+1)).map fun i => Polynomial.monomial i (legA j i : ℝ)).sum

theorem legPoly_eval (j : ℕ) (x : ℝ) : (legPoly j).eval x = legFun j x := by
  simp [legPoly,legFun,Polynomial.eval_listSum,List.map_map,Function.comp_def,Polynomial.eval_monomial]

def legSlope (j : ℕ) : Slope := (legPoly j).toContinuousMapOn Interval

private theorem legSlope_eq (j : ℕ) :
    legSlope j = restrictUnit (legFun j) (by
      simpa only [← funext (legPoly_eval j)] using (legPoly j).continuous) := by
  ext x
  exact legPoly_eval _ _

theorem leg_pair (i j : ℕ) (hi : i<23) (hj : j<23) :
    against (legSlope j) (legSlope i) =
      if i=j then 1/(2*(j:ℝ)+1) else 0 := by
  rw [legSlope_eq i,legSlope_eq j,against_restrict]
  have h := leg_orthogonal i j hi hj
  by_cases he : i=j
  · subst i
    simpa [pairing] using h
  · simpa [pairing,he] using h

def eraseLow (u : Slope) : Slope :=
  u - ∑ j ∈ Finset.range 23, ((2*(j:ℝ)+1)*against (legSlope j) u) • legSlope j

theorem eraseLow_cont : Continuous eraseLow := by
  unfold eraseLow
  fun_prop

theorem eraseLow_orthogonal (u : Slope) (j : ℕ) (hj : j<23) :
    against (legSlope j) (eraseLow u) = 0 := by
  simp only [eraseLow,map_sub,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [leg_pair j j hj hj,if_pos rfl]
    have hp : 2*(j:ℝ)+1 ≠ 0 := by positivity
    field_simp [hp] <;> ring
  · intro i hi hij
    rw [leg_pair i j (Finset.mem_range.mp hi) hj,if_neg hij,mul_zero]
  · exact fun hn => (hn (Finset.mem_range.mpr hj)).elim

theorem eraseLow_fixed (u : Slope)
    (h : ∀ j : ℕ, j<23 → against (legSlope j) u=0) : eraseLow u=u := by
  unfold eraseLow
  suffices hs : (∑ j ∈ Finset.range 23, ((2*(j:ℝ)+1)*against (legSlope j) u) • legSlope j)=0 by
    rw [hs,sub_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rw [h _ (Finset.mem_range.mp hj),mul_zero,zero_smul]

theorem remnant_fixed (k p : ℕ) (hk : k≤20) :
    eraseLow (restrictUnit (remnant k p) (cont_remnant k p)) =
      restrictUnit (remnant k p) (cont_remnant k p) := by
  apply eraseLow_fixed
  intro j hj
  rw [legSlope_eq,against_restrict,remnant_orthogonal _ _ _ hk hj]

def erasedPoly (P : ℝ[X]) : ℝ[X] :=
  P - ∑ j ∈ Finset.range 23, C ((2*(j:ℝ)+1)*against (legSlope j)
    (P.toContinuousMapOn Interval)) * legPoly j

theorem erasedPoly_spec (P : ℝ[X]) :
    (erasedPoly P).toContinuousMapOn Interval = eraseLow (P.toContinuousMapOn Interval) := by
  ext x
  change (erasedPoly P).eval (x:ℝ) = (eraseLow _ x)
  simp [erasedPoly,eraseLow,legSlope,Polynomial.eval_finsetSum,smul_eq_mul]

/-- The fixed-height polynomial provider is needed only for exactly orthogonal
slopes. In particular the simple Gram has no neglected low-rank terms even
before the slope approximation limit. -/
theorem sharp_high_only {n : ℕ} (score : (Fin n → Slope) → ℝ)
    (hc : Continuous score) (u : Fin n → Slope) (hu : ∀ i, eraseLow (u i)=u i)
    (count simple : ℝ → ℝ) (hn : ∀ T, 0≤count T)
    (hp : ∀ p : Fin n → ℝ[X], (∀ i j, j<23 → against (legSlope j) (asSlopes p i)=0) →
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (score (asSlopes p)-ε)*count T ≤ simple T) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (score u-ε)*count T ≤ simple T := by
  let adjust : (Fin n → Slope) → Fin n → Slope := fun v i => eraseLow (v i)
  have hcont : Continuous adjust := continuous_pi fun i => eraseLow_cont.comp (continuous_apply i)
  have hpoint : adjust u = u := funext hu
  have hpoly (p : Fin n → ℝ[X]) :
      asSlopes (fun i => erasedPoly (p i)) = adjust (asSlopes p) :=
    funext fun i => erasedPoly_spec (p i)
  have hfixed (p : Fin n → ℝ[X]) (i j) (hj : j<23) :
      against (legSlope j) (asSlopes (fun k => erasedPoly (p k)) i) = 0 := by
    rw [hpoly]
    exact eraseLow_orthogonal _ _ hj
  have H := sharp_of_polynomials (score ∘ adjust) (hc.comp hcont) u count simple hn
    (fun p => by simpa [Function.comp_def,← hpoly] using hp _ (hfixed p))
  simpa [Function.comp_def,hpoint] using H

end FortyBoxSpline
end
