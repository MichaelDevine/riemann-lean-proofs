/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Fixed-polynomial limits for the complement in the forty-box proof.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic
open scoped BigOperators Polynomial
open Filter Topology

noncomputable section
namespace FortyBoxClipped

abbrev Interval := Set.Icc (0:ℝ) 1
abbrev Slope := C(Interval, ℝ)

def clipped (a : ℝ) (p : ℕ) : Slope :=
  ⟨fun x => (max (a-(x:ℝ)) 0)^p, by fun_prop⟩

def asSlopes {n : ℕ} (p : Fin n → ℝ[X]) : Fin n → Slope :=
  fun i => (p i).toContinuousMapOn Interval

/-- Each unmarked polynomial slope is the derivative of an admissible polynomial taper. -/
theorem primitive_ok (p : ℝ[X]) :
    ∃ q : ℝ[X], q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q, hq, hq0⟩ := hp
    obtain ⟨s, hs, hs0⟩ := hr
    exact ⟨q+s, by simp [hq,hs], by simp [hq0,hs0]⟩
  | monomial n a =>
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    refine ⟨Polynomial.monomial (n+1) (a / ((n:ℝ)+1)), ?_, ?_⟩
    · simp [Polynomial.derivative_monomial_succ, hn]
    · simp [Polynomial.eval_monomial]

/-- This selects all polynomial slopes before any height limit, for any strict
lower comparison of a continuous finite-row certificate functional. -/
theorem select_polynomials {n : ℕ} (score : (Fin n → Slope) → ℝ)
    (hc : Continuous score) (u : Fin n → Slope) {target : ℝ}
    (ht : target < score u) : ∃ p : Fin n → ℝ[X], target < score (asSlopes p) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u))
    (score u - target) (sub_pos.mpr ht)
  choose p hp using fun i => exists_polynomial_near_continuousMap 0 1 (u i) δ hδ
  have hd : dist (asSlopes p) u < δ :=
    (dist_pi_lt_iff hδ).2 (fun i => by simpa [asSlopes, dist_eq_norm] using hp i)
  have hval := hb hd
  rw [Real.dist_eq] at hval
  exact ⟨p, by linarith [(abs_lt.mp hval).1]⟩

/-- Even equality at the exact spline score follows with the fixed-taper
height limit first. The threshold may depend on every polynomial coefficient. -/
theorem sharp_of_polynomials {n : ℕ} (score : (Fin n → Slope) → ℝ)
    (hc : Continuous score) (u : Fin n → Slope) (count simple : ℝ → ℝ)
    (hn : ∀ T, 0 ≤ count T)
    (hp : ∀ p : Fin n → ℝ[X], ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (score (asSlopes p) - ε) * count T ≤ simple T) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (score u - ε) * count T ≤ simple T := by
  intro ε hε
  obtain ⟨p,hp'⟩ := select_polynomials score hc u (target := score u - ε/2) (by linarith)
  obtain ⟨T₀,hT₀⟩ := hp p (ε/2) (by linarith)
  refine ⟨T₀, fun T hT => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hp'] :
    score u - ε ≤ score (asSlopes p) - ε/2) (hn T)).trans (hT₀ T hT)

/-- Explicit continuously extended variational score. The linear forms
contain the word response and the detector cross terms. The square term
is integration of squared residual slopes against the ordinary BHB metric. -/
def trial {n : ℕ} (base cost : ℝ) (L : Fin n → Slope →L[ℝ] ℝ)
    (I : Slope →L[ℝ] ℝ) (u : Fin n → Slope) : ℝ :=
  base + ∑ i, (2 * L i (u i) - cost * I (u i * u i))

theorem trial_continuous {n : ℕ} (base cost : ℝ) (L : Fin n → Slope →L[ℝ] ℝ)
    (I : Slope →L[ℝ] ℝ) : Continuous (trial base cost L I) := by
  unfold trial
  fun_prop

/-- Legendre subtraction preserves continuity of all the clipped channels. -/
def residual (a : ℝ) (p : ℕ) (poly : ℝ[X]) : Slope :=
  clipped a p - poly.toContinuousMapOn Interval

/-- Exact pointwise representation of the primitive by one global polynomial
and one shorter power taper. The short term is written in normalized coordinates. -/
theorem cutoff_power (a v : ℝ) (p : ℕ) (ha : a < 1) :
    (max (a-v) 0)^(p+1) = (a-v)^(p+1) -
      (-1:ℝ)^(p+1) * (1-a)^(p+1) * (max ((v-a)/(1-a)) 0)^(p+1) := by
  have hpos : 0 < 1-a := by linarith
  by_cases h : v ≤ a
  · rw [max_eq_left (by linarith), max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (by linarith) hpos.le)]
    simp
  · have hp : 0 ≤ (v-a)/(1-a) := div_nonneg (by linarith) hpos.le
    rw [max_eq_right (by linarith), max_eq_left hp]
    have he : a-v = (-1:ℝ)*(1-a)*((v-a)/(1-a)) := by field_simp [hpos.ne'] <;> ring
    rw [he, mul_pow, mul_pow]
    simp

end FortyBoxClipped
end
