/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Exact clipped-spline moments. The beta integral comes from the accepted
Devine eight-detector proof and retains its original attribution.
-/
import ClippedBetaIntegral

noncomputable section
open MeasureTheory
namespace FortyBoxSpline

def betaQ (a : ℚ) (j p : ℕ) : ℚ :=
  ((j.factorial * p.factorial : ℕ) : ℚ) / ((j+p+1).factorial : ℚ) * a^(j+p+1)

theorem betaQ_spec (a : ℚ) (j p : ℕ) :
    (∫ t in (0:ℝ)..(a:ℝ), ((a:ℝ)-t)^p * t^j) = (betaQ a j p : ℝ) := by
  rw [taper_beta_integral]
  simp [betaQ]

/-- Clip at the interior knot, including endpoints of the finite-height interval. -/
theorem trim (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (p : ℕ) (g : ℝ → ℝ)
    (hg : Continuous g) :
    (∫ t in (0:ℝ)..1, (max (a-t) 0)^(p+1) * g t) =
    (∫ t in (0:ℝ)..a, (a-t)^(p+1) * g t) := by
  let F := fun t : ℝ => (max (a-t) 0)^(p+1)*g t
  have hf : Continuous F := by dsimp [F]; fun_prop
  have hA : (∫ t in (0:ℝ)..a, F t) = ∫ t in (0:ℝ)..a, (a-t)^(p+1)*g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h0] at ht
    simp [F, max_eq_left (sub_nonneg.mpr ht.2)]
  have hB : (∫ t in a..1, F t) = 0 := by
    calc
      _ = ∫ t in a..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le h1] at ht
        simp [F,max_eq_right (sub_nonpos.mpr ht.1)]
      _ = 0 := by simp
  change (∫ t in (0:ℝ)..1, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
    (hf.intervalIntegrable a 1), hA, hB, add_zero]

theorem moment_spec (a : ℚ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (j p : ℕ) :
    (∫ t in (0:ℝ)..1, (max ((a:ℝ)-t) 0)^(p+1)*t^j) =
      (betaQ a j (p+1) : ℝ) := by
  rw [trim (a:ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1) p
    (fun t : ℝ => t^j) (by fun_prop)]
  exact betaQ_spec a j (p+1)

/-- Exact raw inner product on the common support. Small powers in the
forty-box data make this finite recursion an alternative to the binomial sum. -/
def overlapQ (a b : ℚ) : ℕ → ℕ → ℚ
  | p, 0 => betaQ a 0 p
  | p, q+1 => (b-a)*overlapQ a b p q + overlapQ a b (p+1) q
termination_by _ q => q

theorem overlapQ_spec (a b : ℚ) (p q : ℕ) :
    (∫ t in (0:ℝ)..(a:ℝ), ((a:ℝ)-t)^p*((b:ℝ)-t)^q) = (overlapQ a b p q : ℝ) := by
  induction q generalizing p with
  | zero => simpa [overlapQ] using betaQ_spec a 0 p
  | succ q ih =>
    let f := fun t : ℝ => ((a:ℝ)-t)^p*((b:ℝ)-t)^q
    let g := fun t : ℝ => ((a:ℝ)-t)^(p+1)*((b:ℝ)-t)^q
    have hf : Continuous (fun t : ℝ => ((b:ℝ)-(a:ℝ))*f t) := by dsimp [f]; fun_prop
    have hg : Continuous g := by dsimp [g]; fun_prop
    have heq : (fun t : ℝ => ((a:ℝ)-t)^p*((b:ℝ)-t)^(q+1)) =
        fun t => ((b:ℝ)-(a:ℝ))*f t + g t := by
      funext t
      dsimp [f,g]
      ring
    rw [heq, intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
      intervalIntegral.integral_const_mul]
    dsimp only [f,g]
    rw [ih p, ih (p+1), overlapQ]
    push_cast
    ring

theorem clipped_pair (a b : ℚ) (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : a ≤ 1) (p q : ℕ) :
    (∫ t in (0:ℝ)..1, (max ((a:ℝ)-t) 0)^(p+1)*(max ((b:ℝ)-t) 0)^(q+1)) =
      (overlapQ a b (p+1) (q+1) : ℝ) := by
  rw [trim (a:ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1) p
    (fun t : ℝ => (max ((b:ℝ)-t) 0)^(q+1)) (by fun_prop), ← overlapQ_spec]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by exact_mod_cast h0 : (0:ℝ) ≤ a)] at ht
  have htb : t ≤ (b:ℝ) := ht.2.trans (by exact_mod_cast hab)
  change ((a:ℝ)-t)^(p+1) * (max ((b:ℝ)-t) 0)^(q+1) =
    ((a:ℝ)-t)^(p+1) * ((b:ℝ)-t)^(q+1)
  rw [max_eq_left (sub_nonneg.mpr htb)]

end FortyBoxSpline
end
