/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Response of an individual rational simplex corner to every monomial slope.
-/
import ClippedMoments
import M40Mixed

noncomputable section
namespace FortyBoxSpline
open M40Mixed

/-- Coefficient of a translated clipped power before applying its knot moment. -/
def cornerCoeff (d i k q : ℕ) : ℚ :=
  (20:ℚ)^(i+k+d)*fact i*fact k*fact q / ((40:ℚ)^d*fact (i+k+d+q))

private theorem fact_ne_zero (n : ℕ) : fact n ≠ 0 := by
  unfold fact
  exact_mod_cast Nat.factorial_ne_zero n

private theorem rescale (c : ℚ) (m n : ℕ) :
    (20:ℚ)^m * (c / 20)^(m+n) = c^(m+n) / 20^n := by
  rw [div_pow, pow_add (20:ℚ)]
  field_simp

/-- For j ≥ 0 use the taper v^(j+1), whose derivative is (j+1)v^j.
The factor on the right is 1 for q=0 and 1/(j+2) for q=1. -/
theorem corner_response (d i k q j cut : ℕ) :
    cornerCoeff d i k q * ((j+1:ℕ):ℚ) * betaQ ((cut:ℚ)/20) j (i+k+d+q) =
      (fact (j+1)*fact q/fact (j+1+q)) * simplex d i k (j+1+q) cut := by
  let m := i+k+d
  have hfact : fact (j+1) = ((j+1:ℕ):ℚ)*fact j := by
    simp [fact, Nat.factorial_succ]
  have e₁ : j+(i+k+d+q)+1 = m+(j+1+q) := by dsimp [m]; omega
  have e₂ : i+k+(j+1+q)+d = m+(j+1+q) := by dsimp [m]; omega
  have scale := rescale (cut:ℚ) m (j+1+q)
  by_cases hc : cut=0
  · subst cut
    simp [simplex,betaQ]
  have reduce : cornerCoeff d i k q * ((j+1:ℕ):ℚ) * betaQ ((cut:ℚ)/20) j (i+k+d+q) =
      (fact (j+1)*fact i*fact k*fact q / ((40:ℚ)^d * fact (m+(j+1+q)))) *
        ((20:ℚ)^m * ((cut:ℚ)/20)^(m+(j+1+q))) := by
    unfold cornerCoeff betaQ
    push_cast
    change (20:ℚ)^m*fact i*fact k*fact q / (40^d*fact (i+k+d+q)) *
        (j+1) * (fact j * fact (i+k+d+q) / fact (j+(i+k+d+q)+1) *
          ((cut:ℚ)/20)^(j+(i+k+d+q)+1)) = _
    rw [e₁, hfact]
    push_cast
    field_simp [fact_ne_zero] <;> ring
  rw [reduce, scale, simplex, if_neg hc, e₂]
  field_simp [fact_ne_zero] <;> ring

theorem correction_zero (j : ℕ) : fact (j+1)*fact 0/fact (j+1+0) = 1 := by
  simp [fact,Nat.factorial_ne_zero]

theorem correction_one (j : ℕ) : fact (j+1)*fact 1/fact (j+1+1) = 1/((j:ℚ)+2) := by
  simp only [fact, Nat.factorial_succ (j+1), Nat.factorial_one, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_add]
  field_simp [Nat.factorial_ne_zero] <;> ring

end FortyBoxSpline
end
