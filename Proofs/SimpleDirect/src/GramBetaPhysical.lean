/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0. The elementary beta integral proof
   is Distinct67.WPF.MAA.beta_int from Kristian Muri Knausgård's public Lean source
   knausgard-rh-localised-simple-71338 (Apache-2.0). The fixed-endpoint
   physical interpretation of the exact forty-box kernel follows below. -/
import MarkedBoundedPhysical
import MarkedGramKernel

open MeasureTheory
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Native

theorem beta_int (b : ℕ) : ∀ (a : ℕ) {θ : ℝ}, 0 ≤ θ →
    ∫ x in (0 : ℝ)..θ, x ^ a * (θ - x) ^ b =
      (a.factorial : ℝ) * b.factorial * θ ^ (a + b + 1) / (a + b + 1).factorial := by
  induction b with
  | zero =>
    intro a θ _
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : ((a : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  | succ b ih =>
    intro a θ hθ
    have h1 : ∀ x : ℝ, x ^ a * (θ - x) ^ (b + 1) = θ * (x ^ a * (θ - x) ^ b) - x ^ (a + 1) * (θ - x) ^ b :=
      fun x => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, ih a hθ, ih (a + 1) hθ]
    · rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring, show a + b + 1 = a + (b + 1) by ring]
      rw [Nat.factorial_succ (a + (b + 1)), Nat.factorial_succ a, Nat.factorial_succ b]
      have e1 : a + (b + 1) = (a + b) + 1 := by ring
      rw [e1, Nat.factorial_succ (a + b)]
      push_cast
      have h2 : (a.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (b.factorial : ℝ) ≠ 0 := by positivity
      have h4 : ((a + b).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _).const_mul θ
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- A positive common-direction exponent integrates the value of both
axis profiles along the diagonal. Exponent zero evaluates them at θ. -/
def diagonalMass (c i k : ℕ) (θ : ℝ) : ℝ :=
  match c with
  | 0 => θ^(i+k)
  | d+1 => (∫ v in (0:ℝ)..θ, v^d*(θ-v)^(i+k))/(d.factorial:ℝ)

theorem diagonal_mass_value (c i k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    diagonalMass c i k θ = ((i+k).factorial:ℝ)*θ^(i+k+c)/(i+k+c).factorial := by
  cases c with
  | zero =>
    simp only [diagonalMass,Nat.add_zero]
    field_simp
  | succ d =>
    change (∫ v in (0:ℝ)..θ, v^d*(θ-v)^(i+k))/(d.factorial:ℝ) = _
    rw [beta_int (i+k) d hθ, show d+(i+k)+1=i+k+(d+1) by omega]
    field_simp

/-- The rational betaValue of the certificate is the normalized
common-direction integral for each surviving axis monomial. -/
theorem physical_beta_value (m j i k c : ℕ) {θ : ℚ} (hθ : 0<θ) :
    ((FortyBoxGram.betaValue m j ((m:ℤ)-i) ((j:ℤ)-k) c θ:ℚ):ℝ) =
      ((m.factorial:ℝ)*j.factorial) /
        ((i.factorial:ℝ)*k.factorial*(θ:ℝ)^(m+j)) * diagonalMass c i k θ := by
  have hθr : (0:ℝ)<θ := by exact_mod_cast hθ
  have hi : (m:ℤ)-((m:ℤ)-i) = (i:ℤ) := by ring
  have hk : (j:ℤ)-((j:ℤ)-k) = (k:ℤ) := by ring
  have hp : (c:ℤ)-((m:ℤ)-i)-((j:ℤ)-k) = ((i+k+c:ℕ):ℤ)-((m+j:ℕ):ℤ) := by push_cast; ring
  have hn : ¬ ((i:ℤ)<0 ∨ (k:ℤ)<0) := by omega
  simp only [FortyBoxGram.betaValue,hi,hk,if_neg hn,Int.toNat_natCast]
  rw [hp,zpow_sub₀ hθ.ne',zpow_natCast,zpow_natCast]
  push_cast
  rw [diagonal_mass_value c i k hθr.le]
  field_simp
  <;> ring

end FortyBoxGram.Native
end

