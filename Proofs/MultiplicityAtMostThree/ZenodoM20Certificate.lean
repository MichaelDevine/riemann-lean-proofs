-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Global
import ZenodoM20Imag
import ZenodoM20Local
import ZenodoM20Integrals
import ZenodoM20Pointwise

namespace ZenodoM20

/-- Pointwise global bound, with the constant coordinate normalized to one. -/
theorem global_pointwise (x : Fin 33 → ℝ) (y : Fin 32 → ℝ) (hx : x 0 = 1) :
    (a : ℝ) ≤ quad realQ x + quad imagQ y :=
  global_pointwise_of global_nonneg imag_nonneg x y hx

/-- Pointwise multiple-zero bound. Coordinate 0 is constant, coordinates
1 through 12 are the twelve detector real parts, and 13 through 32 are
real parts of the prime sums. This is an exact inequality before using
the analytic explicit-formula bound for the last twenty coordinates. -/
theorem local_pointwise (x : Fin 33 → ℝ) (y : Fin 32 → ℝ) (hx : x 0 = 1)
    (hd : ∀ i : Fin 33, 0 < i.val → i.val ≤ 12 → x i = 0) :
    (b : ℝ) + (lambda : ℝ)*(1/(h : ℝ)-4-2*∑ k : Fin 20, x (restrictIndex k.succ)) ≤
      quad realQ x + quad imagQ y := by
  rw [quad_restrict x hd]
  exact local_pointwise_of local_nonneg imag_nonneg (fun i => x (restrictIndex i)) y hx

/-- The forward part of the complete contracted second moment is zero if the
forward bin moments vanish within their strict support. All other entries of
F are arbitrary, including all forward terms involving derivatives. -/
theorem forward_sum_zero (F : Fin 32 → Fin 32 → ℝ)
    (hin : ∀ i j : Fin 32, 12 ≤ i.val → 12 ≤ j.val →
      (i.val-12)+(j.val-12)+2 ≤ 20 → F i j = 0) :
    ∑ i : Fin 32, ∑ j : Fin 32,
      ((realQ i.succ j.succ - imagQ i j : ℚ) : ℝ)*F i j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hout : i.val < 12 ∨ j.val < 12 ∨ 20 < (i.val-12)+(j.val-12)+2
  · simp [forward_cancel i j hout]
  · rw [hin i j (by omega) (by omega) (by omega), mul_zero]

theorem parameters_valid : 0 < theta ∧ theta < 1/2 ∧ 0 < h ∧ h < 1 := by decide +kernel

/-- The same contraction in the standard finite-sum notation. -/
theorem contract_finset (μA : Nat → ℚ) (G : Nat → Nat → ℚ) (μW D : Nat → ℚ)
    (R : Nat → Nat → ℚ) :
    contract μA G μW D R =
      realEntry 0 0
      + (∑ i : Fin 12, 2*realEntry 0 (1+i.val)*μA i.val)
      + (∑ i : Fin 12, ∑ j : Fin 12, realEntry (1+i.val) (1+j.val)*G i.val j.val)
      + (∑ j : Fin 20, (2*realEntry 0 (13+j.val)*μW j.val +
          (realEntry (13+j.val) (13+j.val)+imagEntry (12+j.val) (12+j.val))*D j.val/2))
      + (∑ i : Fin 12, ∑ j : Fin 20, 2*realEntry (1+i.val) (13+j.val)*R i.val j.val) := by
  simp only [contract, sums_eq]

/-- The certified proportion, rounded down at 20 decimal places. -/
theorem rate_bound : (99738902533331551278 : ℚ)/10^20 ≤ (b-E)/(b-a) :=
  constants_valid.2.2

end ZenodoM20

#print axioms ZenodoM20.global_pointwise
#print axioms ZenodoM20.local_pointwise
#print axioms ZenodoM20.expectation_eq
#print axioms ZenodoM20.rate_bound

#print axioms ZenodoM20.reflected_interval
