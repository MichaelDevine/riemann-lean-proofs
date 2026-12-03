-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Forms
import ZenodoM20Sums

namespace ZenodoM20

def weightAt (W : Array Int) (k : Nat) : Int := W[k]?.getD 0
def factorAt (V : Array (Array Int)) (i k : Nat) : Int := (V[i]?.getD #[])[k]?.getD 0

def gramInt (W : Array Int) (V : Array (Array Int)) (n i j : Nat) : Int :=
  sums (fun k => weightAt W k * factorAt V i k * factorAt V j k) n

/-- An exact positive-weight integer Gram factor proves nonnegativity over
all real vectors, even though every finitely checked assertion is rational. -/
theorem nonneg_of_gram {n : Nat} (A : Fin n → Fin n → ℚ) (scale : Int)
    (W : Array Int) (V : Array (Array Int)) (hs : 0 < scale)
    (hw : ∀ k : Fin n, 0 ≤ weightAt W k.val)
    (ha : ∀ i j : Fin n, A i j * (scale : ℚ) = (gramInt W V n i.val j.val : ℚ)) :
    Nonneg A := by
  intro x
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hc (i j : Fin n) : (A i j : ℝ) * (scale : ℝ) =
      ∑ k : Fin n, (weightAt W k.val : ℝ) * (factorAt V i.val k.val : ℝ) *
        (factorAt V j.val k.val : ℝ) := by
    have hq := ha i j
    unfold gramInt at hq
    rw [sums_eq] at hq
    exact_mod_cast hq
  have hid : quad A x * (scale : ℝ) =
      ∑ k : Fin n, (weightAt W k.val : ℝ) *
        (∑ i : Fin n, (factorAt V i.val k.val : ℝ) * x i)^2 := by
    unfold quad
    simp only [Finset.sum_mul]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (weightAt W k.val : ℝ) *
          ((factorAt V i.val k.val : ℝ) * x i) *
          ((factorAt V j.val k.val : ℝ) * x j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show (A i j : ℝ)*x i*x j*(scale : ℝ) =
          ((A i j : ℝ)*(scale : ℝ))*x i*x j by ring, hc]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (weightAt W k.val : ℝ) *
          ((factorAt V i.val k.val : ℝ)*x i) *
          ((factorAt V j.val k.val : ℝ)*x j) := by
        calc
          _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (weightAt W k.val : ℝ) *
              ((factorAt V i.val k.val : ℝ)*x i) *
              ((factorAt V j.val k.val : ℝ)*x j) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
          _ = _ := by exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        let u (i : Fin n) : ℝ := (factorAt V i.val k.val : ℝ)*x i
        let w : ℝ := weightAt W k.val
        change (∑ i, ∑ j, w*u i*u j) = w*(∑ i, u i)^2
        calc
          _ = ∑ i, (w*u i)*(∑ j, u j) := by simp only [Finset.mul_sum]
          _ = (∑ i, w*u i)*(∑ j, u j) := by rw [Finset.sum_mul]
          _ = _ := by rw [← Finset.mul_sum, pow_two, mul_assoc]
  apply nonneg_of_mul_nonneg_left (b := (scale : ℝ)) _ hs'
  rw [hid]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hw k) (sq_nonneg _)

end ZenodoM20
