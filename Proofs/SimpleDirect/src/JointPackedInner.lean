/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib

namespace FortyBoxPackedInner
open BigOperators Polynomial

def evaluate (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * b^i

theorem unfold_low (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    evaluate b f (n+1) = f 0 + b * evaluate b (fun i => f (i+1)) n := by
  simp only [evaluate,Finset.sum_range_succ' (fun i => f i*b^i),pow_zero,mul_one,
    Finset.mul_sum,pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem extracted (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (n k : ℕ)
    (hf : ∀ i<n,f i<b) (hk : k<n) :
    (evaluate b f n / b^k)%b=f k := by
  induction k generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [unfold_low,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [unfold_low,Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih (fun i => f (i+1)) n (fun i hi => hf (i+1) (by omega)) (by omega)

/-- The middle radix digit of one integer product equals the full inner product
of oppositely ordered coefficient lists. No numerical multiplication oracle is used. -/
theorem digit_product (b k : ℕ) (hb : 0 < b) (p q : ℕ[X])
    (bound : ∀ i < (p*q).natDegree+1,(p*q).coeff i < b)
    (hk : k < (p*q).natDegree+1) :
    ((p.eval b*q.eval b)/b^k)%b =
      ∑ i ∈ Finset.range (k+1),p.coeff i * q.coeff (k-i) := by
  rw [← Polynomial.eval_mul,Polynomial.eval_eq_sum_range]
  change (evaluate b (p*q).coeff ((p*q).natDegree+1)/b^k)%b=_
  rw [extracted b hb _ _ _ bound hk,Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*q.coeff j) k

theorem signed_center (n : ℕ) (c : ℤ) (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range n,(a i+c)*(b i+c)) -
      c*((∑ i ∈ Finset.range n,a i)+(∑ i ∈ Finset.range n,b i))-(n:ℤ)*c^2 =
      ∑ i ∈ Finset.range n,a i*b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    linear_combination ih

end FortyBoxPackedInner
