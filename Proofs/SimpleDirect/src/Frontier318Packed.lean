/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointPackedInner
namespace Frontier318Packed
open BigOperators FortyBoxPackedInner

def encode (b : ℤ) (f : ℕ → ℤ) (n : ℕ) := ∑ i∈Finset.range n, f i*b^i

/-- The full integer row is packed along its output columns. Both operands may
be signed; a final offset is sufficient for ordinary radix digit recovery. -/
theorem encode_product (base : ℤ) (n w : ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) :
    (∑ k∈Finset.range n,a k*encode base (b k) w)=
      encode base (fun j=>∑k∈Finset.range n,a k*b k j) w := by
  unfold encode
  simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

def digit (z : ℤ) (bits j : ℕ) (bias : ℤ) : ℤ :=
  (((z.toNat >>> (bits*j)) &&& (2^bits-1):ℕ):ℤ)-bias

theorem digit_encode (f : ℕ→ℤ) (bits w j : ℕ) (bias : ℤ) (hj : j<w)
    (bounds : ∀k<w,0≤f k+bias ∧ f k+bias<(2:ℤ)^bits) :
    digit (encode (2^bits) f w+bias*encode (2^bits) (fun _=>1) w) bits j bias=f j := by
  have prep : encode (2^bits) f w + bias*encode (2^bits) (fun _=>1) w =
      (evaluate (2^bits) (fun k=>(f k+bias).toNat) w:ℕ) := by
    unfold encode evaluate
    rw [Finset.mul_sum,←Finset.sum_add_distrib,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_mul,Int.toNat_of_nonneg (bounds k (Finset.mem_range.mp hk)).1]
    push_cast; ring
  have small (k : ℕ) (hk : k<w) : (f k+bias).toNat<2^bits := by
    have h:= (bounds k hk).2
    have pos:0<(2:ℕ)^bits := pow_pos (by decide) _
    exact (Int.toNat_lt (bounds k hk).1).mpr (by exact_mod_cast h)
  rw [prep]
  unfold digit
  rw [Int.toNat_natCast,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
    extracted _ (pow_pos (by decide) _) _ _ _ small hj,Int.toNat_of_nonneg (bounds j hj).1]
  omega

theorem product_digit (z : ℤ) (n w j bits : ℕ) (bias : ℤ) (a : ℕ→ℤ) (b : ℕ→ℕ→ℤ)
    (hj : j<w) (bound : ∀ t<w,0≤(∑k∈Finset.range n,a k*b k t)+bias ∧
        (∑k∈Finset.range n,a k*b k t)+bias<(2:ℤ)^bits)
    (tested : z=∑k∈Finset.range n,a k*encode (2^bits) (b k) w) :
    digit (z+bias*encode (2^bits) (fun _=>1) w) bits j bias=
      ∑k∈Finset.range n,a k*b k j := by
  rw [tested,encode_product,digit_encode _ bits w j bias hj bound]
end Frontier318Packed
