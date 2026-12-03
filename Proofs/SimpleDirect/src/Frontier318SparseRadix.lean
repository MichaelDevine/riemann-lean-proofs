/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Packed
open scoped BigOperators
namespace Frontier318SparseRadix
open Frontier318Packed
variable {I : Type*} [Fintype I]
def place (t:I→ℕ) (f:I→ℤ) (k:ℕ) : ℤ := ∑ i,if t i=k then f i else 0
theorem at_mark (t:I→ℕ) (f:I→ℤ) (hi:Function.Injective t) (i:I) : place t f (t i)=f i := by
  classical
  simp [place,hi.eq_iff]
theorem absent (t:I→ℕ) (f:I→ℤ) {k:ℕ} (h:¬∃i,t i=k) : place t f k=0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (fun e=>h ⟨j,e⟩)
theorem priced (t:I→ℕ) (f:I→ℤ) (b:ℤ) (w:ℕ) (hw:∀i,t i<w) :
    encode b (place t f) w=∑i,f i*b^(t i) := by
  classical
  unfold encode place
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simp [hw i]
theorem zero_of_packed (t:I→ℕ) (f:I→ℤ) (bits w:ℕ) (hi:Function.Injective t)
    (hw:∀i,t i<w) (hb:∀i,|f i|<(2:ℤ)^bits)
    (h:∑i,f i*((2:ℤ)^(bits+1))^(t i)=0) (i:I) : f i=0 := by
  classical
  let d:=(2:ℤ)^bits
  have pos : 0<d:=pow_pos (by decide) _
  have bound(k:ℕ) : 0≤place t f k+d ∧ place t f k+d<(2:ℤ)^(bits+1) := by
    by_cases ex:∃j,t j=k
    · rcases ex with ⟨j,rfl⟩
      rw [at_mark t f hi,pow_succ]
      rcases abs_lt.mp (hb j) with ⟨lo,up⟩
      change 0≤f j+d ∧ f j+d<d*2
      omega
    · rw [absent t f ex,zero_add,pow_succ]
      change 0≤d ∧ d<d*2
      omega
  have zeroB(k:ℕ) : 0≤(0:ℤ)+d ∧ 0+d<(2:ℤ)^(bits+1) := by
    rw [zero_add,pow_succ]
    change 0≤d ∧ d<d*2
    omega
  have out:=digit_encode (place t f) (bits+1) w (t i) d (hw i) (fun k _=>bound k)
  have z:=digit_encode (fun _=>0) (bits+1) w (t i) d (hw i) (fun k _=>zeroB k)
  have ze : encode ((2:ℤ)^(bits+1)) (fun _=>0) w = 0 := by simp [encode]
  rw [priced t f _ w hw,h,at_mark t f hi] at out
  rw [ze] at z
  exact out.symm.trans z
end Frontier318SparseRadix
