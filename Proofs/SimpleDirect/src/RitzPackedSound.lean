/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import RitzPacked

namespace FortyBoxRitzInt
open BigOperators

theorem sumN_spec (n : Nat) (f : Nat → Int) : sumN n f=∑ i ∈ Finset.range n, f i := by
  unfold sumN
  rw [← Array.foldl_toList,Array.toList_range]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]

/-- Decode a whole computed product tile. Every entry is its exact signed dot
product; the inputs require only the stated envelope for the true outputs. -/
theorem decoded_product (base bias : Int) (hb : 0<base) (a : Nat → Int)
    (b : Nat → Nat → Int) (k n : Nat)
    (h : ∀ j<n,0 ≤ sumN k (fun i => a i*b i j)+bias ∧ sumN k (fun i => a i*b i j)+bias<base) :
    (digits base bias n (sumN k (fun i => a i*PackedRows.pack base (b i) n))).reverse =
      (List.range n).map (fun j => sumN k (fun i => a i*b i j)) := by
  simp_rw [sumN_spec] at h ⊢
  rw [← PackedRows.pack_product]
  rw [digits_pack hb _ _ h]
  simp

end FortyBoxRitzInt
