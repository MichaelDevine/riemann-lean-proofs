/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Packed
import Frontier318Product
import Frontier318LinearSound
namespace Frontier318Product
open BigOperators Frontier318Packed Frontier318Linear
theorem code_as_sum (base : ℤ) (ls : List ℤ) :
    codeList base ls=encode base (fun k=>(ls[k]?).getD 0) ls.length := by
  induction ls with
  | nil=>simp [codeList,encode]
  | cons a ls ih=>
    simp only [codeList,ih,encode,List.length_cons,Finset.sum_range_succ',
      List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,List.getElem?_cons_succ,
      Finset.mul_sum,pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
theorem code_eq (a : Array ℤ) (base : ℤ) :
    code base a=encode base (item a) a.size := by
  simp only [code,code_as_sum,Array.length_toList,Array.getElem?_toList]
  rfl
theorem rhs_item (b : Table) (base : ℤ) (k : ℕ) :
    item (rhs base b) k=code base (row b k) := by
  by_cases hk : k<b.size
  · have hr : k<(rhs base b).size := by simpa [rhs] using hk
    simp [rhs,row,item,hk,hr,Array.getElem?_eq_getElem]
  · have hr : (rhs base b).size≤k := by simpa [rhs] using Nat.le_of_not_gt hk
    simp [row,item,Array.getElem?_eq_none (Nat.le_of_not_gt hk),Array.getElem?_eq_none hr,code,codeList]
theorem recover {baseBits m n p : ℕ} (a b c : Table) (bias : ℤ)
    (completed : All (each n (2^baseBits) a b c) m)
    (widthB : ∀k < n,(row b k).size=p) (widthC : ∀i < m,(row c i).size=p)
    (boundP : ∀ i < m,∀j < p,0≤(∑k∈Finset.range n,item (row a i) k*item (row b k) j)+bias ∧
      (∑k∈Finset.range n,item (row a i) k*item (row b k) j)+bias<(2:ℤ)^baseBits)
    (boundC : ∀i < m,∀j < p,0 ≤ item (row c i) j+bias ∧ item (row c i) j+bias<(2:ℤ)^baseBits) :
    (FortyBoxArray.read c : Matrix (Fin m) (Fin p) ℤ)=
      (FortyBoxArray.read a : Matrix (Fin m) (Fin n) ℤ)*FortyBoxArray.read b := by
  apply Matrix.ext
  intro i j
  have raw:=all_get completed i.isLt
  unfold each at raw
  rw [Frontier318Finite.scalar_linear,Frontier318Finite.scalar_eq] at raw
  change (∑k∈Finset.range n,item (row a i) k * item (rhs (2^baseBits) b) k) = _ at raw
  simp only [rhs_item,code_eq,widthC i i.isLt] at raw
  have rep : encode (2^baseBits) (item (row c i)) p =
      ∑k∈Finset.range n,item (row a i) k*encode (2^baseBits) (item (row b k)) p := by
    rw [←raw]
    apply Finset.sum_congr rfl; intro k hk; rw [widthB k (Finset.mem_range.mp hk)]
  have fin := product_digit _ n p j.val baseBits bias (item (row a i)) (fun k=>item (row b k))
    j.isLt (boundP i i.isLt) rep
  rw [digit_encode _ baseBits p j.val bias j.isLt (boundC i i.isLt),Finset.sum_range] at fin
  exact fin
end Frontier318Product
