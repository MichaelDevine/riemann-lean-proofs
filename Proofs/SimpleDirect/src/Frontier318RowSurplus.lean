/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318GramRepair
import Frontier318CheckRows
namespace Frontier318Finite
open Frontier318Linear Frontier318Product BigOperators
def massList (scale den : ℤ) : ℕ → List ℤ → List ℤ → ℤ
  | 0, _, _ => 0
  | k+1, a::as,b::bs=> |scale*a-den*b|+massList scale den k as bs
  | k+1, [], b::bs=> |den*b|+massList scale den k [] bs
  | k+1, a::as, []=> |scale*a|+massList scale den k as []
  | _+1, [], []=>0
theorem mass_eq (scale den : ℤ) (n : ℕ) (a b : List ℤ) : massList scale den n a b =
    ∑i∈Finset.range n, |scale*(a[i]?).getD 0-den*(b[i]?).getD 0| := by
  induction n generalizing a b with
  | zero=>simp [massList]
  | succ n ih=>
    cases a <;> cases b <;> simp [massList,Finset.sum_range_succ',ih,add_comm]
def rowSurplus (a g : Table) (s d : ℤ) (n i : ℕ) : Bool :=
  decide (1+massList s d n (row a i).toList (row g i).toList≤
      2*(s*item (row a i) i-d*item (row g i) i))
theorem guards_of_tests {n} (a g : Table) (s d : ℤ)
    (h : All (fun i=>rowSurplus a g s d n i=true) n) (i:Fin n) :
    1+(∑j:Fin n,if i=j then 0 else |s*(FortyBoxArray.read a) i j-d*(FortyBoxArray.read g) i j|)
      ≤ s*(FortyBoxArray.read a) i i-d*(FortyBoxArray.read g) i i := by
  have ht:=all_get h i.isLt
  change decide (_ ≤ _) = true at ht
  have he:=of_decide_eq_true ht
  simp only [mass_eq,Array.getElem?_toList,Finset.sum_range] at he
  let x : Fin n→ℤ := fun j=>s*(FortyBoxArray.read a) i j-d*(FortyBoxArray.read g) i j
  change 1+(∑j:Fin n,|x j|)≤2*x i at he
  have add (j:Fin n) : |x j|=(if i=j then 0 else |x j|)+(if i=j then |x i| else 0) := by
    by_cases h:i=j <;> simp [h]
  have tot : (∑j:Fin n,|x j|)=(∑j:Fin n,if i=j then 0 else |x j|)+|x i| := by
    calc
      _=(∑j:Fin n,((if i=j then 0 else |x j|)+(if i=j then |x i| else 0))) := Finset.sum_congr rfl (fun j _=>add j)
      _=_ := by rw [Finset.sum_add_distrib]; simp
  rw [tot] at he
  change 1+_≤x i
  linarith [le_abs_self (x i)]
end Frontier318Finite
