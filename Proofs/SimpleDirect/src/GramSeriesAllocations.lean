/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSeriesEvaluation
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series
open Physical

theorem sum_parts {α R : Type*} [AddMonoid R] (s : List α) (F : α → List R) :
    (s.flatMap F).sum=(s.map fun t => (F t).sum).sum := by
  induction s with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.sum_append,ih]

theorem mul_parts {α R : Type*} [Semiring R] (c : R) (s : List α) (f : α → R) :
    c*(s.map f).sum=(s.map fun t => c*f t).sum := by
  induction s with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem list_range {R : Type*} [AddCommMonoid R] (n : ℕ) (F : ℕ → R) :
    (∑ k∈Finset.range n,F k)=((List.range n).map F).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,ih]

theorem series_allocations (d n : ℕ) (F : Fin d → Taylor) :
    PowerSeries.coeff n (∏ i,F i)=((assignments d n).map fun q => ∏ i,PowerSeries.coeff (q i) (F i)).sum := by
  induction d generalizing n with
  | zero => simp only [Fin.prod_univ_zero,PowerSeries.coeff_one,assignments]; split_ifs <;> simp [*]
  | succ d ih =>
    rw [Fin.prod_univ_succ,coeff_mul,list_range]
    simp only [assignments,List.map_flatMap,sum_parts]
    apply congrArg List.sum
    apply List.map_congr_left; intro k _
    rw [ih (n-k) (fun i => F i.succ),mul_parts]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left; intro t _
    let q : Fin (d+1) → ℕ := Fin.cons k t
    simpa only [q,Fin.cons_zero,Fin.cons_succ,Function.comp_apply] using
      (Fin.prod_univ_succ (fun i : Fin (d+1) => PowerSeries.coeff (q i) (F i))).symm

theorem separated_monos {α : Type*} (S : Finset α) (f : α → Exponents) (g : α → ℚ) :
    (∏ a∈S, mono (f a) (g a))=mono (∑ a∈S,f a) (∏ a∈S,g a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mono,AddMonoidAlgebra.one_def]
  | insert a s ha ih => simp only [Finset.prod_insert ha,Finset.sum_insert ha,ih,mono_mul]
end FortyBoxGram.Series
end
