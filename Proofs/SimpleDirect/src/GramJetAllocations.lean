/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramElementaryJets
open MeasureTheory Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

/-- Ordered assignments of an exact Cauchy degree to finitely many factors. -/
def assignments : (d : ℕ) → ℕ → List (Fin d → ℕ)
  | 0,n => if n=0 then [fun _ => 0] else []
  | d+1,n => (List.range (n+1)).flatMap fun k => (assignments d (n-k)).map (Fin.cons k)

private theorem range_as_list (n : ℕ) (F : ℕ → ℂ) :
    (∑ k∈Finset.range n,F k)=((List.range n).map F).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ, List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,ih]

theorem sum_frags {α : Type*} (s : List α) (F : α → List ℂ) :
    (s.flatMap F).sum=(s.map fun t => (F t).sum).sum := by
  induction s with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.sum_append,ih]

theorem mul_frags {α : Type*} (c : ℂ) (s : List α) (f : α → ℂ) :
    c*(s.map f).sum=(s.map fun t => c*f t).sum := by
  induction s with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem cc_all_factors (d n : ℕ) {τ : ℝ} (hτ : 0<τ) (F : Fin d → ℂ → ℂ)
    (hF : ∀ i,ContDiff ℂ ⊤ (F i)) :
    cc τ n (fun z => ∏ i,F i z) =
      ((assignments d n).map fun t => ∏ i,cc τ (t i) (F i)).sum := by
  induction d generalizing n with
  | zero =>
    simp only [Fin.prod_univ_zero,cc_const hτ,assignments]
    by_cases hn : n=0 <;> simp [hn]
  | succ d ih =>
    have h (z : ℂ) : (∏ i,F i z)=F 0 z*(∏ i:Fin d,F i.succ z) := Fin.prod_univ_succ _
    have ht : ContDiff ℂ ⊤ (fun z => ∏ i:Fin d,F i.succ z) := contDiff_prod fun i _ => hF i.succ
    simp only [h,cc_mul_jet hτ n (F 0) _ (hF 0) ht,range_as_list,assignments,List.map_flatMap,sum_frags]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    rw [ih (n-k) (fun i => F i.succ) (fun i => hF i.succ)]
    simp only [List.map_map,Function.comp_apply]
    rw [mul_frags]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    let q : Fin (d+1) → ℕ := Fin.cons k t
    have last := (Fin.prod_univ_succ (fun i : Fin (d+1) => cc τ (q i) (F i))).symm
    simpa only [q,Fin.cons_zero,Fin.cons_succ] using last
end FortyBoxGram.Physical
end
