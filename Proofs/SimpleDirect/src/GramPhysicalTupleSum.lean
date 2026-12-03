/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalTupleCoords
import GramGroupedAssignments

open scoped BigOperators
noncomputable section
open Classical
namespace FortyBoxGram
open FortyBoxMarked

private theorem weight_zero_of_bad (l : Label) (L : ℝ) (x : MarkIdx l) (h : ¬admissible l x) :
    markWt l L x=0 := by
  cases l with
  | empty => exact (h True.intro).elim
  | one _ => exact (h True.intro).elim
  | two r s =>
    have he : x.1=x.2 := Classical.not_not.mp h
    simp [markWt,he]

theorem sum_raw_eq_tuple (l : Label) (N : ℕ) (L : ℝ) (F : ℕ → ℂ) :
    (∑ z ∈ markSet l N, (markWt l L z:ℂ)*F (markProduct l z)) =
      ∑ a : Fin (arity l) ↪ PrimeBox N,
        ((∏ i, (xp L (a i).1)^(degrees l i+1):ℝ):ℂ)*F (∏ i, (a i).1) := by
  let S := (markSet l N).filter (admissible l)
  let G := fun z : MarkIdx l => (markWt l L z:ℂ)*F (markProduct l z)
  have hzero (z : MarkIdx l) (_ : z ∈ markSet l N) (hz : G z≠0) : admissible l z := by
    by_contra he
    exact hz (by simp [G,weight_zero_of_bad l L z he])
  have hfilter : (∑ z ∈ markSet l N, G z) = ∑ z ∈ S, G z := by
    rw [Finset.sum_filter_of_ne]
    exact hzero
  let a : (S : Type) ≃ Raw l N :=
    ⟨fun x => ⟨x.1,Finset.mem_filter.mp x.2⟩,fun z => ⟨z.1,Finset.mem_filter.mpr z.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  let E := a.trans (coordinateEquiv l N)
  change (∑ z ∈ markSet l N, G z) = _
  rw [hfilter,←Finset.sum_coe_sort S G]
  refine Fintype.sum_equiv E _ _ fun z => ?_
  have back : (fromTuple l N (E z)).1 = z.1 :=
    congrArg Subtype.val ((coordinateEquiv l N).left_inv (a z))
  change (markWt l L z.1:ℂ)*F (markProduct l z.1) = _
  rw [←back,tuple_weight,tuple_product]

/-- The product of the two native labelled prime sums, regrouped by
their cross matching. The residual arithmetic may be any function of
the left and right squarefree products. -/
theorem sum_raw_pairs (l r : Label) (N : ℕ) (L : ℝ) (F : ℕ → ℕ → ℂ) :
    (∑ z ∈ markSet l N, (markWt l L z:ℂ)*
      ∑ b ∈ markSet r N, (markWt r L b:ℂ)*F (markProduct l z) (markProduct r b)) =
    ∑ t : Pattern.Match (Fin (arity l)) (Fin (arity r)), ∑ q : Pattern.Joint t ↪ PrimeBox N,
      let w := (Pattern.split t q).1
      ((∏ i, (xp L (w.1 i).1)^(degrees l i+1):ℝ):ℂ) *
      (((∏ k, (xp L (w.2 k).1)^(degrees r k+1):ℝ):ℂ) *
        F (∏ i, (w.1 i).1) (∏ k, (w.2 k).1)) := by
  let G := fun (w : (Fin (arity l) ↪ PrimeBox N) × (Fin (arity r) ↪ PrimeBox N)) =>
    ((∏ i, (xp L (w.1 i).1)^(degrees l i+1):ℝ):ℂ) *
      (((∏ k, (xp L (w.2 k).1)^(degrees r k+1):ℝ):ℂ) *
        F (∏ i, (w.1 i).1) (∏ k, (w.2 k).1))
  change _ = ∑ t, ∑ q, G (Pattern.split t q).1
  trans ∑ w, G w
  · rw [Fintype.sum_prod_type]
    rw [sum_raw_eq_tuple l N L (fun P => ∑ b ∈ markSet r N, (markWt r L b:ℂ)*F P (markProduct r b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_raw_eq_tuple r N L (F (∏ i, (a i).1)),Finset.mul_sum]
  · convert Pattern.sum_assignments G using 1 <;> congr! 5 <;> exact Subsingleton.elim _ _

end FortyBoxGram
end
