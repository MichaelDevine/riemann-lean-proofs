/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointSquaredTrace
namespace FortyBoxJointSpectral
open BigOperators Matrix Set
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Finite endpoint-only interface. Numerical inputs are determinant signs,
tridiagonal trace square, interval arithmetic, and a single square comparison. -/
theorem interval_price (a : Matrix ι ι ℝ) (ha : a.IsHermitian) (l h lo up : κ → ℝ)
    (interval : ∀ i,l i ≤ h i) (sign : ∀ i,a.charpoly.eval (l i)*a.charpoly.eval (h i) < 0)
    (separated : ∀ i j,i ≠ j → Disjoint (Set.Icc (l i) (h i)) (Set.Icc (l j) (h j)))
    (low : ∀ i x,x∈Set.Icc (l i) (h i) → lo i ≤ x^2)
    (high : ∀ i x,x∈Set.Icc (l i) (h i) → |x| ≤ up i)
    (rad : ℝ) (rpos : 0 ≤ rad)
    (tail : ((Fintype.card ι-Fintype.card κ:ℕ):ℝ)*((a*a).trace-∑ i,lo i) ≤ rad^2) :
    (∑ i,|ha.eigenvalues i|) ≤ (∑ i,up i)+rad := by
  classical
  obtain ⟨f,hf⟩ := disjoint_eigen a ha l h interval sign separated
  let part : Finset ι := Finset.univ.map f
  refine price_remaining ha.eigenvalues part (∑ i,up i) (∑ i,lo i) (a*a).trace rad ?_ ?_ (trace_squared a ha).symm rpos ?_
  · simpa only [part,Finset.sum_map,Function.comp_apply] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => high i _ (hf i)))
  · simpa only [part,Finset.sum_map,Function.comp_apply] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i _ (hf i)))
  · simpa only [part,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_map,
      Finset.card_univ] using tail

end FortyBoxJointSpectral
