/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramBudgetSplit
open MeasureTheory Set
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

def atShared {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) (i : Fin f) := perm (Fin.castAdd (d+e) i)
def atLeft {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) (i : Fin d) := perm (Fin.natAdd f (Fin.castAdd e i))
def atRight {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) (i : Fin e) := perm (Fin.natAdd f (Fin.natAdd d i))

theorem split_prod {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) (g : Fin D → ℝ) :
    (∏ i,g i)=(∏ i,g (atShared perm i))*(∏ i,g (atLeft perm i))*(∏ i,g (atRight perm i)) := by
  rw [←perm.prod_comp g,Fin.prod_univ_add,Fin.prod_univ_add]
  simp only [atShared,atLeft,atRight,mul_assoc]

theorem split_sum {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) (g : Fin D → ℝ) :
    (∑ i,g i)=(∑ i,g (atShared perm i))+(∑ i,g (atLeft perm i))+(∑ i,g (atRight perm i)) := by
  rw [←perm.sum_comp g,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [atShared,atLeft,atRight,add_assoc]

theorem sum_piece {D : ℕ} (S : Finset (Fin D)) (g : Fin D → ℝ) :
    ∑ i∈S,g i=∑ i,if i∈S then g i else 0 := by rw [←Finset.sum_filter]; simp

theorem budget_grouped {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) {θ : ℝ} (hθ : 0≤θ)
    (S T : Finset (Fin D)) (p : Fin D → ℕ) (m n : ℕ)
    (hH : ∀ i,atShared perm i∈S ∧ atShared perm i∈T)
    (hL : ∀ i,atLeft perm i∈S ∧ atLeft perm i∉T)
    (hR : ∀ i,atRight perm i∉S ∧ atRight perm i∈T) :
    budgetCell θ S T p m n=groupedAxes (fun i => p (atLeft perm i)) (fun i => p (atRight perm i))
      (fun i => p (atShared perm i)) m n θ := by
  apply budget_grouped_of_layout perm hθ
  intro u hu y hy z hz
  have h0 (i) : join perm u y z (atShared perm i)=u i := by simp [join,atShared]
  have h1 (i) : join perm u y z (atLeft perm i)=y i := by simp [join,atLeft]
  have h2 (i) : join perm u y z (atRight perm i)=z i := by simp [join,atRight]
  have sh (i) := (hH i).1
  have th (i) := (hH i).2
  have sl (i) := (hL i).1
  have tl (i) := (hL i).2
  have sr (i) := (hR i).1
  have tr (i) := (hR i).2
  have xu (i) : max 0 (u i)=u i := max_eq_right (hu.1 i)
  have xy (i) : max 0 (y i)=y i := max_eq_right (hy.1 i)
  have xz (i) : max 0 (z i)=z i := max_eq_right (hz.1 i)
  constructor
  · rw [split_prod perm]
    simp only [h0,h1,h2,axisPower]
  constructor
  · rw [remLog,sum_piece,split_sum perm]
    simp only [sh,sl,sr,if_true,if_false,h0,h1,h2,xu,xy,xz,Finset.sum_const_zero,add_zero]
    ring
  · rw [remLog,sum_piece,split_sum perm]
    simp only [th,tl,tr,if_true,if_false,h0,h1,h2,xu,xy,xz,Finset.sum_const_zero,add_zero]
    ring
end FortyBoxGram.Physical
end
