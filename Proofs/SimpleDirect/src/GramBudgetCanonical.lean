/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramBudgetLayout
open MeasureTheory Set
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

abbrev CommonSites {D : ℕ} (S T : Finset (Fin D)) := {i : {j // j∈S} // i.1∈T}
abbrev LeftSites {D : ℕ} (S T : Finset (Fin D)) := {i : {j // j∈S} // i.1∉T}
abbrev RightSites {D : ℕ} (S : Finset (Fin D)) := {i : Fin D // i∉S}

def commonNumber {D : ℕ} (S T : Finset (Fin D)) := (Fintype.equivFin (CommonSites S T)).symm
def leftNumber {D : ℕ} (S T : Finset (Fin D)) := (Fintype.equivFin (LeftSites S T)).symm
def rightNumber {D : ℕ} (S : Finset (Fin D)) := (Fintype.equivFin (RightSites S)).symm

def budgetPerm {D : ℕ} (S T : Finset (Fin D)) :
    Fin (Fintype.card (CommonSites S T)+(Fintype.card (LeftSites S T)+Fintype.card (RightSites S))) ≃ Fin D :=
  finSumFinEquiv.symm.trans
    (((commonNumber S T).sumCongr (finSumFinEquiv.symm.trans ((leftNumber S T).sumCongr (rightNumber S)))).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
    (((Equiv.sumCompl (fun i : {j // j∈S} => i.1∈T)).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (fun i : Fin D => i∈S)))))

theorem budgetPerm_sites {D : ℕ} (S T : Finset (Fin D)) :
    (∀ i,atShared (budgetPerm S T) i=((commonNumber S T i).1).1) ∧
    (∀ i,atLeft (budgetPerm S T) i=((leftNumber S T i).1).1) ∧
    (∀ i,atRight (budgetPerm S T) i=(rightNumber S i).1) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩ <;>
    simp [atShared,atLeft,atRight,budgetPerm,Equiv.sumCompl]

/-- The simultaneous marked physical simplex with arbitrary possibly
overlapping left and right masks is exactly the grouped beta integral.
The three independent coordinate sets are computed from the masks. -/
theorem budget_evaluation {D : ℕ} {θ : ℝ} (hθ : 0≤θ) (S T : Finset (Fin D))
    (hcov : ∀ i, i∈S ∨ i∈T) (p : Fin D → ℕ) (m n : ℕ) :
    budgetCell θ S T p m n=groupedAxes (fun i => p ((leftNumber S T i).1.1))
      (fun i => p ((rightNumber S i).1)) (fun i => p ((commonNumber S T i).1.1)) m n θ := by
  obtain ⟨a,b,c⟩ := budgetPerm_sites S T
  have hh (i) := (commonNumber S T i).2
  have hl (i) := (leftNumber S T i).2
  have hr (i) := (rightNumber S i).2
  have h0 (i) : atShared (budgetPerm S T) i ∈ S ∧ atShared (budgetPerm S T) i ∈ T := by
    rw [a]; exact ⟨(commonNumber S T i).1.2,hh i⟩
  have h1 (i) : atLeft (budgetPerm S T) i ∈ S ∧ atLeft (budgetPerm S T) i ∉ T := by
    rw [b]; exact ⟨(leftNumber S T i).1.2,hl i⟩
  have h2 (i) : atRight (budgetPerm S T) i ∉ S ∧ atRight (budgetPerm S T) i ∈ T := by
    rw [c]; exact ⟨hr i,(hcov _).resolve_left (hr i)⟩
  simpa only [a,b,c] using budget_grouped (budgetPerm S T) hθ S T p m n h0 h1 h2
end FortyBoxGram.Physical
end
