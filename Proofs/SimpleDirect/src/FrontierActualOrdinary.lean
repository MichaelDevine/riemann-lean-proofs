/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The 318 ordinary moments on actual zero ordinates at the selected bandwidth. -/
import FrontierOrdinary
noncomputable section
open Distinct67
namespace FrontierWords

private theorem arity {w : List ℕ} (hw : w∈words) : w.length≤3 := by
  have all : words.all (fun v => decide (v.length≤3)) = true := by decide +kernel
  simpa using List.all_eq_true.mp all _ hw

private theorem shape {w : List ℕ} (h : w.length≤3) :
    w=[] ∨ (∃a,w=[a]) ∨ (∃a b,w=[a,b]) ∨ (∃a b c,w=[a,b,c]) := by
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_,_,_,rfl⟩))
  · simp at h; omega

theorem actual_ordinary {u v : List ℕ} (hu : u ∈ words) (hv : v ∈ words) :
    pairing ((word u).kern.dilate (psi:ℝ)) ((word v).kern.dilate (psi:ℝ)) = (ordinary u v:ℝ) := by
  have hp : 0 < psi := by norm_num [psi]
  rcases shape (arity hu) with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩ <;>
    rcases shape (arity hv) with rfl | ⟨e,rfl⟩ | ⟨e,f,rfl⟩ | ⟨e,f,g,rfl⟩
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [same_pair hp, entry00]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [adjacent_pair hp, entry01]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [pairing_comm, adjacent_pair hp, entry01]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [same_pair hp, entry11]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [adjacent_pair hp, entry12]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [pairing_comm, adjacent_pair hp, entry12]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [same_pair hp, entry22]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [adjacent_pair hp, entry23]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [pairing_comm, adjacent_pair hp, entry23]
  · simp only [ordinary, Rat.cast_zero, physical0, physical1, physical2, physical3]
    rw [same_pair hp, entry33]

theorem ordinary_RH (rh : RiemannHypothesis) (h : TMA.HeightWeight) (i j : Fin 318) :
    MomentLimit h (fun T z => (((word (indexedWord i)).eval (psi:ℝ) T z) *
      star ((word (indexedWord j)).eval (psi:ℝ) T z)).re)
      (ordinaryAt i j:ℝ) := by
  have e := ordinate_moment rh h i j
  rwa [actual_ordinary (indexedWord_mem i) (indexedWord_mem j)] at e
#print axioms ordinary_RH
end FrontierWords
end
