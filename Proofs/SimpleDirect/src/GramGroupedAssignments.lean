/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPairAssignments

noncomputable section
open Classical
open scoped BigOperators
namespace FortyBoxGram.Pattern

def grouped {L R A : Type*} :
    (L ↪ A) × (R ↪ A) ≃ Σ t : Match L R, Joint t ↪ A := by
  let pass : (L ↪ A) × (R ↪ A) ≃ Σ t : Match L R, {w : (L ↪ A) × (R ↪ A) // Fits t w} :=
    { toFun := fun w => ⟨readMatch w,w,readMatch_fits w⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨t,⟨w,hw⟩⟩
        have he := fits_unique (readMatch_fits w) hw
        subst t
        rfl }
  exact pass.trans (Equiv.sigmaCongrRight (fun t => assignmentEquiv (A:=A) t))

/-- Full decomposition of the two physical prime tuple sums. Each
matched prime is integrated only once. Distinctness of the coordinates
of the remaining single tuple is preserved exactly. -/
theorem sum_assignments {L R A : Type*} [Fintype L] [Fintype R] [Fintype A]
    {V : Type*} [AddCommMonoid V] (F : ((L ↪ A) × (R ↪ A)) → V) :
    (∑ w, F w) = ∑ t : Match L R, ∑ z : Joint t ↪ A, F (split t z).1 := by
  let G := fun z : Σ t : Match L R, Joint t ↪ A => F (split z.1 z.2).1
  change (∑ w, F w) = ∑ t : Match L R, ∑ z : Joint t ↪ A, G ⟨t,z⟩
  rw [←Fintype.sum_sigma (f:=G)]
  refine Fintype.sum_equiv grouped _ _ fun w => congrArg F ?_
  change w = (split (readMatch w) (join (readMatch w) ⟨w,readMatch_fits w⟩)).1
  exact (congrArg Subtype.val ((assignmentEquiv (A:=A) (readMatch w)).left_inv
    ⟨w,readMatch_fits w⟩)).symm

end FortyBoxGram.Pattern
end
