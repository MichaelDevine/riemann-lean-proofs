/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramTupleEulerProduct
import GramPhysicalTupleCoords
import GramPhysicalPrimeSum

open scoped BigOperators Nat Real
open Distinct67
open Classical
noncomputable section
namespace FortyBoxGram

def natCoordinates {I : Type*} {N : ℕ} (x : I ↪ PrimeBox N) : I ↪ ℕ :=
  ⟨fun i => (x i).1,fun _ _ h => x.injective (Subtype.ext h)⟩

def primeTupleEquiv (d : ℕ) (y : ℝ) :
    (Fin d ↪ PrimeBox ⌊y⌋₊) ≃ {p // p ∈ distinctPrimeTuples d y} where
  toFun x := ⟨natCoordinates x,WPB.MB.mem_dpt.mpr
    ⟨fun i => ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp (x i).2).1,(Finset.mem_filter.mp (x i).2).2⟩,
      (natCoordinates x).injective⟩⟩
  invFun p := ⟨fun i => ⟨p.1 i,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ((WPB.MB.mem_dpt.mp p.2).1 i).1,((WPB.MB.mem_dpt.mp p.2).1 i).2⟩⟩,
    fun _ _ he => (WPB.MB.mem_dpt.mp p.2).2 (congrArg Subtype.val he)⟩
  left_inv x := by ext; rfl
  right_inv p := by apply Subtype.ext; rfl

theorem sum_prime_coords {V : Type*} [AddCommMonoid V] (d : ℕ) (y : ℝ) (f : (Fin d → ℕ) → V) :
    (∑ x : Fin d ↪ PrimeBox ⌊y⌋₊, f (natCoordinates x)) = ∑ p ∈ distinctPrimeTuples d y, f p := by
  rw [←Finset.sum_coe_sort _ f]
  exact Fintype.sum_equiv (primeTupleEquiv d y) _ _ fun _ => rfl

theorem primeFactors_coordinates {I : Type*} (x : I ↪ ℕ) (hx : ∀ i, (x i).Prime) (A : Finset I) :
    (∏ i ∈ A, x i).primeFactors = A.map x := by
  have h (p : ℕ) (hp : p ∈ A.map x) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact hx i
  have H := Nat.primeFactors_prod h
  simpa only [Finset.prod_map,Function.comp_apply] using H

/-- Any subset of the arithmetic carrier corresponds to exactly one mask
on the abstract coordinates. The fibre identities account for zero or
repeated left/right degree labels without automorphism factors. -/
theorem sum_prime_masks {I V : Type*} [Fintype I] [AddCommMonoid V]
    (x : I ↪ ℕ) (F : Finset ℕ → V) :
    (∑ D ∈ (Finset.univ.map x).powerset, F D) = ∑ E : Finset I, F (E.map x) := by
  let f := fun E : Finset I => E.map x
  have hin : Function.Injective f := Finset.map_injective x
  have sur (D : Finset ℕ) (hd : D ⊆ Finset.univ.map x) : ∃ E, f E = D := by
    refine ⟨Finset.univ.filter (fun i => x i ∈ D),?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp (hd hp)
      subst p
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  have he : (Finset.univ.map x).powerset = Finset.univ.image f := by
    ext D
    rw [Finset.mem_powerset,Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨E,hE⟩ := sur D hd
      exact ⟨E,Finset.mem_univ _,hE⟩
    · rintro ⟨E,_,rfl⟩
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  rw [he,Finset.sum_image (fun i _ j _ h => hin h)]

theorem carrier_union_sdiff (D A : Finset ℕ) : carrier D*carrier (A \ D) = carrier (D ∪ A) := by
  have hd : Disjoint D (A \ D) := Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  have he : D ∪ (A \ D) = D ∪ A := by ext; simp
  simp only [carrier,←he,Finset.prod_union hd]

/-- The left sharp cutoff at nR uses the union of the shared and left
coordinates; likewise right. Each common prime occurs only once. -/
theorem cutoff_coordinates {I : Type*} [DecidableEq I] (x : I ↪ ℕ) (hx : ∀ i, (x i).Prime) (E A : Finset I) :
    carrier (E.map x)*maskedFresh (∏ i ∈ A, x i) (E.map x) = ∏ i ∈ E ∪ A, x i := by
  rw [maskedFresh,primeFactors_coordinates x hx A,carrier_union_sdiff,←Finset.map_union]
  simp only [carrier,Finset.prod_map,Function.comp_apply]

end FortyBoxGram
end
