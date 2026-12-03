/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMarkCoordinates

open scoped BigOperators Nat Real
open Distinct67
open Classical
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked

abbrev LabelPattern (l r : Label) := Pattern.Match (Fin (arity l)) (Fin (arity r))
def ValidLabel (l : Label) := ∀ i, 1 ≤ degrees l i

def labelDegree (l r : Label) (t : LabelPattern l r) (k : Fin (Pattern.Dim t)) :=
  Pattern.physicalDegree t (fun i => degrees l i+1) (fun j => degrees r j+1) k-2

def numberAssignments {L R A : Type*} [Fintype L] [Fintype R] (t : Pattern.Match L R) :
    (Pattern.Joint t ↪ A) ≃ (Fin (Pattern.Dim t) ↪ A) where
  toFun x := (Pattern.number t).symm.toEmbedding.trans x
  invFun x := (Pattern.number t).toEmbedding.trans x
  left_inv x := by ext i; change x ((Pattern.number t).symm (Pattern.number t i))=x i; simp
  right_inv x := by ext i; change x (Pattern.number t ((Pattern.number t).symm i))=x i; simp

/-- Exact indexing of the native jointly marked word sum into the shapes
of the physical limiting theorem, with the zero, one, and ordered two
labels on their prescribed slots. -/
theorem jointValue_shapes (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (T θ : ℝ) (F : ℕ → ℕ → ℂ) :
    jointValue l r ⌊T^θ⌋₊ (Real.log T) F =
      ∑ t : LabelPattern l r, ∑ p ∈ distinctPrimeTuples (Pattern.Dim t) (T^θ),
        (rawMon (labelDegree l r t) T p:ℂ)*F (sideProduct (Pattern.leftSet t) p) (sideProduct (Pattern.rightSet t) p) := by
  unfold jointValue
  refine Finset.sum_congr rfl fun t _ => ?_
  let d := Pattern.Dim t
  let N := ⌊T^θ⌋₊
  let f := fun p : Fin d → ℕ => (rawMon (labelDegree l r t) T p:ℂ)*
    F (sideProduct (Pattern.leftSet t) p) (sideProduct (Pattern.rightSet t) p)
  change _ = ∑ p ∈ distinctPrimeTuples d (T^θ), f p
  rw [←sum_prime_coords d (T^θ) f]
  refine Fintype.sum_equiv (numberAssignments (A:=PrimeBox N) t) _ _ fun z => ?_
  let num := numberAssignments (A:=PrimeBox N) t z
  let p := fun k => (num k).1
  let v := fun k => un T (p k)
  have hl' (i : Fin (arity l)) : 2 ≤ degrees l i+1 := by have := hl i; omega
  have hr' (j : Fin (arity r)) : 2 ≤ degrees r j+1 := by have := hr j; omega
  have sideL (i : Fin (arity l)) : p (Pattern.leftSlot t i) = ((Pattern.split t z).1.1 i).1 := by
    change (z ((Pattern.number t).symm (Pattern.number t (Sum.inl i)))).1 = _
    simp only [Equiv.symm_apply_apply]; rfl
  have sideR (j : Fin (arity r)) : p (Pattern.rightSlot t j) = ((Pattern.split t z).1.2 j).1 := by
    change (z ((Pattern.number t).symm (Pattern.number t (Pattern.addr t j)))).1 = _
    simp only [Equiv.symm_apply_apply]; rfl
  have PL : sideProduct (Pattern.leftSet t) p = ∏ i, ((Pattern.split t z).1.1 i).1 := by
    simp only [sideProduct,Pattern.leftSet,Finset.prod_map,sideL]
  have PR : sideProduct (Pattern.rightSet t) p = ∏ j, ((Pattern.split t z).1.2 j).1 := by
    simp only [sideProduct,Pattern.rightSet,Finset.prod_map,sideR]
  have powEq := Pattern.physical_weights t (fun i => degrees l i+1) (fun j => degrees r j+1) hl' hr' v
  have weights :
    (∏ i, (xp (Real.log T) (((Pattern.split t z).1.1 i).1))^(degrees l i+1))*
    (∏ j, (xp (Real.log T) (((Pattern.split t z).1.2 j).1))^(degrees r j+1)) =
      rawMon (labelDegree l r t) T p := by
    simpa only [v,sideL,sideR,xp,un,labelDegree,rawMon] using powEq
  change _ = (rawMon (labelDegree l r t) T p:ℂ)*F (sideProduct (Pattern.leftSet t) p) (sideProduct (Pattern.rightSet t) p)
  dsimp only
  rw [PL,PR,←weights,Complex.ofReal_mul,mul_assoc]

end FortyBoxGram.Physical
end
