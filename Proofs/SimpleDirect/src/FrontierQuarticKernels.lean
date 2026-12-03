/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The four-leaf squarefree word kernel, including coincident taper labels.
   Degree-four companion of `FrontierCubicKernels`: the product of one letter with a
   three-coordinate kernel, and the kernel of a product of four letters. -/
import FrontierCubicKernels
noncomputable section
open Distinct67
open scoped BigOperators
namespace FrontierMarked

/-- The symmetrization of `f ⊗ g ⊗ h ⊗ k` over the 24 orderings of four coordinates, written by
the coordinate that `f` takes. -/
def quad (f g h k : ℝ→ℝ) (x : Fin 4→ℝ) : ℝ :=
  f (x 0)*triple g h k ![x 1,x 2,x 3]+f (x 1)*triple g h k ![x 0,x 2,x 3]+
  f (x 2)*triple g h k ![x 0,x 1,x 3]+f (x 3)*triple g h k ![x 0,x 1,x 2]

/-- The increasing enumeration of a three-element set of coordinates. -/
theorem restrict_three (x : Fin 4→ℝ) (S : Finset (Fin 4)) {b c d : Fin 4} (hS : S={b,c,d})
    (hbc : b<c) (hcd : c<d) (h3 : S.card=3) :
    (fun i : Fin 3=>Kern.restrict x S (Fin.cast h3.symm i))=![x b,x c,x d] := by
  let g : Fin S.card→Fin 4 := fun i=>(![b,c,d] : Fin 3→Fin 4) (Fin.cast h3 i)
  have gm : ∀ i,g i∈S := by
    intro i
    rw [hS]
    dsimp only [g]
    generalize Fin.cast h3 i=p
    fin_cases p <;> simp
  have gs : StrictMono g := by
    intro i j hij
    have hc : Fin.cast h3 i<Fin.cast h3 j := hij
    dsimp only [g]
    generalize Fin.cast h3 i=p at hc ⊢
    generalize Fin.cast h3 j=q at hc ⊢
    fin_cases p <;> fin_cases q <;> first
      | exact absurd hc (by decide)
      | exact hbc
      | exact hcd
      | exact hbc.trans hcd
  have e := Finset.orderEmbOfFin_unique rfl gm gs
  funext i
  have hi := congrFun e (Fin.cast h3.symm i)
  have hg : g (Fin.cast h3.symm i)=(![b,c,d] : Fin 3→Fin 4) i :=
    congrArg (![b,c,d] : Fin 3→Fin 4) (Fin.ext rfl)
  unfold Kern.restrict
  rw [←hi,hg]
  fin_cases i <;> rfl

def splitTerm4 (f : ℝ→ℝ) (v : (Fin 3→ℝ)→ℝ) (x : Fin 4→ℝ) (S : Finset (Fin 4)) : ℝ :=
   (Kern.single 1 (fun y=>f (y 0))).f S.card (Kern.restrict x S) *
    (Kern.single 3 v).f Sᶜ.card (Kern.restrict x Sᶜ)

theorem split_at4 (f : ℝ→ℝ) (v : (Fin 3→ℝ)→ℝ) (x : Fin 4→ℝ) (a b c d : Fin 4)
    (hS:({a}:Finset (Fin 4))ᶜ={b,c,d}) (hbc:b<c) (hcd:c<d) :
    splitTerm4 f v x {a}=f (x a)*v ![x b,x c,x d] := by
  have h1 : ({a}:Finset (Fin 4)).card=1 := by simp
  have h3 : ({a}:Finset (Fin 4))ᶜ.card=3 := by rw [Finset.card_compl,h1,Fintype.card_fin]
  have onlya := ({a}:Finset (Fin 4)).orderEmbOfFin_mem rfl (Fin.cast h1.symm 0)
  rw [Finset.mem_singleton] at onlya
  have three := restrict_three x _ hS hbc hcd h3
  simp only [splitTerm4,Kern.single,dif_pos h1,dif_pos h3,three]
  simp only [Kern.restrict,onlya]

/-- One letter times a three-coordinate kernel: the letter takes each of the four coordinates. -/
theorem one_three (f : ℝ→ℝ) (v : (Fin 3→ℝ)→ℝ) :
    Kern.single 1 (fun y=>f (y 0))*Kern.single 3 v=
    Kern.single 4 (fun x=>f (x 0)*v ![x 1,x 2,x 3]+f (x 1)*v ![x 0,x 2,x 3]+
      f (x 2)*v ![x 0,x 1,x 3]+f (x 3)*v ![x 0,x 1,x 2]) := by
  ext r u
  rw [Kern.mul_f]
  by_cases hr:r=4
  · subst r
    rw [WPB.WK.single_f_self]
    let T : Finset (Finset (Fin 4)) := {{0},{1},{2},{3}}
    have cut : (∑ S,splitTerm4 f v u S)=∑ S∈T,splitTerm4 f v u S := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hn
      have h:S.card≠1 := by
        intro h; obtain ⟨a,rfl⟩:=Finset.card_eq_one.mp h
        fin_cases a <;> simp [T] at hn
      simp [splitTerm4,WPB.WK.single_f_ne _ h]
    change (∑ S,splitTerm4 f v u S)=_
    rw [cut]
    have a0:=split_at4 f v u 0 1 2 3 (by decide) (by decide) (by decide)
    have a1:=split_at4 f v u 1 0 2 3 (by decide) (by decide) (by decide)
    have a2:=split_at4 f v u 2 0 1 3 (by decide) (by decide) (by decide)
    have a3:=split_at4 f v u 3 0 1 2 (by decide) (by decide) (by decide)
    have n0 : ({0}:Finset (Fin 4))∉({{1},{2},{3}}:Finset (Finset (Fin 4))) := by decide
    have n1 : ({1}:Finset (Fin 4))∉({{2},{3}}:Finset (Finset (Fin 4))) := by decide
    have n2 : ({2}:Finset (Fin 4))∉({{3}}:Finset (Finset (Fin 4))) := by decide
    simp only [T,Finset.sum_insert n0,Finset.sum_insert n1,Finset.sum_insert n2,Finset.sum_singleton,a0,a1,a2,a3]
    ring
  · rw [WPB.WK.single_f_ne _ hr]
    apply Finset.sum_eq_zero; intro S _
    by_cases h:S.card=1
    · have h3:Sᶜ.card≠3 := by
        have z:=Finset.card_add_card_compl S
        simp only [Fintype.card_fin,h] at z; omega
      rw [WPB.WK.single_f_ne _ h3,mul_zero]
    · rw [WPB.WK.single_f_ne _ h,zero_mul]

theorem four_letters (f g h k : ℝ→ℝ) :
    Kern.single 1 (fun y=>f (y 0))*(Kern.single 1 (fun y=>g (y 0))*
      (Kern.single 1 (fun y=>h (y 0))*Kern.single 1 (fun y=>k (y 0))))=
    Kern.single 4 (quad f g h k) := by
  rw [three_letters g h k]
  exact one_three f (triple g h k)

#print axioms four_letters
end FrontierMarked
end
