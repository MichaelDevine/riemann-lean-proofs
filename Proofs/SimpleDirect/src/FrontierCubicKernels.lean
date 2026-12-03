/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The three-leaf squarefree word kernel, including coincident taper labels. -/
import MixedNativeKernels
noncomputable section
open Distinct67
open scoped BigOperators
namespace FrontierMarked

def triple (f g h : ℝ→ℝ) (x : Fin 3→ℝ) : ℝ :=
  f (x 0)*(g (x 1)*h (x 2)+g (x 2)*h (x 1))+
  f (x 1)*(g (x 0)*h (x 2)+g (x 2)*h (x 0))+
  f (x 2)*(g (x 0)*h (x 1)+g (x 1)*h (x 0))

theorem restrict_pair (S : Finset (Fin 3)) {b c : Fin 3} (hS:S={b,c}) (hbc:b<c)
    (hc:S.card=2) :
    S.orderEmbOfFin rfl (Fin.cast hc.symm 0)=b ∧ S.orderEmbOfFin rfl (Fin.cast hc.symm 1)=c := by
  let i : Fin S.card := Fin.cast hc.symm 0
  let j : Fin S.card := Fin.cast hc.symm 1
  have h0 := S.orderEmbOfFin_mem rfl i
  have h1 := S.orderEmbOfFin_mem rfl j
  have hij : i<j := by change (0:ℕ)<1; decide
  have ho := (S.orderEmbOfFin rfl).strictMono hij
  have m0 : S.orderEmbOfFin rfl i=b ∨ S.orderEmbOfFin rfl i=c := by simpa only [hS,Finset.mem_insert,Finset.mem_singleton] using h0
  have m1 : S.orderEmbOfFin rfl j=b ∨ S.orderEmbOfFin rfl j=c := by simpa only [hS,Finset.mem_insert,Finset.mem_singleton] using h1
  change S.orderEmbOfFin rfl i=b ∧ S.orderEmbOfFin rfl j=c
  rcases m0 with m|m <;> rcases m1 with k|k
  · rw [m,k] at ho; exact False.elim ((lt_irrefl _) ho)
  · exact ⟨m,k⟩
  · rw [m,k] at ho; exact False.elim (lt_asymm hbc ho)
  · rw [m,k] at ho; exact False.elim ((lt_irrefl _) ho)

def splitTerm (f : ℝ→ℝ) (v : ℝ→ℝ→ℝ) (x : Fin 3→ℝ) (S : Finset (Fin 3)) : ℝ :=
   (Kern.single 1 (fun y=>f (y 0))).f S.card (Kern.restrict x S) *
    (Kern.single 2 (fun y=>v (y 0) (y 1))).f Sᶜ.card (Kern.restrict x Sᶜ)

theorem split_at (f : ℝ→ℝ) (v : ℝ→ℝ→ℝ) (x : Fin 3→ℝ) (a b c : Fin 3)
    (hS:({a}:Finset (Fin 3))ᶜ={b,c}) (hbc:b<c) :
    splitTerm f v x {a}=f (x a)*v (x b) (x c) := by
  have h1 : ({a}:Finset (Fin 3)).card=1 := by simp
  have h2 : ({a}:Finset (Fin 3))ᶜ.card=2 := by rw [Finset.card_compl,h1,Fintype.card_fin]
  have onlya := ({a}:Finset (Fin 3)).orderEmbOfFin_mem rfl (Fin.cast h1.symm 0)
  rw [Finset.mem_singleton] at onlya
  have two:=restrict_pair _ hS hbc h2
  simp only [splitTerm,Kern.single,dif_pos h1,dif_pos h2,Kern.restrict,onlya,two.1,two.2]

theorem one_two (f : ℝ→ℝ) (v : ℝ→ℝ→ℝ) :
    Kern.single 1 (fun y=>f (y 0))*Kern.single 2 (fun y=>v (y 0) (y 1))=
    Kern.single 3 (fun x=>f (x 0)*v (x 1) (x 2)+f (x 1)*v (x 0) (x 2)+f (x 2)*v (x 0) (x 1)) := by
  ext r u
  rw [Kern.mul_f]
  by_cases hr:r=3
  · subst r
    rw [WPB.WK.single_f_self]
    let T : Finset (Finset (Fin 3)) := {{0},{1},{2}}
    have cut : (∑ S,splitTerm f v u S)=∑ S∈T,splitTerm f v u S := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hn
      have h:S.card≠1 := by
        intro h; obtain ⟨a,rfl⟩:=Finset.card_eq_one.mp h
        fin_cases a <;> simp [T] at hn
      simp [splitTerm,WPB.WK.single_f_ne _ h]
    change (∑ S,splitTerm f v u S)=_
    rw [cut]
    have a0:=split_at f v u 0 1 2 (by decide) (by decide)
    have a1:=split_at f v u 1 0 2 (by decide) (by decide)
    have a2:=split_at f v u 2 0 1 (by decide) (by decide)
    have n0 : ({0}:Finset (Fin 3))∉({{1},{2}}:Finset (Finset (Fin 3))) := by decide
    have n1 : ({1}:Finset (Fin 3))∉({{2}}:Finset (Finset (Fin 3))) := by decide
    simp only [T,Finset.sum_insert n0,Finset.sum_insert n1,Finset.sum_singleton,a0,a1,a2]; ring
  · rw [WPB.WK.single_f_ne _ hr]
    apply Finset.sum_eq_zero; intro S _
    by_cases h:S.card=1
    · have h2:Sᶜ.card≠2 := by
        have z:=Finset.card_add_card_compl S
        simp only [Fintype.card_fin,h] at z; omega
      rw [WPB.WK.single_f_ne _ h2,mul_zero]
    · rw [WPB.WK.single_f_ne _ h,zero_mul]

theorem three_letters (f g h : ℝ→ℝ) :
    Kern.single 1 (fun y=>f (y 0))*(Kern.single 1 (fun y=>g (y 0))*Kern.single 1 (fun y=>h (y 0)))=
    Kern.single 3 (triple f g h) := by
  rw [FortyBoxPhysicalWords.single_product g h]
  exact one_two f (fun x y=>g x*h y+g y*h x)

#print axioms three_letters
end FrontierMarked
end
