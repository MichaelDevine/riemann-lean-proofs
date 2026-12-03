/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Explicit squarefree homogeneous kernels of each of the three kinds of
   actual forty-box words. The full word includes the separate sharp remainder. -/
import MixedPhysicalWords

noncomputable section
open Distinct67
open scoped BigOperators
namespace FortyBoxPhysicalWords

def pairTaper (a b : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  taper a (x 0)*taper b (x 1)+taper a (x 1)*taper b (x 0)

theorem single_product (f g : ℝ → ℝ) :
    Kern.single 1 (fun v => f (v 0)) * Kern.single 1 (fun v => g (v 0)) =
        Kern.single 2 (fun x => f (x 0)*g (x 1)+f (x 1)*g (x 0)) := by
  ext r u
  by_cases hr : r=2
  · subst r
    rw [Kern.mul_f,WPB.WK.single_f_self]
    have enum : (Finset.univ:Finset (Finset (Fin 2))) = {∅,{0},{1},Finset.univ} := by decide
    have hc0 : ({0}:Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1}:Finset (Fin 2))ᶜ = {0} := by decide
    have h0 : (∅:Finset (Fin 2)) ∉ ({{0},{1},Finset.univ}:Finset (Finset (Fin 2))) := by decide
    have h1 : ({0}:Finset (Fin 2)) ∉ ({{1},Finset.univ}:Finset (Finset (Fin 2))) := by decide
    have h2 : ({1}:Finset (Fin 2)) ∉ ({Finset.univ}:Finset (Finset (Fin 2))) := by decide
    rw [enum]
    simp only [Finset.sum_insert h0,
      Finset.sum_insert h1,
      Finset.sum_insert h2,Finset.sum_singleton,
      hc0,hc1,Finset.compl_empty,Finset.compl_univ,Finset.card_empty,Finset.card_singleton,
      Finset.card_univ,Fintype.card_fin,Kern.single]
    have pos {S : Finset (Fin 2)} {p : Fin 2} (hs : S={p}) (i : Fin S.card) :
        S.orderEmbOfFin rfl i=p := by
      have hm := Finset.orderEmbOfFin_mem S rfl i
      simpa only [hs,Finset.mem_singleton] using hm
    simp [Kern.restrict] <;> simp only [pos (S:={0}) rfl,pos (S:={1}) rfl,pos hc0,pos hc1]
  · rw [Kern.mul_f,WPB.WK.single_f_ne _ hr]
    apply Finset.sum_eq_zero
    intro s _
    by_cases h : s.card=1
    · have h' : sᶜ.card ≠ 1 := by
        intro hn
        have e := Finset.card_add_card_compl s
        simp only [Fintype.card_fin,h,hn] at e
        omega
      rw [WPB.WK.single_f_ne _ h',mul_zero]
    · rw [WPB.WK.single_f_ne _ h,zero_mul]

theorem letter_kernel (a : ℕ) : (word (.one a)).kern = Kern.single 1 (fun x => taper a (x 0)) := by
  simp [word,Word.kern,letter,Letter.kern]

theorem pair_kernel (a b : ℕ) : (word (.two a b)).kern = Kern.single 2 (pairTaper a b) := by
  have K : (word (.two a b)).kern =
      Kern.single 1 (fun x=>taper a (x 0)) * Kern.single 1 (fun x=>taper b (x 0)) := by
    simp [word,Word.kern,letter,Letter.kern]
  rw [K]
  exact single_product (taper a) (taper b)

#print axioms pair_kernel
end FortyBoxPhysicalWords
end
