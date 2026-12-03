/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Homogeneous M10-word kernels, normalized for all repeated channel labels. -/
import FrontierUnsignedWord
noncomputable section
open MeasureTheory Distinct67 Polynomial FortyBoxMarked FrontierWords
open scoped BigOperators
namespace FrontierCubature
def perm0 : List (Equiv.Perm (Fin 0)) := [Equiv.refl _]
def perm1 : List (Equiv.Perm (Fin 1)) := [Equiv.refl _]
def perm2 : List (Equiv.Perm (Fin 2)) := [Equiv.refl _,Equiv.swap 0 1]
def perm3 : List (Equiv.Perm (Fin 3)) := [Equiv.refl _,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
  (Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1)]

theorem normalized0 (l:Label) (n:ℕ) (hq:[]∈words):
    wordIntegral l n []=rectangle 0 ![] (complete l n):=by
  have H:(word []).kern=Kern.single 0 (fun _=>1):=by
    ext d u;by_cases h:d=0
    · subst d;simp [word,Word.kern,Kern.one_f,WPB.WK.single_f_self]
    · simp [word,Word.kern,Kern.one_f,WPB.WK.single_f_ne _ h,h]
  rw [←unsigned_complete, singleton_value l n [] hq rfl _ H ![] perm0 (by change perm0.length=(0:ℕ).factorial;decide)]
  intro u;simp [perm0,cells]

theorem normalized1 (l:Label) (n a:ℕ) (hq:[a]∈words):
    wordIntegral l n [a]=rectangle 1 ![a] (complete l n):=by
  rw [←unsigned_complete,singleton_value l n [a] hq rfl _ (kernel_one a) ![a] perm1 (by change perm1.length=(1:ℕ).factorial;decide)]
  intro u;simp [perm1,cells,scaled]

theorem normalized2 (l:Label) (n a b:ℕ) (hq:[a,b]∈words):
    wordIntegral l n [a,b]=rectangle 2 ![a,b] (complete l n):=by
  rw [←unsigned_complete,singleton_value l n [a,b] hq rfl _ (kernel_two a b) ![a,b] perm2 (by change perm2.length=(2:ℕ).factorial;decide)]
  intro u;simp [perm2,cells,scaled,Fin.prod_univ_succ,pairTaper,Equiv.swap_apply_def];ring

theorem normalized3 (l:Label) (n a b c:ℕ) (hq:[a,b,c]∈words):
    wordIntegral l n [a,b,c]=rectangle 3 ![a,b,c] (complete l n):=by
  rw [←unsigned_complete,singleton_value l n [a,b,c] hq rfl _ (kernel_three a b c) ![a,b,c] perm3 (by change perm3.length=(3:ℕ).factorial;decide)]
  intro u;simp [perm3,cells,scaled,FrontierMarked.triple,Fin.prod_univ_succ,Equiv.swap_apply_def];ring

#print axioms normalized3
end FrontierCubature
end
