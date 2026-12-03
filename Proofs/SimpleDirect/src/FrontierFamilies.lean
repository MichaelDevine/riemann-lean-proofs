/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Ordinary ten-bin moments through cubic prime words. -/
import FrontierTensor
import FrontierPhysicalKernels
noncomputable section
open MeasureTheory Distinct67
open scoped BigOperators
namespace FrontierWords

def family0  : Fin 1 → Fin 0 → ℕ := fun _ => Fin.elim0
theorem physical0 (p : ℝ) : ((word []).kern.dilate p) = Kern.single 0 (symRight p family0) := by
  ext d x
  by_cases hd : d=0
  · subst d; simp [word,Word.kern,Kern.dilate,Kern.one_f,WPB.WK.single_f_self,symRight]
  · simp [word,Word.kern,Kern.dilate,Kern.one_f,WPB.WK.single_f_ne _ hd,hd]

def family1 (a : ℕ) : Fin 1 → Fin 1 → ℕ := ![![a]]
theorem physical1 (p : ℝ) (a : ℕ) :
    ((word [a]).kern.dilate p) = Kern.single 1 (symRight p (family1 a)) := by
  rw [kernel_one]
  ext d x
  by_cases hd : d=1
  · subst d
    simp [Kern.dilate,WPB.WK.single_f_self,symRight,family1,Fin.sum_univ_succ,Fin.prod_univ_succ,scaled,pairTaper,FrontierMarked.triple] <;> ring
  · simp [Kern.dilate,WPB.WK.single_f_ne _ hd]

def family2 (a b : ℕ) : Fin 2 → Fin 2 → ℕ := ![![a, b], ![b, a]]
theorem physical2 (p : ℝ) (a b : ℕ) :
    ((word [a, b]).kern.dilate p) = Kern.single 2 (symRight p (family2 a b)) := by
  rw [kernel_two]
  ext d x
  by_cases hd : d=2
  · subst d
    simp [Kern.dilate,WPB.WK.single_f_self,symRight,family2,Fin.sum_univ_succ,Fin.prod_univ_succ,scaled,pairTaper,FrontierMarked.triple] <;> ring
  · simp [Kern.dilate,WPB.WK.single_f_ne _ hd]

def family3 (a b c : ℕ) : Fin 6 → Fin 3 → ℕ := ![![a, b, c], ![a, c, b], ![b, a, c], ![b, c, a], ![c, a, b], ![c, b, a]]
theorem physical3 (p : ℝ) (a b c : ℕ) :
    ((word [a, b, c]).kern.dilate p) = Kern.single 3 (symRight p (family3 a b c)) := by
  rw [kernel_three]
  ext d x
  by_cases hd : d=3
  · subst d
    simp [Kern.dilate,WPB.WK.single_f_self,symRight,family3,Fin.sum_univ_succ,Fin.prod_univ_succ,scaled,pairTaper,FrontierMarked.triple] <;> ring
  · simp [Kern.dilate,WPB.WK.single_f_ne _ hd]
end FrontierWords
end
