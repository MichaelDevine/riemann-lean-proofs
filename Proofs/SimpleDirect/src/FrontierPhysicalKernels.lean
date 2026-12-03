/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Squarefree homogeneous kernels for actual products on the ten-box grid. -/
import FrontierCubicKernels
import FrontierWords
noncomputable section
open Distinct67
namespace FrontierWords

def pairTaper (a b:ℕ) (x : Fin 2→ℝ) := taper a (x 0)*taper b (x 1)+taper a (x 1)*taper b (x 0)
theorem kernel_one (a:ℕ) : (word [a]).kern=Kern.single 1 (fun u=>taper a (u 0)) := by
  simp [word,Word.kern,letter,Letter.kern]
theorem kernel_two (a b:ℕ) : (word [a,b]).kern=Kern.single 2 (pairTaper a b) := by
  rw [show word [a,b]=letter a ::ₘ word [b] from rfl,WPB.WK.word_kern_cons,kernel_one]
  exact FortyBoxPhysicalWords.single_product _ _
theorem kernel_three (a b c:ℕ) :
    (word [a,b,c]).kern=Kern.single 3 (FrontierMarked.triple (taper a) (taper b) (taper c)) := by
  rw [show word [a,b,c]=letter a ::ₘ word [b,c] from rfl,WPB.WK.word_kern_cons,
    show word [b,c]=letter b ::ₘ word [c] from rfl,WPB.WK.word_kern_cons,kernel_one]
  exact FrontierMarked.three_letters _ _ _

theorem degree (q:List ℕ) : WPB.wordDeg (word q)=q.length := by
  induction q with
  | nil => simp [word,WPB.wordDeg]
  | cons a q ih =>
    have h : WPB.wordDeg (word (a::q))=1+WPB.wordDeg (word q) := by
      simp [word,WPB.wordDeg,letter,WPB.letterDeg]
    rw [h,ih,List.length_cons]; omega
#print axioms kernel_three
end FrontierWords
end
