/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Ordinary ten-bin moments through cubic prime words. -/
import FrontierFamilies
noncomputable section
open MeasureTheory Distinct67
open scoped BigOperators
namespace FrontierWords
set_option linter.all false

theorem pad0 {m : ℕ} (a : Fin m → Fin 0 → ℕ) (i : Fin m) : padded a i = ![none] := by
  funext k; fin_cases k <;> rfl
theorem pad1 {m : ℕ} (a : Fin m → Fin 1 → ℕ) (i : Fin m) : padded a i = ![some (a i 0), none] := by
  funext k; fin_cases k <;> rfl
theorem pad2 {m : ℕ} (a : Fin m → Fin 2 → ℕ) (i : Fin m) : padded a i = ![some (a i 0), some (a i 1), none] := by
  funext k; fin_cases k <;> rfl

def o00  : ℚ := 1
theorem entry00  :
    sameGram psi (family0) (family0) = o00  := by
  simp [sameGram,tensorGram,entry,pad0,pad1,pad2,family0,o00,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def o01 (e : ℕ) : ℚ := -psi * (deletion e)
theorem entry01 (e : ℕ) :
    adjacentGram psi (family0) (family1 e) = o01 e := by
  simp [adjacentGram,tensorGram,entry,pad0,pad1,pad2,family0,family1,o01,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def o11 (a e : ℕ) : ℚ := covariance a e
theorem entry11 (a e : ℕ) :
    sameGram psi (family1 a) (family1 e) = o11 a e := by
  simp [sameGram,tensorGram,entry,pad0,pad1,pad2,family1,o11,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def o12 (a e f : ℕ) : ℚ := -psi * (covariance a e*deletion f + covariance a f*deletion e)
theorem entry12 (a e f : ℕ) :
    adjacentGram psi (family1 a) (family2 e f) = o12 a e f := by
  simp [adjacentGram,tensorGram,entry,pad0,pad1,pad2,family1,family2,o12,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def o22 (a b e f : ℕ) : ℚ := covariance a e*covariance b f + covariance a f*covariance b e
theorem entry22 (a b e f : ℕ) :
    sameGram psi (family2 a b) (family2 e f) = o22 a b e f := by
  simp [sameGram,tensorGram,entry,pad0,pad1,pad2,family2,o22,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def o23 (a b e f g : ℕ) : ℚ := -psi * (covariance a e*covariance b f*deletion g + covariance a e*covariance b g*deletion f + covariance a f*covariance b e*deletion g + covariance a f*covariance b g*deletion e + covariance a g*covariance b e*deletion f + covariance a g*covariance b f*deletion e)
theorem entry23 (a b e f g : ℕ) :
    adjacentGram psi (family2 a b) (family3 e f g) = o23 a b e f g := by
  simp [adjacentGram,tensorGram,entry,pad0,pad1,pad2,family2,family3,o23,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def o33 (a b c e f g : ℕ) : ℚ := covariance a e*covariance b f*covariance c g + covariance a e*covariance b g*covariance c f + covariance a f*covariance b e*covariance c g + covariance a f*covariance b g*covariance c e + covariance a g*covariance b e*covariance c f + covariance a g*covariance b f*covariance c e
theorem entry33 (a b c e f g : ℕ) :
    sameGram psi (family3 a b c) (family3 e f g) = o33 a b c e f g := by
  simp [sameGram,tensorGram,entry,pad0,pad1,pad2,family3,o33,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

def ordinary : List ℕ → List ℕ → ℚ
  | [], [] => o00
  | [], [e] => o01 e
  | [], [e, f] => 0
  | [], [e, f, g] => 0
  | [a], [] => o01 a
  | [a], [e] => o11 a e
  | [a], [e, f] => o12 a e f
  | [a], [e, f, g] => 0
  | [a, b], [] => 0
  | [a, b], [e] => o12 e a b
  | [a, b], [e, f] => o22 a b e f
  | [a, b], [e, f, g] => o23 a b e f g
  | [a, b, c], [] => 0
  | [a, b, c], [e] => 0
  | [a, b, c], [e, f] => o23 e f a b c
  | [a, b, c], [e, f, g] => o33 a b c e f g
  | _,_ => 0
def ordinaryAt (i j : Fin 318) := ordinary (indexedWord i) (indexedWord j)
end FrontierWords
end
