/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Forward means of the short detectors: reduction from words to kernel polynomials.
   The forward mean of a short detector `d` against a word value `A_f` is the mean of
   `Re (d * A_f)` (no conjugation). The archive's kernel-to-word transport
   (`physicalWord_of_terms`) holds for any field with a Gram limit, so applied to the conjugated
   detector it removes the collisions and prime powers inside the word: the forward mean against
   a valid word is the sum of the forward means against the squarefree kernel polynomials of
   its kernel. What remains, and is NOT proved in this file, is the forward mean against a
   squarefree kernel polynomial (`ForwardKernelLimit`). -/
import ShortMixedWords
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed FrontierWords
open scoped BigOperators
namespace Frontier580

/-- The forward mean of the short detector `(c, j)` against the squarefree kernel polynomial of a
kernel `K` in `r` prime variables tends to `v`. A statement, not a theorem: it is proved nowhere
in this file. -/
def ForwardKernelLimit (wt : BHB.Weight) (c : ℕ) (j : Fin 6) (r : ℕ) (K : (Fin r → ℝ) → ℝ)
    (v : ℝ) : Prop :=
  MomentLimit wt.toHeightWeight
    (fun T z => (shortDetector c j T z * WPD.Xpoly (WPD.kernCoef r K T) z).re) v

theorem star_mul_re (a b : ℂ) : (star a * star b).re = (a * b).re := by
  rw [← star_mul', Complex.star_def, Complex.conj_re]

/-- Forward mean against a valid word from the forward means against its kernel polynomials.
Collisions and prime powers inside the word are handled by the archive's transport; the detector
enters only through its Gram limit. -/
theorem forward_word_of_kernels (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {q : List ℕ} (hv : valid q = true) (v : ℕ → ℝ)
    (hterms : ∀ r ∈ Finset.range (WPB.wordDeg (word q) + 1),
      ForwardKernelLimit wt c j r (((word q).kern.dilate (FrontierWords.psi:ℝ)).f r) (v r)) :
    MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * (word q).eval (FrontierWords.psi:ℝ) T z).re)
      (∑ r ∈ Finset.range (WPB.wordDeg (word q) + 1), v r) := by
  have hp : (0:ℝ) < (FrontierWords.psi:ℝ) := by norm_num [FrontierWords.psi]
  have h1 : (FrontierWords.psi:ℝ) < 1 := by norm_num [FrontierWords.psi]
  have a := admissible_valid hv
  let X : ℝ → ℂ → ℂ := fun T z => star (shortDetector c j T z)
  have hG : MomentLimit wt.toHeightWeight (fun T z => (X T z * star (X T z)).re)
      ((shortGramQ c j j : ℚ) : ℝ) :=
    MomentLimit.congr (fun T z => by simp [X, FortyBoxProjection.dot, mul_comm])
      (short_gram rh wt hc j j)
  have key := physicalWord_of_terms rh wt (word q) a.1 a.2 hp h1 X hG v (fun r hr =>
    MomentLimit.congr (fun T z => (star_mul_re _ _).symm) (hterms r hr))
  exact MomentLimit.congr (fun T z => star_mul_re _ _) key

/-- The forward column of the BEN block: `dot d (conj A)` is the forward mean. -/
theorem dot_conj_eq (d A : FortyBoxProjection.Field) (T : ℝ) (z : ℂ) :
    FortyBoxProjection.dot d (fun T z => star (A T z)) T z = (d T z * A T z).re := by
  simp [FortyBoxProjection.dot]

#print axioms forward_word_of_kernels
end Frontier580
end
