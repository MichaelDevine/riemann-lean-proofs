/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The partial identifications of prime slots give the native ordered matching polynomial. -/
import GramPatternEvaluation
import MixedPartLift
noncomputable section
open scoped BigOperators
namespace FortyBoxGram.Series
open Physical FortyBoxMarked

private theorem val_left (l r : Label) (h : ValidLabel l) (P : PrimeRole → ℕ → ℚ)
    (i : Fin (arity l)) : valSite l r P (lsite i) = physicalLeft P (degrees l i) := by
  have n : degrees l i - 1 + 1 = degrees l i := by have := h i; omega
  simp [valSite,lsite,physicalLeft,n]
private theorem val_right (l r : Label) (h : ValidLabel r) (P : PrimeRole → ℕ → ℚ)
    (j : Fin (arity r)) : valSite l r P (rsite j) = physicalRight P (degrees r j) := by
  have n : degrees r j - 1 + 1 = degrees r j := by have := h j; omega
  simp [valSite,rsite,physicalRight,n]
private theorem val_pair (l r : Label) (P : PrimeRole → ℕ → ℚ)
    (i : Fin (arity l)) (j : Fin (arity r)) :
    valSite l r P (pairSite i j) = physicalPair P (degrees l i) (degrees r j) := by
  have n : degrees l i + 1 + (degrees r j + 1) - 2 + 1 = degrees l i + degrees r j + 1 := by omega
  simp [valSite,pairSite,physicalPair,n]

theorem marked_as_matching (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (P : PrimeRole → ℕ → ℚ) : markedProduct l r P =
      matchingModel (Mixed.listOfLabel l) (Mixed.listOfLabel r) (physicalLeft P) (physicalRight P) (physicalPair P) := by
  rw [marked_as_shapes]
  cases l <;> cases r <;>
    simp only [arity,enumerate00,enumerate01,enumerate02,enumerate10,enumerate11,enumerate12,
      enumerate20,enumerate21,enumerate22,shapes00,shapes01,shapes02,shapes10,shapes11,shapes12,
      shapes20,shapes21,shapes22] <;>
    simp [valShape, val_left _ _ hl, val_right _ _ hr, val_pair, degrees,
      Mixed.listOfLabel,matchingModel,FortyBoxGram.choices] <;> ring

#print axioms marked_as_matching
end FortyBoxGram.Series
end
