/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Move the original marked product to its ordered left/right slot descriptions. -/
import GramPatternCodes
noncomputable section
open scoped BigOperators
open Classical
namespace FortyBoxGram.Series
open Physical FortyBoxMarked Pattern

def valSite (l r : Label) (P : PrimeRole→ℕ→ℚ) (s : Sites (arity l) (arity r)) : Taylor :=
  let n := ((∑ i ∈ s.1, (degrees l i+1))+(∑ j ∈ s.2, (degrees r j+1)))-2+1
  let role := if s.1.Nonempty then (if s.2.Nonempty then PrimeRole.bothFree else .freeLeft) else .freeRight
  pulseSeries P .shared n + pulseSeries P role n

def valShape (l r : Label) (P : PrimeRole→ℕ→ℚ) (s : Shape (arity l) (arity r)) :=
  (s.map (valSite l r P)).prod

private theorem left_member {l r : Label} (t : LabelPattern l r) (q : Joint t) :
    number t q ∈ leftSet t ↔ (codeSite t q).1.Nonempty := by
  simp [codeSite,leftSet,leftSlot,Finset.Nonempty]

private theorem right_member {l r : Label} (t : LabelPattern l r) (q : Joint t) :
    number t q ∈ rightSet t ↔ (codeSite t q).2.Nonempty := by
  simp [codeSite,rightSet,rightSlot,Finset.Nonempty]

private theorem value_at (l r : Label) (P : PrimeRole→ℕ→ℚ) (t : LabelPattern l r) (q : Joint t) :
    pulseSeries P .shared (labelDegree l r t (number t q)+1) +
    pulseSeries P (unshared (leftSet t) (rightSet t) (number t q)) (labelDegree l r t (number t q)+1)
      = valSite l r P (codeSite t q) := by
  have e : physicalDegree t (fun i=>(degrees l i+1)) (fun j=>(degrees r j+1)) (number t q) =
      (∑ i ∈ (codeSite t q).1, (degrees l i+1))+(∑ j ∈ (codeSite t q).2, (degrees r j+1)) := by
    simp [physicalDegree,slotDegree,leftSlot,rightSlot,codeSite,Finset.sum_filter]
  simp only [valSite,unshared,left_member,right_member,labelDegree,e]

theorem marked_as_shapes (l r : Label) (P : PrimeRole→ℕ→ℚ) :
    markedProduct l r P = ((shapes (arity l) (arity r)).map (valShape l r P)).sum := by
  unfold markedProduct
  unfold shapes
  rw [Multiset.map_map]
  change _ = ∑ t : LabelPattern l r, valShape l r P ((Finset.univ : Finset (Joint t)).val.map (codeSite t))
  apply Finset.sum_congr rfl
  intro t _
  rw [←Equiv.prod_comp (number t)]
  unfold valShape
  rw [Multiset.map_map]
  change _ = ∏ q : Joint t,valSite l r P (codeSite t q)
  exact Finset.prod_congr rfl fun q _ => value_at l r P t q

end FortyBoxGram.Series
end
