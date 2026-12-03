/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramProfilePlacement
import GramPhysicalTupleSum

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
open Classical
namespace FortyBoxGram
open FortyBoxMarked

def peeledValue (N n : ℕ) (C H : ℕ → ℂ) (P : ℕ) : ℂ :=
  let R := freshPart P n
  ((μ R:ℂ)*C R)*(if n*R ≤ N then H (n*R) else 0)

def jointValue (l r : Label) (N : ℕ) (L : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ t : Pattern.Match (Fin (arity l)) (Fin (arity r)), ∑ q : Pattern.Joint t ↪ PrimeBox N,
    let w := (Pattern.split t q).1
    ((∏ i, (xp L (w.1 i).1)^(degrees l i+1):ℝ):ℂ) *
      (((∏ k, (xp L (w.2 k).1)^(degrees r k+1):ℝ):ℂ) *
        F (∏ i, (w.1 i).1) (∏ k, (w.2 k).1))

/-- The product of the two analytic comparison profiles, including both
sharp coprime-length cuts, is one finite sum over distinct prime tuples
for each partial matching. The left and right functions are independent. -/
theorem profile_pair_formula (l r : Label) (y L : ℝ) (C K H G : ℕ → ℂ)
    (hC1 : C 1=1) (hK1 : K 1=1)
    (hC : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → C (a*b)=C a*C b)
    (hK : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → K (a*b)=K a*K b)
    (n : ℕ) (hn : 0 < n) (hny : (n:ℝ) ≤ y) :
    markProfile l y L (phaseCoeff C) H n * markProfile r y L (phaseCoeff K) G n =
      jointValue l r ⌊y⌋₊ L (fun p q => peeledValue ⌊y⌋₊ n C H p * peeledValue ⌊y⌋₊ n K G q) := by
  rw [profile_placements l y L C H hC1 hC n hn hny,
      profile_placements r y L K G hK1 hK n hn hny]
  unfold jointValue
  rw [←sum_raw_pairs l r ⌊y⌋₊ L (fun p q => peeledValue ⌊y⌋₊ n C H p * peeledValue ⌊y⌋₊ n K G q)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [peeledValue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end FortyBoxGram
end
