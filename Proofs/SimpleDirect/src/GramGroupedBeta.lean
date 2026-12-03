/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGroupedAxes
open MeasureTheory
open scoped Nat BigOperators Real
noncomputable section
namespace FortyBoxGram.Native
/-- The coefficient for a derivative, value or primitive of a raw degree
a monomial, when the resulting endpoint power is t. -/
def endpointCoef (a t : ℕ) (θ : ℝ) : ℝ := (a ! : ℝ)/((t ! : ℝ)*θ^a)

/-- With arbitrary integral left, right, and common exponents, every
grouped physical simplex atom is the actual rational table's betaValue
times its prime factorials. This includes zero coordinates in any group. -/
theorem grouped_beta {d e f : ℕ} (p : Fin d → ℕ) (q : Fin e → ℕ) (h : Fin f → ℕ)
    (a b m n : ℕ) {θ : ℚ} (hθ : 0<θ) :
    let M := axisDegree p+m
    let N := axisDegree q+n
    endpointCoef a m θ*endpointCoef b n θ*groupedAxes p q h m n θ =
      axisFac p*axisFac q*axisFac h*((FortyBoxGram.betaValue a b ((a:ℤ)-M) ((b:ℤ)-N) (axisDegree h+1) θ:ℚ):ℝ) := by
  dsimp only
  have hp : 0<(θ:ℝ) := by exact_mod_cast hθ
  rw [grouped_value p q h m n hp.le,physical_beta_value _ _ _ _ _ hθ]
  unfold endpointCoef
  rw [pow_add]
  field_simp [hp.ne'] <;> ring
end FortyBoxGram.Native
end
