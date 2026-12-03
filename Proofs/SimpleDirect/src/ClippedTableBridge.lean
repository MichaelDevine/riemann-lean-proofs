/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
The raw integrals in M40Clipped have the stated values on the entire grid.
-/
import ClippedMoments
import M40Clipped

open MeasureTheory
namespace FortyBoxSpline
open M40Clipped

theorem monomialMoment_eq (k j p : ℕ) :
    betaQ (endpoint k) j p = monomialMoment k p j := by
  unfold betaQ monomialMoment M40Mixed.fact
  rw [show j+p+1=p+j+1 by omega]
  push_cast
  ring

theorem raw_monomial (k j p : ℕ) (hk : k ≤ 20) :
    (∫ t in (0:ℝ)..1, (max ((endpoint k : ℝ)-t) 0)^(p+1)*t^j) =
      (monomialMoment k (p+1) j : ℝ) := by
  rw [← monomialMoment_eq]
  have lo : 0 ≤ endpoint k := by unfold endpoint; positivity
  have hi : endpoint k ≤ 1 := by
    unfold endpoint
    exact (div_le_one (by norm_num : (0:ℚ)<20)).mpr (by exact_mod_cast hk)
  exact moment_spec (endpoint k) lo hi j p

/-- Finite power range only. The two knot locations remain entirely symbolic. -/
theorem orderedProduct_eq (k l p q : ℕ) (hp : p ≤ 5) (hq : q ≤ 5) :
    orderedProduct k p l q = overlapQ (endpoint k) (endpoint l) p q := by
  have h₄₂ : Nat.choose 4 2=6 := by decide
  have h₅₂ : Nat.choose 5 2=10 := by decide
  have h₅₃ : Nat.choose 5 3=10 := by decide
  interval_cases p <;> interval_cases q <;>
    norm_num [orderedProduct,overlapQ,betaQ,List.range_succ,h₄₂,h₅₂,h₅₃] <;> ring

theorem raw_pair (k l p q : ℕ) (hkl : k ≤ l) (hk : k ≤ 20) (hp : p+1 ≤ 5) (hq : q+1 ≤ 5) :
    (∫ t in (0:ℝ)..1, (max ((endpoint k : ℝ)-t) 0)^(p+1) *
      (max ((endpoint l : ℝ)-t) 0)^(q+1)) = (orderedProduct k (p+1) l (q+1) : ℝ) := by
  rw [orderedProduct_eq _ _ _ _ hp hq]
  apply clipped_pair
  · unfold endpoint
    positivity
  · unfold endpoint
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by norm_num)
  · unfold endpoint
    exact (div_le_one (by norm_num : (0:ℚ)<20)).mpr (by exact_mod_cast hk)

end FortyBoxSpline
