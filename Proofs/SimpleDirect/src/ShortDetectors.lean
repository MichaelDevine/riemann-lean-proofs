/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The unmarked short detectors of the multi-grade blocks: taper powers 1 to 6 at the cut
   `ψ (1/2 - c/10)` for a grade `c`. Under RH their Gram means have the rational limits of the
   marked Gram table at that cut, and they vanish at every zero that is not simple. These are the
   `vanish` and `gram` fields of `ShortDetectorInputs`. The Gram theorem of the published proof is
   already stated for every rational cut below one half; nothing new is proved about zeta here. -/
import MultiGradeBEN
import GramBoardAgreement
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection Matrix FrontierWords Polynomial
open scoped BigOperators
namespace Frontier580
open FortyBoxMarked FortyBoxMarked.Mixed FortyBoxGram.Physical

/-- Cut of the short detectors of grade `c`: `ψ (1/2 - c/10)`. -/
def shortTheta (c : ℕ) : ℚ := psi * (1 / 2 - (c : ℚ) / 10)

theorem shortTheta_pos {c : ℕ} (hc : c ≤ 4) : 0 < shortTheta c := by
  interval_cases c <;> norm_num [shortTheta, psi]

theorem shortTheta_lt (c : ℕ) : shortTheta c < 1 / 2 := by
  have h : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
  have hp : (0 : ℚ) < psi := by norm_num [psi]
  have h1 : psi < 1 := by norm_num [psi]
  unfold shortTheta
  nlinarith

/-- The unmarked short detectors of grade `c`: taper powers 1 to 6 at the cut `shortTheta c`. -/
def shortDetector (c : ℕ) (j : Fin 6) : FortyBoxProjection.Field := fun T z =>
  physicalDetector .empty (X ^ (j.val + 1)) ((shortTheta c : ℚ) : ℝ) T z

/-- The rational Gram table of the short detectors of grade `c`. -/
def shortGramQ (c : ℕ) : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  FortyBoxGram.gram [] (i.val + 1) [] (j.val + 1) (shortTheta c)

theorem short_vanish (c : ℕ) (j : Fin 6) (T : ℝ) (z : JointSmoothStrata.Zero)
    (hz : Zeta23.zeroMult z ≠ 1) : shortDetector c j T z = 0 :=
  vanishes_on_repeats .empty _ _ T z hz

theorem short_gram (rh : RiemannHypothesis) (w : BHB.Weight) {c : ℕ} (hc : c ≤ 4) (i j : Fin 6) :
    MomentLimit w.toHeightWeight (dot (shortDetector c i) (shortDetector c j))
      ((shortGramQ c i j : ℚ) : ℝ) :=
  physical_native_gram rh .empty .empty (fun i => i.elim0) (fun i => i.elim0) i.val j.val w
    (shortTheta_pos hc) (shortTheta_lt c)

#print axioms short_vanish
#print axioms short_gram
end Frontier580
end
