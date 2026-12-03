/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMellinTransport

open scoped Nat
noncomputable section
namespace FortyBoxMellin
open FortyBoxMarked

def rawMark (l : Label) (j : ℕ) (θ y : ℝ) (k : ℕ) : ℝ :=
  (Real.log (y / k) / Real.log y)^j * l.weight (Real.log y / θ) k

def marked (l : Label) (j : ℕ) (θ : ℝ) : Family where
  taper y k := if |(ArithmeticFunction.moebius k : ℝ) * rawMark l j θ y k| ≤ 1
    then rawMark l j θ y k else 0
  bounded := by
    intro y k _
    split_ifs with h
    · exact h
    · simp

theorem marked_phys (l : Label) (j : ℕ) {θ T : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hT : 1 < T) {k : ℕ} (hk : k ∈ _root_.BHB.Krange θ T) :
    ((marked l j θ).toTrace).coeff θ T k = monomialCoeff l j θ T k := by
  have hT' : 0 < T := by linarith
  have hlog : Real.log (_root_.BHB.ymol θ T) / θ = Real.log T := by
    rw [_root_.BHB.ymol, Real.log_rpow hT']
    field_simp [hθ.ne']
  have he : (ArithmeticFunction.moebius k : ℝ) * rawMark l j θ (_root_.BHB.ymol θ T) k =
      monomialCoeff l j θ T k := by
    unfold rawMark monomialCoeff
    rw [hlog, mul_assoc]
  have hb : |(ArithmeticFunction.moebius k : ℝ) * rawMark l j θ (_root_.BHB.ymol θ T) k| ≤ 1 := by
    rw [he]
    exact abs_monomialCoeff_le_one l j hθ hθ' hT hk
  simpa only [Family.toTrace, marked, if_pos hb] using he

end FortyBoxMellin
end
