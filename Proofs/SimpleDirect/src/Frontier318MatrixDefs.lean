/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Price
import Frontier318Pivot
import FrontierActualOrdinary
import FrontierMixedAt
set_option maxRecDepth 32768
namespace Frontier318Finite
open Matrix
open scoped BigOperators
def qY : Matrix W W ℚ := Frontier318.Y
def qZ : Matrix W W ℚ := Frontier318.Z
def qE : Matrix W W ℚ := fun i j=>if i=0 ∧ j=0 then 1 else 0
def qRP := rationalTable rpNum 10000000
def qP := qRP.transpose*qRP + (3553/10000000000:ℚ) • (1:Matrix W W ℚ)
def qO : Matrix W W ℚ := FrontierWords.ordinaryAt
def qC : Matrix K W ℚ := FrontierCertifiedMixed.mixedAt
def qG : Matrix K K ℚ := FrontierDetectors.gramAt
def qH := qC.transpose*qV + qV.transpose*qC - qV.transpose*qG*qV
noncomputable def toReal {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j=>(a i j:ℝ)

theorem transpose_rp : qRP.transpose= rationalTable rpNum.transpose 10000000 := rfl
theorem toReal_mul {m n k : ℕ} (a : Matrix (Fin m) (Fin n) ℚ) (b : Matrix (Fin n) (Fin k) ℚ) :
    toReal (a*b)=toReal a*toReal b := by
  ext i j; simp [toReal,Matrix.mul_apply]
theorem qP_psd : (toReal qP).PosSemidef := by
  have h : toReal qP=(toReal qRP).conjTranspose*(toReal qRP)+(3553/10000000000:ℝ) • 1 := by
    unfold qP
    ext i j
    simp [toReal,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
    split <;> norm_num
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.PosSemidef.one.smul (by norm_num : (0:ℝ)≤3553/10000000000))
end Frontier318Finite
