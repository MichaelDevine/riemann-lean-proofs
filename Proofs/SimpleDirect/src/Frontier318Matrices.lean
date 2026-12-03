/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318MatrixDefs
namespace Frontier318Finite
open Matrix
private theorem fracAdd {m n} (a b : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
   rationalTable (a+b) d = rationalTable a d+rationalTable b d := by
  apply Matrix.ext
  intro i j
  simp only [rationalTable,Matrix.add_apply,Int.cast_add,add_div]
private theorem fracSub {m n} (a b : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
   rationalTable (a-b) d = rationalTable a d-rationalTable b d := by
  apply Matrix.ext
  intro i j
  simp only [rationalTable,Matrix.sub_apply,Int.cast_sub,sub_div]
private theorem fracMatch {m n} (a : Matrix (Fin m) (Fin n) ℤ)
    (q : Matrix (Fin m) (Fin n) ℚ) (d : ℤ) (ne : (d:ℚ)≠0)
    (h : ∀ i j, (a i j:ℚ)=(d:ℚ)*q i j) : rationalTable a d=q := by
  apply Matrix.ext
  intro i j
  exact (div_eq_iff ne).mpr ((h i j).trans (mul_comm _ _))
private theorem fracP {r n} (a : Matrix (Fin r) (Fin n) ℤ) :
    rationalTable ((8817899911821:ℤ) • (a.transpose*a)+(313299983867000130000:ℤ) • 1)
      881789991182100000000000000 =
    (rationalTable a 10000000).transpose*rationalTable a 10000000+
      (3553/10000000000:ℚ) • (1:Matrix (Fin n) (Fin n) ℚ) := by
  rw [qtrans,qmul]
  apply Matrix.ext
  intro i j
  simp only [rationalTable,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,smul_eq_mul]
  split <;> push_cast <;> ring
private theorem eScaled : rationalTable eInt Frontier318.denom=qE := by
  apply Matrix.ext
  intro i j
  unfold eInt qE rationalTable
  by_cases h : i=0 ∧ j=0 <;> simp [h,Frontier318.denom]
private theorem dnonzero : (Frontier318.denom:ℚ)≠0 := by norm_num [Frontier318.denom]
private theorem zScaled : rationalTable zMat Frontier318.denom=qZ :=
  fracMatch zMat qZ Frontier318.denom dnonzero Frontier318.zInt_eq
private theorem yScaled : rationalTable yMat Frontier318.denom=qY :=
  fracMatch yMat qY Frontier318.denom dnonzero Frontier318.yInt_eq
private theorem pScaled : rationalTable pInt Frontier318.denom=qP := fracP rpNum
theorem qN_spec : qN=qE+qZ+qP := by
  change rationalTable ((eInt+zMat)+pInt) Frontier318.denom=_
  rw [fracAdd,fracAdd,eScaled,zScaled,pScaled]
theorem qM_spec : qM=qN-qY := by
  change rationalTable (nInt-yMat) Frontier318.denom=_
  rw [fracSub,yScaled]
  rfl
end Frontier318Finite
