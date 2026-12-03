/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Matrices
namespace Frontier318Finite
open Matrix
private theorem bank_sym (b : Frontier318.IntBank) :
    Matrix.transpose (Frontier318.symInt b)=Frontier318.symInt b := by
  apply Matrix.ext
  intro i j
  exact add_comm _ _
theorem zSym : zMat.transpose=zMat := bank_sym Frontier318.iZBank
theorem ySym : yMat.transpose=yMat := bank_sym Frontier318.iYBank
theorem eSym : eInt.transpose=eInt := by
  apply Matrix.ext
  intro i j
  simp only [eInt,Matrix.transpose_apply,and_comm]
theorem pSym : pInt.transpose=pInt := by
  unfold pInt
  simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
theorem nSym : nInt.transpose=nInt := by
  change (eInt+zMat+pInt).transpose=_
  rw [Matrix.transpose_add,Matrix.transpose_add,eSym,zSym,pSym]
  rfl
theorem mSym : mInt.transpose=mInt := by
  change (nInt-yMat).transpose=_
  rw [Matrix.transpose_sub,nSym,ySym]
  rfl
theorem qM_sym : qM.transpose=qM := by
  change (rationalTable mInt Frontier318.denom).transpose=_
  rw [qtrans,mSym]
  rfl
theorem qM_hermitian : (toReal qM).IsHermitian := by
  apply Matrix.ext
  intro i j
  have h:=congrFun (congrFun qM_sym i) j
  change qM j i=qM i j at h
  simp only [Matrix.conjTranspose_apply,star_trivial,toReal,h]
end Frontier318Finite
