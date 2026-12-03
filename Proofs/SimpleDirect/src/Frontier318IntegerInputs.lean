/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierIntBridge
import ReleaseArrayProducts
namespace Frontier318Finite
open Matrix FortyBoxArray
abbrev K := Fin 146
abbrev W := Fin 318
abbrev Rho := Fin 171
def vNum : Matrix K W ℤ := read Frontier318Data.vInt
def rpNum : Matrix Rho W ℤ := read Frontier318Data.rpInt

def pInt : Matrix W W ℤ :=
  (8817899911821:ℤ) • (rpNum.transpose*rpNum)+
  (313299983867000130000 : ℤ) • 1

def eInt : Matrix W W ℤ := fun i j=>if i=0 ∧ j=0 then Frontier318.denom else 0
def zMat : Matrix W W ℤ := fun i j => Frontier318.zInt i j
def yMat : Matrix W W ℤ := fun i j => Frontier318.yInt i j
def nInt : Matrix W W ℤ := eInt+zMat+pInt
def mInt : Matrix W W ℤ := nInt-yMat

def rpGramRows := product 318 171 318 (trans 171 318 Frontier318Data.rpInt) Frontier318Data.rpInt
def nRaw : Matrix W W ℤ := eInt+zMat+
  (8817899911821:ℤ) • (read rpGramRows:Matrix W W ℤ)+(313299983867000130000:ℤ) • (1:Matrix W W ℤ)
def nRows : Rows := tab nRaw
def mRaw : Matrix W W ℤ := (read nRows:Matrix W W ℤ)-yMat
def mRows : Rows := tab mRaw
theorem rgEq : (read rpGramRows:Matrix W W ℤ)=rpNum.transpose*rpNum := by
  unfold rpGramRows; rw [read_product,read_trans]; rfl
theorem nRowsEq : (read nRows:Matrix W W ℤ)=nInt := by
  refine (read_tab nRaw).trans ?_
  unfold nRaw nInt pInt
  rw [rgEq]
  abel
theorem mRowsEq : (read mRows:Matrix W W ℤ)=mInt := by
  refine (read_tab mRaw).trans ?_
  unfold mRaw mInt
  rw [nRowsEq]

def vMRows := product 146 318 318 Frontier318Data.vInt mRows
def vMvRows := product 146 318 146 vMRows (trans 146 318 Frontier318Data.vInt)
theorem vMRowsEq : (read vMRows:Matrix K W ℤ)=vNum*mInt := by
  unfold vMRows; rw [read_product,mRowsEq]; rfl
theorem vMvRowsEq : (read vMvRows:Matrix K K ℤ)=vNum*mInt*vNum.transpose := by
  unfold vMvRows; rw [read_product,vMRowsEq,read_trans]; rfl
end Frontier318Finite
