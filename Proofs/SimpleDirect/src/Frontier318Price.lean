/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318IntegerInputs
import Frontier318Numbers
import Frontier318Trace
import Frontier318Dot
open scoped BigOperators
namespace Frontier318Finite
open Matrix FortyBoxArray
def oden : ℤ := 10691463903120000000000000000
def cden : ℤ := 97639330798474264800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def gden : ℤ := 352602504509807792891078243505930240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def vden : ℤ := 100000000000000
def rationalTable {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
    Matrix (Fin m) (Fin n) ℚ := fun i j=>(a i j:ℚ)/d
def qV:=rationalTable vNum vden
def qM:=rationalTable mInt Frontier318.denom
def qN:=rationalTable nInt Frontier318.denom

theorem qmul {m n p : ℕ} (a : Matrix (Fin m) (Fin n) ℤ) (b : Matrix (Fin n) (Fin p) ℤ)
    (d e : ℤ) : rationalTable a d*rationalTable b e=rationalTable (a*b) (d*e) := by
  ext i j
  simp only [Matrix.mul_apply,rationalTable,Int.cast_mul,Int.cast_sum,div_mul_div_comm,←Finset.sum_div]
theorem qtrans {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
    (rationalTable a d).transpose=rationalTable a.transpose d := rfl

theorem qfrob {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℤ) (d e : ℤ) :
    frob (rationalTable a d) (rationalTable b e)=((frob a b:ℤ):ℚ)/((d:ℚ)*e) := by
  simp only [frob,rationalTable,div_mul_div_comm,←Finset.sum_div,Int.cast_mul,Int.cast_sum]

theorem scalar_eq (a b : Array ℤ) (n : ℕ) :
    Frontier318Dot.scalar a b n=∑ j∈Finset.range n,Frontier318Dot.item a j*Frontier318Dot.item b j := by
  induction n with
  | zero=>simp [Frontier318Dot.scalar]
  | succ n ih=>rw [Frontier318Dot.scalar,Finset.sum_range_succ,ih]

theorem prefix_eq (a b : Rows) (m n : ℕ) :
    Frontier318Dot.prefixSum a b n m=frob (read a:Matrix (Fin m) (Fin n) ℤ) (read b) := by
  have sumEq (k:ℕ) : Frontier318Dot.prefixSum a b n k=∑ i∈Finset.range k,
      Frontier318Dot.scalar (Frontier318Dot.row a i) (Frontier318Dot.row b i) n := by
    induction k with
    | zero => simp [Frontier318Dot.prefixSum]
    | succ k h=>rw [Frontier318Dot.prefixSum,Finset.sum_range_succ,h]
  rw [sumEq,Finset.sum_range]
  unfold frob
  apply Finset.sum_congr rfl; intro i _
  rw [scalar_eq,Finset.sum_range]
  rfl

theorem certified_price (ort g c : Rows)
    (no : Frontier318Dot.prefixSum nRows ort 318 318=dot_no)
    (mc : Frontier318Dot.prefixSum vMRows c 318 146=dot_mc)
    (mg : Frontier318Dot.prefixSum vMvRows g 146 146=dot_mg) :
    target < 1-frob qN (rationalTable (read ort:Matrix W W ℤ) oden)+
        2*frob (qV*qM) (rationalTable (read c:Matrix K W ℤ) cden)-
        frob (qV*qM*qV.transpose) (rationalTable (read g:Matrix K K ℤ) gden) := by
  rw [prefix_eq,nRowsEq] at no
  rw [prefix_eq,vMRowsEq] at mc
  rw [prefix_eq,vMvRowsEq] at mg
  unfold qN qV qM
  rw [qtrans,qmul,qmul,qfrob,qfrob,qfrob,no,mc,mg]
  convert strictTarget using 1 <;>
    norm_num [releasedPrice,den_no,den_mc,den_mg,Frontier318.denom,oden,vden,cden,gden] <;> ring

end Frontier318Finite
