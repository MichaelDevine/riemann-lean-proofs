/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Read and materialize rectangular signed-integer matrix products without
   recomputing an intermediate table for each subsequent entry. -/
import RitzPackedSound
import ProceduralCholesky
open scoped BigOperators
namespace FortyBoxArray
open FortyBoxRitzInt
abbrev Rows := Array (Array ℤ)
def read (x : Rows) {m n : ℕ} : Matrix (Fin m) (Fin n) ℤ := fun i j=>get x i.val j.val
def tab {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℤ) : Rows := Array.ofFn fun i=>Array.ofFn (a i)

theorem read_tab {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℤ) : read (tab a)=a := by
  funext i j
  simp only [read,tab,FortyBoxRitzInt.get,Array.getElem?_ofFn,dif_pos i.isLt,dif_pos j.isLt,Option.getD_some]

def trans (m n : ℕ) (a : Rows) : Rows := tab ((read a : Matrix (Fin m) (Fin n) ℤ).transpose)
def addRows (m n : ℕ) (a b : Rows) : Rows :=
  tab ((read a : Matrix (Fin m) (Fin n) ℤ)+read b)
def mapRows (a : Rows) (f : ℤ→ℤ) : Rows := a.map (fun r=>r.map f)

/-- A row of the right matrix is transposed into contiguous storage before
dot products are accumulated. Both product axes are materialized once. -/
def product (m n p : ℕ) (a b : Rows) : Rows :=
  let bt:=trans n p b
  let ix:=Array.range n
  tab fun (i:Fin m) (j:Fin p)=>
    let ar:=(a[i.val]?).getD #[]
    let br:=(bt[j.val]?).getD #[]
    ix.foldl (fun s k=>s+(ar[k]?).getD 0*(br[k]?).getD 0) 0

theorem read_product (m n p : ℕ) (a b : Rows) :
    (read (product m n p a b):Matrix (Fin m) (Fin p) ℤ)=
      (read a:Matrix (Fin m) (Fin n) ℤ)*(read b:Matrix (Fin n) (Fin p) ℤ) := by
  unfold product
  dsimp only
  refine (read_tab (m:=m) (n:=p) _).trans ?_
  funext i j
  change sumN n (fun k=>get a i.val k*get (trans n p b) j.val k)=_
  rw [sumN_spec,Finset.sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  have h := congrFun (congrFun (read_tab ((read b:Matrix (Fin n) (Fin p) ℤ).transpose)) j) k
  exact congrArg (get a i.val k*·) h

theorem read_trans (m n : ℕ) (a : Rows) :
    (read (trans m n a):Matrix (Fin n) (Fin m) ℤ)=(read a:Matrix (Fin m) (Fin n) ℤ).transpose := read_tab _

#print axioms read_product
end FortyBoxArray
