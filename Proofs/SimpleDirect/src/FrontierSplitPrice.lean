/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Rank-three separation of each rigid external left/right split in the M10 table. -/
import FrontierParametricPrices
namespace FrontierSplitPrice
open FrontierMixedTable FrontierCubature
abbrev Triple := ℚ×ℚ×ℚ
def contract (x y:Triple):ℚ:=x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def rightOf (C:ℕ→ℕ→ℚ) (ψ:ℚ) (r:List ℕ):Triple:=
  let ids:=List.range r.length
  let unit:=momentOf C r []
  let lin:=(ids.map fun i=>momentOf C r [(i,1)]).sum
  let sq:=(ids.map fun i=>momentOf C r [(i,2)]).sum
  let cross:=(ids.map fun i=>(ids.map fun k=>if i<k then momentOf C r [(i,1),(k,1)] else 0).sum).sum
  (unit/2-ψ*lin+ψ^2*(cross-sq/2),unit-ψ*lin,unit)

def leftOf (S:ℕ→List ℕ→ℚ) (ψ θ:ℚ) (β rad:ℕ→ℕ→ℚ) (m:List ℕ) (j:ℕ):Triple:=
  let base (m:List ℕ):=θ/(j+1:ℚ)*S (j+1) m
  let lin (a:ℕ) (m:List ℕ):=rad (a+1) j*S (a+j+2) m
  let corr (a:ℕ) (m:List ℕ):= -((a:ℚ)/(2*((a:ℚ)+2)))*rad (a+2) j*S (a+j+3) m
  match m with
  | []=>(S j [],base [],0)
  | [a]=>(ψ^(a+1)*S j [a],ψ^(a+1)*base [a]+lin a [],corr a [])
  | [a,b]=>(ψ^(a+b+2)*S j [a,b],ψ^(a+b+2)*base [a,b]+ψ^(a+1)*lin b [a]+ψ^(b+1)*lin a [b],
      ψ^(a+1)*corr b [a]+ψ^(b+1)*corr a [b]+β (a+1) (b+1)*rad (a+b+3) j*S (a+b+j+4) [])
  | _=>(0,0,0)

theorem separated (T:List WP→ℕ→ℚ) (C:ℕ→ℕ→ℚ) (ψ θ:ℚ) (β rad:ℕ→ℕ→ℚ) (ms:List ℕ) (j:ℕ) (l r:List ℕ):
    partOf T C ψ θ β rad ms j l r=
      contract (rightOf C ψ r) (leftOf (sharedOf T l) ψ θ β rad ms j) :=by
  match ms with
  | [] | [_] | [_,_] | _::_::_::_ =>
    simp only [partOf,contract,rightOf,leftOf] <;> ring

def rawLeft (T:List WP→ℕ→ℚ) (row:List ℕ×ℕ) (l:List ℕ):Triple:=
  leftOf (sharedOf T l) FrontierWords.psi θ beta radial row.1 row.2
def rawRight:=rightOf cm FrontierWords.psi
theorem actual (r:List ℕ×ℕ) (l w:List ℕ):
    FrontierMixedTable.part r.1 r.2 l w=contract (rawRight w) (rawLeft FrontierMixedTable.trunc r l):=by
  rw [part_as];exact separated _ _ _ _ _ _ _ _ _ _
#print axioms actual
end FrontierSplitPrice
