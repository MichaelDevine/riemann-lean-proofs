/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Lean
namespace Frontier318Dot
open Lean Elab Command Meta
abbrev Rows := Array (Array Int)
def row (a : Rows) (i : Nat) := (a[i]?).getD #[]
def item (a : Array Int) (i : Nat) := (a[i]?).getD 0

def scalar (a b : Array Int) : Nat → Int
  | 0 => 0
  | k+1 => scalar a b k+item a k*item b k

def prefixSum (a b : Rows) (cols : Nat) : Nat → Int
  | 0 => 0
  | k+1 => prefixSum a b cols k+scalar (row a k) (row b k) cols

theorem step (a b : Rows) (cols k : Nat) (x y z : Int)
    (hx : prefixSum a b cols k=x)
    (hy : scalar (row a k) (row b k) cols=y) (hz : x+y=z) :
    prefixSum a b cols (k+1)=z := by rw [prefixSum,hx,hy,hz]

private def sint (x : Int) : Expr := match x with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

private def getRows (id : Ident) : CommandElabM (Expr × Rows) := liftTermElabM do
  let e ← Term.elabTerm id none
  let x ← unsafe evalExpr Rows (← inferType e) e
  return (e,x)

private def proved (nm : Name) (type val : Expr) : CommandElabM Expr := do
  liftCoreM <| addDecl <| .thmDecl {name := nm, levelParams := [], type := type, value := val}
  return mkConst nm

elab "frontier_dot " id:ident m:num n:num aa:ident bb:ident : command => do
  let (a,xs) ← getRows aa
  let (b,ys) ← getRows bb
  let nr := m.getNat
  let nc := n.getNat
  unless nr=xs.size && nr=ys.size do throwError "wrong row count"
  let key := (←getCurrNamespace) ++ id.getId
  let nce := mkNatLit nc
  let mut acc : Int := 0
  let mut prior ← liftTermElabM <| mkEqRefl (sint 0)
  for i in [:nr] do
    let r := xs[i]!
    let s := ys[i]!
    unless r.size=nc && s.size=nc do throwError "wrong column count"
    let term := (Array.range nc).foldl (fun z k=>z+r[k]!*s[k]!) 0
    let ie := mkNatLit i
    let re := mkApp2 (mkConst ``row) a ie
    let se := mkApp2 (mkConst ``row) b ie
    let val := sint term
    let he ← liftTermElabM <| mkEq (mkApp3 (mkConst ``scalar) re se nce) val
    let hr ← liftTermElabM <| mkEqRefl val
    let fact ← proved (key.str s!"row{i}") he hr
    let total := acc+term
    let te := sint total
    let sumProof ← liftTermElabM <| mkEqRefl te
    let hstep := mkAppN (mkConst ``step) #[a,b,nce,ie,sint acc,val,te,prior,fact,sumProof]
    let htype ← liftTermElabM <| mkEq (mkApp4 (mkConst ``prefixSum) a b nce (mkNatLit (i+1))) te
    prior ← proved (key.str s!"sum{i}") htype hstep
    acc := total
  let finalT ← liftTermElabM <| mkEq (mkApp4 (mkConst ``prefixSum) a b nce (mkNatLit nr)) (sint acc)
  let _ ← proved key finalT prior
end Frontier318Dot
