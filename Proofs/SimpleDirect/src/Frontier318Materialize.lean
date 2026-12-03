/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Lean
namespace Frontier318Materialize
open Lean Elab Command Meta
abbrev Rows := Array (Array Int)
private def signed (v : Int) : Expr := match v with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)
/-- Emit unchecked *witness data* from a recipe. All propositions about these
data, including purported products, are separate kernel-checked obligations. -/
elab "frontier_trial " id:ident " := " t:term : command => do
  let key := (←getCurrNamespace) ++ id.getId
  let a ← liftTermElabM do
    let e ← Term.elabTerm t (some (mkConst ``Rows))
    unsafe evalExpr Rows (←inferType e) e
  let intT:=mkConst ``Int
  let arrT:=mkApp (mkConst ``Array [.zero]) intT
  let mut rows := #[]
  for i in [:a.size] do
    let body ← liftTermElabM <| mkArrayLit intT ((a[i]!).map signed).toList
    let ri:=key.str s!"entry{i}"
    liftCoreM <| addAndCompile <| .defnDecl {name:=ri,levelParams:=[],type:=arrT,value:=body,hints:=.regular 1,safety:=.safe}
    rows:=rows.push (mkConst ri)
  let body ← liftTermElabM <| mkArrayLit arrT rows.toList
  liftCoreM <| addAndCompile <| .defnDecl {name:=key,levelParams:=[],type:=mkConst ``Rows,value:=body,hints:=.regular 1,safety:=.safe}
end Frontier318Materialize
