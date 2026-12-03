/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Product
namespace Frontier318RowCheck
open Lean Elab Command Meta Frontier318Product
/-- Finite universal checking split into closed kernel reductions and linked
over prefixes. The generated proof uses exactly the supplied Bool predicate. -/
elab "frontier_rows " key:ident n:num pred:term : command => do
  let count:=n.getNat
  let name:=(←getCurrNamespace) ++ key.getId
  let p ← liftTermElabM do
    let e←Term.elabTerm pred (some (←mkArrow (mkConst ``Nat) (mkConst ``Bool)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let pp ← liftTermElabM <| withLocalDeclD `i (mkConst ``Nat) fun i=>do
    mkLambdaFVars #[i] (←mkEq (mkApp p i) (mkConst ``Bool.true))
  let mut prior:=mkConst ``True.intro
  for i in [:count] do
    let ii:=mkNatLit i
    let ty:=mkApp pp ii
    let proof ← liftTermElabM <| mkEqRefl (mkConst ``Bool.true)
    let nm:=name.str s!"single{i}"
    liftCoreM <| addDecl <| .thmDecl {name:=nm,levelParams:=[],type:=ty,value:=proof}
    let h:=mkApp2 (mkConst ``All) pp ii
    let both:=mkApp4 (mkConst ``And.intro) h ty prior (mkConst nm)
    let next:=name.str s!"prefix{i}"
    liftCoreM <| addDecl <| .thmDecl {name:=next,levelParams:=[],type:=mkApp2 (mkConst ``All) pp (mkNatLit (i+1)),value:=both}
    prior:=mkConst next
  liftCoreM <| addDecl <| .thmDecl {name:=name,levelParams:=[],type:=mkApp2 (mkConst ``All) pp (mkNatLit count),value:=prior}
end Frontier318RowCheck
