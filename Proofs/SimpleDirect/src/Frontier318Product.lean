/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Linear
namespace Frontier318Product
open Lean Elab Command Meta
open Frontier318Linear
abbrev Table := Array (Array Int)

def totalAbs (a : Table) : Int :=
  (a.toList.map fun r=>(r.toList.map (fun v=>Int.ofNat v.natAbs)).sum).sum

def radix (k : Nat) (a b c : Table) : Int := 1+(k:Int)*totalAbs a*totalAbs b+totalAbs c

def codeList (base : Int) : List Int → Int
  | [] => 0
  | x::xs => x+base*codeList base xs

def code (base : Int) (x : Array Int) : Int := codeList base x.toList
def rhs (base : Int) (b : Table) := b.map (code base)
def each (k : Nat) (base : Int) (a b c : Table) (i : Nat) : Prop :=
  scalar (row a i) (rhs base b) k=code base (row c i)
def All (p : Nat→Prop) : Nat → Prop
  | 0 => True
  | n+1 => All p n ∧ p n

theorem all_get {p : Nat→Prop} {m} (h : All p m) {i} (hi : i < m) : p i := by
  induction m with
  | zero=>omega
  | succ k ih=>rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
               · exact ih h.1 lt
               · simpa [eq] using h.2

theorem rhsByRows (base : Int) (b : Table) (r : Array Int) (n : Nat) (sz : b.size=n) (rs : r.size=n)
    (hk : All (fun i=>code base (row b i)=item r i) n) : rhs base b=r := by
  apply Array.ext
  · simp [rhs,sz,rs]
  · intro i hi hj
    have hbi : i < b.size := by simpa [rhs] using hi
    have he := all_get hk (sz ▸ hbi)
    simpa [rhs,row,item,Array.getElem?_eq_getElem hbi,Array.getElem?_eq_getElem hj] using he

theorem checkedRow (n : Nat) (base : Int) (a b c : Table) (i : Nat)
    (r : Array Int) (z : Int) (br : rhs base b=r)
    (lft : scalar (row a i) r n=z) (endP : code base (row c i)=z) : each n base a b c i := by
  unfold each; rw [br,lft,endP]

private def sint (x : Int) : Expr := match x with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)
private def inp (id : Ident) : CommandElabM (Expr × Table) := liftTermElabM do
  let e ← Term.elabTerm id none
  let z ← unsafe evalExpr Table (←inferType e) e
  return (e,z)
private def fact (id : Name) (ty pf : Expr) : CommandElabM Expr := do
  liftCoreM <| addDecl <| .thmDecl {name:=id,levelParams:=[],type:=ty,value:=pf}
  return mkConst id
private def equality (id : Name) (a b : Expr) : CommandElabM Expr := do
  let t ← liftTermElabM <| mkEq a b
  let p ← liftTermElabM <| mkEqRefl b
  fact id t p

elab "frontier_product " id:ident m:num n:num p:num aa:ident bb:ident cc:ident : command => do
  let (a,x) ← inp aa
  let (b,y) ← inp bb
  let (c,t) ← inp cc
  let nk := n.getNat
  let nr := m.getNat
  let w := p.getNat
  unless x.size=nr && t.size=nr && y.size=nk && x.all (fun v=>v.size=nk) &&
    y.all (fun v=>v.size=w) && t.all (fun v=>v.size=w) do throwError "product shape"
  let name := (←getCurrNamespace) ++ id.getId
  let nE := mkNatLit nk
  let base : Int := 2^320
  let be := sint base
  let re := rhs base y
  let arrType := mkApp (mkConst ``Array [.zero]) (mkConst ``Int)
  let rr ← liftTermElabM <| mkArrayLit (mkConst ``Int) (re.map sint).toList
  let rv := name.str "columns"
  liftCoreM <| addDecl <| .defnDecl {name:=rv,levelParams:=[],type:=arrType,value:=rr,hints:=.regular 1,safety:=.safe}
  let r := mkConst rv
  let rhsPredicate ← liftTermElabM <| withLocalDeclD `i (mkConst ``Nat) fun ie=>do
    let a1 := mkApp2 (mkConst ``code) be (mkApp2 (mkConst ``row) b ie)
    let b1 := mkApp2 (mkConst ``item) r ie
    mkLambdaFVars #[ie] (←mkEq a1 b1)
  let mut priorR := mkConst ``True.intro
  for k in [:nk] do
    let ix := mkNatLit k
    let a1 := mkApp2 (mkConst ``code) be (mkApp2 (mkConst ``row) b ix)
    let b1 := mkApp2 (mkConst ``item) r ix
    let fct ← equality (name.str s!"operand{k}") a1 b1
    let hp := mkApp2 (mkConst ``All) rhsPredicate ix
    let tp := mkApp rhsPredicate ix
    let pf := mkApp4 (mkConst ``And.intro) hp tp priorR fct
    priorR ← fact (name.str s!"input{k}") (mkApp2 (mkConst ``All) rhsPredicate (mkNatLit (k+1))) pf
  let sz ← liftTermElabM <| mkEqRefl nE
  let chkR := mkAppN (mkConst ``rhsByRows) #[be,b,r,nE,sz,sz,priorR]
  let rEq ← fact (name.str "columnsOk") (←liftTermElabM <| mkEq (mkApp2 (mkConst ``rhs) be b) r) chkR
  let pred := mkApp5 (mkConst ``each) nE be a b c
  let mut pri := mkConst ``True.intro
  for i in [:nr] do
    let ix := mkNatLit i
    let z := code base t[i]!
    let native := scalar x[i]! re nk
    if native != z then throwError m!"wrong product row {i}"
    let zv := sint z
    let left ← equality (name.str s!"product{i}") (mkApp3 (mkConst ``scalar) (mkApp2 (mkConst ``row) a ix) r nE) zv
    let right ← equality (name.str s!"target{i}") (mkApp2 (mkConst ``code) be (mkApp2 (mkConst ``row) c ix)) zv
    let done := mkAppN (mkConst ``checkedRow) #[nE,be,a,b,c,ix,r,zv,rEq,left,right]
    let hp := mkApp2 (mkConst ``All) pred ix
    let tp := mkApp pred ix
    let joined := mkApp4 (mkConst ``And.intro) hp tp pri done
    pri ← fact (name.str s!"through{i}") (mkApp2 (mkConst ``All) pred (mkNatLit (i+1))) joined
  let finalTy := mkApp2 (mkConst ``All) pred (mkNatLit nr)
  let _ ← fact name finalTy pri
end Frontier318Product
