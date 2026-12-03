/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact rational marked mixed entries for the ten-bin, degree-three witness.
   Corners integrate translated monomials with the multivariate beta integral. -/
import FrontierWordIndex
import MarkedGramKernel
namespace FrontierMixedTable
open FrontierWords
abbrev WP := ℕ×ℕ
def θ : ℚ := psi/2
def beta (a b:ℕ) : ℚ := (a.factorial:ℚ)*b.factorial/(a+b+1).factorial
def ep (c h:ℕ) : ℚ := ((c/2+h:ℕ):ℚ)/10
def poly0 (c h:ℕ) : ℚ := if c%2=0 then 1 else (h:ℚ)-center (c/2)
def poly1 (c:ℕ) : ℚ := if c%2=0 then 0 else 10
def translate (p:ℕ) (b:ℚ) (i:ℕ) : ℚ :=
  if i≤p then (p.choose i:ℚ)*b^(p-i) else 0
def coef (c p h i:ℕ) : ℚ :=
  poly0 c h*translate p (ep c h) i+
    (if 0 < i then poly1 c*translate p (ep c h) (i-1) else 0)
def face (w:WP) : List (ℚ×ℕ×ℚ) :=
  [0,1].flatMap fun h=>(List.range (w.2+2)).map fun i=>
    (ep w.1 h,i,(-1:ℚ)^h*coef w.1 w.2 h i*(i.factorial:ℚ))
def corners : List WP→List (ℚ×ℕ×ℚ)
  | []=>[(0,0,1)]
  | x::xs=>(face x).flatMap fun a=>(corners xs).map fun b=>
    (a.1+b.1,a.2.1+1+b.2.1,a.2.2*b.2.2)
def trunc (ws:List WP) (j:ℕ) : ℚ :=
  ((corners ws).map fun a=>if a.1≤1/2 then
    a.2.2*2^j*(j.factorial:ℚ)*(1/2-a.1)^(j+a.2.1)/(j+a.2.1).factorial else 0).sum
def primitive (q:ℚ) (k:ℕ) : ℚ := q^(k+1)/(k+1:ℚ)
def cm (c k:ℕ) : ℚ :=
  (poly0 c 0-poly1 c*ep c 0)*(primitive (ep c 1) k-primitive (ep c 0) k)+
    poly1 c*(primitive (ep c 1) (k+1)-primitive (ep c 0) (k+1))

def splits : List ℕ → List (List ℕ×List ℕ)
  | []=>[([],[])]
  | c::cs=>(splits cs).flatMap (fun s=>[(c::s.1,s.2),(s.1,c::s.2)])
def bumpAt (ws:List WP) (i p:ℕ) : List WP :=
  ws.zipIdx.map fun a=>if a.2=i then (a.1.1,a.1.2+p) else a.1
def shared (w:List ℕ) (j:ℕ) (ms:List ℕ) : ℚ :=
  let v:=w.map fun c=>(c,0)
  match ms with
  | []=>trunc v j
  | [a]=>((List.range w.length).map fun i=>trunc (bumpAt v i (a+1)) j).sum
  | [a,b]=>((List.range w.length).map fun i=>((List.range w.length).map fun k=>
    if i=k then 0 else trunc (bumpAt (bumpAt v i (a+1)) k (b+1)) j).sum).sum
  | _=>0
def moment (w:List ℕ) (a:List (ℕ×ℕ)) : ℚ :=
  (w.zipIdx.map fun z=>cm z.1 ((a.filter (fun x=>x.1=z.2)).map Prod.snd).sum).prod
def radial (k j:ℕ) : ℚ := θ^(k+1)*beta k j
def part (marks:List ℕ) (j:ℕ) (w r:List ℕ) : ℚ :=
  let ids:=List.range r.length
  let unit:=moment r []
  let lin:=(ids.map fun i=>moment r [(i,1)]).sum
  let sq:=(ids.map fun i=>moment r [(i,2)]).sum
  let cross:=(ids.map fun i=>(ids.map fun k=>if i<k then moment r [(i,1),(k,1)] else 0).sum).sum
  let f:=unit/2-psi*lin+psi^2*(cross-sq/2)
  let h:=unit-psi*lin
  let base (m:List ℕ):=f*shared w j m+h*θ/(j+1:ℚ)*shared w (j+1) m
  let single (a:ℕ) (m:List ℕ):=h*radial (a+1) j*shared w (a+j+2) m-
    unit*(a:ℚ)/(2*((a:ℚ)+2))*radial (a+2) j*shared w (a+j+3) m
  match marks with
  | []=>base []
  | [a]=>psi^(a+1)*base [a]+single a []
  | [a,b]=>psi^(a+b+2)*base [a,b]+psi^(a+1)*single b [a]+psi^(b+1)*single a [b]+
    unit*beta (a+1) (b+1)*radial (a+b+3) j*shared w (a+b+j+4) []
  | _=>0
def mixed (marks:List ℕ) (j:ℕ) (w:List ℕ) : ℚ :=
  ((splits w).map fun s=>(-1:ℚ)^s.1.length*part marks j s.1 s.2).sum
end FrontierMixedTable
