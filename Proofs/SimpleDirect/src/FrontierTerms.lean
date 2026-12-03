/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact oriented word-pair terms of the signed and rectangular ten-bin localizers. -/
import FrontierWordIndex
namespace Frontier318
abbrev RawWord := List ℕ
abbrev Pair := RawWord × RawWord
abbrev Term := ℚ × Pair
structure Column where
  bin : ℕ
  anti : Bool
  w : RawWord
deriving Inhabited,DecidableEq,Repr

def normal (a : Column) : Pair := if a.anti then ([],a.w) else (a.w,[])
def swap (p : Pair) : Pair := (p.2,p.1)
def plusPair (p q : Pair) : Pair := (p.1++q.1,p.2++q.2)
def wordPair (a b : Column) : Pair := plusPair (normal a) (swap (normal b))
def taps (d : ℕ) : List (ℕ×ℚ) :=
  [(2*d,-10*(1-FrontierWords.center d)),(2*d+1,10)]++
     (if d=0 then [] else [(2*(d-1),-10*FrontierWords.center (d-1)),(2*(d-1)+1,-10)])
def directed (a b : ℕ) : List Term := if b ≤ a then
  (taps (a-b)).map (fun t=>(t.2,([t.1],[]))) else []
def kernelTerms (mu : ℕ) (a b : ℕ) : List Term :=
  [((if a=b then (10:ℚ)/FrontierWords.psi else 0)-mu,([],[]))]++
    directed a b++(directed b a).map (fun t=>(t.1,swap t.2))
def lfTerms (mu : ℕ) (a b : Column) : List Term :=
  (kernelTerms mu a.bin b.bin).map (fun t=>(t.1,plusPair t.2 (wordPair a b)))
def cutTerms (a b : Pair) : List Term := [(1,(a.1++b.2,b.1++a.2))]

def lfColumns (B : Option ℕ) := (List.range 10).flatMap (fun a=>
  let h:=FrontierWords.words.filter (fun (w:RawWord)=>decide (w.length ≤ (if B.isSome then 1 else 2) ∧
    FrontierWords.cost w ≤ min (9-a) (B.getD 10)))
  let v:=match B with
    | none => []
    | some k => FrontierWords.words.filter (fun (w:RawWord)=>decide (w.length=1 ∧ FrontierWords.cost w ≤ min a (10-k)))
  (h.map (fun w=>(⟨a,false,w⟩ : Column)))++(v.map (fun w=>(⟨a,true,w⟩ : Column))))

def cutColumns (s : ℕ) : List Pair :=
  let vs:=FrontierWords.words.filter (fun (w:RawWord)=>decide (w.length ≤ 1 ∧ FrontierWords.cost w ≤ 10-s))
  (FrontierWords.words.filter (fun (w:RawWord)=>decide (w.length ≤ 2 ∧ FrontierWords.cost w ≤ s))).flatMap
    (fun w=>vs.map (fun v=>(w,v)))
end Frontier318
