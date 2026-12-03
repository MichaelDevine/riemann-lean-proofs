/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Sparse rational arithmetic for the graded Mellin expansion. Combining
   equal terms early prevents products from expanding cancelled coefficients. -/
import FrontierGramCollect
open FortyBoxGram
namespace FrontierGramCollect

abbrev Test := ℕ → Index → ℚ
def linear (f : Test) (p : Sum) : ℚ := (p.map (fun t=>t.coeff*f t.degree (idx t))).sum
def Same (p q : Sum) := ∀ f : Test, linear f p=linear f q
private theorem lin_cons (f : Test) (t : Term) (p : Sum) :
    linear f (t::p)=t.coeff*f t.degree (idx t)+linear f p := rfl
theorem lin_append (f : Test) (p q : Sum) : linear f (p++q)=linear f p+linear f q := by
  simp [linear]
theorem same_refl (p : Sum) : Same p p := fun _ => rfl
theorem same_trans {a b c : Sum} (h : Same a b) (k : Same b c) : Same a c :=
  fun f => (h f).trans (k f)
theorem same_append {a b c d : Sum} (h : Same a b) (k : Same c d) : Same (a++c) (b++d) :=
  fun f => by rw [lin_append,lin_append,h f,k f]

def Coeffs.toTerms (d : ℕ) : Coeffs → Sum
  | .empty => []
  | .branch l k w r =>
    l.toTerms d ++ (if w=0 then r.toTerms d else ⟨w,d,k.s,k.u,k.v⟩ :: r.toTerms d)
private theorem lin_terms (f : Test) (d : ℕ) (t : Coeffs) :
    linear f (t.toTerms d)=t.pair (f d) := by
  induction t with
  | empty => rfl
  | branch l k w r il ir =>
    simp only [Coeffs.toTerms,lin_append,Coeffs.pair,il]
    by_cases hz : w=0
    · simp [hz,ir]
    · simp [hz,lin_cons,idx,ir,add_assoc]

abbrev Layers := List (ℕ × Coeffs)
def addTerm (t : Term) : Layers → Layers
  | [] => [(t.degree,Coeffs.empty.add (idx t) t.coeff)]
  | (d,p)::rest => if t.degree=d then (d,p.add (idx t) t.coeff)::rest
    else (d,p)::addTerm t rest
def combine (p : Sum) := p.foldl (fun a t=>if t.coeff=0 then a else addTerm t a) []
def expand (xs : Layers) := xs.flatMap fun x=>x.2.toTerms x.1
def norm (p : Sum) : Sum := expand (combine p)
private theorem expand_cons (a : ℕ × Coeffs) (b : Layers) :
    expand (a::b)=a.2.toTerms a.1 ++ expand b := rfl
private theorem insert_price (xs : Layers) (t : Term) (f : Test) :
    linear f (expand (addTerm t xs)) = t.coeff*f t.degree (idx t)+linear f (expand xs) := by
  induction xs with
  | nil => simp [addTerm,expand,linear,Coeffs.add,Coeffs.toTerms,idx]; split <;> simp_all
  | cons a xs ih =>
    rcases a with ⟨d,p⟩
    by_cases e : t.degree=d
    · simp [addTerm,e,expand_cons,lin_append,lin_terms,pair_add]; ring
    · simp [addTerm,e,expand_cons,lin_append,ih]; ring
private theorem fold_sound (p : Sum) (a : Layers) (f : Test) :
    linear f (expand (p.foldl (fun b t=>if t.coeff=0 then b else addTerm t b) a))=
      linear f (expand a)+linear f p := by
  induction p generalizing a with
  | nil => simp [linear]
  | cons t p ih =>
    simp only [List.foldl_cons, ih,lin_cons]
    by_cases hz : t.coeff=0
    · simp [hz]
    · simp [hz,insert_price]; ring
theorem norm_sound (p : Sum) : Same (norm p) p := by
  intro f
  unfold norm combine
  rw [fold_sound]
  simp [expand,linear]
end FrontierGramCollect
