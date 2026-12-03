/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Sound compression at every sum, truncated product and shift evaluation. -/
import FrontierGramNormal
open FortyBoxGram
namespace FrontierGramCollect
private theorem lin_head (f : Test) (t : Term) (p : Sum) :
    linear f (t::p)=t.coeff*f t.degree (idx t)+linear f p := rfl
def sumKey (a b : Index) : Index := ⟨a.s+b.s,a.u+b.u,a.v+b.v⟩
def shiftTest (f : Test) (d : ℕ) (x : Index) : Test := fun e y=>
  if d+e≤4 then f (d+e) (sumKey x y) else 0
def shiftTerm (t w : Term) : Term :=
  ⟨t.coeff*w.coeff,t.degree+w.degree,t.s+w.s,t.u+w.u,t.v+w.v⟩

private theorem price_right (f : Test) (t : Term) (q : Sum) :
    linear f ((q.filter fun w=>t.degree+w.degree≤4).map (shiftTerm t))=
      t.coeff*linear (shiftTest f t.degree (idx t)) q := by
  induction q with
  | nil => simp [linear]
  | cons w q ih =>
    by_cases h : t.degree+w.degree≤4 <;>
      simp [List.filter_cons,lin_head,h,shiftTest,shiftTerm,sumKey,idx,ih,mul_add,mul_assoc]

theorem price_times (f : Test) (a b : Sum) :
    linear f (times a b)=linear (fun d k=>linear (shiftTest f d k) b) a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    change linear f (((b.filter fun w=>t.degree+w.degree≤4).map (shiftTerm t)) ++ times a b)=_
    rw [lin_append,price_right,ih,lin_head]
theorem same_times {a b c d : Sum} (h : Same a b) (k : Same c d) : Same (times a c) (times b d) := by
  intro f
  rw [price_times,price_times,h]
  exact congrArg (fun u=>linear u b) (by funext e s; exact k (shiftTest f e s))

private theorem price_scale (f : Test) (c : ℚ) (a : Sum) :
    linear f (scale c a)=c*linear f a := by
  induction a with
  | nil => simp [scale,linear]
  | cons t a ih =>
    change linear f ({t with coeff:=c*t.coeff}::scale c a)=_
    simp only [lin_head,idx,ih,mul_add,mul_assoc]
theorem same_scale {p q : Sum} (h : Same p q) (c : ℚ) : Same (scale c p) (scale c q) :=
  fun f=>by rw [price_scale,price_scale,h]

def expTest (k : ℤ) (n : ℕ) (f : Test) : Test := fun d s=>
  if d≤n then (k:ℚ)^(n-d)/((n-d).factorial:ℚ)*f 0 s else 0
private theorem price_exp (k : ℤ) (n : ℕ) (f : Test) (p : Sum) :
    linear f (expCoeff k n p)=linear (expTest k n f) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : t.degree≤n
    · change linear f ((expCoeff k n (t::p)))=_
      have head : expCoeff k n (t::p)=
          {t with degree:=0, coeff:=t.coeff*(k:ℚ)^(n-t.degree)/((n-t.degree).factorial:ℚ)}
            ::expCoeff k n p := by simp [expCoeff,List.filter_cons,h]
      rw [head,lin_head,lin_head,ih]
      simp [expTest,h,idx]; ring
    · have head : expCoeff k n (t::p)=expCoeff k n p := by simp [expCoeff,List.filter_cons,h]
      rw [head,lin_head,ih]; simp [expTest,h]
theorem same_exp {a b : Sum} (h : Same a b) (k : ℤ) (n : ℕ) : Same (expCoeff k n a) (expCoeff k n b) :=
  fun f=>by rw [price_exp,price_exp,h]

theorem same_bind {α : Type} (xs : List α) {p q : α → Sum} (h : ∀ x, Same (p x) (q x)) :
    Same (xs.flatMap p) (xs.flatMap q) := by
  induction xs with
  | nil => exact same_refl []
  | cons x xs ih => exact same_append (h x) ih
def mul (a b : Sum) := norm (times a b)
theorem mul_sound {a b c d : Sum} (h : Same a b) (k : Same c d) :
    Same (mul a c) (times b d) := same_trans (norm_sound _) (same_times h k)
def muls (ls : List ℕ) (f : ℕ → Sum) := ls.foldl (fun p n=>mul p (f n)) one
theorem muls_sound (ls : List ℕ) (f : ℕ → Sum) : Same (muls ls f) (product ls f) := by
  have gen (l : List ℕ) (a b : Sum) (h : Same a b) :
      Same (l.foldl (fun p n=>mul p (f n)) a) (l.foldl (fun p n=>times p (f n)) b) := by
    induction l generalizing a b with
    | nil => exact h
    | cons n l ih => exact ih _ _ (mul_sound h (same_refl _))
  exact gen ls one one (same_refl _)
end FrontierGramCollect
