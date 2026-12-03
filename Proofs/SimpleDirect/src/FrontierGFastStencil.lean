/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Algebraic reduction of FortyBoxGram.terms and FortyBoxGram.gram to the 24x integer
   shift-stencil expansion, plus exact symmetry `gramAt i j = gramAt j i`.
   Authoring model: Gemini 4 Neon (neon-gram). -/
import FrontierGFastStencils
import FrontierDetectors

namespace FrontierGFastStencil
open FortyBoxGram FrontierGramCollect

/-! ### Linearity and shift equivariance of `iOp`, `jOp`, `sumIOp`, `sumJOp` -/

def shiftIdx (f : Test) (s u v : ℤ) : Test := fun d k => f d ⟨k.s + s, k.u + u, k.v + v⟩

def shiftSum (c0 : ℤ) (s u v : ℤ) (p : Sum) : Sum :=
  p.map fun t => ⟨(c0 : ℚ) * t.coeff, t.degree, t.s + s, t.u + u, t.v + v⟩

private theorem lin_shiftSum (f : Test) (c0 s u v : ℤ) (p : Sum) :
    linear f (shiftSum c0 s u v p) = (c0 : ℚ) * linear (shiftIdx f s u v) p := by
  induction p with
  | nil => simp [shiftSum, linear]
  | cons t ts ih =>
    simp only [shiftSum, List.map_cons, linear, List.sum_cons, idx, shiftIdx] at ih ⊢
    rw [ih]; ring

private theorem shiftTest_shiftIdx (f : Test) (d : ℕ) (x : Index) (s u v : ℤ) :
    FrontierGramCollect.shiftTest (shiftIdx f s u v) d x =
      shiftIdx (FrontierGramCollect.shiftTest f d x) s u v := by
  funext e y
  simp only [FrontierGramCollect.shiftTest, shiftIdx, sumKey]
  split
  · congr 1; simp only [Index.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · rfl

private theorem expTest_shiftIdx (k : ℤ) (n : ℕ) (f : Test) (s u v : ℤ) :
    expTest k n (shiftIdx f s u v) = shiftIdx (expTest k n f) s u v := by
  funext d x; rfl

private theorem price_exp_aux (k : ℤ) (n : ℕ) (f : Test) (p : Sum) :
    linear f (expCoeff k n p) = linear (expTest k n f) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.degree ≤ n
    · have hd : expCoeff k n (t :: ts) =
          { t with degree := 0, coeff := t.coeff * (k : ℚ) ^ (n - t.degree) / ((n - t.degree).factorial : ℚ) }
            :: expCoeff k n ts := by simp [expCoeff, h]
      rw [hd]
      change (t.coeff * (k : ℚ) ^ (n - t.degree) / ((n - t.degree).factorial : ℚ)) * f 0 (idx t) +
        linear f (expCoeff k n ts) = t.coeff * expTest k n f t.degree (idx t) + linear (expTest k n f) ts
      rw [ih]; simp only [expTest, h, ite_true]; ring
    · have hd : expCoeff k n (t :: ts) = expCoeff k n ts := by simp [expCoeff, h]
      rw [hd]
      change linear f (expCoeff k n ts) = t.coeff * expTest k n f t.degree (idx t) + linear (expTest k n f) ts
      rw [ih]; simp only [expTest, h, ite_false]; ring

private theorem price_times_shift (f : Test) (a b : Sum) (c0 s u v : ℤ) :
    linear f (times a (shiftSum c0 s u v b)) =
      (c0 : ℚ) * linear (shiftIdx f s u v) (times a b) := by
  rw [price_times, price_times]
  have hfn : (fun d k => linear (FrontierGramCollect.shiftTest f d k) (shiftSum c0 s u v b)) =
      (fun d k => (c0 : ℚ) * linear (FrontierGramCollect.shiftTest (shiftIdx f s u v) d k) b) := by
    funext d k
    rw [lin_shiftSum, shiftTest_shiftIdx]
  rw [hfn]
  clear hfn
  induction a with
  | nil => simp [linear]
  | cons t ts ih =>
    simp only [linear, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

private theorem times_append_right (x p q : Sum) : Same (times x (p ++ q)) (times x p ++ times x q) := by
  intro g
  rw [lin_append, price_times, price_times, price_times]
  induction x with
  | nil => simp [linear]
  | cons t ts ih =>
    change t.coeff * linear (FrontierGramCollect.shiftTest g t.degree (idx t)) (p ++ q) +
        linear (fun d k => linear (FrontierGramCollect.shiftTest g d k) (p ++ q)) ts =
      (t.coeff * linear (FrontierGramCollect.shiftTest g t.degree (idx t)) p +
        linear (fun d k => linear (FrontierGramCollect.shiftTest g d k) p) ts) +
      (t.coeff * linear (FrontierGramCollect.shiftTest g t.degree (idx t)) q +
        linear (fun d k => linear (FrontierGramCollect.shiftTest g d k) q) ts)
    rw [lin_append, ih]; ring

private theorem lin_iOp_append (f : Test) (a b c k : ℤ) (p q : Sum) :
    linear f (iOp a b c k (p ++ q)) = linear f (iOp a b c k p) + linear f (iOp a b c k q) := by
  unfold iOp
  rw [same_exp (times_append_right _ p q) k 4 f, price_exp_aux, lin_append, ← price_exp_aux, ← price_exp_aux]

private theorem lin_jOp_append (f : Test) (a b k : ℤ) (p q : Sum) :
    linear f (jOp a b k (p ++ q)) = linear f (jOp a b k p) + linear f (jOp a b k q) := by
  unfold jOp
  rw [same_exp (times_append_right _ p q) k 3 f, price_exp_aux, lin_append, ← price_exp_aux, ← price_exp_aux]

private theorem lin_iOp_nil (f : Test) (a b c k : ℤ) : linear f (iOp a b c k []) = 0 := by
  unfold iOp
  have h0 : Same (times (times (atom ((b : ℚ) / ((a + b : ℤ) * (b + c : ℤ) : ℤ)) 0 0 (-1) (-1))
      (times (linearShift true b) (times (linearShift false a) (linearShift false c)))) []) [] := by
    intro g; rw [price_times]; simp [linear]
  rw [same_exp h0 k 4]; rfl

private theorem lin_jOp_nil (f : Test) (a b k : ℤ) : linear f (jOp a b k []) = 0 := by
  unfold jOp
  have h0 : Same (times (times (atom ((1 : ℚ) / (a + b : ℤ)) 0 0 0 (-1))
      (times (linearShift true b) (linearShift false a))) []) [] := by
    intro g; rw [price_times]; simp [linear]
  rw [same_exp h0 k 3]; rfl

private theorem lin_iOp_shift (f : Test) (a b c k c0 s u v : ℤ) (p : Sum) :
    linear f (iOp a b c k (shiftSum c0 s u v p)) =
      (c0 : ℚ) * linear (shiftIdx f s u v) (iOp a b c k p) := by
  unfold iOp
  rw [price_exp_aux, price_exp_aux, price_times_shift, expTest_shiftIdx]

private theorem lin_jOp_shift (f : Test) (a b k c0 s u v : ℤ) (p : Sum) :
    linear f (jOp a b k (shiftSum c0 s u v p)) =
      (c0 : ℚ) * linear (shiftIdx f s u v) (jOp a b k p) := by
  unfold jOp
  rw [price_exp_aux, price_exp_aux, price_times_shift, expTest_shiftIdx]

private theorem lin_scale (f : Test) (c : ℚ) (p : Sum) : linear f (scale c p) = c * linear f p := by
  induction p with
  | nil => simp [scale, linear]
  | cons t ts ih =>
    change (c * t.coeff) * f t.degree (idx t) + linear f (scale c ts) = _
    rw [ih]; simp only [linear, List.map_cons, List.sum_cons]; ring

theorem sumIOp_congr {F G : ℤ → ℤ → ℤ → Sum} (h : ∀ a b c, Same (F a b c) (G a b c)) :
    Same (sumIOp F) (sumIOp G) := by
  unfold sumIOp
  apply same_bind; intro da; apply same_bind; intro db; apply same_bind; intro dc
  apply same_scale _ _
  refine same_append (same_append ?_ ?_) ?_ <;>
    exact same_exp (same_times (same_refl _) (h _ _ _)) _ _

theorem sumIOp_nil (f : Test) : linear f (sumIOp (fun _ _ _ => [])) = 0 := by
  simp [sumIOp, nodes, lin_append, lin_scale, lin_iOp_nil]

theorem sumIOp_append (f : Test) (F G : ℤ → ℤ → ℤ → Sum) :
    linear f (sumIOp (fun a b c => F a b c ++ G a b c)) =
      linear f (sumIOp F) + linear f (sumIOp G) := by
  simp [sumIOp, nodes, lin_append, lin_scale, lin_iOp_append]
  ring

theorem sumIOp_shift (f : Test) (c0 s u v : ℤ) (F : ℤ → ℤ → ℤ → Sum) :
    linear f (sumIOp (fun a b c => shiftSum c0 s u v (F a b c))) =
      (c0 : ℚ) * linear (shiftIdx f s u v) (sumIOp F) := by
  simp [sumIOp, nodes, lin_append, lin_scale, lin_iOp_shift]
  ring

/-! ### Degree-3 equivalence for `sumJOp` -/

def Same3 (p q : Sum) : Prop :=
  ∀ f : Test, (∀ d > 3, ∀ k, f d k = 0) → linear f p = linear f q

private theorem same3_refl (p : Sum) : Same3 p p := fun _ _ => rfl
private theorem same3_trans {a b c : Sum} (h : Same3 a b) (k : Same3 b c) : Same3 a c :=
  fun f hf => (h f hf).trans (k f hf)
private theorem same3_of_same {a b : Sum} (h : Same a b) : Same3 a b := fun f _ => h f
private theorem same3_append {a b c d : Sum} (h : Same3 a b) (k : Same3 c d) :
    Same3 (a ++ c) (b ++ d) :=
  fun f hf => by rw [lin_append, lin_append, h f hf, k f hf]

private theorem shiftTest_deg3 {f : Test} (hf : ∀ d > 3, ∀ k, f d k = 0) (d : ℕ) (x : Index) :
    ∀ e > 3, ∀ y, FrontierGramCollect.shiftTest f d x e y = 0 := by
  intro e he y
  simp only [FrontierGramCollect.shiftTest]
  split
  · exact hf (d + e) (by omega) _
  · rfl

private theorem same3_times {a b c d : Sum} (h : Same3 a b) (k : Same3 c d) :
    Same3 (times a c) (times b d) := by
  intro f hf
  rw [price_times, price_times]
  have hfn : (fun d0 x => linear (FrontierGramCollect.shiftTest f d0 x) c) =
      (fun d0 x => linear (FrontierGramCollect.shiftTest f d0 x) d) := by
    funext d0 x; exact k _ (shiftTest_deg3 hf d0 x)
  rw [hfn]
  apply h
  intro d0 hd0 x
  have hz : FrontierGramCollect.shiftTest f d0 x = fun _ _ => 0 := by
    funext e y
    simp only [FrontierGramCollect.shiftTest]
    split
    · exact hf (d0 + e) (by omega) _
    · rfl
  rw [hz]
  clear k hfn h hf
  induction d with
  | nil => rfl
  | cons t ts ih => simp only [linear, List.map_cons, List.sum_cons, mul_zero, zero_add] at ih ⊢; exact ih

private theorem same_exp3_of_same3 {a b : Sum} (h : Same3 a b) (k : ℤ) :
    Same (expCoeff k 3 a) (expCoeff k 3 b) := by
  intro f
  rw [price_exp_aux, price_exp_aux]
  apply h
  intro d hd x
  simp [expTest, show ¬ d ≤ 3 by omega]

theorem sumJOp_congr {F G : ℤ → ℤ → Sum} (h : ∀ a b, Same3 (F a b) (G a b)) :
    Same (sumJOp F) (sumJOp G) := by
  unfold sumJOp
  apply same_bind; intro da; apply same_bind; intro db
  apply same_scale _ _
  refine same_append ?_ ?_ <;>
    exact same_exp3_of_same3 (same3_times (same3_refl _) (h _ _)) _

theorem sumJOp_nil (f : Test) : linear f (sumJOp (fun _ _ => [])) = 0 := by
  simp [sumJOp, nodes, lin_append, lin_scale, lin_jOp_nil]

theorem sumJOp_append (f : Test) (F G : ℤ → ℤ → Sum) :
    linear f (sumJOp (fun a b => F a b ++ G a b)) =
      linear f (sumJOp F) + linear f (sumJOp G) := by
  simp [sumJOp, nodes, lin_append, lin_scale, lin_jOp_append]
  ring

theorem sumJOp_shift (f : Test) (c0 s u v : ℤ) (F : ℤ → ℤ → Sum) :
    linear f (sumJOp (fun a b => shiftSum c0 s u v (F a b))) =
      (c0 : ℚ) * linear (shiftIdx f s u v) (sumJOp F) := by
  simp [sumJOp, nodes, lin_append, lin_scale, lin_jOp_shift]
  ring

/-! ### Pure-integer symbolic factors `SymL`, `SymRI`, `SymRJ` -/

structure SymL where
  c : ℤ
  dl : ℕ
  s : ℤ
  v : ℤ

structure SymRI where
  c : ℤ
  dr : List ℕ
  u : ℤ
  v : ℤ

structure SymRJ where
  c : ℤ
  dr : ℕ
  u : ℤ
  v : ℤ

def realL (b : ℤ) (p : List SymL) : Sum :=
  p.map fun t => ⟨(t.c : ℚ) * (-b : ℚ) ^ t.dl, t.dl, t.s, 0, t.v⟩

def realRI (a c : ℤ) (p : List SymRI) : Sum :=
  p.map fun t => ⟨(t.c : ℚ) * (t.dr.map fun k => (-a : ℚ) ^ k + (-c : ℚ) ^ k).prod, t.dr.sum, 0, t.u, t.v⟩

def realRJ (a : ℤ) (p : List SymRJ) : Sum :=
  p.map fun t => ⟨(t.c : ℚ) * (-a : ℚ) ^ t.dr, t.dr, 0, t.u, t.v⟩

def leftOne (cap r : ℕ) : List SymL :=
  let fac : ℤ := r.factorial
  ⟨fac, 0, 0, -((r + 1 : ℕ) : ℤ)⟩ ::
    (List.range (cap + 1)).map fun k =>
      ⟨-(fac * (((r + k).choose k : ℕ) : ℤ)), k, -((r + 1 + k : ℕ) : ℤ), 0⟩

def rightIOne (r : ℕ) : List SymRI :=
  let fac : ℤ := r.factorial
  [⟨fac, [], 0, -((r + 1 : ℕ) : ℤ)⟩,
   ⟨-fac, [], -((r + 1 : ℕ) : ℤ), 0⟩,
   ⟨-(fac * (((r + 1).choose 1 : ℕ) : ℤ)), [1], -((r + 2 : ℕ) : ℤ), 0⟩,
   ⟨-(fac * (((r + 2).choose 2 : ℕ) : ℤ)), [2], -((r + 3 : ℕ) : ℤ), 0⟩,
   ⟨-(fac * (((r + 3).choose 3 : ℕ) : ℤ)), [3], -((r + 4 : ℕ) : ℤ), 0⟩,
   ⟨-(fac * (((r + 4).choose 4 : ℕ) : ℤ)), [4], -((r + 5 : ℕ) : ℤ), 0⟩]

def rightJOne (r : ℕ) : List SymRJ :=
  let fac : ℤ := r.factorial
  ⟨fac, 0, 0, -((r + 1 : ℕ) : ℤ)⟩ ::
    (List.range 4).map fun k =>
      ⟨-(fac * (((r + k).choose k : ℕ) : ℤ)), k, -((r + 1 + k : ℕ) : ℤ), 0⟩

private theorem leftOne4_sound (b : ℤ) (r : ℕ) :
    Same (realL b (leftOne 4 r)) (leftMark b r) := by
  intro f
  simp only [realL, leftOne, leftMark, invShift, scale, atom, linear,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    idx, Nat.add_sub_cancel, ite_true]
  push_cast
  ring

private theorem leftOne3_sound (b : ℤ) (r : ℕ) :
    Same3 (realL b (leftOne 3 r)) (leftMark b r) := by
  intro f hf
  have h4 := hf 4 (by omega)
  simp only [realL, leftOne, leftMark, invShift, scale, atom, linear,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    idx, Nat.add_sub_cancel, ite_true, h4]
  push_cast
  ring

private theorem rightIOne_sound (a c : ℤ) (r : ℕ) :
    Same (realRI a c (rightIOne r)) (rightI a c r) := by
  intro f
  simp only [realRI, rightIOne, rightI, invShift, scale, atom, linear,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, idx, Nat.add_sub_cancel, Nat.choose_zero_right,
    Bool.false_eq_true, ite_false, Nat.add_zero]
  push_cast
  ring

private theorem rightJOne_sound (a : ℤ) (r : ℕ) :
    Same3 (realRJ a (rightJOne r)) (rightJ a r) := by
  intro f hf
  have h4 := hf 4 (by omega)
  simp only [realRJ, rightJOne, rightJ, invShift, scale, atom, linear,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    idx, Nat.add_sub_cancel, Bool.false_eq_true, ite_false, h4]
  push_cast
  ring

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => insertNat x (mergeSorted xs ys)

private theorem insertNat_sum (x : ℕ) (ys : List ℕ) : (insertNat x ys).sum = x + ys.sum := by
  induction ys with
  | nil => simp [insertNat]
  | cons y ys ih =>
    unfold insertNat; split <;> simp [ih]; omega

private theorem mergeSorted_sum (xs ys : List ℕ) : (mergeSorted xs ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [mergeSorted]
  | cons x xs ih => simp [mergeSorted, insertNat_sum, ih]; omega

private theorem insertNat_prod (g : ℕ → ℚ) (x : ℕ) (ys : List ℕ) :
    ((insertNat x ys).map g).prod = g x * (ys.map g).prod := by
  induction ys with
  | nil => simp [insertNat]
  | cons y ys ih =>
    unfold insertNat; split
    · simp
    · simp only [List.map_cons, List.prod_cons, ih]; ring

private theorem mergeSorted_prod (g : ℕ → ℚ) (xs ys : List ℕ) :
    ((mergeSorted xs ys).map g).prod = (xs.map g).prod * (ys.map g).prod := by
  induction xs with
  | nil => simp [mergeSorted]
  | cons x xs ih => simp only [mergeSorted, insertNat_prod, ih, List.map_cons, List.prod_cons]; ring

def timesL (cap : ℕ) (p q : List SymL) : List SymL :=
  p.flatMap fun x => (q.filter fun y => x.dl + y.dl ≤ cap).map fun y =>
    ⟨x.c * y.c, x.dl + y.dl, x.s + y.s, x.v + y.v⟩

def timesRI (p q : List SymRI) : List SymRI :=
  p.flatMap fun x => (q.filter fun y => x.dr.sum + y.dr.sum ≤ 4).map fun y =>
    ⟨x.c * y.c, mergeSorted x.dr y.dr, x.u + y.u, x.v + y.v⟩

def timesRJ (p q : List SymRJ) : List SymRJ :=
  p.flatMap fun x => (q.filter fun y => x.dr + y.dr ≤ 3).map fun y =>
    ⟨x.c * y.c, x.dr + y.dr, x.u + y.u, x.v + y.v⟩

private theorem realL_times4 (b : ℤ) (p q : List SymL) :
    realL b (timesL 4 p q) = times (realL b p) (realL b q) := by
  have sec (x : SymL) (ys : List SymL) :
      realL b ((ys.filter fun y => x.dl + y.dl ≤ 4).map fun y => ⟨x.c * y.c, x.dl + y.dl, x.s + y.s, x.v + y.v⟩) =
        ((realL b ys).filter fun w => x.dl + w.degree ≤ 4).map fun w =>
          (⟨((x.c : ℚ) * (-b : ℚ) ^ x.dl) * w.coeff, x.dl + w.degree, x.s + w.s, 0 + w.u, x.v + w.v⟩ : Term) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h : x.dl + y.dl ≤ 4
      · simp only [List.filter_cons, realL, List.map_cons, h, decide_true, ite_true, zero_add] at ih ⊢
        rw [ih]; congr 1; simp only [Term.mk.injEq, Int.cast_mul, pow_add, and_true, true_and]; ring
      · simp only [List.filter_cons, realL, List.map_cons, h, decide_false, Bool.false_eq_true, ite_false] at ih ⊢
        exact ih
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change realL b (_ ++ timesL 4 xs q) = _ ++ times (realL b xs) (realL b q)
    simp only [realL, List.map_append] at ih ⊢
    rw [← ih]; exact congrArg (· ++ _) (sec x q)

private theorem realRI_times (a c : ℤ) (p q : List SymRI) :
    realRI a c (timesRI p q) = times (realRI a c p) (realRI a c q) := by
  have sec (x : SymRI) (ys : List SymRI) :
      realRI a c ((ys.filter fun y => x.dr.sum + y.dr.sum ≤ 4).map fun y =>
          ⟨x.c * y.c, mergeSorted x.dr y.dr, x.u + y.u, x.v + y.v⟩) =
        ((realRI a c ys).filter fun w => x.dr.sum + w.degree ≤ 4).map fun w =>
          (⟨((x.c : ℚ) * (x.dr.map fun k => (-a : ℚ) ^ k + (-c : ℚ) ^ k).prod) * w.coeff,
            x.dr.sum + w.degree, 0 + w.s, x.u + w.u, x.v + w.v⟩ : Term) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h : x.dr.sum + y.dr.sum ≤ 4
      · simp only [List.filter_cons, realRI, List.map_cons, h, decide_true, ite_true, zero_add] at ih ⊢
        rw [ih]; congr 1
        simp only [Term.mk.injEq, Int.cast_mul, mergeSorted_prod, mergeSorted_sum, and_true, true_and]; ring
      · simp only [List.filter_cons, realRI, List.map_cons, h, decide_false, Bool.false_eq_true, ite_false] at ih ⊢
        exact ih
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change realRI a c (_ ++ timesRI xs q) = _ ++ times (realRI a c xs) (realRI a c q)
    simp only [realRI, List.map_append] at ih ⊢
    rw [← ih]; exact congrArg (· ++ _) (sec x q)

private theorem realL_times3 (b : ℤ) (p q : List SymL) :
    Same3 (realL b (timesL 3 p q)) (times (realL b p) (realL b q)) := by
  intro f hf
  have sec (x : SymL) (ys : List SymL) :
      linear f (realL b ((ys.filter fun y => x.dl + y.dl ≤ 3).map fun y =>
          ⟨x.c * y.c, x.dl + y.dl, x.s + y.s, x.v + y.v⟩)) =
      linear f (((realL b ys).filter fun w => x.dl + w.degree ≤ 4).map fun w =>
          (⟨((x.c : ℚ) * (-b : ℚ) ^ x.dl) * w.coeff, x.dl + w.degree, x.s + w.s, 0 + w.u, x.v + w.v⟩ : Term)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h3 : x.dl + y.dl ≤ 3
      · have h4 : x.dl + y.dl ≤ 4 := by omega
        simp only [List.filter_cons, realL, List.map_cons, h3, h4, decide_true, ite_true,
          linear, List.sum_cons, idx, zero_add, Int.cast_mul, pow_add] at ih ⊢
        rw [ih]; ring
      · by_cases h4 : x.dl + y.dl ≤ 4
        · have hz := hf (x.dl + y.dl) (by omega) ⟨x.s + y.s, 0, x.v + y.v⟩
          simp only [List.filter_cons, realL, List.map_cons, h3, h4, decide_true, decide_false,
            Bool.false_eq_true, ite_true, ite_false, linear, List.sum_cons, idx, zero_add, hz,
            mul_zero, zero_add] at ih ⊢
          exact ih
        · simp only [List.filter_cons, realL, List.map_cons, h3, h4, decide_false,
            Bool.false_eq_true, ite_false] at ih ⊢
          exact ih
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change linear f (realL b (_ ++ timesL 3 xs q)) = linear f (_ ++ times (realL b xs) (realL b q))
    have hmap : ∀ l1 l2, realL b (l1 ++ l2) = realL b l1 ++ realL b l2 := fun _ _ => by simp [realL]
    rw [hmap, lin_append, lin_append, sec x q, ih]

private theorem realRJ_times (a : ℤ) (p q : List SymRJ) :
    Same3 (realRJ a (timesRJ p q)) (times (realRJ a p) (realRJ a q)) := by
  intro f hf
  have sec (x : SymRJ) (ys : List SymRJ) :
      linear f (realRJ a ((ys.filter fun y => x.dr + y.dr ≤ 3).map fun y =>
          ⟨x.c * y.c, x.dr + y.dr, x.u + y.u, x.v + y.v⟩)) =
      linear f (((realRJ a ys).filter fun w => x.dr + w.degree ≤ 4).map fun w =>
          (⟨((x.c : ℚ) * (-a : ℚ) ^ x.dr) * w.coeff, x.dr + w.degree, 0 + w.s, x.u + w.u, x.v + w.v⟩ : Term)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h3 : x.dr + y.dr ≤ 3
      · have h4 : x.dr + y.dr ≤ 4 := by omega
        simp only [List.filter_cons, realRJ, List.map_cons, h3, h4, decide_true, ite_true,
          linear, List.sum_cons, idx, zero_add, Int.cast_mul, pow_add] at ih ⊢
        rw [ih]; ring
      · by_cases h4 : x.dr + y.dr ≤ 4
        · have hz := hf (x.dr + y.dr) (by omega) ⟨0, x.u + y.u, x.v + y.v⟩
          simp only [List.filter_cons, realRJ, List.map_cons, h3, h4, decide_true, decide_false,
            Bool.false_eq_true, ite_true, ite_false, linear, List.sum_cons, idx, zero_add, hz,
            mul_zero, zero_add] at ih ⊢
          exact ih
        · simp only [List.filter_cons, realRJ, List.map_cons, h3, h4, decide_false,
            Bool.false_eq_true, ite_false] at ih ⊢
          exact ih
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change linear f (realRJ a (_ ++ timesRJ xs q)) = linear f (_ ++ times (realRJ a xs) (realRJ a q))
    have hmap : ∀ l1 l2, realRJ a (l1 ++ l2) = realRJ a l1 ++ realRJ a l2 := fun _ _ => by simp [realRJ]
    rw [hmap, lin_append, lin_append, sec x q, ih]

def prodL (cap : ℕ) (ls : List ℕ) : List SymL :=
  ls.foldl (fun p r => timesL cap p (leftOne cap r)) [⟨1, 0, 0, 0⟩]

def prodRI (rs : List ℕ) : List SymRI :=
  rs.foldl (fun p r => timesRI p (rightIOne r)) [⟨1, [], 0, 0⟩]

def prodRJ (rs : List ℕ) : List SymRJ :=
  rs.foldl (fun p r => timesRJ p (rightJOne r)) [⟨1, 0, 0, 0⟩]

private theorem prodL4_sound (b : ℤ) (ls : List ℕ) :
    Same (realL b (prodL 4 ls)) (product ls (leftMark b)) := by
  have gen (l : List ℕ) (p : List SymL) (q : Sum) (h : Same (realL b p) q) :
      Same (realL b (l.foldl (fun a r => timesL 4 a (leftOne 4 r)) p))
           (l.foldl (fun a r => times a (leftMark b r)) q) := by
    induction l generalizing p q with
    | nil => exact h
    | cons r rs ih =>
      apply ih
      rw [realL_times4]
      exact same_times h (leftOne4_sound b r)
  apply gen
  intro f; simp [realL, one, atom, linear]

private theorem prodL3_sound (b : ℤ) (ls : List ℕ) :
    Same3 (realL b (prodL 3 ls)) (product ls (leftMark b)) := by
  have gen (l : List ℕ) (p : List SymL) (q : Sum) (h : Same3 (realL b p) q) :
      Same3 (realL b (l.foldl (fun a r => timesL 3 a (leftOne 3 r)) p))
            (l.foldl (fun a r => times a (leftMark b r)) q) := by
    induction l generalizing p q with
    | nil => exact h
    | cons r rs ih =>
      apply ih
      exact same3_trans (realL_times3 b _ _) (same3_times h (leftOne3_sound b r))
  apply gen
  intro f _; simp [realL, one, atom, linear]

private theorem prodRI_sound (a c : ℤ) (rs : List ℕ) :
    Same (realRI a c (prodRI rs)) (product rs (rightI a c)) := by
  have gen (l : List ℕ) (p : List SymRI) (q : Sum) (h : Same (realRI a c p) q) :
      Same (realRI a c (l.foldl (fun x r => timesRI x (rightIOne r)) p))
           (l.foldl (fun x r => times x (rightI a c r)) q) := by
    induction l generalizing p q with
    | nil => exact h
    | cons r rs ih =>
      apply ih
      rw [realRI_times]
      exact same_times h (rightIOne_sound a c r)
  apply gen
  intro f; simp [realRI, one, atom, linear]

private theorem prodRJ_sound (a : ℤ) (rs : List ℕ) :
    Same3 (realRJ a (prodRJ rs)) (product rs (rightJ a)) := by
  have gen (l : List ℕ) (p : List SymRJ) (q : Sum) (h : Same3 (realRJ a p) q) :
      Same3 (realRJ a (l.foldl (fun x r => timesRJ x (rightJOne r)) p))
            (l.foldl (fun x r => times x (rightJ a r)) q) := by
    induction l generalizing p q with
    | nil => exact h
    | cons r rs ih =>
      apply ih
      exact same3_trans (realRJ_times a _ _) (same3_times h (rightJOne_sound a r))
  apply gen
  intro f _; simp [realRJ, one, atom, linear]

/-! ### Matching symbolic combinations and key validity for `length ≤ 2` -/

structure MonI where
  c : ℤ
  dl : ℕ
  dr : List ℕ
  s : ℤ
  u : ℤ
  v : ℤ

structure MonJ where
  c : ℤ
  dl : ℕ
  dr : ℕ
  s : ℤ
  u : ℤ
  v : ℤ

def realMonI (a b c : ℤ) (m : MonI) : Sum :=
  shiftSum m.c m.s m.u m.v (monoI a b c m.dl m.dr)

def realMonJ (a b : ℤ) (m : MonJ) : Sum :=
  shiftSum m.c m.s m.u m.v (monoJ a b m.dl m.dr)

def pairProdI (mult : ℤ) (v0 : ℤ) (ls rs : List ℕ) : List MonI :=
  let lp := prodL 4 ls
  let rp := prodRI rs
  lp.flatMap fun x => (rp.filter fun y => x.dl + y.dr.sum ≤ 4).map fun y =>
    ⟨mult * x.c * y.c, x.dl, y.dr, x.s, y.u, v0 + x.v + y.v⟩

def pairProdJ (mult : ℤ) (v0 : ℤ) (ls rs : List ℕ) : List MonJ :=
  let lp := prodL 3 ls
  let rp := prodRJ rs
  lp.flatMap fun x => (rp.filter fun y => x.dl + y.dr ≤ 3).map fun y =>
    ⟨mult * x.c * y.c, x.dl, y.dr, x.s, y.u, v0 + x.v + y.v⟩

private theorem pairProdI_sound (a b c : ℤ) (mult v0 : ℤ) (ls rs : List ℕ) :
    Same ((pairProdI mult v0 ls rs).flatMap (realMonI a b c))
         (times (atom (mult : ℚ) 0 0 0 v0) (times (product ls (leftMark b)) (product rs (rightI a c)))) := by
  have htimes : Same (times (realL b (prodL 4 ls)) (realRI a c (prodRI rs)))
                     (times (product ls (leftMark b)) (product rs (rightI a c))) :=
    same_times (prodL4_sound b ls) (prodRI_sound a c rs)
  refine same_trans ?_ (same_times (same_refl _) htimes)
  intro f
  have hprod : ((pairProdI mult v0 ls rs).flatMap (realMonI a b c)) =
      times (atom (mult : ℚ) 0 0 0 v0) (times (realL b (prodL 4 ls)) (realRI a c (prodRI rs))) := by
    unfold pairProdI
    simp only [times, atom, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have step (x : SymL) (ys : List SymRI) :
        ((ys.filter fun y => x.dl + y.dr.sum ≤ 4).map fun y =>
            (⟨mult * x.c * y.c, x.dl, y.dr, x.s, y.u, v0 + x.v + y.v⟩ : MonI)).flatMap (realMonI a b c) =
        (((((realRI a c ys).filter fun w => x.dl + w.degree ≤ 4).map fun w =>
            (⟨((x.c : ℚ) * (-b : ℚ) ^ x.dl) * w.coeff, x.dl + w.degree, x.s + w.s, 0 + w.u, x.v + w.v⟩ : Term)).filter
              fun w => 0 + w.degree ≤ 4).map fun w =>
            (⟨(mult : ℚ) * w.coeff, 0 + w.degree, 0 + w.s, 0 + w.u, v0 + w.v⟩ : Term)) := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        by_cases h : x.dl + y.dr.sum ≤ 4
        · simp only [List.filter_cons, realRI, List.map_cons, List.flatMap_cons, h, decide_true, ite_true,
            zero_add, realMonI, shiftSum, monoI, atom, List.cons_append, List.nil_append, add_zero] at ih ⊢
          rw [ih]; congr 1
          simp only [Term.mk.injEq, Int.cast_mul, and_true, true_and]
          exact ⟨by ring, by omega⟩
        · simp only [List.filter_cons, realRI, List.map_cons, h, decide_false, Bool.false_eq_true, ite_false] at ih ⊢
          exact ih
    generalize prodL 4 ls = lp; generalize prodRI rs = rp
    induction lp with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.flatMap_append, realL, List.map_cons, List.filter_append, List.map_append] at ih ⊢
      rw [step x rp, ih]
  rw [hprod]

private theorem pairProdJ_sound (a b : ℤ) (mult v0 : ℤ) (ls rs : List ℕ) :
    Same3 ((pairProdJ mult v0 ls rs).flatMap (realMonJ a b))
          (times (atom (mult : ℚ) 0 0 0 v0) (times (product ls (leftMark b)) (product rs (rightJ a)))) := by
  have htimes : Same3 (times (realL b (prodL 3 ls)) (realRJ a (prodRJ rs)))
                      (times (product ls (leftMark b)) (product rs (rightJ a))) :=
    same3_times (prodL3_sound b ls) (prodRJ_sound a rs)
  refine same3_trans ?_ (same3_times (same3_refl _) htimes)
  intro f hf
  have hstep (x : SymL) (ys : List SymRJ) :
      linear f (((ys.filter fun y => x.dl + y.dr ≤ 3).map fun y =>
          (⟨mult * x.c * y.c, x.dl, y.dr, x.s, y.u, v0 + x.v + y.v⟩ : MonJ)).flatMap (realMonJ a b)) =
      linear f (((((realRJ a ys).filter fun w => x.dl + w.degree ≤ 4).map fun w =>
          (⟨((x.c : ℚ) * (-b : ℚ) ^ x.dl) * w.coeff, x.dl + w.degree, x.s + w.s, 0 + w.u, x.v + w.v⟩ : Term)).filter
            fun w => 0 + w.degree ≤ 4).map fun w =>
          (⟨(mult : ℚ) * w.coeff, 0 + w.degree, 0 + w.s, 0 + w.u, v0 + w.v⟩ : Term)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h3 : x.dl + y.dr ≤ 3
      · have h4 : x.dl + y.dr ≤ 4 := by omega
        simp only [List.filter_cons, realRJ, List.map_cons, List.flatMap_cons, h3, h4, decide_true, ite_true,
          zero_add, realMonJ, shiftSum, monoJ, atom, List.cons_append, List.map_nil, List.nil_append, add_zero,
          linear, List.sum_cons, idx, Int.cast_mul] at ih ⊢
        rw [ih, show v0 + x.v + y.v = v0 + (x.v + y.v) by omega]; ring
      · by_cases h4 : x.dl + y.dr ≤ 4
        · have hz : ∀ k, f (x.dl + y.dr) k = 0 := hf (x.dl + y.dr) (by omega)
          simp only [List.filter_cons, realRJ, List.map_cons, h3, h4, decide_true, decide_false,
            Bool.false_eq_true, ite_true, ite_false, zero_add, linear, List.sum_cons, idx, hz,
            mul_zero, zero_add] at ih ⊢
          exact ih
        · simp only [List.filter_cons, realRJ, List.map_cons, h3, h4, decide_false,
            Bool.false_eq_true, ite_false] at ih ⊢
          exact ih
  unfold pairProdJ
  simp only [times, atom, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  generalize prodL 3 ls = lp; generalize prodRJ rs = rp
  induction lp with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.flatMap_append, realL, List.map_cons, List.filter_append, List.map_append, lin_append] at ih ⊢
    rw [hstep x rp, ih]

def matchMonI (ls rs : List ℕ) : List MonI :=
  let main := pairProdI 1 0 ls rs
  let singles := (choices ls).flatMap fun i => (choices rs).flatMap fun j =>
    pairProdI ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2
  let doubles := match ls, rs with
    | [i, j], [k, n] =>
        pairProdI (((i + k + 1).factorial * (j + n + 1).factorial : ℕ) : ℤ)
          (-((i + k + 2 : ℕ) : ℤ) + -((j + n + 2 : ℕ) : ℤ)) [] [] ++
        pairProdI (((i + n + 1).factorial * (j + k + 1).factorial : ℕ) : ℤ)
          (-((i + n + 2 : ℕ) : ℤ) + -((j + k + 2 : ℕ) : ℤ)) [] []
    | _, _ => []
  main ++ singles ++ doubles

def doublesJ : List ℕ → List ℕ → List MonJ
  | [i, j], [k, n] =>
      pairProdJ (((i + k + 1).factorial * (j + n + 1).factorial : ℕ) : ℤ)
        (-((i + k + 2 : ℕ) : ℤ) + -((j + n + 2 : ℕ) : ℤ)) [] [] ++
      pairProdJ (((i + n + 1).factorial * (j + k + 1).factorial : ℕ) : ℤ)
        (-((i + n + 2 : ℕ) : ℤ) + -((j + k + 2 : ℕ) : ℤ)) [] []
  | _, _ => []

def matchMonJ (ls rs : List ℕ) : List MonJ :=
  let main := pairProdJ 1 0 ls rs
  let singles := (choices ls).flatMap fun i => (choices rs).flatMap fun j =>
    pairProdJ ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2
  main ++ singles ++ doublesJ ls rs

private theorem flatMap_flatMap_aux {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem times_one_left (p : Sum) : Same (times (atom 1 0 0 0 0) p) (p.filter fun t => t.degree ≤ 4) := by
  intro f
  simp only [times, atom, List.flatMap_cons, List.flatMap_nil, List.append_nil, zero_add]
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.degree ≤ 4
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, linear, List.sum_cons, idx, one_mul] at ih ⊢
      rw [ih]
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false] at ih ⊢
      exact ih

private theorem deg_le4_times (p q : Sum) : ∀ t ∈ times p q, t.degree ≤ 4 := by
  intro t ht
  simp only [times, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
  rcases ht with ⟨a, _, b, ⟨_, hab⟩, rfl⟩
  exact hab

private theorem filter_le4_of_le4 (p : Sum) (h : ∀ t ∈ p, t.degree ≤ 4) :
    (p.filter fun t => t.degree ≤ 4) = p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.filter_cons, h t (by simp), decide_true, ite_true]
    exact congrArg (t :: ·) (ih fun x hx => h x (by simp [hx]))

private theorem double_common_I (a b c : ℤ) (p q r s : ℕ) :
    Same ((pairProdI (((p + q + 1).factorial * (r + s + 1).factorial : ℕ) : ℤ)
            (-((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)) [] []).flatMap (realMonI a b c))
         (times (common p q) (common r s)) := by
  intro f
  have hL : (pairProdI (((p + q + 1).factorial * (r + s + 1).factorial : ℕ) : ℤ)
      (-((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)) [] []).flatMap (realMonI a b c) =
      [⟨((((p + q + 1).factorial * (r + s + 1).factorial : ℕ) : ℤ) * 1 * 1 : ℤ) * ((-b : ℚ) ^ 0 * 1),
        0, 0, 0, -((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)⟩] := by
    simp [pairProdI, prodL, prodRI, realMonI, shiftSum, monoI, atom]
  have hR : times (common p q) (common r s) =
      [⟨((p + q + 1).factorial : ℚ) * ((r + s + 1).factorial : ℚ), 0, 0, 0,
        -((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)⟩] := by
    simp [common, times, atom]
  rw [hL, hR]
  simp only [linear, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, idx]
  push_cast; ring

private theorem double_common_J (a b : ℤ) (p q r s : ℕ) :
    Same3 ((pairProdJ (((p + q + 1).factorial * (r + s + 1).factorial : ℕ) : ℤ)
            (-((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)) [] []).flatMap (realMonJ a b))
          (times (common p q) (common r s)) := by
  intro f _
  have hL : (pairProdJ (((p + q + 1).factorial * (r + s + 1).factorial : ℕ) : ℤ)
      (-((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)) [] []).flatMap (realMonJ a b) =
      [⟨((((p + q + 1).factorial * (r + s + 1).factorial : ℕ) : ℤ) * 1 * 1 : ℤ) * ((-b : ℚ) ^ 0 * (-a : ℚ) ^ 0),
        0, 0, 0, -((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)⟩] := by
    simp [pairProdJ, prodL, prodRJ, realMonJ, shiftSum, monoJ, atom]
  have hR : times (common p q) (common r s) =
      [⟨((p + q + 1).factorial : ℚ) * ((r + s + 1).factorial : ℚ), 0, 0, 0,
        -((p + q + 2 : ℕ) : ℤ) + -((r + s + 2 : ℕ) : ℤ)⟩] := by
    simp [common, times, atom]
  rw [hL, hR]
  simp only [linear, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, idx]
  push_cast; ring

private theorem matchMonI_sound (a b c : ℤ) (ls rs : List ℕ) :
    Same ((matchMonI ls rs).flatMap (realMonI a b c)) (matchings ls rs (leftMark b) (rightI a c)) := by
  unfold matchMonI matchings
  simp only [List.flatMap_append]
  apply same_append
  · apply same_append
    · refine same_trans (pairProdI_sound a b c 1 0 ls rs) ?_
      have h1 := times_one_left (times (product ls (leftMark b)) (product rs (rightI a c)))
      rw [filter_le4_of_le4 _ (deg_le4_times _ _)] at h1
      simpa using h1
    · rw [flatMap_flatMap_aux]
      apply same_bind; intro i
      rw [flatMap_flatMap_aux]
      apply same_bind; intro j
      simpa [common] using pairProdI_sound a b c ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2
  · rcases ls with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩ <;> rcases rs with _ | ⟨k, _ | ⟨n, _ | ⟨_, _⟩⟩⟩ <;>
      try exact same_refl []
    simp only [List.flatMap_append]
    exact same_append (double_common_I a b c i k j n) (double_common_I a b c i n j k)

private theorem matchMonJ_sound (a b : ℤ) (ls rs : List ℕ) :
    Same3 ((matchMonJ ls rs).flatMap (realMonJ a b)) (matchings ls rs (leftMark b) (rightJ a)) := by
  unfold matchMonJ matchings
  simp only [List.flatMap_append]
  apply same3_append
  · apply same3_append
    · refine same3_trans (pairProdJ_sound a b 1 0 ls rs) ?_
      apply same3_of_same
      have h1 := times_one_left (times (product ls (leftMark b)) (product rs (rightJ a)))
      rw [filter_le4_of_le4 _ (deg_le4_times _ _)] at h1
      simpa using h1
    · rw [flatMap_flatMap_aux]
      have hbind : ∀ {α : Type} (xs : List α) {p q : α → Sum}, (∀ x, Same3 (p x) (q x)) →
          Same3 (xs.flatMap p) (xs.flatMap q) := by
        intro α xs p q h
        induction xs with
        | nil => exact same3_refl []
        | cons x xs ih => exact same3_append (h x) ih
      apply hbind; intro i
      rw [flatMap_flatMap_aux]
      apply hbind; intro j
      simpa [common] using pairProdJ_sound a b ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2
  · rcases ls with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩ <;> rcases rs with _ | ⟨k, _ | ⟨n, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp only [doublesJ]; exact same3_refl [])
    simp only [doublesJ, List.flatMap_append]
    exact same3_append (double_common_J a b i k j n) (double_common_J a b i n j k)

/-! ### Key validity for lists of length ≤ 2 -/

private def validDr (dr : List ℕ) : Prop :=
  dr ∈ ([ [], [1], [2], [3], [4], [1, 1], [1, 2], [1, 3], [2, 2] ] : List (List ℕ))

private theorem validI_of_validDr {dl : ℕ} {dr : List ℕ} (hdr : validDr dr) (hsum : dl + dr.sum ≤ 4) :
    (dl, dr) ∈ validIKeys := by
  have hdl : dl ≤ 4 := by omega
  unfold validDr at hdr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdr
  rcases hdr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp at hsum; interval_cases dl <;> first | omega | decide)

private theorem validJ_of_le3 {dl dr : ℕ} (h : dl + dr ≤ 3) : (dl, dr) ∈ validJKeys := by
  have h1 : dl ≤ 3 := by omega
  have h2 : dr ≤ 3 := by omega
  interval_cases dl <;> interval_cases dr <;> first | omega | decide

private theorem prodRI_valid (rs : List ℕ) (hlen : rs.length ≤ 2) :
    ∀ t ∈ prodRI rs, validDr t.dr := by
  rcases rs with _ | ⟨r1, _ | ⟨r2, _ | ⟨_, _⟩⟩⟩
  · intro t ht; simp [prodRI] at ht; subst ht; simp [validDr]
  · intro t ht
    simp only [prodRI, List.foldl_cons, List.foldl_nil, timesRI, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
    rcases ht with ⟨y, ⟨hy, _⟩, rfl⟩
    simp only [rightIOne, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [validDr, mergeSorted]
  · intro t ht
    simp only [prodRI, List.foldl_cons, List.foldl_nil, timesRI, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
    rcases ht with ⟨x, ⟨y1, ⟨hy1, _⟩, rfl⟩, y2, ⟨hy2, hsum⟩, rfl⟩
    simp only [rightIOne, List.mem_cons, List.not_mem_nil, or_false] at hy1 hy2
    rcases hy1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [validDr, mergeSorted, insertNat] at hsum ⊢
  · simp at hlen

private theorem choices_len {ls : List ℕ} {x : ℕ × List ℕ} (hx : x ∈ choices ls) :
    x.2.length + 1 = ls.length := by
  induction ls generalizing x with
  | nil => simp [choices] at hx
  | cons a as ih =>
    simp only [choices, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp
    · have := ih hy; simp; omega

private theorem pairProdI_valid (mult v0 : ℤ) (ls rs : List ℕ) (hr : rs.length ≤ 2) :
    ∀ m ∈ pairProdI mult v0 ls rs, (m.dl, m.dr) ∈ validIKeys := by
  intro m hm
  simp only [pairProdI, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
  rcases hm with ⟨x, _, y, ⟨hy, hsum⟩, rfl⟩
  exact validI_of_validDr (prodRI_valid rs hr y hy) hsum

private theorem matchMonI_valid (ls rs : List ℕ) (hr : rs.length ≤ 2) :
    ∀ m ∈ matchMonI ls rs, (m.dl, m.dr) ∈ validIKeys := by
  intro m hm
  unfold matchMonI at hm
  simp only [List.mem_append, List.mem_flatMap] at hm
  rcases hm with (h1 | ⟨i, _, j, hj, h2⟩) | h3
  · exact pairProdI_valid _ _ _ _ hr m h1
  · have hjlen := choices_len hj
    exact pairProdI_valid _ _ _ _ (by omega) m h2
  · rcases ls with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rcases rs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp at h3; done)
    simp only [List.mem_append] at h3
    rcases h3 with h3a | h3b <;> exact pairProdI_valid _ _ [] [] (by decide) m (by assumption)

private theorem pairProdJ_valid (mult v0 : ℤ) (ls rs : List ℕ) :
    ∀ m ∈ pairProdJ mult v0 ls rs, (m.dl, m.dr) ∈ validJKeys := by
  intro m hm
  simp only [pairProdJ, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
  rcases hm with ⟨x, _, y, ⟨_, hsum⟩, rfl⟩
  exact validJ_of_le3 hsum

private theorem matchMonJ_valid (ls rs : List ℕ) :
    ∀ m ∈ matchMonJ ls rs, (m.dl, m.dr) ∈ validJKeys := by
  intro m hm
  unfold matchMonJ at hm
  simp only [List.mem_append, List.mem_flatMap] at hm
  rcases hm with (h1 | ⟨i, _, j, _, h2⟩) | h3
  · exact pairProdJ_valid _ _ _ _ m h1
  · exact pairProdJ_valid _ _ _ _ m h2
  · rcases ls with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rcases rs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      try (simp [doublesJ] at h3; done)
    simp only [doublesJ, List.mem_append] at h3
    rcases h3 with h3a | h3b <;> exact pairProdJ_valid _ _ _ _ m (by assumption)

/-! ### Pure-integer 24x term expansion and soundness -/

/-- A 24x-scaled integer Gram term `(w24, s, u, v)`. -/
structure IntTerm where
  w24 : ℤ
  s : ℤ
  u : ℤ
  v : ℤ

def toSum24 (ts : List IntTerm) : Sum :=
  ts.map fun t => ⟨(t.w24 : ℚ) / 24, 0, t.s, t.u, t.v⟩

private theorem toSum24_append (a b : List IntTerm) :
    toSum24 (a ++ b) = toSum24 a ++ toSum24 b := by
  simp [toSum24]

def expandMonI (m : MonI) : List IntTerm :=
  (stencilI24 m.dl m.dr).map fun st => ⟨m.c * st.1, m.s + st.2.1, m.u + st.2.2, m.v - 1⟩

def expandMonJ (m : MonJ) : List IntTerm :=
  (stencilJ24 m.dl m.dr).map fun st => ⟨m.c * st.1, m.s + st.2.1, m.u + st.2.2, m.v - 1⟩

def expandI (ls rs : List ℕ) : List IntTerm :=
  (matchMonI ls rs).flatMap expandMonI

def expandJ (ls rs : List ℕ) : List IntTerm :=
  (matchMonJ ls rs).flatMap expandMonJ

def flipIntTerm (t : IntTerm) : IntTerm := ⟨t.w24, t.u, t.s, t.v⟩

def profileTerms24 (ls rs : List ℕ) : List IntTerm :=
  expandI ls rs ++ (expandI rs ls).map flipIntTerm ++ expandJ ls rs

private theorem lin_toSum24_expandMonI (f : Test) (m : MonI) :
    linear f (toSum24 (expandMonI m)) =
      (m.c : ℚ) * linear (shiftIdx f m.s m.u m.v) (ofSt24 (stencilI24 m.dl m.dr)) := by
  unfold expandMonI toSum24 ofSt24
  generalize stencilI24 m.dl m.dr = st
  induction st with
  | nil => simp [linear]
  | cons x xs ih =>
    simp only [List.map_cons, linear, List.sum_cons, idx, shiftIdx, Int.cast_mul] at ih ⊢
    rw [ih, show x.2.1 + m.s = m.s + x.2.1 by omega, show x.2.2 + m.u = m.u + x.2.2 by omega,
      show (-1 : ℤ) + m.v = m.v - 1 by omega]
    ring

private theorem lin_toSum24_expandMonJ (f : Test) (m : MonJ) :
    linear f (toSum24 (expandMonJ m)) =
      (m.c : ℚ) * linear (shiftIdx f m.s m.u m.v) (ofSt24 (stencilJ24 m.dl m.dr)) := by
  unfold expandMonJ toSum24 ofSt24
  generalize stencilJ24 m.dl m.dr = st
  induction st with
  | nil => simp [linear]
  | cons x xs ih =>
    simp only [List.map_cons, linear, List.sum_cons, idx, shiftIdx, Int.cast_mul] at ih ⊢
    rw [ih, show x.2.1 + m.s = m.s + x.2.1 by omega, show x.2.2 + m.u = m.u + x.2.2 by omega,
      show (-1 : ℤ) + m.v = m.v - 1 by omega]
    ring

private theorem sumI_eq_sumIOp (ls rs : List ℕ) :
    sumI ls rs = sumIOp (fun a b c => matchings ls rs (leftMark b) (rightI a c)) := by
  unfold sumI sumIOp; congr 1

private theorem sumJ_eq_sumJOp (ls rs : List ℕ) :
    sumJ ls rs = sumJOp (fun a b => matchings ls rs (leftMark b) (rightJ a)) := by
  unfold sumJ sumJOp; congr 1

theorem sumI_eq_expandI (ls rs : List ℕ) (hr : rs.length ≤ 2) :
    Same (sumI ls rs) (toSum24 (expandI ls rs)) := by
  have h1 : Same (sumI ls rs) (sumIOp (fun a b c => (matchMonI ls rs).flatMap (realMonI a b c))) := by
    rw [sumI_eq_sumIOp]
    exact sumIOp_congr fun a b c => same_symm (matchMonI_sound a b c ls rs)
  refine same_trans h1 ?_
  intro f
  have hval := matchMonI_valid ls rs hr
  unfold expandI
  generalize matchMonI ls rs = ms at hval ⊢
  induction ms with
  | nil => simp only [List.flatMap_nil, sumIOp_nil, toSum24, List.map_nil]; rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, toSum24_append] at ih ⊢
    rw [sumIOp_append, lin_append, ih (fun x hx => hval x (by simp [hx]))]
    congr 1
    have hfun : (fun a b c => realMonI a b c m) = (fun a b c => shiftSum m.c m.s m.u m.v (monoI a b c m.dl m.dr)) := rfl
    rw [hfun, sumIOp_shift]
    have hraw : sumIOp (fun a b c => monoI a b c m.dl m.dr) = rawStI m.dl m.dr := rfl
    rw [hraw, stencilI_sound (hval m (by simp)) (shiftIdx f m.s m.u m.v), ← lin_toSum24_expandMonI]

theorem sumJ_eq_expandJ (ls rs : List ℕ) :
    Same (sumJ ls rs) (toSum24 (expandJ ls rs)) := by
  have h1 : Same (sumJ ls rs) (sumJOp (fun a b => (matchMonJ ls rs).flatMap (realMonJ a b))) := by
    rw [sumJ_eq_sumJOp]
    exact sumJOp_congr fun a b => fun f hf => (matchMonJ_sound a b ls rs f hf).symm
  refine same_trans h1 ?_
  intro f
  have hval := matchMonJ_valid ls rs
  unfold expandJ
  generalize matchMonJ ls rs = ms at hval ⊢
  induction ms with
  | nil => simp only [List.flatMap_nil, sumJOp_nil, toSum24, List.map_nil]; rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, toSum24_append] at ih ⊢
    rw [sumJOp_append, lin_append, ih (fun x hx => hval x (by simp [hx]))]
    congr 1
    have hfun : (fun a b => realMonJ a b m) = (fun a b => shiftSum m.c m.s m.u m.v (monoJ a b m.dl m.dr)) := rfl
    rw [hfun, sumJOp_shift]
    have hraw : sumJOp (fun a b => monoJ a b m.dl m.dr) = rawStJ m.dl m.dr := rfl
    rw [hraw, stencilJ_sound (hval m (by simp)) (shiftIdx f m.s m.u m.v), ← lin_toSum24_expandMonJ]

theorem terms_eq_profileTerms24 (ls rs : List ℕ) (hl : ls.length ≤ 2) (hr : rs.length ≤ 2) :
    Same (terms ls rs) (toSum24 (profileTerms24 ls rs)) := by
  unfold terms profileTerms24
  simp only [toSum24_append]
  apply same_append _ (sumJ_eq_expandJ ls rs)
  apply same_append (sumI_eq_expandI ls rs hr)
  intro f
  have hmap : toSum24 ((expandI rs ls).map flipIntTerm) = (toSum24 (expandI rs ls)).map flipTerm := by
    simp [toSum24, flipIntTerm, flipTerm, List.map_map, Function.comp_def]
  rw [hmap]
  have hfl : ∀ p : Sum, linear f (p.map flipTerm) = linear (fun d k => f d ⟨k.u, k.s, k.v⟩) p := by
    intro p; simp [linear, List.map_map, Function.comp_def, flipTerm, idx]
  change linear f ((sumI rs ls).map flipTerm) = linear f ((toSum24 (expandI rs ls)).map flipTerm)
  rw [hfl, hfl]
  exact sumI_eq_expandI rs ls hl _

theorem gram_eq_profileTerms24 (ls rs : List ℕ) (hl : ls.length ≤ 2) (hr : rs.length ≤ 2)
    (m n : ℕ) (θ : ℚ) :
    gram ls m rs n θ =
      (1 / 24 : ℚ) * ((profileTerms24 ls rs).map fun t => (t.w24 : ℚ) * price m n θ ⟨t.s, t.u, t.v⟩).sum := by
  have h0 : gram ls m rs n θ = linear (fun _ => price m n θ) (terms ls rs) := by
    rw [← compact_correct]
    have hfold : ∀ (ts : Sum) (a : Coeffs),
        (ts.foldl accumulate a).pair (price m n θ) = a.pair (price m n θ) + linear (fun _ => price m n θ) ts := by
      intro ts
      induction ts with
      | nil => intro a; simp [linear]
      | cons t ts ih =>
        intro a
        change (ts.foldl accumulate (accumulate a t)).pair (price m n θ) = _
        rw [ih]
        by_cases hz : t.coeff = 0
        · simp [accumulate, hz, linear]
        · simp [accumulate, hz, pair_add, linear, add_assoc]
    simpa [compact, Coeffs.pair] using hfold (terms ls rs) .empty
  rw [h0, terms_eq_profileTerms24 ls rs hl hr]
  unfold toSum24 linear
  generalize profileTerms24 ls rs = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, idx] at ih ⊢
    rw [ih]; ring

/-! ### Exact symmetry `gramAt i j = gramAt j i` -/

private theorem prodL3_eq_prodRJ (ls : List ℕ) :
    (prodL 3 ls).map (fun x => (⟨x.c, x.dl, x.s, x.v⟩ : SymRJ)) = prodRJ ls := by
  have h1 : ∀ r, (leftOne 3 r).map (fun x => (⟨x.c, x.dl, x.s, x.v⟩ : SymRJ)) = rightJOne r := by
    intro r; simp [leftOne, rightJOne, List.map_map, Function.comp_def]
  have h2 : ∀ (p q : List SymL),
      (timesL 3 p q).map (fun x => (⟨x.c, x.dl, x.s, x.v⟩ : SymRJ)) =
        timesRJ (p.map fun x => ⟨x.c, x.dl, x.s, x.v⟩) (q.map fun x => ⟨x.c, x.dl, x.s, x.v⟩) := by
    intro p q
    induction p with
    | nil => rfl
    | cons x xs ih =>
      simp only [timesL, timesRJ, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
      rw [ih]; congr 1
      clear ih
      induction q with
      | nil => rfl
      | cons y ys ihy =>
        by_cases h : x.dl + y.dl ≤ 3 <;> simp [List.filter_cons, h, ihy]
  have gen (l : List ℕ) (p : List SymL) :
      (l.foldl (fun a r => timesL 3 a (leftOne 3 r)) p).map (fun x => (⟨x.c, x.dl, x.s, x.v⟩ : SymRJ)) =
        l.foldl (fun a r => timesRJ a (rightJOne r)) (p.map fun x => ⟨x.c, x.dl, x.s, x.v⟩) := by
    induction l generalizing p with
    | nil => rfl
    | cons r rs ih => simp only [List.foldl_cons, ih, h2, h1]
  simpa [prodL, prodRJ] using gen ls [⟨1, 0, 0, 0⟩]

private def swapMonJ (m : MonJ) : MonJ := ⟨m.c, m.dr, m.dl, m.u, m.s, m.v⟩

private theorem lin_expandMonJ_swap (f : Test) (m : MonJ) (h : (m.dl, m.dr) ∈ validJKeys) :
    linear f (toSum24 (expandMonJ m)) =
      linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 (expandMonJ (swapMonJ m))) := by
  rw [lin_toSum24_expandMonJ, lin_toSum24_expandMonJ]
  have hfl := stencilJ_flip h (shiftIdx f m.s m.u m.v)
  rw [hfl]
  simp only [swapMonJ]
  congr 1
  simp only [linear, List.map_map, Function.comp_def, flipTerm, shiftIdx, idx]

private theorem sumJ_flip (ls rs : List ℕ) :
    Same (sumJ ls rs) ((sumJ rs ls).map flipTerm) := by
  intro f
  rw [sumJ_eq_expandJ ls rs]
  have hfl : linear f ((sumJ rs ls).map flipTerm) =
      linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (sumJ rs ls) := by
    simp [linear, List.map_map, Function.comp_def, flipTerm, idx]
  rw [hfl, sumJ_eq_expandJ rs ls]
  have hpair : ∀ (mult v0 : ℤ) (l r : List ℕ),
      linear f (toSum24 ((pairProdJ mult v0 l r).flatMap expandMonJ)) =
      linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 ((pairProdJ mult v0 r l).flatMap expandMonJ)) := by
    intro mult v0 l r
    have hmap : ∀ (ms : List MonJ), (∀ m ∈ ms, (m.dl, m.dr) ∈ validJKeys) →
        linear f (toSum24 (ms.flatMap expandMonJ)) =
          linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 ((ms.map swapMonJ).flatMap expandMonJ)) := by
      intro ms hms
      induction ms with
      | nil => simp [toSum24, linear]
      | cons m ms ih =>
        simp only [List.flatMap_cons, List.map_cons, toSum24_append, lin_append] at ih ⊢
        rw [lin_expandMonJ_swap f m (hms m (by simp)), ih (fun x hx => hms x (by simp [hx]))]
    rw [hmap _ (pairProdJ_valid mult v0 l r)]
    have hsum_comm : ∀ {α β : Type} (xs : List α) (ys : List β) (g : α → β → ℚ),
        (xs.map fun x => (ys.map fun y => g x y).sum).sum =
        (ys.map fun y => (xs.map fun x => g x y).sum).sum := by
      intro α β xs ys g
      induction xs with
      | nil =>
        induction ys with
        | nil => rfl
        | cons y ys ihy => simp [ihy]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction ys with
        | nil => simp
        | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; linarith
    have hsum_flatMap : ∀ {α β : Type} (xs : List α) (F : α → List β) (g : β → ℚ),
        ((xs.flatMap F).map g).sum = (xs.map fun x => ((F x).map g).sum).sum := by
      intro α β xs F g
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have hsum_filter : ∀ {α : Type} (xs : List α) (p : α → Bool) (g : α → ℚ),
        ((xs.filter p).map g).sum = (xs.map fun x => if p x then g x else 0).sum := by
      intro α xs p g
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases hp : p x <;> simp [List.filter_cons, hp, ih]
    have hlin_flat : ∀ (g0 : Test) (ms : List MonJ),
        linear g0 (toSum24 (ms.flatMap expandMonJ)) =
          (ms.map fun m => linear g0 (toSum24 (expandMonJ m))).sum := by
      intro g0 ms
      induction ms with
      | nil => simp [toSum24, linear]
      | cons m ms ih => simp only [List.flatMap_cons, toSum24_append, lin_append, List.map_cons, List.sum_cons, ih]
    rw [hlin_flat, hlin_flat]
    unfold pairProdJ
    rw [List.map_map, hsum_flatMap, hsum_flatMap]
    simp only [List.map_map, Function.comp_def, hsum_filter]
    rw [hsum_comm (prodL 3 l) (prodRJ r)]
    rw [← prodL3_eq_prodRJ r, ← prodL3_eq_prodRJ l]
    simp only [List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro y _
    congr 1; apply List.map_congr_left; intro x _
    by_cases h : x.dl + y.dl ≤ 3
    · have h' : y.dl + x.dl ≤ 3 := by omega
      simp only [h, h', decide_true, ite_true, swapMonJ]
      have heq : (⟨mult * x.c * y.c, y.dl, x.dl, y.s, x.s, v0 + x.v + y.v⟩ : MonJ) =
          ⟨mult * y.c * x.c, y.dl, x.dl, y.s, x.s, v0 + y.v + x.v⟩ := by
        simp only [MonJ.mk.injEq, true_and, and_true]
        exact ⟨by ring, by omega⟩
      rw [heq]
    · have h' : ¬ y.dl + x.dl ≤ 3 := by omega
      simp only [h, h', decide_false, Bool.false_eq_true, ite_false]
  have hflat : ∀ (g0 : Test) (a b : List MonJ),
      linear g0 (toSum24 ((a ++ b).flatMap expandMonJ)) =
        linear g0 (toSum24 (a.flatMap expandMonJ)) + linear g0 (toSum24 (b.flatMap expandMonJ)) := by
    intro g0 a b; simp [List.flatMap_append, toSum24_append, lin_append]
  unfold expandJ matchMonJ
  rw [hflat, hflat, hflat, hflat]
  have hsingles :
      linear f (toSum24 ((((choices ls).flatMap fun i => (choices rs).flatMap fun j =>
          pairProdJ ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2)).flatMap expandMonJ)) =
      linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 ((((choices rs).flatMap fun j => (choices ls).flatMap fun i =>
          pairProdJ ((j.1 + i.1 + 1).factorial : ℤ) (-((j.1 + i.1 + 2 : ℕ) : ℤ)) j.2 i.2)).flatMap expandMonJ)) := by
    have hsum_comm : ∀ {α β : Type} (xs : List α) (ys : List β) (g : α → β → ℚ),
        (xs.map fun x => (ys.map fun y => g x y).sum).sum =
        (ys.map fun y => (xs.map fun x => g x y).sum).sum := by
      intro α β xs ys g
      induction xs with
      | nil =>
        induction ys with
        | nil => rfl
        | cons y ys ihy => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction ys with
        | nil => simp
        | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; linarith
    have hflat_bind : ∀ {α : Type} (g0 : Test) (xs : List α) (F : α → List MonJ),
        linear g0 (toSum24 ((xs.flatMap F).flatMap expandMonJ)) =
          (xs.map fun x => linear g0 (toSum24 ((F x).flatMap expandMonJ))).sum := by
      intro α g0 xs F
      induction xs with
      | nil => simp [toSum24, linear]
      | cons x xs ih => simp only [List.flatMap_cons, List.flatMap_append, toSum24_append, lin_append, List.map_cons, List.sum_cons, ih]
    rw [hflat_bind, hflat_bind]
    have h1 : ∀ (i : ℕ × List ℕ), linear f (toSum24 (((choices rs).flatMap fun j =>
        pairProdJ ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2).flatMap expandMonJ)) =
      ((choices rs).map fun j =>
        linear f (toSum24 ((pairProdJ ((i.1 + j.1 + 1).factorial : ℤ) (-((i.1 + j.1 + 2 : ℕ) : ℤ)) i.2 j.2).flatMap expandMonJ))).sum :=
      fun i => hflat_bind _ _ _
    have h2 : ∀ (j : ℕ × List ℕ), linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 (((choices ls).flatMap fun i =>
        pairProdJ ((j.1 + i.1 + 1).factorial : ℤ) (-((j.1 + i.1 + 2 : ℕ) : ℤ)) j.2 i.2).flatMap expandMonJ)) =
      ((choices ls).map fun i =>
        linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 ((pairProdJ ((j.1 + i.1 + 1).factorial : ℤ) (-((j.1 + i.1 + 2 : ℕ) : ℤ)) j.2 i.2).flatMap expandMonJ))).sum :=
      fun j => hflat_bind _ _ _
    simp only [h1, h2]
    rw [hsum_comm (choices ls) (choices rs)]
    congr 1; apply List.map_congr_left; intro j _
    congr 1; apply List.map_congr_left; intro i _
    rw [hpair, Nat.add_comm i.1 j.1]
  have hdoubles :
      linear f (toSum24 ((doublesJ ls rs).flatMap expandMonJ)) =
      linear (fun d k => f d ⟨k.u, k.s, k.v⟩) (toSum24 ((doublesJ rs ls).flatMap expandMonJ)) := by
    have hempty : ∀ l r : List ℕ, l.length ≠ 2 ∨ r.length ≠ 2 → doublesJ l r = [] := by
      intro l r h
      rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
        simp_all [doublesJ]
    cases ls with
    | nil => rw [hempty _ _ (by simp), hempty _ _ (by simp)]; rfl
    | cons i ls1 => cases ls1 with
      | nil => rw [hempty _ _ (by simp), hempty _ _ (by simp)]; rfl
      | cons j ls2 => cases ls2 with
        | cons _ _ => rw [hempty _ _ (by simp), hempty _ _ (by simp)]; rfl
        | nil => cases rs with
          | nil => rw [hempty _ _ (by simp), hempty _ _ (by simp)]; rfl
          | cons k rs1 => cases rs1 with
            | nil => rw [hempty _ _ (by simp), hempty _ _ (by simp)]; rfl
            | cons n rs2 => cases rs2 with
              | cons _ _ => rw [hempty _ _ (by simp), hempty _ _ (by simp)]; rfl
              | nil =>
                simp only [doublesJ]
                rw [hflat, hflat]
                have ha := hpair (((i + k + 1).factorial * (j + n + 1).factorial : ℕ) : ℤ)
                  (-((i + k + 2 : ℕ) : ℤ) + -((j + n + 2 : ℕ) : ℤ)) [] []
                have hb := hpair (((i + n + 1).factorial * (j + k + 1).factorial : ℕ) : ℤ)
                  (-((i + n + 2 : ℕ) : ℤ) + -((j + k + 2 : ℕ) : ℤ)) [] []
                rw [ha, hb]
                have h1 : (i + k + 1).factorial * (j + n + 1).factorial = (k + i + 1).factorial * (n + j + 1).factorial := by
                  rw [Nat.add_comm i k, Nat.add_comm j n]
                have h2 : (-((i + k + 2 : ℕ) : ℤ) + -((j + n + 2 : ℕ) : ℤ)) = (-((k + i + 2 : ℕ) : ℤ) + -((n + j + 2 : ℕ) : ℤ)) := by
                  omega
                have h3 : (i + n + 1).factorial * (j + k + 1).factorial = (k + j + 1).factorial * (n + i + 1).factorial := by
                  rw [Nat.mul_comm, Nat.add_comm j k, Nat.add_comm i n]
                have h4 : (-((i + n + 2 : ℕ) : ℤ) + -((j + k + 2 : ℕ) : ℤ)) = (-((k + j + 2 : ℕ) : ℤ) + -((n + i + 2 : ℕ) : ℤ)) := by
                  omega
                rw [h1, h2, h3, h4]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hpair 1 0 ls rs) hsingles) hdoubles

private theorem betaValue_symm (m n : ℕ) (a b : ℤ) (c : ℕ) (θ : ℚ) :
    betaValue m n b a c θ = betaValue n m a b c θ := by
  unfold betaValue
  by_cases h : (m : ℤ) - b < 0 ∨ (n : ℤ) - a < 0
  · have h' : (n : ℤ) - a < 0 ∨ (m : ℤ) - b < 0 := h.symm
    simp only [h, h', ite_true]
  · have h' : ¬ ((n : ℤ) - a < 0 ∨ (m : ℤ) - b < 0) := fun x => h x.symm
    simp only [h, h', ite_false]
    rw [Nat.add_comm ((m : ℤ) - b).toNat ((n : ℤ) - a).toNat,
      show (c : ℤ) - b - a = (c : ℤ) - a - b by omega]
    ring

private theorem price_symm (m n : ℕ) (θ : ℚ) (k : Index) :
    price m n θ ⟨k.u, k.s, k.v⟩ = price n m θ k := by
  unfold price evalTerm
  dsimp only
  split
  · rw [betaValue_symm]
  · congr 1
    set N := k.v.toNat
    have hrev : ∀ (f : ℕ → ℚ), ((List.range (N + 1)).map f).sum =
        ((List.range (N + 1)).map fun j => f (N - j)).sum := by
      intro f
      have : (List.range (N + 1)).reverse = (List.range (N + 1)).map (fun j => N - j) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
          omega
      rw [← List.sum_reverse, ← List.map_reverse, this, List.map_map]; rfl
    rw [hrev]
    congr 1; apply List.map_congr_left; intro j hj
    have hjN : j ≤ N := by simp only [List.mem_range] at hj; omega
    rw [Nat.choose_symm hjN, Nat.sub_sub_self hjN, betaValue_symm]

theorem gram_symm (ls rs : List ℕ) (m n : ℕ) (θ : ℚ) :
    gram ls m rs n θ = gram rs n ls m θ := by
  have hlin : ∀ l r a b, gram l a r b θ = linear (fun _ => price a b θ) (terms l r) := by
    intro l r a b
    rw [← compact_correct]
    have hfold : ∀ (ts : Sum) (acc : Coeffs),
        (ts.foldl accumulate acc).pair (price a b θ) = acc.pair (price a b θ) + linear (fun _ => price a b θ) ts := by
      intro ts; induction ts with
      | nil => intro acc; simp [linear]
      | cons t ts ih =>
        intro acc
        change (ts.foldl accumulate (accumulate acc t)).pair (price a b θ) = _
        rw [ih]
        by_cases hz : t.coeff = 0
        · simp [accumulate, hz, linear]
        · simp [accumulate, hz, pair_add, linear, add_assoc]
    simpa [compact, Coeffs.pair] using hfold (terms l r) .empty
  rw [hlin, hlin]
  have hfl : ∀ (f : Test) (p : Sum), linear f (p.map flipTerm) = linear (fun d k => f d ⟨k.u, k.s, k.v⟩) p := by
    intro f p; simp [linear, List.map_map, Function.comp_def, flipTerm, idx]
  have hterms : Same (terms ls rs) ((terms rs ls).map flipTerm) := by
    intro f
    unfold terms
    simp only [List.map_append, lin_append]
    have hff : ((sumI ls rs).map flipTerm).map flipTerm = sumI ls rs := by
      simp [List.map_map, Function.comp_def, flipTerm]
    change linear f (sumI ls rs) + linear f ((sumI rs ls).map flipTerm) + linear f (sumJ ls rs) =
      linear f ((sumI rs ls).map flipTerm) + linear f (((sumI ls rs).map flipTerm).map flipTerm) +
      linear f ((sumJ rs ls).map flipTerm)
    rw [hff, sumJ_flip ls rs f]
    ring
  rw [hterms, hfl]
  have hp : (fun (_ : ℕ) (k : Index) => price m n θ ⟨k.u, k.s, k.v⟩) = fun _ => price n m θ := by
    funext _ k; exact price_symm m n θ k
  rw [hp]

theorem gramAt_symm (i j : Fin 146) :
    FrontierDetectors.gramAt i j = FrontierDetectors.gramAt j i :=
  gram_symm _ _ _ _ _

#print axioms gram_eq_profileTerms24
#print axioms gramAt_symm
end FrontierGFastStencil
