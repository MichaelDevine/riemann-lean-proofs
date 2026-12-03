/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Pre-evaluated 24x integer shift stencils (22 I-stencils, 10 J-stencils) for the marked
   detector Gram kernel, kernel-verified against FortyBoxGram.sumI / sumJ.
   Authoring model: Gemini 4 Neon (neon-gram). -/
import FrontierGramAlgebra
import Frontier318CheckRows

namespace FrontierGFastStencil
open FortyBoxGram FrontierGramCollect

/-- A 24x-scaled integer stencil term: `(w24, s, u)` represents `(w24 / 24) * S^s * U^u * (S+U)^(-1)`. -/
abbrev StTerm := ℤ × ℤ × ℤ

/-- The 22 exact I-stencils scaled by 24, indexed by `(dl, dr)` with `dr` sorted, `dr.length ≤ 2`, `dl + dr.sum ≤ 4`. -/
def stencilI24 : ℕ → List ℕ → List StTerm
  | 0, []     => [(24, 0, -1), (-8, 0, 1), (12, 1, -1), (4, 1, 0), (-3, 1, 1)]
  | 0, [1]    => [(-24, 0, -1), (-48, 0, 0), (-24, 1, -1), (-36, 1, 0), (-4, 1, 1)]
  | 0, [2]    => [(48, 0, 0), (-24, 1, -1), (24, 1, 0), (12, 1, 1)]
  | 0, [3]    => [(-24, 0, 1), (48, 1, 0)]
  | 0, [4]    => [(-24, 1, 1)]
  | 0, [1, 1] => [(96, 0, 0), (48, 0, 1), (24, 1, -1), (72, 1, 0), (36, 1, 1)]
  | 0, [1, 2] => [(-48, 0, 1), (24, 1, 0), (-24, 1, 1)]
  | 0, [1, 3] => [(-48, 1, 1)]
  | 0, [2, 2] => [(24, 1, 1)]
  | 1, []     => [(-24, 0, -1), (24, 0, 0), (12, 0, 1), (-24, 1, -1), (8, 1, 1)]
  | 1, [1]    => [(24, 0, 0), (-24, 0, 1), (24, 1, -1), (48, 1, 0)]
  | 1, [2]    => [(24, 0, 1), (-48, 1, 0)]
  | 1, [3]    => [(24, 1, 1)]
  | 1, [1, 1] => [(-24, 0, 1), (-96, 1, 0), (-48, 1, 1)]
  | 1, [1, 2] => [(48, 1, 1)]
  | 2, []     => [(-48, 0, 0), (24, 1, -1), (-24, 1, 0), (-12, 1, 1)]
  | 2, [1]    => [(48, 0, 1), (-24, 1, 0), (24, 1, 1)]
  | 2, [2]    => [(-24, 1, 1)]
  | 2, [1, 1] => [(24, 1, 1)]
  | 3, []     => [(-24, 0, 1), (48, 1, 0)]
  | 3, [1]    => [(-48, 1, 1)]
  | 4, []     => [(24, 1, 1)]
  | _, _      => []

/-- The 10 exact J-stencils scaled by 24, indexed by `(dl, dr)` with `dl + dr ≤ 3`. -/
def stencilJ24 : ℕ → ℕ → List StTerm
  | 0, 0 => [(24, 0, 0), (12, 0, 1), (12, 1, 0), (8, 1, 1)]
  | 0, 1 => [(-24, 0, 0), (-24, 0, 1), (-12, 1, 1)]
  | 0, 2 => [(24, 0, 1), (-24, 1, 0)]
  | 0, 3 => [(24, 1, 1)]
  | 1, 0 => [(-24, 0, 0), (-24, 1, 0), (-12, 1, 1)]
  | 1, 1 => [(24, 0, 1), (24, 1, 0), (24, 1, 1)]
  | 1, 2 => [(-24, 1, 1)]
  | 2, 0 => [(-24, 0, 1), (24, 1, 0)]
  | 2, 1 => [(-24, 1, 1)]
  | 3, 0 => [(24, 1, 1)]
  | _, _ => []

def ofSt24 (st : List StTerm) : Sum :=
  st.map fun t => ⟨(t.1 : ℚ) / 24, 0, t.2.1, t.2.2, -1⟩

def validIKeys : List (ℕ × List ℕ) :=
  [(0, []), (0, [1]), (0, [2]), (0, [3]), (0, [4]), (0, [1, 1]), (0, [1, 2]), (0, [1, 3]), (0, [2, 2]),
   (1, []), (1, [1]), (1, [2]), (1, [3]), (1, [1, 1]), (1, [1, 2]),
   (2, []), (2, [1]), (2, [2]), (2, [1, 1]),
   (3, []), (3, [1]),
   (4, [])]

def validJKeys : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)]

def iOp (a b c k : ℤ) (p : Sum) : Sum :=
  let base := times (linearShift true b) (times (linearShift false a) (linearShift false c))
  let pref := atom ((b : ℚ) / ((a + b : ℤ) * (b + c : ℤ) : ℤ)) 0 0 (-1) (-1)
  expCoeff k 4 (times (times pref base) p)

def jOp (a b k : ℤ) (p : Sum) : Sum :=
  let base := times (linearShift true b) (linearShift false a)
  let pref := atom ((1 : ℚ) / (a + b : ℤ)) 0 0 0 (-1)
  expCoeff k 3 (times (times pref base) p)

def sumIOp (F : ℤ → ℤ → ℤ → Sum) : Sum :=
  nodes.flatMap fun da => nodes.flatMap fun db => nodes.flatMap fun dc =>
    let a : ℤ := 1 + (da : ℤ)
    let b : ℤ := 4 + (db : ℤ)
    let c : ℤ := 8 + (dc : ℤ)
    scale ((-1 : ℚ) ^ (3 - da - db - dc))
      (iOp a b c 0 (F a b c) ++ iOp (-b) (-a) c (-a - b) (F (-b) (-a) c) ++
       iOp a (-c) (-b) (-b - c) (F a (-c) (-b)))

def sumJOp (F : ℤ → ℤ → Sum) : Sum :=
  nodes.flatMap fun da => nodes.flatMap fun db =>
    let a : ℤ := 1 + (da : ℤ)
    let b : ℤ := 4 + (db : ℤ)
    scale ((-1 : ℚ) ^ (2 - da - db))
      (jOp a b 0 (F a b) ++ jOp (-b) (-a) (-a - b) (F (-b) (-a)))

def monoI (a b c : ℤ) (dl : ℕ) (dr : List ℕ) : Sum :=
  atom ((-b : ℚ) ^ dl * (dr.map fun k => (-a : ℚ) ^ k + (-c : ℚ) ^ k).prod) (dl + dr.sum) 0 0 0

def monoJ (a b : ℤ) (dl dr : ℕ) : Sum :=
  atom ((-b : ℚ) ^ dl * (-a : ℚ) ^ dr) (dl + dr) 0 0 0

def rawStI (dl : ℕ) (dr : List ℕ) : Sum := sumIOp (fun a b c => monoI a b c dl dr)
def rawStJ (dl dr : ℕ) : Sum := sumJOp (fun a b => monoJ a b dl dr)

def eqTerm (x y : Term) : Bool :=
  decide (x.coeff = y.coeff ∧ x.degree = y.degree ∧ x.s = y.s ∧ x.u = y.u ∧ x.v = y.v)

theorem eqTerm_eq {x y : Term} (h : eqTerm x y = true) : x = y := by
  cases x; cases y
  simp only [eqTerm, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

def eqSum : Sum → Sum → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqTerm x y && eqSum xs ys
  | _, _ => false

theorem eqSum_eq {xs ys : Sum} (h : eqSum xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqSum] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqSum] at h
    | cons y ys =>
      simp only [eqSum, Bool.and_eq_true] at h
      rw [eqTerm_eq h.1, ih h.2]

theorem same_symm {a b : Sum} (h : Same a b) : Same b a := fun f => (h f).symm

def checkStI (k : ℕ) : Bool :=
  match validIKeys[k]? with
  | some (dl, dr) => eqSum (norm (rawStI dl dr)) (norm (ofSt24 (stencilI24 dl dr)))
  | none => true

def checkStJ (k : ℕ) : Bool :=
  match validJKeys[k]? with
  | some (dl, dr) => eqSum (norm (rawStJ dl dr)) (norm (ofSt24 (stencilJ24 dl dr)))
  | none => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows stIChecks 22 checkStI

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows stJChecks 10 checkStJ

theorem stencilI_sound {dl : ℕ} {dr : List ℕ} (h : (dl, dr) ∈ validIKeys) :
    Same (rawStI dl dr) (ofSt24 (stencilI24 dl dr)) := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h
  have hc := Frontier318Product.all_get stIChecks (show k < 22 by simpa [validIKeys] using hk)
  simp only [checkStI, List.getElem?_eq_getElem hk, heq] at hc
  have hn := eqSum_eq hc
  exact same_trans (same_symm (norm_sound _)) (hn ▸ norm_sound _)

theorem stencilJ_sound {dl dr : ℕ} (h : (dl, dr) ∈ validJKeys) :
    Same (rawStJ dl dr) (ofSt24 (stencilJ24 dl dr)) := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h
  have hc := Frontier318Product.all_get stJChecks (show k < 10 by simpa [validJKeys] using hk)
  simp only [checkStJ, List.getElem?_eq_getElem hk, heq] at hc
  have hn := eqSum_eq hc
  exact same_trans (same_symm (norm_sound _)) (hn ▸ norm_sound _)

def flipTerm (t : Term) : Term := { t with s := t.u, u := t.s }

private theorem jStencil_flip_check :
    validJKeys.all (fun p =>
      eqSum (norm (ofSt24 (stencilJ24 p.1 p.2)))
            (norm ((ofSt24 (stencilJ24 p.2 p.1)).map flipTerm))) = true := by
  decide +kernel

theorem stencilJ_flip {dl dr : ℕ} (h : (dl, dr) ∈ validJKeys) :
    Same (ofSt24 (stencilJ24 dl dr)) ((ofSt24 (stencilJ24 dr dl)).map flipTerm) := by
  have hc := List.all_eq_true.mp jStencil_flip_check (dl, dr) h
  have hn := eqSum_eq hc
  exact same_trans (same_symm (norm_sound _)) (hn ▸ norm_sound _)

#print axioms stencilI_sound
#print axioms stencilJ_sound
#print axioms stencilJ_flip
end FrontierGFastStencil
