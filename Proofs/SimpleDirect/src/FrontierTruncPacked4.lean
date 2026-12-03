/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker-packed evaluation of the truncated corner integrals of the ten-bin mixed table.
   A corner with endpoint numerator `s` (endpoint `s/10`) and degree `n` is the monomial `z^(8n+s)`.
   Each letter's face becomes one packed integer (a checked literal table); the corner sum of a profile
   is the product of its letters' packed faces, and the truncated-kernel pairing is one more product
   with a packed reversed weight vector, read off as a single radix digit.  `trunc_packed` is exact.
   Apache-2.0.  Authoring model: Claude Opus 5.5 (C1). -/
import FrontierMixedTable
import Frontier318Packed
import Frontier318Materialize
import Frontier318CheckRows
namespace FrontierTruncPacked4
open FrontierMixedTable FrontierWords Frontier318Product

/-! ### Constants -/

/-- Radix bits. -/
abbrev bits : ℕ := 256
/-- Degree cap: every corner degree is at most `capM`. -/
abbrev capM : ℕ := 19
/-- Read position `8 * capM + 7`. -/
abbrev readT : ℕ := 179
/-- Radix digits of the final product (exponents are at most `2 * readT`). -/
abbrev digits : ℕ := 360

/-! ### Exact integer faces -/

def Dc (c : ℕ) : ℕ := if c % 2 = 0 then 1 else 3 * (2 * (c / 2) + 1)
def binom (p i : ℕ) : ℕ := if i ≤ p then p.factorial / (i.factorial * (p - i).factorial) else 0
def P0 (c h : ℕ) : ℤ :=
  if c % 2 = 0 then 1 else ((3 * (2 * (c / 2) + 1) * h : ℕ) : ℤ) - ((3 * (c / 2) + 2 : ℕ) : ℤ)
def Q1 (c : ℕ) : ℤ := if c % 2 = 0 then 0 else ((10 * Dc c : ℕ) : ℤ)
/-- `Dc c * 10^p * coef c p h i`, in closed integer form. -/
def coefI (c p h i : ℕ) : ℤ :=
  P0 c h * ((binom p i * (c / 2 + h) ^ (p - i) * 10 ^ i : ℕ) : ℤ) +
    (if 0 < i then Q1 c * ((binom p (i - 1) * (c / 2 + h) ^ (p - (i - 1)) * 10 ^ (i - 1) : ℕ) : ℤ)
     else 0)

theorem Dc_pos (c : ℕ) : 0 < Dc c := by
  unfold Dc; split_ifs <;> omega

theorem tr_eq (p i m : ℕ) :
    (((binom p i * m ^ (p - i) * 10 ^ i : ℕ) : ℤ) : ℚ) =
      (10 : ℚ) ^ p * FrontierMixedTable.translate p ((m : ℚ) / 10) i := by
  unfold binom FrontierMixedTable.translate
  by_cases h : i ≤ p
  · rw [if_pos h, if_pos h, ← Nat.choose_eq_factorial_div_factorial h]
    have e : (10 : ℚ) ^ p = 10 ^ (p - i) * 10 ^ i := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [e, div_pow]
    push_cast
    field_simp
    try ring
  · rw [if_neg h, if_neg h]
    simp

theorem P0_eq (c h : ℕ) : ((P0 c h : ℤ) : ℚ) = (Dc c : ℚ) * poly0 c h := by
  unfold P0 Dc poly0 center
  by_cases hc : c % 2 = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    generalize c / 2 = b
    have : (3 * (2 * (b : ℚ) + 1)) ≠ 0 := by positivity
    push_cast
    field_simp
    try ring

theorem Q1_eq (c : ℕ) : ((Q1 c : ℤ) : ℚ) = (Dc c : ℚ) * poly1 c := by
  unfold Q1 poly1
  by_cases hc : c % 2 = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    push_cast
    ring

theorem coefI_eq (c p h i : ℕ) : ((coefI c p h i : ℤ) : ℚ) = (Dc c : ℚ) * 10 ^ p * coef c p h i := by
  have t0 := tr_eq p i (c / 2 + h)
  have t1 := tr_eq p (i - 1) (c / 2 + h)
  have e : ep c h = (((c / 2 + h : ℕ) : ℚ)) / 10 := rfl
  unfold coefI coef
  rw [e, Int.cast_add, Int.cast_mul, P0_eq, t0]
  by_cases hi : 0 < i
  · rw [if_pos hi, if_pos hi, Int.cast_mul, Q1_eq, t1]
    ring
  · rw [if_neg hi, if_neg hi, Int.cast_zero]
    ring

/-! ### Integer corners -/

/-- Integer face monomials `(endpoint numerator, degree index, value)`. -/
def faceI (x : WP) : List (ℕ × ℕ × ℤ) :=
  [0, 1].flatMap fun h => (List.range (x.2 + 2)).map fun i =>
    (x.1 / 2 + h, i, (-1 : ℤ) ^ h * coefI x.1 x.2 h i * (i.factorial : ℤ))

def Dl (x : WP) : ℕ := Dc x.1 * 10 ^ x.2

theorem Dl_pos (x : WP) : 0 < Dl x := Nat.mul_pos (Dc_pos _) (pow_pos (by norm_num) _)

def castC (d : ℕ) (m : ℕ × ℕ × ℤ) : ℚ × ℕ × ℚ := ((m.1 : ℚ) / 10, m.2.1, (m.2.2 : ℚ) / d)

theorem map_flatMap' {α β γ : Type} (L : List α) (g : α → List β) (f : β → γ) :
    (L.flatMap g).map f = L.flatMap (fun a => (g a).map f) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem flatMap_map' {α β γ : Type} (L : List α) (f : α → β) (g : β → List γ) :
    (L.map f).flatMap g = L.flatMap (fun a => g (f a)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem flatMap_congr' {α β : Type} (L : List α) (f g : α → List β) (h : ∀ a ∈ L, f a = g a) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem face_val (x : WP) (h i : ℕ) :
    (-1 : ℚ) ^ h * coef x.1 x.2 h i * (i.factorial : ℚ) =
      ((((-1 : ℤ) ^ h * coefI x.1 x.2 h i * (i.factorial : ℤ) : ℤ)) : ℚ) / (Dl x : ℚ) := by
  have hD : (Dl x : ℚ) ≠ 0 := by exact_mod_cast (Dl_pos x).ne'
  rw [eq_div_iff hD]
  push_cast
  rw [coefI_eq]
  unfold Dl
  push_cast
  ring

theorem face_cast (x : WP) : face x = (faceI x).map (castC (Dl x)) := by
  unfold face faceI
  rw [map_flatMap']
  apply flatMap_congr'
  intro h _
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, castC]
  rw [face_val]
  rfl

def den : List WP → ℕ
  | [] => 1
  | x :: xs => Dl x * den xs

theorem den_pos : ∀ ws : List WP, 0 < den ws
  | [] => Nat.one_pos
  | x :: xs => Nat.mul_pos (Dl_pos x) (den_pos xs)

def combI (a b : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ := (a.1 + b.1, a.2.1 + 1 + b.2.1, a.2.2 * b.2.2)

def cornersI : List WP → List (ℕ × ℕ × ℤ)
  | [] => [(0, 0, 1)]
  | x :: xs => (faceI x).flatMap fun a => (cornersI xs).map (combI a)

theorem corners_cast : ∀ ws : List WP, corners ws = (cornersI ws).map (castC (den ws))
  | [] => by simp [corners, cornersI, castC, den]
  | x :: xs => by
    simp only [corners, cornersI]
    rw [face_cast, corners_cast xs, flatMap_map', map_flatMap']
    apply flatMap_congr'
    intro a _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply, castC, combI, den]
    push_cast
    congr 1
    · ring
    · congr 1
      ring

theorem faceI_bound (x : WP) (a : ℕ × ℕ × ℤ) (ha : a ∈ faceI x) :
    a.1 ≤ x.1 / 2 + 1 ∧ a.2.1 + 1 ≤ x.2 + 2 := by
  simp only [faceI, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨h, hh, i, hi, rfl⟩ := ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl <;> simp <;> omega

theorem cornersI_bound : ∀ (ws : List WP) (m : ℕ × ℕ × ℤ), m ∈ cornersI ws →
    m.1 ≤ (ws.map fun x => x.1 / 2 + 1).sum ∧ m.2.1 ≤ (ws.map fun x => x.2 + 2).sum
  | [], m, hm => by
    simp only [cornersI, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    simp
  | x :: xs, m, hm => by
    simp only [cornersI, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    have hb' := cornersI_bound xs b hb
    have ha' := faceI_bound x a ha
    simp only [combI, List.map_cons, List.sum_cons]
    omega

/-! ### The truncated kernel as integer weights -/

def tf (j : ℕ) (a : ℚ × ℕ × ℚ) : ℚ :=
  if a.1 ≤ 1 / 2 then a.2.2 * 2 ^ j * (j.factorial : ℚ) * (1 / 2 - a.1) ^ (j + a.2.1) / (j + a.2.1).factorial
  else 0

theorem trunc_tf (ws : List WP) (j : ℕ) : trunc ws j = ((corners ws).map (tf j)).sum := rfl

/-- Integer weight of endpoint numerator `s` and degree `n` (valid for `n ≤ capM`). -/
def wI (j s n : ℕ) : ℤ :=
  if s ≤ 5 then (((5 - s) ^ (j + n) * 10 ^ (capM - n) * (j + capM).descFactorial (capM - n) : ℕ) : ℤ)
  else 0

theorem term_eq (j d : ℕ) (hd : 0 < d) (m : ℕ × ℕ × ℤ) (hn : m.2.1 ≤ capM) :
    tf j (castC d m) = (2 ^ j * j.factorial : ℚ) / (d * 10 ^ (j + capM) * (j + capM).factorial) *
      (((wI j m.1 m.2.1 * m.2.2 : ℤ)) : ℚ) := by
  obtain ⟨s, n, v⟩ := m
  simp only at hn
  show (if (s : ℚ) / 10 ≤ 1 / 2 then ((v : ℚ) / d) * 2 ^ j * (j.factorial : ℚ) *
      (1 / 2 - (s : ℚ) / 10) ^ (j + n) / ((j + n).factorial : ℚ) else 0) =
    (2 ^ j * j.factorial : ℚ) / (d * 10 ^ (j + capM) * (j + capM).factorial) * (((wI j s n * v : ℤ)) : ℚ)
  unfold wI
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hs : s ≤ 5
  · have hq : (s : ℚ) / 10 ≤ 1 / 2 := by
      have : (s : ℚ) ≤ 5 := by exact_mod_cast hs
      linarith
    rw [if_pos hq, if_pos hs]
    have hsub : (1 / 2 - (s : ℚ) / 10) = ((5 - s : ℕ) : ℚ) / 10 := by
      rw [Nat.cast_sub hs]; push_cast; ring
    have hdesc : 0 < (j + capM).descFactorial (capM - n) := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [Nat.descFactorial_eq_zero_iff_lt] at h0
      omega
    have hf : ((j + n).factorial : ℚ) * ((j + capM).descFactorial (capM - n) : ℚ) =
        ((j + capM).factorial : ℚ) := by
      have := Nat.factorial_mul_descFactorial (show capM - n ≤ j + capM by omega)
      rw [show j + capM - (capM - n) = j + n by omega] at this
      exact_mod_cast this
    have hp : (10 : ℚ) ^ (j + capM) = 10 ^ (j + n) * 10 ^ (capM - n) := by
      rw [← pow_add]; congr 1; omega
    have h1 : ((j + n).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : ((j + capM).descFactorial (capM - n) : ℚ) ≠ 0 := by exact_mod_cast hdesc.ne'
    rw [hsub, ← hf, hp, div_pow]
    push_cast
    field_simp
    try ring
  · have hq : ¬ ((s : ℚ) / 10 ≤ 1 / 2) := by
      have : (6 : ℚ) ≤ s := by exact_mod_cast (show 6 ≤ s by omega)
      intro h; linarith
    rw [if_neg hq, if_neg hs, zero_mul, Int.cast_zero, mul_zero]

theorem cast_sum' {α : Type} (L : List α) (f : α → ℤ) :
    (((L.map f).sum : ℤ) : ℚ) = (L.map fun a => ((f a : ℤ) : ℚ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem sum_map_mul_left' {β : Type} (L : List β) (f : β → ℚ) (r : ℚ) :
    (L.map fun b => r * f b).sum = r * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [ih, mul_add]

theorem trunc_sum (ws : List WP) (j : ℕ) (hn : ∀ m ∈ cornersI ws, m.2.1 ≤ capM) :
    trunc ws j = (2 ^ j * j.factorial : ℚ) / (den ws * 10 ^ (j + capM) * (j + capM).factorial) *
      ((((cornersI ws).map fun m => wI j m.1 m.2.1 * m.2.2).sum : ℤ) : ℚ) := by
  rw [trunc_tf, corners_cast, List.map_map, cast_sum', ← sum_map_mul_left']
  congr 1
  apply List.map_congr_left
  intro m hm
  exact term_eq j (den ws) (den_pos ws) m (hn m hm)

/-! ### Monomial lists and radix packing -/

def packL (L : List (ℕ × ℤ)) : ℤ := (L.map fun m => m.2 * ((2 ^ (bits * m.1) : ℕ) : ℤ)).sum
def coeffL (L : List (ℕ × ℤ)) (t : ℕ) : ℤ := (L.map fun m => if m.1 = t then m.2 else 0).sum
def l1L (L : List (ℕ × ℤ)) : ℕ := (L.map fun m => m.2.natAbs).sum
def mulL (L1 L2 : List (ℕ × ℤ)) : List (ℕ × ℤ) := L1.flatMap fun a => L2.map fun b => (a.1 + b.1, a.2 * b.2)

@[simp] theorem packL_nil : packL [] = 0 := rfl
theorem packL_cons (m : ℕ × ℤ) (L : List (ℕ × ℤ)) :
    packL (m :: L) = m.2 * ((2 ^ (bits * m.1) : ℕ) : ℤ) + packL L := by simp [packL]
theorem packL_append (L1 L2 : List (ℕ × ℤ)) : packL (L1 ++ L2) = packL L1 + packL L2 := by
  simp [packL]
@[simp] theorem l1L_nil : l1L [] = 0 := rfl
theorem l1L_cons (m : ℕ × ℤ) (L : List (ℕ × ℤ)) : l1L (m :: L) = m.2.natAbs + l1L L := by simp [l1L]
theorem l1L_append (L1 L2 : List (ℕ × ℤ)) : l1L (L1 ++ L2) = l1L L1 + l1L L2 := by simp [l1L]
theorem coeffL_cons (m : ℕ × ℤ) (L : List (ℕ × ℤ)) (t : ℕ) :
    coeffL (m :: L) t = (if m.1 = t then m.2 else 0) + coeffL L t := by simp [coeffL]
theorem coeffL_append (L1 L2 : List (ℕ × ℤ)) (t : ℕ) :
    coeffL (L1 ++ L2) t = coeffL L1 t + coeffL L2 t := by simp [coeffL]
theorem mulL_cons (a : ℕ × ℤ) (L L2 : List (ℕ × ℤ)) :
    mulL (a :: L) L2 = L2.map (fun b => (a.1 + b.1, a.2 * b.2)) ++ mulL L L2 := by
  simp [mulL]

theorem packL_map_mul (a : ℕ × ℤ) (L2 : List (ℕ × ℤ)) :
    packL (L2.map fun b => (a.1 + b.1, a.2 * b.2)) = a.2 * ((2 ^ (bits * a.1) : ℕ) : ℤ) * packL L2 := by
  induction L2 with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, packL_cons, packL_cons, ih]
    simp only [Nat.mul_add, pow_add, Nat.cast_mul]
    ring

theorem packL_mul (L1 L2 : List (ℕ × ℤ)) : packL (mulL L1 L2) = packL L1 * packL L2 := by
  induction L1 with
  | nil => simp [mulL]
  | cons a L ih =>
    rw [mulL_cons, packL_append, packL_map_mul, ih, packL_cons]
    ring

theorem l1L_map_mul (a : ℕ × ℤ) (L2 : List (ℕ × ℤ)) :
    l1L (L2.map fun b => (a.1 + b.1, a.2 * b.2)) = a.2.natAbs * l1L L2 := by
  induction L2 with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, l1L_cons, l1L_cons, ih, Int.natAbs_mul]
    ring

theorem l1L_mul (L1 L2 : List (ℕ × ℤ)) : l1L (mulL L1 L2) = l1L L1 * l1L L2 := by
  induction L1 with
  | nil => simp [mulL]
  | cons a L ih =>
    rw [mulL_cons, l1L_append, l1L_map_mul, ih, l1L_cons]
    ring

theorem abs_add_two (x y : ℤ) (a b : ℤ) (hx : |x| ≤ a) (hy : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le x y).trans (add_le_add hx hy)

theorem coeffL_abs (L : List (ℕ × ℤ)) (t : ℕ) : |coeffL L t| ≤ (l1L L : ℤ) := by
  induction L with
  | nil => simp [coeffL]
  | cons m L ih =>
    rw [coeffL_cons, l1L_cons]
    push_cast
    apply abs_add_two _ _ _ _ _ ih
    split_ifs <;> simp

theorem packL_encode (L : List (ℕ × ℤ)) (w : ℕ) (hL : ∀ m ∈ L, m.1 < w) :
    packL L = Frontier318Packed.encode (2 ^ bits) (coeffL L) w := by
  induction L with
  | nil => simp [coeffL, Frontier318Packed.encode]
  | cons m L ih =>
    have hm : m.1 < w := hL m (by simp)
    rw [packL_cons, ih (fun m' h' => hL m' (by simp [h']))]
    have e : coeffL (m :: L) = fun t => (if m.1 = t then m.2 else 0) + coeffL L t := by
      funext t; exact coeffL_cons m L t
    rw [e]
    unfold Frontier318Packed.encode
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hm)]
    push_cast
    rw [pow_mul]

/-! ### Profiles as monomial lists -/

def ex (m : ℕ × ℕ × ℤ) : ℕ := 9 * m.2.1 + m.1
def cmono (ws : List WP) : List (ℕ × ℤ) := (cornersI ws).map fun m => (ex m, m.2.2)
def fmono (x : WP) : List (ℕ × ℤ) := (faceI x).map fun a => (9 * (a.2.1 + 1) + a.1, a.2.2)

theorem cmono_cons (x : WP) (xs : List WP) : cmono (x :: xs) = mulL (fmono x) (cmono xs) := by
  unfold cmono fmono mulL
  simp only [cornersI]
  rw [map_flatMap', flatMap_map']
  apply flatMap_congr'
  intro a _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, ex, combI]
  congr 1
  omega

theorem packL_cmono : ∀ ws : List WP, packL (cmono ws) = (ws.map fun x => packL (fmono x)).prod
  | [] => by simp [cmono, cornersI, ex, packL]
  | x :: xs => by rw [cmono_cons, packL_mul, packL_cmono xs, List.map_cons, List.prod_cons]

theorem l1L_cmono : ∀ ws : List WP, l1L (cmono ws) = (ws.map fun x => l1L (fmono x)).prod
  | [] => by simp [cmono, cornersI, ex, l1L]
  | x :: xs => by rw [cmono_cons, l1L_mul, l1L_cmono xs, List.map_cons, List.prod_cons]

/-! ### Reversed weights and the single digit -/

def wt (j t : ℕ) : ℤ := wI j (t % 9) (t / 9)
def wmono (j : ℕ) : List (ℕ × ℤ) := (List.range (readT + 1)).map fun t => (readT - t, wt j t)

theorem sum_range_ite (N e : ℕ) (f : ℕ → ℤ) (he : e < N) :
    ((List.range N).map fun t => if t = e then f t else 0).sum = f e := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : e < N
    · rw [ih h]
      simp [show N ≠ e by omega]
    · have hN : e = N := by omega
      subst hN
      have h0 : ((List.range e).map fun t => if t = e then f t else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        simp [show t ≠ e by omega]
      rw [h0]
      simp

theorem coeffL_wrow (j e : ℕ) (v : ℤ) (he : e ≤ readT) :
    coeffL ((wmono j).map fun b => (e + b.1, v * b.2)) readT = v * wt j e := by
  unfold coeffL wmono
  rw [List.map_map, List.map_map]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (sum_range_ite (readT + 1) e (fun t => v * wt j t) (by omega))
  intro t ht
  rw [List.mem_range] at ht
  simp only [Function.comp_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

theorem coeffL_mulL (C W : List (ℕ × ℤ)) (t : ℕ) :
    coeffL (mulL C W) t = (C.map fun c => coeffL (W.map fun b => (c.1 + b.1, c.2 * b.2)) t).sum := by
  induction C with
  | nil => simp [mulL, coeffL]
  | cons c C ih => rw [mulL_cons, coeffL_append, ih, List.map_cons, List.sum_cons]

theorem read_eq (ws : List WP) (j : ℕ) (hb : ∀ m ∈ cornersI ws, m.1 ≤ 8 ∧ m.2.1 ≤ capM) :
    coeffL (mulL (cmono ws) (wmono j)) readT =
      ((cornersI ws).map fun m => wI j m.1 m.2.1 * m.2.2).sum := by
  rw [coeffL_mulL, cmono, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  have h := hb m hm
  simp only [Function.comp_apply]
  have hT : readT = 179 := rfl
  have hM : capM = 19 := rfl
  rw [coeffL_wrow j (ex m) m.2.2 (by unfold ex; omega)]
  unfold wt ex
  rw [show (9 * m.2.1 + m.1) % 9 = m.1 by omega, show (9 * m.2.1 + m.1) / 9 = m.2.1 by omega]
  ring

/-! ### Checked literal tables -/

abbrev Rows := Array (Array ℤ)
def getI (a : Rows) (i k : ℕ) : ℤ := (((a[i]?).getD #[])[k]?).getD 0

def faceRowsDef : Rows := Array.ofFn fun c : Fin 20 => Array.ofFn fun k : Fin 24 =>
  if k.val < 12 then packL (fmono (c.val, k.val)) else ((l1L (fmono (c.val, k.val - 12)) : ℕ) : ℤ)

set_option maxRecDepth 100000 in
frontier_trial faceLit := faceRowsDef

def fp (x : WP) : ℤ := getI faceLit x.1 x.2
def l1f (x : WP) : ℕ := (getI faceLit x.1 (12 + x.2)).toNat

def faceCheck (k : ℕ) : Bool :=
  decide (fp (k / 12, k % 12) = packL (fmono (k / 12, k % 12)) ∧
    l1f (k / 12, k % 12) = l1L (fmono (k / 12, k % 12)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows faceRows 240 faceCheck

theorem fp_eq (x : WP) (hx : x.1 < 20 ∧ x.2 < 12) : fp x = packL (fmono x) ∧ l1f x = l1L (fmono x) := by
  have h := all_get faceRows (show 12 * x.1 + x.2 < 240 by omega)
  have e1 : (12 * x.1 + x.2) / 12 = x.1 := by omega
  have e2 : (12 * x.1 + x.2) % 12 = x.2 := by omega
  simp only [faceCheck, e1, e2] at h
  exact of_decide_eq_true h

def wRowsDef : Rows := Array.ofFn fun j : Fin 19 =>
  #[packL (wmono j.val), ((2 ^ j.val * j.val.factorial : ℕ) : ℤ),
    ((10 ^ (j.val + capM) * (j.val + capM).factorial : ℕ) : ℤ), ((l1L (wmono j.val) : ℕ) : ℤ)]

set_option maxRecDepth 100000 in
frontier_trial wLit := wRowsDef

def wp (j : ℕ) : ℤ := getI wLit j 0
def numJ (j : ℕ) : ℤ := getI wLit j 1
def denJ (j : ℕ) : ℤ := getI wLit j 2
def l1w (j : ℕ) : ℕ := (getI wLit j 3).toNat

def wCheck (j : ℕ) : Bool :=
  decide (wp j = packL (wmono j) ∧ l1w j = l1L (wmono j) ∧ numJ j = ((2 ^ j * j.factorial : ℕ) : ℤ) ∧
    denJ j = ((10 ^ (j + capM) * (j + capM).factorial : ℕ) : ℤ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows wRows 19 wCheck

theorem w_eq (j : ℕ) (hj : j < 19) : wp j = packL (wmono j) ∧ l1w j = l1L (wmono j) ∧
    numJ j = ((2 ^ j * j.factorial : ℕ) : ℤ) ∧ denJ j = ((10 ^ (j + capM) * (j + capM).factorial : ℕ) : ℤ) :=
  of_decide_eq_true (all_get wRows hj)

/-! ### The packed evaluator -/

def bias : ℤ := ((2 ^ (bits - 1) : ℕ) : ℤ)
def onesN : ℕ := ((2 ^ bits) ^ digits - 1) / (2 ^ bits - 1)

theorem ones_eq : ((onesN : ℕ) : ℤ) = Frontier318Packed.encode (2 ^ bits) (fun _ => 1) digits := by
  unfold Frontier318Packed.encode onesN
  rw [← Nat.geomSum_eq (le_trans (le_of_eq (pow_one 2).symm)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) : 2 ≤ 2 ^ bits) digits]
  push_cast
  simp

/-- Packed corner product of a profile. -/
def gpack (ws : List WP) : ℤ := (ws.map fp).prod

/-- The radix digit read from a packed profile `G`. -/
def numOf (G : ℤ) (j : ℕ) : ℤ := Frontier318Packed.digit (G * wp j + bias * (onesN : ℤ)) bits readT bias

/-- Kernel-cheap packed value: `trunc ws j` up to the explicit scale of `trunc_packed`. -/
def truncNum (ws : List WP) (j : ℕ) : ℤ := numOf (gpack ws) j

/-- Profile side conditions of `trunc_packed` (independent of `j`), checked by evaluation. -/
def profOk (ws : List WP) : Bool :=
  ws.all (fun x => decide (x.1 < 20 ∧ x.2 < 12)) &&
    decide (ws.length ≤ 4 ∧ (ws.map fun x => x.1 / 2 + 1).sum ≤ 8 ∧ (ws.map fun x => x.2 + 2).sum ≤ capM)

/-- Packed-magnitude bound of a profile (independent of `j`). -/
def l1p (ws : List WP) : ℕ := (ws.map l1f).prod

/-- Per-key condition from the shared profile magnitude `L = l1p ws`. -/
def keyOk (L j : ℕ) : Bool := decide (j < 19) && decide (L * l1w j < 2 ^ (bits - 1))

/-- Side conditions of `trunc_packed`, checked by evaluation. -/
def truncOk (ws : List WP) (j : ℕ) : Bool := profOk ws && keyOk (l1p ws) j

theorem prod_le_pow' (L : List ℕ) (b : ℕ) (h : ∀ x ∈ L, x ≤ b) : L.prod ≤ b ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, List.length_cons, pow_succ]
    have ha := h a (by simp)
    have hL := ih (fun x hx => h x (by simp [hx]))
    calc a * L.prod ≤ b * b ^ L.length := Nat.mul_le_mul ha hL
      _ = b ^ L.length * b := Nat.mul_comm _ _

theorem trunc_packed (ws : List WP) (j : ℕ) (h : truncOk ws j = true) :
    trunc ws j = (truncNum ws j : ℚ) * (2 ^ j * j.factorial) /
      (den ws * 10 ^ (j + capM) * (j + capM).factorial) := by
  simp only [truncOk, profOk, keyOk, l1p, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hlen, hs, hn⟩, hj, hb⟩ := h
  have hfp : ∀ x ∈ ws, fp x = packL (fmono x) ∧ l1f x = l1L (fmono x) := fun x hx' => fp_eq x (hx x hx')
  have hg : gpack ws = packL (cmono ws) := by
    rw [packL_cmono, gpack]
    congr 1
    exact List.map_congr_left (fun x hx' => (hfp x hx').1)
  have hl : (ws.map l1f).prod = l1L (cmono ws) := by
    rw [l1L_cmono]
    congr 1
    exact List.map_congr_left (fun x hx' => (hfp x hx').2)
  obtain ⟨hw0, hw1, -, -⟩ := w_eq j hj
  have hcb : ∀ m ∈ cornersI ws, m.1 ≤ 8 ∧ m.2.1 ≤ capM := by
    intro m hm
    have := cornersI_bound ws m hm
    omega
  -- exponents of the full product
  have hexp : ∀ m ∈ mulL (cmono ws) (wmono j), m.1 < digits := by
    intro m hm
    simp only [mulL, List.mem_flatMap, List.mem_map, cmono, wmono, List.mem_range] at hm
    obtain ⟨a, ⟨c, hc, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩ := hm
    have := hcb c hc
    have hT : readT = 179 := rfl
    have hM : capM = 19 := rfl
    have hD : digits = 360 := rfl
    simp only [ex]
    omega
  set L := mulL (cmono ws) (wmono j) with hL
  have hpack : gpack ws * wp j = Frontier318Packed.encode (2 ^ bits) (coeffL L) digits := by
    rw [hg, hw0, ← packL_mul, ← hL]
    exact packL_encode L digits hexp
  have hbound : ∀ k < digits, 0 ≤ coeffL L k + bias ∧ coeffL L k + bias < (2 : ℤ) ^ bits := by
    intro k _
    have h1 := coeffL_abs L k
    have h2 : (l1L L : ℤ) < ((2 ^ (bits - 1) : ℕ) : ℤ) := by
      have hlt : l1L L < 2 ^ (bits - 1) := by
        rw [hL, l1L_mul, ← hl, ← hw1]
        exact of_decide_eq_true hb
      exact_mod_cast hlt
    have h3 := abs_le.mp (h1.trans h2.le)
    have h4 : (2 : ℤ) ^ bits = 2 * ((2 ^ (bits - 1) : ℕ) : ℤ) := by push_cast; rw [← pow_succ'] <;> rfl
    unfold bias
    constructor <;> linarith [h3.1, h3.2, abs_nonneg (coeffL L k), h1, h2, le_abs_self (coeffL L k),
      neg_abs_le (coeffL L k)]
  have hnum : truncNum ws j = coeffL L readT := by
    unfold truncNum numOf
    rw [hpack, ones_eq]
    exact Frontier318Packed.digit_encode (coeffL L) bits digits readT bias (by norm_num) hbound
  rw [trunc_sum ws j (fun m hm => (hcb m hm).2), hnum, hL, read_eq ws j hcb]
  have hd : (den ws : ℚ) ≠ 0 := by exact_mod_cast (den_pos ws).ne'
  have h10 : (10 : ℚ) ^ (j + capM) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : ((j + capM).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-! ### Integer interface: `D * trunc ws j` as an exact integer -/

def truncInt (D : ℤ) (ws : List WP) (j : ℕ) : ℤ :=
  (truncNum ws j * D * numJ j) / ((den ws : ℤ) * denJ j)

def divOk (D : ℤ) (ws : List WP) (j : ℕ) : Bool :=
  decide ((truncNum ws j * D * numJ j) % ((den ws : ℤ) * denJ j) = 0)

theorem truncInt_spec (D : ℤ) (ws : List WP) (j : ℕ) (h : truncOk ws j = true)
    (hd : divOk D ws j = true) : (truncInt D ws j : ℚ) = D * trunc ws j := by
  have hj : j < 19 := by
    simp only [truncOk, keyOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.1
  obtain ⟨-, -, hn, hdn⟩ := w_eq j hj
  have hdiv : ((den ws : ℤ) * denJ j) ∣ truncNum ws j * D * numJ j :=
    Int.dvd_of_emod_eq_zero (of_decide_eq_true hd)
  have hden : (((den ws : ℤ) * denJ j : ℤ) : ℚ) ≠ 0 := by
    rw [hdn]
    push_cast
    have : (den ws : ℚ) ≠ 0 := by exact_mod_cast (den_pos ws).ne'
    have : ((j + capM).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    positivity
  unfold truncInt
  rw [Int.cast_div hdiv hden, trunc_packed ws j h, hn, hdn]
  push_cast
  have : (den ws : ℚ) ≠ 0 := by exact_mod_cast (den_pos ws).ne'
  have : ((j + capM).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

/-! ### Per-profile batch: profile work once, then one multiply and one digit per `j` -/

/-- One key from the shared profile data `G = gpack ws` and `d = den ws`. -/
def keyVal (D G d : ℤ) (L j : ℕ) : Bool × ℤ :=
  (keyOk L j && decide ((numOf G j * D * numJ j) % (d * denJ j) = 0),
    (numOf G j * D * numJ j) / (d * denJ j))

set_option maxRecDepth 100000 in
theorem keyVal_eq (D : ℤ) (ws : List WP) (j : ℕ) :
    keyVal D (gpack ws) (den ws : ℤ) (l1p ws) j = (keyOk (l1p ws) j && divOk D ws j, truncInt D ws j) := by
  unfold keyVal divOk truncInt truncNum
  rfl

/-- All keys `(ws, j)` for `j ∈ js` at once: `(all side conditions hold, D * trunc ws j for j ∈ js)`. -/
def truncMany (D : ℤ) (ws : List WP) (js : List ℕ) : Bool × List ℤ :=
  let G := gpack ws
  let d : ℤ := (den ws : ℤ)
  let L := l1p ws
  let rs := js.map (keyVal D G d L)
  (profOk ws && rs.all (fun r => r.1), rs.map (fun r => r.2))

theorem truncMany_spec (D : ℤ) (ws : List WP) (js : List ℕ) (h : (truncMany D ws js).1 = true) :
    (truncMany D ws js).2.map (fun z : ℤ => (z : ℚ)) = js.map (fun j => (D : ℚ) * trunc ws j) := by
  simp only [truncMany, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨hp, hall⟩ := h
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hk := hall (keyVal D (gpack ws) (den ws : ℤ) (l1p ws) j) (List.mem_map_of_mem hj)
  simp only [Function.comp_apply]
  rw [keyVal_eq] at hk ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact truncInt_spec D ws j (by simp only [truncOk, hp, hk.1, Bool.and_self]) hk.2

#print axioms trunc_packed
#print axioms truncInt_spec
#print axioms truncMany_spec
end FrontierTruncPacked4
