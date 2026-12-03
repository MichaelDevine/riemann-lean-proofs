/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Fast integer 2D Pascal sweep and binomial factorization for the marked detector Gram matrix.
   Turns the 24x shift-stencil expansion into pure integer arithmetic over a 16x16x5 binary trie
   plus a linear-time 2D Pascal recurrence and a 5-term contraction against invFac35 * powTheta.
   Authoring model: Gemini 4 Neon (neon-gram). -/
import FrontierGFastStencil
import FrontierGramProfileRows
import Frontier318MatrixDefs
import Frontier318Materialize
import Frontier318Linear

namespace FrontierGFastPascal
open FortyBoxGram FrontierGFastStencil
open scoped BigOperators

/-! ### Exact constants and pre-checked literal tables -/

def A : ℕ := 99999999
def B : ℕ := 200000000
def K_lhs : ℕ := 235998033739776000000

theorem k_lhs_gden :
    (K_lhs : ℤ) * Frontier318Finite.gden = ((24 * Nat.factorial 35 * A * B ^ 25 : ℕ) : ℤ) := by
  decide +kernel

theorem theta_eq : FrontierDetectors.theta = (A : ℚ) / (B : ℚ) := by
  norm_num [FrontierDetectors.theta, FrontierWords.psi, A, B]

/-- Emit an unchecked literal `Array Nat` from an elaboration-time recipe; all mathematical
properties are verified separately by kernel theorems below. -/
elab "frontier_nat_array " id:ident " := " t:term : command => do
  let key := (← Lean.getCurrNamespace) ++ id.getId
  let a ← Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm t (some (Lean.mkApp (Lean.mkConst ``Array [.zero]) (Lean.mkConst ``Nat)))
    unsafe Lean.Meta.evalExpr (Array Nat) (← Lean.Meta.inferType e) e
  let body ← Lean.Elab.Command.liftTermElabM <|
    Lean.Meta.mkArrayLit (Lean.mkConst ``Nat) (a.map Lean.mkNatLit).toList
  Lean.Elab.Command.liftCoreM <| Lean.addAndCompile <|
    .defnDecl { name := key, levelParams := [],
                type := Lean.mkApp (Lean.mkConst ``Array [.zero]) (Lean.mkConst ``Nat),
                value := body, hints := .regular 1, safety := .safe }

frontier_nat_array facLit := Array.ofFn fun m : Fin 17 => Nat.factorial m.val
frontier_nat_array invFac35Lit := Array.ofFn fun d : Fin 36 => Nat.factorial 35 / Nat.factorial d.val
frontier_nat_array powThetaLit := Array.ofFn fun k : Fin 27 => A ^ k.val * B ^ (26 - k.val)

private theorem facLit_check :
    (List.range 17).all (fun m => decide ((facLit[m]?).getD 0 = Nat.factorial m)) = true := by
  decide +kernel

private theorem invFac35_check :
    (List.range 36).all (fun d => decide ((invFac35Lit[d]?).getD 0 * Nat.factorial d = Nat.factorial 35)) = true := by
  decide +kernel

private theorem powTheta_check0 :
    (powThetaLit[0]?).getD 0 = B ^ 26 := by
  decide +kernel

private theorem powTheta_checkStep :
    (List.range 26).all (fun k => decide ((powThetaLit[k + 1]?).getD 0 * B = (powThetaLit[k]?).getD 0 * A)) = true := by
  decide +kernel

theorem facLit_ok {m : ℕ} (hm : m < 17) : (facLit[m]?).getD 0 = Nat.factorial m :=
  of_decide_eq_true (List.all_eq_true.mp facLit_check m (List.mem_range.mpr hm))

theorem invFac35_ok {d : ℕ} (hd : d < 36) :
    ((invFac35Lit[d]?).getD 0 : ℚ) = (Nat.factorial 35 : ℚ) / (Nat.factorial d : ℚ) := by
  have h := of_decide_eq_true (List.all_eq_true.mp invFac35_check d (List.mem_range.mpr hd))
  have hq : (((invFac35Lit[d]?).getD 0 : ℕ) : ℚ) * (Nat.factorial d : ℚ) = (Nat.factorial 35 : ℚ) := by
    exact_mod_cast h
  have hne : (Nat.factorial d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact (eq_div_iff hne).mpr hq

theorem powTheta_ok {k : ℕ} (hk : k < 27) :
    ((powThetaLit[k]?).getD 0 : ℚ) =
      ((A : ℚ) * (B : ℚ) ^ 25) * FrontierDetectors.theta ^ ((k : ℤ) - 1) := by
  rw [theta_eq]
  have hA : (A : ℚ) ≠ 0 := by norm_num [A]
  have hB : (B : ℚ) ≠ 0 := by norm_num [B]
  induction k with
  | zero =>
    rw [powTheta_check0]
    push_cast
    rw [zpow_neg_one]
    field_simp [hA, hB]
  | succ k ih =>
    have hstep := of_decide_eq_true (List.all_eq_true.mp powTheta_checkStep k (List.mem_range.mpr (by omega)))
    have hsq : (((powThetaLit[k + 1]?).getD 0 : ℕ) : ℚ) * (B : ℚ) =
        (((powThetaLit[k]?).getD 0 : ℕ) : ℚ) * (A : ℚ) := by
      exact_mod_cast hstep
    have heq : (((powThetaLit[k + 1]?).getD 0 : ℕ) : ℚ) =
        (((powThetaLit[k]?).getD 0 : ℕ) : ℚ) * ((A : ℚ) / (B : ℚ)) := by
      rw [← mul_div_assoc, eq_div_iff hB]
      exact hsq
    rw [heq, ih (by omega), show (((k + 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 1 by omega,
      zpow_add_one₀ (div_ne_zero hA hB)]
    ring

/-! ### Binomial factorization of `betaValue` and Pascal recurrence -/

def binomZ (p q : ℤ) : ℤ :=
  if p < 0 ∨ q < 0 then 0 else (Nat.choose (p.toNat + q.toNat) p.toNat : ℤ)

theorem binomZ_rec (p q : ℤ) :
    binomZ p q = binomZ (p - 1) q + binomZ p (q - 1) + (if p = 0 ∧ q = 0 then 1 else 0) := by
  unfold binomZ
  by_cases hp : p < 0
  · have hp1 : p - 1 < 0 := by omega
    have hp0 : ¬ (p = 0 ∧ q = 0) := by omega
    simp [hp, hp1, hp0]
  · by_cases hq : q < 0
    · have hq1 : q - 1 < 0 := by omega
      have hq0 : ¬ (p = 0 ∧ q = 0) := by omega
      simp [hq, hq1, hq0]
    · by_cases hp0 : p = 0
      · subst hp0
        by_cases hq0 : q = 0
        · subst hq0; simp
        · have hqpos : 0 < q := by omega
          have hq1 : ¬ q - 1 < 0 := by omega
          simp [hq, hq1, hq0]
      · by_cases hq0 : q = 0
        · subst hq0
          have hppos : 0 < p := by omega
          have hp1 : ¬ p - 1 < 0 := by omega
          simp [hp, hp1, hp0]
        · have hppos : 0 < p := by omega
          have hqpos : 0 < q := by omega
          have hp1 : ¬ p - 1 < 0 := by omega
          have hq1 : ¬ q - 1 < 0 := by omega
          simp only [hp, hq, hp1, hq1, hp0, false_and, or_self, if_false, add_zero]
          set a := (p - 1).toNat
          set b := (q - 1).toNat
          have hpa : p.toNat = a + 1 := by omega
          have hqb : q.toNat = b + 1 := by omega
          rw [hpa, hqb, show a + 1 + (b + 1) = (a + b + 1) + 1 by omega,
            show a + (b + 1) = a + b + 1 by omega,
            show (a + 1) + b = a + b + 1 by omega,
            Nat.choose_succ_succ]
          push_cast; ring

theorem price_eq_scaled_binom (m n : ℕ) (s u v : ℤ) (hv : v ≤ 0) (hs : s ≤ (m : ℤ)) (hu : u ≤ (n : ℤ))
    (hm : m < 17) (hn : n < 17) (he0 : -1 ≤ -v - s - u) (he1 : -v - s - u ≤ 25)
    (hd : (m : ℤ) + n + (-v - s - u) < 36) :
    let e : ℤ := -v - s - u
    let ek : ℕ := (e + 1).toNat
    let d : ℕ := ((m : ℤ) + n + e).toNat
    ((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) * ((1 / 24 : ℚ) * FrontierGramCollect.price m n FrontierDetectors.theta ⟨s, u, v⟩) =
      (((((facLit[m]?).getD 0 * (facLit[n]?).getD 0 : ℕ) : ℤ) *
        binomZ ((m : ℤ) - s) ((n : ℤ) - u) *
        ((invFac35Lit[d]?).getD 0 : ℤ) *
        ((powThetaLit[ek]?).getD 0 : ℤ) : ℤ) : ℚ) := by
  intro e ek d
  have hc_eq : ((-v).toNat : ℤ) = -v := Int.toNat_of_nonneg (by omega)
  have he_eq : ((-v).toNat : ℤ) - s - u = e := by omega
  have hms : ¬ ((m : ℤ) - s < 0) := by omega
  have hnu : ¬ ((n : ℤ) - u < 0) := by omega
  set i := ((m : ℤ) - s).toNat
  set j := ((n : ℤ) - u).toNat
  have hi_eq : (i : ℤ) = (m : ℤ) - s := Int.toNat_of_nonneg (by omega)
  have hj_eq : (j : ℤ) = (n : ℤ) - u := Int.toNat_of_nonneg (by omega)
  have hd_eq : i + j + (-v).toNat = d := by omega
  have hek_lt : ek < 27 := by omega
  have hek_eq : (ek : ℤ) - 1 = e := by omega
  have hd_lt : d < 36 := by omega
  have hpr : FrontierGramCollect.price m n FrontierDetectors.theta ⟨s, u, v⟩ =
      (m.factorial : ℚ) * n.factorial * (i + j).factorial /
        ((i.factorial : ℚ) * j.factorial * (d.factorial : ℚ)) * FrontierDetectors.theta ^ e := by
    simp only [FrontierGramCollect.price, evalTerm, hv, if_true, one_mul, betaValue, hms, hnu, or_self, if_false]
    rw [hd_eq, he_eq]
  have hch : (Nat.choose (i + j) i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) = ((i + j).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hbin : (binomZ ((m : ℤ) - s) ((n : ℤ) - u) : ℚ) = (Nat.choose (i + j) i : ℚ) := by
    simp [binomZ, hms, hnu, i, j]
  have hkg : ((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) =
      (24 : ℚ) * (Nat.factorial 35 : ℚ) * ((A : ℚ) * (B : ℚ) ^ 25) := by
    have h := k_lhs_gden
    have hq : (((K_lhs : ℤ) * Frontier318Finite.gden : ℤ) : ℚ) =
        (((24 * Nat.factorial 35 * A * B ^ 25 : ℕ) : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    linarith
  rw [hkg, hpr]
  push_cast
  rw [facLit_ok hm, facLit_ok hn, invFac35_ok hd_lt, powTheta_ok hek_lt, hek_eq, hbin]
  have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hdf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [← hch]
  field_simp [hif, hjf, hdf]

/-! ### Complete 16-leaf binary tree `T16` and 5-bucket grid `Grid5` -/

structure P2 (α : Type) where
  lo : α
  hi : α

abbrev T4 (α : Type) := P2 (P2 α)
abbrev T8 (α : Type) := P2 (T4 α)
abbrev T16 (α : Type) := P2 (T8 α)

def get2 {α} (p : P2 α) (i : ℕ) : α := if Nat.blt i 1 then p.lo else p.hi
def upd2 {α} (p : P2 α) (i : ℕ) (f : α → α) : P2 α :=
  if Nat.blt i 1 then ⟨f p.lo, p.hi⟩ else ⟨p.lo, f p.hi⟩

def get4 {α} (p : T4 α) (i : ℕ) : α := if Nat.blt i 2 then get2 p.lo i else get2 p.hi (i - 2)
def upd4 {α} (p : T4 α) (i : ℕ) (f : α → α) : T4 α :=
  if Nat.blt i 2 then ⟨upd2 p.lo i f, p.hi⟩ else ⟨p.lo, upd2 p.hi (i - 2) f⟩

def get8 {α} (p : T8 α) (i : ℕ) : α := if Nat.blt i 4 then get4 p.lo i else get4 p.hi (i - 4)
def upd8 {α} (p : T8 α) (i : ℕ) (f : α → α) : T8 α :=
  if Nat.blt i 4 then ⟨upd4 p.lo i f, p.hi⟩ else ⟨p.lo, upd4 p.hi (i - 4) f⟩

def get16 {α} (p : T16 α) (i : ℕ) : α := if Nat.blt i 8 then get8 p.lo i else get8 p.hi (i - 8)
def upd16 {α} (p : T16 α) (i : ℕ) (f : α → α) : T16 α :=
  if Nat.blt i 8 then ⟨upd8 p.lo i f, p.hi⟩ else ⟨p.lo, upd8 p.hi (i - 8) f⟩

def toList2 {α} (p : P2 α) : List α := [p.lo, p.hi]
def toList4 {α} (p : T4 α) : List α := toList2 p.lo ++ toList2 p.hi
def toList8 {α} (p : T8 α) : List α := toList4 p.lo ++ toList4 p.hi
def toList16 {α} (p : T16 α) : List α := toList8 p.lo ++ toList8 p.hi

private theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  simp [Nat.blt, h]

private theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  unfold Nat.blt
  cases hb : Nat.ble (a + 1) b with
  | false => rfl
  | true => have := Nat.le_of_ble_eq_true hb; omega

private theorem get2_upd2 {α} (p : P2 α) {i j : ℕ} (hi : i < 2) (hj : j < 2) (f : α → α) :
    get2 (upd2 p i f) j = if i = j then f (get2 p j) else get2 p j := by
  interval_cases i <;> interval_cases j <;> rfl

private theorem get4_upd4 {α} (p : T4 α) {i j : ℕ} (hi : i < 4) (hj : j < 4) (f : α → α) :
    get4 (upd4 p i f) j = if i = j then f (get4 p j) else get4 p j := by
  unfold get4 upd4
  by_cases h1 : i < 2 <;> by_cases h2 : j < 2
  · simp only [blt_true h1, blt_true h2, ite_true]; exact get2_upd2 p.lo h1 h2 f
  · have hij : i ≠ j := by omega
    simp only [blt_true h1, blt_false h2, Bool.false_eq_true, ite_true, ite_false, hij]
  · have hij : i ≠ j := by omega
    simp only [blt_false h1, blt_true h2, Bool.false_eq_true, ite_true, ite_false, hij]
  · simp only [blt_false h1, blt_false h2, Bool.false_eq_true, ite_false]
    rw [get2_upd2 p.hi (by omega) (by omega) f]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i - 2 ≠ j - 2 := by omega
      simp [hij, hij']

private theorem get8_upd8 {α} (p : T8 α) {i j : ℕ} (hi : i < 8) (hj : j < 8) (f : α → α) :
    get8 (upd8 p i f) j = if i = j then f (get8 p j) else get8 p j := by
  unfold get8 upd8
  by_cases h1 : i < 4 <;> by_cases h2 : j < 4
  · simp only [blt_true h1, blt_true h2, ite_true]; exact get4_upd4 p.lo h1 h2 f
  · have hij : i ≠ j := by omega
    simp only [blt_true h1, blt_false h2, Bool.false_eq_true, ite_true, ite_false, hij]
  · have hij : i ≠ j := by omega
    simp only [blt_false h1, blt_true h2, Bool.false_eq_true, ite_true, ite_false, hij]
  · simp only [blt_false h1, blt_false h2, Bool.false_eq_true, ite_false]
    rw [get4_upd4 p.hi (by omega) (by omega) f]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i - 4 ≠ j - 4 := by omega
      simp [hij, hij']

theorem get16_upd16 {α} (p : T16 α) {i j : ℕ} (hi : i < 16) (hj : j < 16) (f : α → α) :
    get16 (upd16 p i f) j = if i = j then f (get16 p j) else get16 p j := by
  unfold get16 upd16
  by_cases h1 : i < 8 <;> by_cases h2 : j < 8
  · simp only [blt_true h1, blt_true h2, ite_true]; exact get8_upd8 p.lo h1 h2 f
  · have hij : i ≠ j := by omega
    simp only [blt_true h1, blt_false h2, Bool.false_eq_true, ite_true, ite_false, hij]
  · have hij : i ≠ j := by omega
    simp only [blt_false h1, blt_true h2, Bool.false_eq_true, ite_true, ite_false, hij]
  · simp only [blt_false h1, blt_false h2, Bool.false_eq_true, ite_false]
    rw [get8_upd8 p.hi (by omega) (by omega) f]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : i - 8 ≠ j - 8 := by omega
      simp [hij, hij']

private theorem toList2_len {α} (p : P2 α) : (toList2 p).length = 2 := rfl
private theorem toList4_len {α} (p : T4 α) : (toList4 p).length = 4 := rfl
private theorem toList8_len {α} (p : T8 α) : (toList8 p).length = 8 := rfl
theorem toList16_len {α} (p : T16 α) : (toList16 p).length = 16 := rfl

private theorem toList2_get {α} (p : P2 α) {i : ℕ} (hi : i < 2) : (toList2 p)[i]? = some (get2 p i) := by
  interval_cases i <;> rfl
private theorem toList4_get {α} (p : T4 α) {i : ℕ} (hi : i < 4) : (toList4 p)[i]? = some (get4 p i) := by
  unfold toList4 get4
  by_cases h : i < 2
  · rw [List.getElem?_append_left (by simp [toList2_len]; omega), toList2_get p.lo h]; simp [Nat.blt, h]
  · rw [List.getElem?_append_right (by simp [toList2_len]; omega), toList2_len, toList2_get p.hi (by omega)]; simp [Nat.blt, h]
private theorem toList8_get {α} (p : T8 α) {i : ℕ} (hi : i < 8) : (toList8 p)[i]? = some (get8 p i) := by
  unfold toList8 get8
  by_cases h : i < 4
  · rw [List.getElem?_append_left (by simp [toList4_len]; omega), toList4_get p.lo h]; simp [Nat.blt, h]
  · rw [List.getElem?_append_right (by simp [toList4_len]; omega), toList4_len, toList4_get p.hi (by omega)]; simp [Nat.blt, h]
theorem toList16_get {α} (p : T16 α) {i : ℕ} (hi : i < 16) : (toList16 p)[i]? = some (get16 p i) := by
  unfold toList16 get16
  by_cases h : i < 8
  · rw [List.getElem?_append_left (by simp [toList8_len]; omega), toList8_get p.lo h]; simp [Nat.blt, h]
  · rw [List.getElem?_append_right (by simp [toList8_len]; omega), toList8_len, toList8_get p.hi (by omega)]; simp [Nat.blt, h]

def mk16 {α} (x : α) : T16 α :=
  let a := P2.mk x x
  let b := P2.mk a a
  let c := P2.mk b b
  P2.mk c c

theorem get16_mk16 {α} (x : α) (i : ℕ) : get16 (mk16 x) i = x := by
  unfold mk16 get16 get8 get4 get2; split <;> split <;> split <;> split <;> rfl

abbrev Grid16 := T16 (T16 ℤ)
def zeroGrid : Grid16 := mk16 (mk16 0)

structure Grid5 where
  g0 : Grid16
  g1 : Grid16
  g2 : Grid16
  g3 : Grid16
  g4 : Grid16

def zeroGrid5 : Grid5 := ⟨zeroGrid, zeroGrid, zeroGrid, zeroGrid, zeroGrid⟩

def getG5 (g : Grid5) : ℕ → Grid16
  | 0 => g.g0
  | 1 => g.g1
  | 2 => g.g2
  | 3 => g.g3
  | _ => g.g4

def addG16 (si ui : ℕ) (w : ℤ) (g : Grid16) : Grid16 :=
  upd16 g si (fun row => upd16 row ui (· + w))

def addG5 (r si ui : ℕ) (w : ℤ) (g : Grid5) : Grid5 :=
  match r with
  | 0 => { g with g0 := addG16 si ui w g.g0 }
  | 1 => { g with g1 := addG16 si ui w g.g1 }
  | 2 => { g with g2 := addG16 si ui w g.g2 }
  | 3 => { g with g3 := addG16 si ui w g.g3 }
  | _ => { g with g4 := addG16 si ui w g.g4 }

private theorem get16_addG16 (g : Grid16) {si ui sj uj : ℕ} (hsi : si < 16) (hui : ui < 16)
    (hsj : sj < 16) (huj : uj < 16) (w : ℤ) :
    get16 (get16 (addG16 si ui w g) sj) uj =
      if si = sj ∧ ui = uj then get16 (get16 g sj) uj + w else get16 (get16 g sj) uj := by
  unfold addG16
  rw [get16_upd16 g hsi hsj]
  by_cases hs : si = sj
  · subst hs; simp only [if_true, true_and]; exact get16_upd16 _ hui huj _
  · simp [hs]

theorem getG5_addG5 (g : Grid5) {r r' si ui sj uj : ℕ}
    (hr : r < 5) (hr' : r' < 5) (hsi : si < 16) (hui : ui < 16) (hsj : sj < 16) (huj : uj < 16) (w : ℤ) :
    get16 (get16 (getG5 (addG5 r si ui w g) r') sj) uj =
      if r = r' ∧ si = sj ∧ ui = uj then get16 (get16 (getG5 g r') sj) uj + w
      else get16 (get16 (getG5 g r') sj) uj := by
  interval_cases r <;> interval_cases r' <;>
    simp [getG5, addG5, get16_addG16 _ hsi hui hsj huj w]

/-! ### Single-pass bounds check + scatter into `Grid5` -/

def scatterStep (e0 : ℤ) (acc : Bool × Grid5) (t : IntTerm) : Bool × Grid5 :=
  match t.v with
  | Int.ofNat (_ + 1) => (false, acc.2)
  | _ =>
    match t.s + 14, t.u + 14, -t.v - t.s - t.u - e0 with
    | Int.ofNat si, Int.ofNat ui, Int.ofNat eo =>
        if Nat.blt si 16 then
          if Nat.blt ui 16 then
            if Nat.blt eo 5 then (acc.1, addG5 eo si ui t.w24 acc.2)
            else (false, acc.2)
          else (false, acc.2)
        else (false, acc.2)
    | _, _, _ => (false, acc.2)

def scatter (e0 : ℤ) (ts : List IntTerm) : Bool × Grid5 :=
  ts.foldl (scatterStep e0) (true, zeroGrid5)

def inBounds (e0 : ℤ) (t : IntTerm) : Prop :=
  t.v ≤ 0 ∧ -14 ≤ t.s ∧ t.s ≤ 1 ∧ -14 ≤ t.u ∧ t.u ≤ 1 ∧
  e0 ≤ -t.v - t.s - t.u ∧ -t.v - t.s - t.u ≤ e0 + 4

private theorem scatterStep_false (e0 : ℤ) (g : Grid5) (t : IntTerm) :
    (scatterStep e0 (false, g) t).1 = false := by
  unfold scatterStep
  cases t.v with
  | ofNat n =>
    cases n with
    | zero =>
      dsimp only
      split
      · split <;> [split <;> [split <;> rfl; rfl]; rfl]
      · rfl
    | succ _ => rfl
  | negSucc _ =>
    dsimp only
    split
    · split <;> [split <;> [split <;> rfl; rfl]; rfl]
    · rfl

private theorem scatter_fold_false (e0 : ℤ) (ts : List IntTerm) (g : Grid5) :
    (ts.foldl (scatterStep e0) (false, g)).1 = false := by
  induction ts generalizing g with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    have h := scatterStep_false e0 g t
    cases hx : scatterStep e0 (false, g) t with
    | mk b g' =>
      rw [hx] at h; subst h; exact ih g'

private theorem sum_addG5 (g : Grid5) (val : ℕ → ℕ → ℕ → ℚ) {r si ui : ℕ}
    (hr : r < 5) (hsi : si < 16) (hui : ui < 16) (w : ℤ) :
    (∑ r' ∈ Finset.range 5, ∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
        ((get16 (get16 (getG5 (addG5 r si ui w g) r') sj) uj : ℤ) : ℚ) * val r' sj uj) =
      (∑ r' ∈ Finset.range 5, ∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
        ((get16 (get16 (getG5 g r') sj) uj : ℤ) : ℚ) * val r' sj uj) +
      (w : ℚ) * val r si ui := by
  have hterm : ∀ r' ∈ Finset.range 5, ∀ sj ∈ Finset.range 16, ∀ uj ∈ Finset.range 16,
      ((get16 (get16 (getG5 (addG5 r si ui w g) r') sj) uj : ℤ) : ℚ) * val r' sj uj =
      ((get16 (get16 (getG5 g r') sj) uj : ℤ) : ℚ) * val r' sj uj +
        if r = r' ∧ si = sj ∧ ui = uj then (w : ℚ) * val r' sj uj else 0 := by
    intro r' hr' sj hsj uj huj
    rw [getG5_addG5 g hr (Finset.mem_range.mp hr') hsi hui (Finset.mem_range.mp hsj) (Finset.mem_range.mp huj) w]
    split <;> push_cast <;> ring
  calc
    (∑ r' ∈ Finset.range 5, ∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
        ((get16 (get16 (getG5 (addG5 r si ui w g) r') sj) uj : ℤ) : ℚ) * val r' sj uj)
      = ∑ r' ∈ Finset.range 5, ∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
          (((get16 (get16 (getG5 g r') sj) uj : ℤ) : ℚ) * val r' sj uj +
            if r = r' ∧ si = sj ∧ ui = uj then (w : ℚ) * val r' sj uj else 0) := by
          refine Finset.sum_congr rfl fun r' hr' => Finset.sum_congr rfl fun sj hsj =>
            Finset.sum_congr rfl fun uj huj => hterm r' hr' sj hsj uj huj
    _ = (∑ r' ∈ Finset.range 5, ∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
          ((get16 (get16 (getG5 g r') sj) uj : ℤ) : ℚ) * val r' sj uj) +
        (∑ r' ∈ Finset.range 5, ∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
          if r = r' ∧ si = sj ∧ ui = uj then (w : ℚ) * val r' sj uj else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = _ := by
          congr 1
          have h1 : ∀ r', (∑ sj ∈ Finset.range 16, ∑ uj ∈ Finset.range 16,
              if r = r' ∧ si = sj ∧ ui = uj then (w : ℚ) * val r' sj uj else 0) =
              if r = r' then (w : ℚ) * val r' si ui else 0 := by
            intro r'
            by_cases hrr : r = r'
            · simp only [hrr, true_and, ite_true]
              rw [Finset.sum_eq_single si]
              · rw [Finset.sum_eq_single ui]
                · simp
                · intro uj _ huj; simp [Ne.symm huj]
                · intro h; exact absurd (Finset.mem_range.mpr hui) h
              · intro sj _ hsj
                apply Finset.sum_eq_zero; intro uj _; simp [Ne.symm hsj]
              · intro h; exact absurd (Finset.mem_range.mpr hsi) h
            · simp only [hrr, false_and, ite_false, Finset.sum_const_zero]
          simp only [h1]
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hrr; simp [Ne.symm hrr]
          · intro h; exact absurd (Finset.mem_range.mpr hr) h

theorem scatter_sound (e0 : ℤ) (ts : List IntTerm) (G : Grid5) (hok : scatter e0 ts = (true, G)) :
    (∀ t ∈ ts, inBounds e0 t) ∧
    ∀ (val : ℕ → ℕ → ℕ → ℚ),
      (ts.map fun t => (t.w24 : ℚ) * val (-t.v - t.s - t.u - e0).toNat (t.s + 14).toNat (t.u + 14).toNat).sum =
        ∑ r ∈ Finset.range 5, ∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
          ((get16 (get16 (getG5 G r) si) ui : ℤ) : ℚ) * val r si ui := by
  have gen : ∀ (l : List IntTerm) (g0 : Grid5),
      l.foldl (scatterStep e0) (true, g0) = (true, G) →
      (∀ t ∈ l, inBounds e0 t) ∧
      ∀ (val : ℕ → ℕ → ℕ → ℚ),
        (∑ r ∈ Finset.range 5, ∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
          ((get16 (get16 (getG5 g0 r) si) ui : ℤ) : ℚ) * val r si ui) +
        (l.map fun t => (t.w24 : ℚ) * val (-t.v - t.s - t.u - e0).toNat (t.s + 14).toNat (t.u + 14).toNat).sum =
        ∑ r ∈ Finset.range 5, ∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
          ((get16 (get16 (getG5 G r) si) ui : ℤ) : ℚ) * val r si ui := by
    intro l
    induction l with
    | nil =>
      intro g0 h
      simp only [List.foldl_nil, Prod.mk.injEq, true_and] at h
      subst h
      exact ⟨fun _ hx => by simp at hx, fun _ => by simp⟩
    | cons t ts ih =>
      intro g0 h
      simp only [List.foldl_cons] at h
      cases hstep : scatterStep e0 (true, g0) t with
      | mk b g1 =>
        rw [hstep] at h
        cases b with
        | false =>
          have hf := scatter_fold_false e0 ts g1
          rw [h] at hf; simp at hf
        | true =>
          have hinfo : inBounds e0 t ∧
              g1 = addG5 (-t.v - t.s - t.u - e0).toNat (t.s + 14).toNat (t.u + 14).toNat t.w24 g0 ∧
              (-t.v - t.s - t.u - e0).toNat < 5 ∧ (t.s + 14).toNat < 16 ∧ (t.u + 14).toNat < 16 := by
            unfold scatterStep at hstep
            cases hv : t.v with
            | ofNat n =>
              cases n with
              | succ k => rw [hv] at hstep; simp at hstep
              | zero =>
                rw [hv] at hstep
                dsimp only at hstep
                cases hs : t.s + 14 with
                | negSucc _ => rw [hs] at hstep; simp at hstep
                | ofNat si =>
                  cases hu : t.u + 14 with
                  | negSucc _ => rw [hs, hu] at hstep; simp at hstep
                  | ofNat ui =>
                    cases he : -(Int.ofNat 0) - t.s - t.u - e0 with
                    | negSucc _ => rw [hs, hu, he] at hstep; simp at hstep
                    | ofNat eo =>
                      rw [hs, hu, he] at hstep
                      dsimp only at hstep
                      by_cases hsi : si < 16
                      · by_cases hui : ui < 16
                        · by_cases heo : eo < 5
                          · simp only [blt_true hsi, blt_true hui, blt_true heo, ite_true, Prod.mk.injEq, true_and] at hstep
                            have hvz : t.v = 0 := hv
                            have hsz : t.s + 14 = (si : ℤ) := hs
                            have huz : t.u + 14 = (ui : ℤ) := hu
                            have hez : -t.v - t.s - t.u - e0 = (eo : ℤ) := by rw [hvz]; exact he
                            refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, by omega, by omega, by omega⟩
                            rw [← hstep]; rfl
                          · simp [blt_true hsi, blt_true hui, blt_false heo] at hstep
                        · simp [blt_true hsi, blt_false hui] at hstep
                      · simp [blt_false hsi] at hstep
            | negSucc k =>
              rw [hv] at hstep
              dsimp only at hstep
              cases hs : t.s + 14 with
              | negSucc _ => rw [hs] at hstep; simp at hstep
              | ofNat si =>
                cases hu : t.u + 14 with
                | negSucc _ => rw [hs, hu] at hstep; simp at hstep
                | ofNat ui =>
                  cases he : -(Int.negSucc k) - t.s - t.u - e0 with
                  | negSucc _ => rw [hs, hu, he] at hstep; simp at hstep
                  | ofNat eo =>
                    rw [hs, hu, he] at hstep
                    dsimp only at hstep
                    by_cases hsi : si < 16
                    · by_cases hui : ui < 16
                      · by_cases heo : eo < 5
                        · simp only [blt_true hsi, blt_true hui, blt_true heo, ite_true, Prod.mk.injEq, true_and] at hstep
                          have hvz : t.v = -((k : ℤ) + 1) := hv
                          have hsz : t.s + 14 = (si : ℤ) := hs
                          have huz : t.u + 14 = (ui : ℤ) := hu
                          have hez : -t.v - t.s - t.u - e0 = (eo : ℤ) := by rw [hv]; exact he
                          refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, by omega, by omega, by omega⟩
                          rw [← hstep]; rfl
                        · simp [blt_true hsi, blt_true hui, blt_false heo] at hstep
                      · simp [blt_true hsi, blt_false hui] at hstep
                    · simp [blt_false hsi] at hstep
          rcases hinfo with ⟨hb, hg1, heo, hsi, hui⟩
          obtain ⟨hrest, hsum⟩ := ih g1 h
          refine ⟨fun x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hb
            · exact hrest x hx', fun val => ?_⟩
          have hs1 := hsum val
          rw [hg1, sum_addG5 g0 val heo hsi hui t.w24] at hs1
          simp only [List.map_cons, List.sum_cons]
          linarith
  obtain ⟨hb, hs⟩ := gen ts zeroGrid5 hok
  refine ⟨hb, fun val => ?_⟩
  have hzero : (∑ r ∈ Finset.range 5, ∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
      ((get16 (get16 (getG5 zeroGrid5 r) si) ui : ℤ) : ℚ) * val r si ui) = 0 := by
    apply Finset.sum_eq_zero; intro r hr
    apply Finset.sum_eq_zero; intro si _
    apply Finset.sum_eq_zero; intro ui _
    have hz : getG5 zeroGrid5 r = zeroGrid := by
      have := Finset.mem_range.mp hr; interval_cases r <;> rfl
    rw [hz, zeroGrid, get16_mk16, get16_mk16]; simp
  have := hs val
  rw [hzero, zero_add] at this
  exact this

/-! ### Pure-functional 2D Pascal sweep -/

def pascalRow (acc : ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | p :: ps, w :: ws =>
      let v := acc + p + w
      v :: pascalRow v ps ws
  | p :: ps, [] =>
      let v := acc + p
      v :: pascalRow v ps []

def pascalRowsAux (prev : List ℤ) : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | n + 1, w :: ws =>
      let curr := pascalRow 0 prev w
      curr :: pascalRowsAux curr n ws
  | n + 1, [] =>
      let curr := pascalRow 0 prev []
      curr :: pascalRowsAux curr n []

def pascalSweep (rows cols : ℕ) (g : Grid16) : List (List ℤ) :=
  pascalRowsAux (List.replicate cols 0) rows ((toList16 g).map toList16)

def pascalBlock (ma mb : ℕ) (g : Grid16) : List (List ℤ) :=
  (pascalSweep (ma + 15) (mb + 15) g).drop 15 |>.map (·.drop 15)

private theorem pascalRow_len (acc : ℤ) (ps ws : List ℤ) :
    (pascalRow acc ps ws).length = ps.length := by
  induction ps generalizing acc ws with
  | nil => rfl
  | cons p ps ih => cases ws <;> simp [pascalRow, ih]

private theorem pascalRow_get (acc : ℤ) (ps ws : List ℤ) {c : ℕ} (hc : c < ps.length) :
    (pascalRow acc ps ws)[c]? = some (
      (if c = 0 then acc else ((pascalRow acc ps ws)[c - 1]?).getD 0) +
      (ps[c]?).getD 0 + (ws[c]?).getD 0) := by
  induction ps generalizing acc ws c with
  | nil => simp at hc
  | cons p ps ih =>
    cases ws with
    | nil =>
      cases c with
      | zero => simp [pascalRow]
      | succ c =>
        simp only [List.length_cons] at hc
        have ih' := ih (acc + p) [] (c := c) (by omega)
        cases c with
        | zero => simp [pascalRow] at ih' ⊢; simpa using ih'
        | succ c =>
          simp only [pascalRow, List.getElem?_cons_succ, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel] at ih' ⊢
          exact ih'
    | cons w ws =>
      cases c with
      | zero => simp [pascalRow]
      | succ c =>
        simp only [List.length_cons] at hc
        have ih' := ih (acc + p + w) ws (c := c) (by omega)
        cases c with
        | zero => simp [pascalRow] at ih' ⊢; simpa using ih'
        | succ c =>
          simp only [pascalRow, List.getElem?_cons_succ, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel] at ih' ⊢
          exact ih'

private def gridSum (g : Grid16) (r c : ℤ) : ℤ :=
  ∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
    get16 (get16 g si) ui * binomZ (r - (si : ℤ)) (c - (ui : ℤ))

private theorem gridSum_rec (g : Grid16) (r c : ℕ) :
    gridSum g r c =
      gridSum g ((r : ℤ) - 1) c + gridSum g r ((c : ℤ) - 1) +
        (if r < 16 ∧ c < 16 then get16 (get16 g r) c else 0) := by
  unfold gridSum
  have h1 : ∀ si ∈ Finset.range 16, ∀ ui ∈ Finset.range 16,
      get16 (get16 g si) ui * binomZ ((r : ℤ) - si) ((c : ℤ) - ui) =
      get16 (get16 g si) ui * binomZ (((r : ℤ) - 1) - si) ((c : ℤ) - ui) +
      get16 (get16 g si) ui * binomZ ((r : ℤ) - si) (((c : ℤ) - 1) - ui) +
      if (r : ℤ) - si = 0 ∧ (c : ℤ) - ui = 0 then get16 (get16 g si) ui else 0 := by
    intro si _ ui _
    rw [binomZ_rec ((r : ℤ) - si) ((c : ℤ) - ui),
      show ((r : ℤ) - si) - 1 = ((r : ℤ) - 1) - si by omega,
      show ((c : ℤ) - ui) - 1 = ((c : ℤ) - 1) - ui by omega]
    split <;> ring
  calc
    gridSum g r c
      = ∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
          (get16 (get16 g si) ui * binomZ (((r : ℤ) - 1) - si) ((c : ℤ) - ui) +
           get16 (get16 g si) ui * binomZ ((r : ℤ) - si) (((c : ℤ) - 1) - ui) +
           if (r : ℤ) - si = 0 ∧ (c : ℤ) - ui = 0 then get16 (get16 g si) ui else 0) := by
          refine Finset.sum_congr rfl fun si hsi => Finset.sum_congr rfl fun ui hui => h1 si hsi ui hui
    _ = (∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
           get16 (get16 g si) ui * binomZ (((r : ℤ) - 1) - si) ((c : ℤ) - ui)) +
        (∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
           get16 (get16 g si) ui * binomZ ((r : ℤ) - si) (((c : ℤ) - 1) - ui)) +
        (∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
           if (r : ℤ) - si = 0 ∧ (c : ℤ) - ui = 0 then get16 (get16 g si) ui else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = _ := by
          congr 1
          by_cases hrc : r < 16 ∧ c < 16
          · simp only [hrc, ite_true]
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single c]
              · simp [sub_self]
              · intro ui _ hui
                have : (c : ℤ) - ui ≠ 0 := by omega
                simp [this]
              · intro h; exact absurd (Finset.mem_range.mpr hrc.2) h
            · intro si _ hsi
              apply Finset.sum_eq_zero; intro ui _
              have : ¬ ((r : ℤ) - si = 0 ∧ (c : ℤ) - ui = 0) := by omega
              simp [this]
            · intro h; exact absurd (Finset.mem_range.mpr hrc.1) h
          · simp only [hrc, ite_false]
            apply Finset.sum_eq_zero; intro si hsi
            apply Finset.sum_eq_zero; intro ui hui
            have hsi' := Finset.mem_range.mp hsi
            have hui' := Finset.mem_range.mp hui
            have : ¬ ((r : ℤ) - si = 0 ∧ (c : ℤ) - ui = 0) := by omega
            simp [this]

private theorem gridSum_neg_left (g : Grid16) (c : ℤ) : gridSum g (-1) c = 0 := by
  unfold gridSum
  apply Finset.sum_eq_zero; intro si _
  apply Finset.sum_eq_zero; intro ui _
  have : (-1 : ℤ) - si < 0 := by omega
  simp [binomZ, this]

private theorem gridSum_neg_right (g : Grid16) (r : ℤ) : gridSum g r (-1) = 0 := by
  unfold gridSum
  apply Finset.sum_eq_zero; intro si _
  apply Finset.sum_eq_zero; intro ui _
  have : (-1 : ℤ) - ui < 0 := by omega
  simp [binomZ, this]

private theorem pascalRow_sound (g : Grid16) (r cols : ℕ) (prev ws : List ℤ)
    (hplen : prev.length = cols)
    (hprev : ∀ c < cols, (prev[c]?).getD 0 = gridSum g ((r : ℤ) - 1) c)
    (hws : ∀ c < cols, (ws[c]?).getD 0 = if r < 16 ∧ c < 16 then get16 (get16 g r) c else 0) :
    ∀ c < cols, ((pascalRow 0 prev ws)[c]?).getD 0 = gridSum g r c := by
  intro c
  induction c with
  | zero =>
    intro hc
    have h0 := pascalRow_get 0 prev ws (hplen ▸ hc)
    rw [h0]; simp only [ite_true, Option.getD_some, zero_add]
    rw [hprev 0 hc, hws 0 hc, gridSum_rec g r 0, Nat.cast_zero, zero_sub, gridSum_neg_right]
    ring
  | succ c ih =>
    intro hc
    have h1 := pascalRow_get 0 prev ws (hplen ▸ hc)
    rw [h1]; simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Option.getD_some]
    rw [ih (by omega), hprev (c + 1) hc, hws (c + 1) hc, gridSum_rec g r (c + 1),
      show ((c + 1 : ℕ) : ℤ) - 1 = (c : ℤ) by omega]
    ring

theorem pascalSweep_sound (g : Grid16) (rows cols : ℕ) :
    (pascalSweep rows cols g).length = rows ∧
    ∀ r < rows, ∃ row, (pascalSweep rows cols g)[r]? = some row ∧ row.length = cols ∧
      ∀ c < cols, (row[c]?).getD 0 = gridSum g r c := by
  have gen : ∀ (n r0 : ℕ) (prev : List ℤ) (wrows : List (List ℤ)),
      prev.length = cols →
      (∀ c < cols, (prev[c]?).getD 0 = gridSum g ((r0 : ℤ) - 1) c) →
      (∀ k c, c < cols → ((wrows[k]?).getD [] |>.getD c 0) =
        if r0 + k < 16 ∧ c < 16 then get16 (get16 g (r0 + k)) c else 0) →
      (pascalRowsAux prev n wrows).length = n ∧
      ∀ k < n, ∃ row, (pascalRowsAux prev n wrows)[k]? = some row ∧ row.length = cols ∧
        ∀ c < cols, (row[c]?).getD 0 = gridSum g ((r0 + k : ℕ) : ℤ) c := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _; exact ⟨rfl, fun _ h => by omega⟩
    | succ n ih =>
      intro r0 prev wrows hplen hprev hwrows
      cases wrows with
      | nil =>
        have hws0 : ∀ c < cols, (([] : List ℤ)[c]?).getD 0 =
            if r0 < 16 ∧ c < 16 then get16 (get16 g r0) c else 0 := by
          intro c hc; simpa using hwrows 0 c hc
        set curr := pascalRow 0 prev []
        have hclen : curr.length = cols := (pascalRow_len 0 prev []).trans hplen
        have hcurr : ∀ c < cols, (curr[c]?).getD 0 = gridSum g r0 c :=
          pascalRow_sound g r0 cols prev [] hplen hprev hws0
        have hnext := ih (r0 + 1) curr [] hclen
          (fun c hc => by simpa [show ((r0 + 1 : ℕ) : ℤ) - 1 = (r0 : ℤ) by omega] using hcurr c hc)
          (fun k c hc => by
            have := hwrows (k + 1) c hc
            simpa [show r0 + (k + 1) = r0 + 1 + k by omega] using this)
        refine ⟨by simp [pascalRowsAux, curr, hnext.1], fun k hk => ?_⟩
        cases k with
        | zero => exact ⟨curr, by simp [pascalRowsAux, curr], hclen, by simpa using hcurr⟩
        | succ k =>
          obtain ⟨row, hrow, hlen, hval⟩ := hnext.2 k (by omega)
          exact ⟨row, by simpa [pascalRowsAux, curr] using hrow, hlen,
            fun c hc => by
              have hv := hval c hc
              rwa [show r0 + 1 + k = r0 + (k + 1) by omega] at hv⟩
      | cons w ws =>
        have hws0 : ∀ c < cols, (w[c]?).getD 0 =
            if r0 < 16 ∧ c < 16 then get16 (get16 g r0) c else 0 := by
          intro c hc; simpa [List.getD_eq_getElem?_getD] using hwrows 0 c hc
        set curr := pascalRow 0 prev w
        have hclen : curr.length = cols := (pascalRow_len 0 prev w).trans hplen
        have hcurr : ∀ c < cols, (curr[c]?).getD 0 = gridSum g r0 c :=
          pascalRow_sound g r0 cols prev w hplen hprev hws0
        have hnext := ih (r0 + 1) curr ws hclen
          (fun c hc => by simpa [show ((r0 + 1 : ℕ) : ℤ) - 1 = (r0 : ℤ) by omega] using hcurr c hc)
          (fun k c hc => by
            have := hwrows (k + 1) c hc
            simpa [show r0 + (k + 1) = r0 + 1 + k by omega] using this)
        refine ⟨by simp [pascalRowsAux, curr, hnext.1], fun k hk => ?_⟩
        cases k with
        | zero => exact ⟨curr, by simp [pascalRowsAux, curr], hclen, by simpa using hcurr⟩
        | succ k =>
          obtain ⟨row, hrow, hlen, hval⟩ := hnext.2 k (by omega)
          exact ⟨row, by simpa [pascalRowsAux, curr] using hrow, hlen,
            fun c hc => by
              have hv := hval c hc
              rwa [show r0 + 1 + k = r0 + (k + 1) by omega] at hv⟩
  simpa [pascalSweep] using gen rows 0 (List.replicate cols 0) ((toList16 g).map toList16)
    (by simp)
    (fun c hc => by simp [List.getElem?_replicate, hc, gridSum_neg_left])
    (fun k c hc => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Nat.zero_add]
      by_cases hk : k < 16
      · rw [toList16_get g hk]
        simp only [Option.map_some, Option.getD_some]
        by_cases hc16 : c < 16
        · rw [toList16_get _ hc16]; simp [hk, hc16]
        · have hnone : (toList16 (get16 g k))[c]? = none :=
            List.getElem?_eq_none (by rw [toList16_len]; omega)
          rw [hnone]; simp [hk, hc16]
      · have hnone : (toList16 g)[k]? = none :=
          List.getElem?_eq_none (by rw [toList16_len]; omega)
        rw [hnone]; simp [hk])

theorem pascalBlock_sound (g : Grid16) (ma mb : ℕ) :
    (pascalBlock ma mb g).length = ma ∧
    ∀ a < ma, ∃ row, (pascalBlock ma mb g)[a]? = some row ∧ row.length = mb ∧
      ∀ b < mb, (row[b]?).getD 0 = gridSum g (a + 15) (b + 15) := by
  obtain ⟨hlen, hrow⟩ := pascalSweep_sound g (ma + 15) (mb + 15)
  refine ⟨by simp [pascalBlock, hlen], fun a ha => ?_⟩
  obtain ⟨r, hr, hrlen, hrval⟩ := hrow (a + 15) (by omega)
  refine ⟨r.drop 15, ?_, by simp [hrlen], fun b hb => ?_⟩
  · simp only [pascalBlock, List.getElem?_map, List.getElem?_drop, show 15 + a = a + 15 by omega, hr, Option.map_some]
  · simp only [List.getElem?_drop, show 15 + b = b + 15 by omega]
    exact hrval (b + 15) (by omega)

/-! ### Detector label-row layout and single-pass sorted row extractor -/

def labelRowsArr : Array (List ℕ) := #[
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [16,17,18,19,20,21,62,63,64],
  [22,23,24,25,26,27,65,66,67],
  [28,29,30,31,32,33,68,69,70],
  [34,35,36,37,38,39,71,72,73],
  [40,41,42,43,44,45,74,75,76],
  [46,47,48,49,102,103,104],
  [50,51,52,53,105,106,107],
  [54,55,56,57,108,109,110],
  [58,59,60,61,111,112,113],
  [77,78,79,80,81],
  [82,83,84,85,86],
  [87,88,89,90,91],
  [92,93,94,95,96],
  [97,98,99,100,101],
  [114,115,116,117],
  [118,119,120,121],
  [122,123,124,125],
  [126,127,128,129],
  [130,131,132,133],
  [134,135,136,137],
  [138,139,140,141],
  [142,143,144,145]]

def strictInc : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, j :: js => Nat.ble lo j && strictInc (j + 1) js

private theorem labelRows_check :
    (List.range 23).all (fun a =>
      let rs := (labelRowsArr[a]?).getD []
      strictInc 0 rs && decide (((FrontierGramCollect.labels[a]?).getD []).length ≤ 2) &&
      decide (rs.length ≤ 16)) = true := by
  decide +kernel

private theorem detector_layout_check :
    (List.range 146).all (fun i =>
      let a := (FrontierGramCollect.labelCodes[i]?).getD 0
      let r := (FrontierDetectors.rows[i]?).getD ([], 0)
      let rs := (labelRowsArr[a]?).getD []
      decide (a < 23 ∧ (FrontierGramCollect.labels[a]?).getD [] = r.1 ∧
        1 ≤ r.2 ∧ r.2 ≤ rs.length ∧ rs[r.2 - 1]? = some i)) = true := by
  decide +kernel

def pairOfIdxAux (a k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, a + k)
  | fuel + 1 =>
      let len := 23 - a
      if Nat.blt k len then (a, a + k) else pairOfIdxAux (a + 1) (k - len) fuel

def pairOfIdx (p : ℕ) : ℕ × ℕ := pairOfIdxAux 0 p 23

def pairIdx (a b : ℕ) : ℕ := a * 23 - a * (a - 1) / 2 + (b - a)

private theorem pairOfIdx_check :
    (List.range 23).all (fun a => (List.range 23).all fun b =>
      if a ≤ b then decide (pairIdx a b < 276 ∧ pairOfIdx (pairIdx a b) = (a, b)) else true) = true := by
  decide +kernel

/-- Single-pass extraction of entries at strictly increasing indices `js` from a row `xs`. -/
def pickSorted (xs : List ℤ) (cur : ℕ) : List ℕ → List ℤ
  | [] => []
  | j :: js =>
      match xs.drop (j - cur) with
      | [] => 0 :: pickSorted [] j js
      | v :: rest => v :: pickSorted rest (j + 1) js

private theorem pickSorted_nil (cur : ℕ) (js : List ℕ) :
    pickSorted [] cur js = js.map (fun _ => (0 : ℤ)) := by
  induction js generalizing cur with
  | nil => rfl
  | cons j js ih => simp [pickSorted, ih]

private theorem strictInc_mem {lo : ℕ} {js : List ℕ} (h : strictInc lo js = true) :
    ∀ k ∈ js, lo ≤ k := by
  induction js generalizing lo with
  | nil => intro k hk; simp at hk
  | cons j js ih =>
    simp only [strictInc, Bool.and_eq_true, Nat.ble_eq] at h
    intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk'
    · exact h.1
    · have := ih h.2 k hk'; omega

private theorem pickSorted_sound (xs : List ℤ) (cur : ℕ) (js : List ℕ) (h : strictInc cur js = true) :
    pickSorted (xs.drop cur) cur js = js.map (fun j => (xs[j]?).getD 0) := by
  induction js generalizing cur with
  | nil => rfl
  | cons j js ih =>
    simp only [strictInc, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨hle, hrest⟩
    unfold pickSorted
    rw [List.drop_drop, show cur + (j - cur) = j by omega]
    cases hd : xs.drop j with
    | nil =>
      have hlen : xs.length ≤ j := List.drop_eq_nil_iff.mp hd
      have hjnone : xs[j]? = none := List.getElem?_eq_none hlen
      simp only [List.map_cons, hjnone, Option.getD_none, pickSorted_nil]
      congr 1
      apply List.map_congr_left; intro k hk
      have hjk := strictInc_mem hrest k hk
      rw [List.getElem?_eq_none (by omega)]; rfl
    | cons v rest =>
      have hget : xs[j]? = some v := by
        have := congrArg List.head? hd
        simp only [List.head?_drop, List.head?_cons] at this
        exact this
      have hrest_eq : rest = xs.drop (j + 1) := by
        have := congrArg List.tail hd
        simpa [List.tail_drop] using this.symm
      simp only [List.map_cons, hget, Option.getD_some, hrest_eq]
      congr 1
      exact ih (j + 1) hrest

/-! ### Block contraction checker and exact theorem -/

def labelWeight (ls : List ℕ) : ℕ := (ls.map (· + 1)).sum

def checkEntryRow (e0p1 m n : ℕ) (fm p0 p1 p2 p3 p4 : ℤ) :
    List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | [], [], [], [], [], [] => true
  | gv :: gs, v0 :: r0, v1 :: r1, v2 :: r2, v3 :: r3, v4 :: r4 =>
      let fn : ℤ := ((facLit[n]?).getD 0 : ℤ)
      let d0 : ℕ := m + n + e0p1 - 1
      let s : ℤ :=
        (v0 * ((invFac35Lit[d0]?).getD 0 : ℤ)) * p0 +
        (v1 * ((invFac35Lit[d0 + 1]?).getD 0 : ℤ)) * p1 +
        (v2 * ((invFac35Lit[d0 + 2]?).getD 0 : ℤ)) * p2 +
        (v3 * ((invFac35Lit[d0 + 3]?).getD 0 : ℤ)) * p3 +
        (v4 * ((invFac35Lit[d0 + 4]?).getD 0 : ℤ)) * p4
      let rhs : ℤ := (fm * fn) * s
      if ((K_lhs : ℤ) * gv) == rhs then
        checkEntryRow e0p1 m (n + 1) fm p0 p1 p2 p3 p4 gs r0 r1 r2 r3 r4
      else false
  | _, _, _, _, _, _ => false

def checkEntryRows (g : Frontier318Linear.Rows) (rowsB : List ℕ) (e0p1 m : ℕ) (p0 p1 p2 p3 p4 : ℤ) :
    List ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | [], [], [], [], [], [] => true
  | i :: is, r0 :: f0, r1 :: f1, r2 :: f2, r3 :: f3, r4 :: f4 =>
      let fm : ℤ := ((facLit[m]?).getD 0 : ℤ)
      let gRow := pickSorted ((g[i]?).getD #[]).toList 0 rowsB
      if checkEntryRow e0p1 m 1 fm p0 p1 p2 p3 p4 gRow r0 r1 r2 r3 r4 then
        checkEntryRows g rowsB e0p1 (m + 1) p0 p1 p2 p3 p4 is f0 f1 f2 f3 f4
      else false
  | _, _, _, _, _, _ => false

def checkBlock (g : Frontier318Linear.Rows) (a b : ℕ) : Bool :=
  let la := (FrontierGramCollect.labels[a]?).getD []
  let lb := (FrontierGramCollect.labels[b]?).getD []
  let rowsA := (labelRowsArr[a]?).getD []
  let rowsB := (labelRowsArr[b]?).getD []
  let ma := rowsA.length
  let mb := rowsB.length
  let e0p1 := labelWeight la + labelWeight lb
  if Nat.blt (e0p1 + 4) 27 && Nat.blt (ma + mb + e0p1 + 3) 36 then
    let e0 : ℤ := (e0p1 : ℤ) - 1
    let (ok, G5) := scatter e0 (profileTerms24 la lb)
    if ok then
      let f0 := pascalBlock ma mb G5.g0
      let f1 := pascalBlock ma mb G5.g1
      let f2 := pascalBlock ma mb G5.g2
      let f3 := pascalBlock ma mb G5.g3
      let f4 := pascalBlock ma mb G5.g4
      let p0 : ℤ := ((powThetaLit[e0p1]?).getD 0 : ℤ)
      let p1 : ℤ := ((powThetaLit[e0p1 + 1]?).getD 0 : ℤ)
      let p2 : ℤ := ((powThetaLit[e0p1 + 2]?).getD 0 : ℤ)
      let p3 : ℤ := ((powThetaLit[e0p1 + 3]?).getD 0 : ℤ)
      let p4 : ℤ := ((powThetaLit[e0p1 + 4]?).getD 0 : ℤ)
      checkEntryRows g rowsB e0p1 1 p0 p1 p2 p3 p4 rowsA f0 f1 f2 f3 f4
    else false
  else false

def checkPair (g : Frontier318Linear.Rows) (p : ℕ) : Bool :=
  let (a, b) := pairOfIdx p
  checkBlock g a b

def checkSymRow (g : Frontier318Linear.Rows) (i : ℕ) : Bool :=
  let ri := (g[i]?).getD #[]
  (List.range 146).all fun j =>
    ((ri[j]?).getD 0) == (((g[j]?).getD #[])[i]?).getD 0

private theorem checkEntryRow_get (e0p1 m n0 : ℕ) (fm p0 p1 p2 p3 p4 : ℤ)
    (gs r0 r1 r2 r3 r4 : List ℤ) (h : checkEntryRow e0p1 m n0 fm p0 p1 p2 p3 p4 gs r0 r1 r2 r3 r4 = true)
    {k : ℕ} (hk : k < gs.length) :
    (K_lhs : ℤ) * (gs[k]?).getD 0 =
      (fm * ((facLit[n0 + k]?).getD 0 : ℤ)) *
        (((r0[k]?).getD 0 * ((invFac35Lit[m + (n0 + k) + e0p1 - 1]?).getD 0 : ℤ)) * p0 +
         ((r1[k]?).getD 0 * ((invFac35Lit[m + (n0 + k) + e0p1 - 1 + 1]?).getD 0 : ℤ)) * p1 +
         ((r2[k]?).getD 0 * ((invFac35Lit[m + (n0 + k) + e0p1 - 1 + 2]?).getD 0 : ℤ)) * p2 +
         ((r3[k]?).getD 0 * ((invFac35Lit[m + (n0 + k) + e0p1 - 1 + 3]?).getD 0 : ℤ)) * p3 +
         ((r4[k]?).getD 0 * ((invFac35Lit[m + (n0 + k) + e0p1 - 1 + 4]?).getD 0 : ℤ)) * p4) := by
  induction gs generalizing n0 r0 r1 r2 r3 r4 k with
  | nil => simp at hk
  | cons gv gs ih =>
    cases r0 with | nil => simp [checkEntryRow] at h | cons v0 r0 =>
    cases r1 with | nil => simp [checkEntryRow] at h | cons v1 r1 =>
    cases r2 with | nil => simp [checkEntryRow] at h | cons v2 r2 =>
    cases r3 with | nil => simp [checkEntryRow] at h | cons v3 r3 =>
    cases r4 with | nil => simp [checkEntryRow] at h | cons v4 r4 =>
    unfold checkEntryRow at h
    dsimp only at h
    split at h
    · rename_i heq
      cases k with
      | zero => simpa using (beq_iff_eq.mp heq)
      | succ k =>
        simp only [List.length_cons] at hk
        have := ih (n0 + 1) r0 r1 r2 r3 r4 h (k := k) (by omega)
        simpa [show n0 + 1 + k = n0 + (k + 1) by omega] using this
    · simp at h

private theorem checkEntryRows_get (g : Frontier318Linear.Rows) (rowsB : List ℕ) (e0p1 m0 : ℕ)
    (p0 p1 p2 p3 p4 : ℤ) (rowsA : List ℕ) (f0 f1 f2 f3 f4 : List (List ℤ))
    (hinc : strictInc 0 rowsB = true)
    (h : checkEntryRows g rowsB e0p1 m0 p0 p1 p2 p3 p4 rowsA f0 f1 f2 f3 f4 = true)
    {a b : ℕ} (ha : a < rowsA.length) (hb : b < rowsB.length) :
    let i := (rowsA[a]?).getD 0
    let j := (rowsB[b]?).getD 0
    (K_lhs : ℤ) * (((g[i]?).getD #[])[j]?).getD 0 =
      (((facLit[m0 + a]?).getD 0 : ℤ) * ((facLit[1 + b]?).getD 0 : ℤ)) *
        (((((f0[a]?).getD [])[b]?).getD 0 * ((invFac35Lit[(m0 + a) + (1 + b) + e0p1 - 1]?).getD 0 : ℤ)) * p0 +
         ((((f1[a]?).getD [])[b]?).getD 0 * ((invFac35Lit[(m0 + a) + (1 + b) + e0p1 - 1 + 1]?).getD 0 : ℤ)) * p1 +
         ((((f2[a]?).getD [])[b]?).getD 0 * ((invFac35Lit[(m0 + a) + (1 + b) + e0p1 - 1 + 2]?).getD 0 : ℤ)) * p2 +
         ((((f3[a]?).getD [])[b]?).getD 0 * ((invFac35Lit[(m0 + a) + (1 + b) + e0p1 - 1 + 3]?).getD 0 : ℤ)) * p3 +
         ((((f4[a]?).getD [])[b]?).getD 0 * ((invFac35Lit[(m0 + a) + (1 + b) + e0p1 - 1 + 4]?).getD 0 : ℤ)) * p4) := by
  induction rowsA generalizing m0 f0 f1 f2 f3 f4 a with
  | nil => simp at ha
  | cons i is ih =>
    cases f0 with | nil => simp [checkEntryRows] at h | cons r0 f0 =>
    cases f1 with | nil => simp [checkEntryRows] at h | cons r1 f1 =>
    cases f2 with | nil => simp [checkEntryRows] at h | cons r2 f2 =>
    cases f3 with | nil => simp [checkEntryRows] at h | cons r3 f3 =>
    cases f4 with | nil => simp [checkEntryRows] at h | cons r4 f4 =>
    unfold checkEntryRows at h
    dsimp only at h
    split at h
    · rename_i hrow
      cases a with
      | zero =>
        have hpick : pickSorted ((g[i]?).getD #[]).toList 0 rowsB =
            rowsB.map (fun j => (((g[i]?).getD #[]).toList[j]?).getD 0) := by
          simpa using pickSorted_sound ((g[i]?).getD #[]).toList 0 rowsB hinc
        have hplen : (pickSorted ((g[i]?).getD #[]).toList 0 rowsB).length = rowsB.length := by
          rw [hpick]; simp
        have hres := checkEntryRow_get e0p1 m0 1 ((facLit[m0]?).getD 0 : ℤ) p0 p1 p2 p3 p4 _ r0 r1 r2 r3 r4 hrow (hplen ▸ hb)
        rw [hpick] at hres
        have hjb : ((rowsB.map (fun j => (((g[i]?).getD #[]).toList[j]?).getD 0))[b]?).getD 0 =
            (((g[i]?).getD #[])[(rowsB[b]?).getD 0]?).getD 0 := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hb]
          simp [Array.getElem?_toList]
        rw [hjb] at hres
        simpa using hres
      | succ a =>
        simp only [List.length_cons] at ha
        have := ih (m0 + 1) f0 f1 f2 f3 f4 h (a := a) (by omega)
        simpa [show m0 + 1 + a = m0 + (a + 1) by omega] using this
    · simp at h

theorem block_sound (g : Frontier318Linear.Rows) {a b : ℕ} (ha : a < 23) (hb : b < 23)
    (hblk : checkBlock g a b = true)
    {i j : Fin 146}
    (hia : (FrontierGramCollect.labelCodes[i.val]?).getD 0 = a)
    (hjb : (FrontierGramCollect.labelCodes[j.val]?).getD 0 = b) :
    ((FortyBoxArray.read g i j : ℤ) : ℚ) = (Frontier318Finite.gden : ℚ) * FrontierDetectors.gramAt i j := by
  have hlayI := of_decide_eq_true (List.all_eq_true.mp detector_layout_check i.val (List.mem_range.mpr i.isLt))
  have hlayJ := of_decide_eq_true (List.all_eq_true.mp detector_layout_check j.val (List.mem_range.mpr j.isLt))
  have hlrA := List.all_eq_true.mp labelRows_check a (List.mem_range.mpr ha)
  have hlrB := List.all_eq_true.mp labelRows_check b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlrA hlrB
  rcases hlrA with ⟨⟨_, hlaLen⟩, hmaLe⟩
  rcases hlrB with ⟨⟨hincB, hlbLen⟩, hmbLe⟩
  rw [hia] at hlayI; rw [hjb] at hlayJ
  rcases hlayI with ⟨_, hrowIL, hm1, hmLe, hrowIIdx⟩
  rcases hlayJ with ⟨_, hrowJL, hn1, hnLe, hrowJIdx⟩
  set la := (FrontierGramCollect.labels[a]?).getD []
  set lb := (FrontierGramCollect.labels[b]?).getD []
  set rowsA := (labelRowsArr[a]?).getD []
  set rowsB := (labelRowsArr[b]?).getD []
  set ma := rowsA.length
  set mb := rowsB.length
  set e0p1 := labelWeight la + labelWeight lb
  set e0 : ℤ := (e0p1 : ℤ) - 1
  set m := (FrontierDetectors.row i).2
  set n := (FrontierDetectors.row j).2
  have hri : (FrontierDetectors.rows[i.val]?).getD ([], 0) = FrontierDetectors.row i := by
    simp [FrontierDetectors.row, Array.getElem?_eq_getElem (show i.val < FrontierDetectors.rows.size from i.isLt)]
  have hrj : (FrontierDetectors.rows[j.val]?).getD ([], 0) = FrontierDetectors.row j := by
    simp [FrontierDetectors.row, Array.getElem?_eq_getElem (show j.val < FrontierDetectors.rows.size from j.isLt)]
  rw [hri] at hrowIL hm1 hmLe hrowIIdx
  rw [hrj] at hrowJL hn1 hnLe hrowJIdx
  unfold checkBlock at hblk
  dsimp only at hblk
  split at hblk
  · rename_i hcond
    simp only [Bool.and_eq_true, Nat.blt] at hcond
    have he0p1_lt : e0p1 + 4 < 27 := of_decide_eq_true hcond.1
    have hmaxd_lt : ma + mb + e0p1 + 3 < 36 := of_decide_eq_true hcond.2
    cases hsc : scatter e0 (profileTerms24 la lb) with
    | mk ok G5 =>
      rw [hsc] at hblk
      dsimp only at hblk
      cases ok with
      | false => simp at hblk
      | true =>
        simp only [if_true] at hblk
        obtain ⟨hBnd, hScSum⟩ := scatter_sound e0 (profileTerms24 la lb) G5 hsc
        have hma : m - 1 < ma := by omega
        have hnb : n - 1 < mb := by omega
        have hrowEq := checkEntryRows_get g rowsB e0p1 1
          ((powThetaLit[e0p1]?).getD 0 : ℤ) ((powThetaLit[e0p1 + 1]?).getD 0 : ℤ)
          ((powThetaLit[e0p1 + 2]?).getD 0 : ℤ) ((powThetaLit[e0p1 + 3]?).getD 0 : ℤ)
          ((powThetaLit[e0p1 + 4]?).getD 0 : ℤ) rowsA
          (pascalBlock ma mb G5.g0) (pascalBlock ma mb G5.g1) (pascalBlock ma mb G5.g2)
          (pascalBlock ma mb G5.g3) (pascalBlock ma mb G5.g4) hincB hblk hma hnb
        dsimp only at hrowEq
        rw [hrowIIdx, hrowJIdx, Option.getD_some, Option.getD_some] at hrowEq
        have hread : FortyBoxArray.read g i j = (((g[i.val]?).getD #[])[j.val]?).getD 0 := rfl
        rw [← hread] at hrowEq
        -- Substitute each pascalBlock entry with gridSum
        have hpb : ∀ (gr : Grid16),
            ((((pascalBlock ma mb gr)[m - 1]?).getD [])[n - 1]?).getD 0 =
              gridSum gr ((m : ℤ) + 14) ((n : ℤ) + 14) := by
          intro gr
          obtain ⟨_, hpr⟩ := pascalBlock_sound gr ma mb
          obtain ⟨rw0, hrw0, _, hval0⟩ := hpr (m - 1) hma
          rw [hrw0, Option.getD_some, hval0 (n - 1) hnb]
          rw [show ((m - 1 : ℕ) : ℤ) + 15 = (m : ℤ) + 14 by omega,
              show ((n - 1 : ℕ) : ℤ) + 15 = (n : ℤ) + 14 by omega]
        rw [hpb G5.g0, hpb G5.g1, hpb G5.g2, hpb G5.g3, hpb G5.g4] at hrowEq
        have hmEq : 1 + (m - 1) = m := by omega
        have hnEq : 1 + (n - 1) = n := by omega
        rw [hmEq, hnEq] at hrowEq
        -- Cast hrowEq to ℚ and equate RHS with (K_lhs * gden) * gramAt i j
        have hqEq : ((K_lhs : ℤ) : ℚ) * ((FortyBoxArray.read g i j : ℤ) : ℚ) =
            (((((facLit[m]?).getD 0 : ℤ) * ((facLit[n]?).getD 0 : ℤ)) *
              ((gridSum G5.g0 (m + 14) (n + 14) * ((invFac35Lit[m + n + e0p1 - 1]?).getD 0 : ℤ)) * ((powThetaLit[e0p1]?).getD 0 : ℤ) +
               (gridSum G5.g1 (m + 14) (n + 14) * ((invFac35Lit[m + n + e0p1 - 1 + 1]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 1]?).getD 0 : ℤ) +
               (gridSum G5.g2 (m + 14) (n + 14) * ((invFac35Lit[m + n + e0p1 - 1 + 2]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 2]?).getD 0 : ℤ) +
               (gridSum G5.g3 (m + 14) (n + 14) * ((invFac35Lit[m + n + e0p1 - 1 + 3]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 3]?).getD 0 : ℤ) +
               (gridSum G5.g4 (m + 14) (n + 14) * ((invFac35Lit[m + n + e0p1 - 1 + 4]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 4]?).getD 0 : ℤ)) : ℤ) : ℚ) := by
          exact_mod_cast hrowEq
        -- Express (K_lhs * gden) * gramAt i j via scatter_sound
        have hgram : ((K_lhs : ℤ) : ℚ) * ((Frontier318Finite.gden : ℚ) * FrontierDetectors.gramAt i j) =
            ((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) *
              ((1 / 24 : ℚ) * ((profileTerms24 la lb).map fun t =>
                (t.w24 : ℚ) * FrontierGramCollect.price m n FrontierDetectors.theta ⟨t.s, t.u, t.v⟩).sum) := by
          unfold FrontierDetectors.gramAt
          rw [← hrowIL, ← hrowJL, gram_eq_profileTerms24 la lb hlaLen hlbLen m n FrontierDetectors.theta]
          ring
        -- Push factor inside the list sum and apply price_eq_scaled_binom
        set valFn : ℕ → ℕ → ℕ → ℚ := fun r si ui =>
          (((facLit[m]?).getD 0 : ℤ) : ℚ) * (((facLit[n]?).getD 0 : ℤ) : ℚ) *
            (binomZ ((m : ℤ) - ((si : ℤ) - 14)) ((n : ℤ) - ((ui : ℤ) - 14)) : ℚ) *
            (((invFac35Lit[m + n + e0p1 - 1 + r]?).getD 0 : ℤ) : ℚ) *
            (((powThetaLit[e0p1 + r]?).getD 0 : ℤ) : ℚ)
        have htermEq : ∀ t ∈ profileTerms24 la lb,
            ((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) *
              ((1 / 24 : ℚ) * ((t.w24 : ℚ) * FrontierGramCollect.price m n FrontierDetectors.theta ⟨t.s, t.u, t.v⟩)) =
            (t.w24 : ℚ) * valFn (-t.v - t.s - t.u - e0).toNat (t.s + 14).toNat (t.u + 14).toNat := by
          intro t ht
          rcases hBnd t ht with ⟨hv, hs0, hs1, hu0, hu1, heL, heU⟩
          have hps := price_eq_scaled_binom m n t.s t.u t.v hv (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          dsimp only at hps
          have h1 : ((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) *
              ((1 / 24 : ℚ) * ((t.w24 : ℚ) * FrontierGramCollect.price m n FrontierDetectors.theta ⟨t.s, t.u, t.v⟩)) =
              (t.w24 : ℚ) * (((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) *
                ((1 / 24 : ℚ) * FrontierGramCollect.price m n FrontierDetectors.theta ⟨t.s, t.u, t.v⟩)) := by ring
          rw [h1, hps]
          simp only [valFn]
          have hsi : (((t.s + 14).toNat : ℤ) - 14) = t.s := by omega
          have hui : (((t.u + 14).toNat : ℤ) - 14) = t.u := by omega
          have hdi : ((m : ℤ) + n + (-t.v - t.s - t.u)).toNat = m + n + e0p1 - 1 + (-t.v - t.s - t.u - e0).toNat := by omega
          have heki : (-t.v - t.s - t.u + 1).toNat = e0p1 + (-t.v - t.s - t.u - e0).toNat := by omega
          rw [hsi, hui, hdi, heki]
          push_cast; ring
        have hlistMul : ∀ (c : ℚ) (l : List IntTerm) (f : IntTerm → ℚ),
            c * (l.map f).sum = (l.map fun t => c * f t).sum := by
          intro c l f; induction l with
          | nil => simp
          | cons x xs ih => simp [mul_add, ih]
        rw [hlistMul, hlistMul] at hgram
        have hmapEq : ((profileTerms24 la lb).map fun t =>
            ((K_lhs : ℤ) * Frontier318Finite.gden : ℚ) *
              ((1 / 24 : ℚ) * ((t.w24 : ℚ) * FrontierGramCollect.price m n FrontierDetectors.theta ⟨t.s, t.u, t.v⟩))) =
            ((profileTerms24 la lb).map fun t =>
              (t.w24 : ℚ) * valFn (-t.v - t.s - t.u - e0).toNat (t.s + 14).toNat (t.u + 14).toNat) :=
          List.map_congr_left htermEq
        rw [hmapEq, hScSum valFn] at hgram
        -- Expand ∑ r ∈ Finset.range 5 into r = 0,1,2,3,4 and match hqEq!
        have hrange5 : ∀ (F : ℕ → ℚ), ∑ r ∈ Finset.range 5, F r = F 0 + F 1 + F 2 + F 3 + F 4 := by
          intro F; simp [Finset.sum_range_succ]
        rw [hrange5] at hgram
        have hbucket : ∀ (r : ℕ),
            (∑ si ∈ Finset.range 16, ∑ ui ∈ Finset.range 16,
              ((get16 (get16 (getG5 G5 r) si) ui : ℤ) : ℚ) * valFn r si ui) =
            (((facLit[m]?).getD 0 : ℤ) : ℚ) * (((facLit[n]?).getD 0 : ℤ) : ℚ) *
              ((gridSum (getG5 G5 r) (m + 14) (n + 14) : ℚ) *
                (((invFac35Lit[m + n + e0p1 - 1 + r]?).getD 0 : ℤ) : ℚ)) *
                (((powThetaLit[e0p1 + r]?).getD 0 : ℤ) : ℚ) := by
          intro r
          unfold gridSum
          push_cast
          simp only [valFn, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun si _ => Finset.sum_congr rfl fun ui _ => ?_
          rw [show (m : ℤ) - ((si : ℤ) - 14) = ((m : ℤ) + 14) - (si : ℤ) by omega,
              show (n : ℤ) - ((ui : ℤ) - 14) = ((n : ℤ) + 14) - (ui : ℤ) by omega]
          push_cast; ring
        rw [hbucket 0, hbucket 1, hbucket 2, hbucket 3, hbucket 4] at hgram
        simp only [getG5, Nat.add_zero] at hgram
        have hboth : ((K_lhs : ℤ) : ℚ) * ((FortyBoxArray.read g i j : ℤ) : ℚ) =
            ((K_lhs : ℤ) : ℚ) * ((Frontier318Finite.gden : ℚ) * FrontierDetectors.gramAt i j) := by
          rw [hqEq, hgram]; push_cast; ring
        have hkne : ((K_lhs : ℤ) : ℚ) ≠ 0 := by norm_num [K_lhs]
        exact mul_left_cancel₀ hkne hboth
  · simp at hblk

theorem provider_of_checks (g : Frontier318Linear.Rows)
    (hpairs : Frontier318Product.All (fun p => checkPair g p = true) 276)
    (hsym : Frontier318Product.All (fun i => checkSymRow g i = true) 146)
    (i j : Fin 146) :
    ((FortyBoxArray.read g i j : ℤ) : ℚ) =
      (Frontier318Finite.gden : ℚ) * Frontier318Finite.qG i j := by
  change ((FortyBoxArray.read g i j : ℤ) : ℚ) = (Frontier318Finite.gden : ℚ) * FrontierDetectors.gramAt i j
  have hlayI := of_decide_eq_true (List.all_eq_true.mp detector_layout_check i.val (List.mem_range.mpr i.isLt))
  have hlayJ := of_decide_eq_true (List.all_eq_true.mp detector_layout_check j.val (List.mem_range.mpr j.isLt))
  set a := (FrontierGramCollect.labelCodes[i.val]?).getD 0
  set b := (FrontierGramCollect.labelCodes[j.val]?).getD 0
  have ha : a < 23 := hlayI.1
  have hb : b < 23 := hlayJ.1
  by_cases hab : a ≤ b
  · have hup := List.all_eq_true.mp (List.all_eq_true.mp pairOfIdx_check a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
    simp only [hab, ite_true, decide_eq_true_eq] at hup
    have hc := Frontier318Product.all_get hpairs hup.1
    simp only [checkPair, hup.2] at hc
    exact block_sound g ha hb hc rfl rfl
  · have hba : b ≤ a := by omega
    have hup := List.all_eq_true.mp (List.all_eq_true.mp pairOfIdx_check b (List.mem_range.mpr hb)) a (List.mem_range.mpr ha)
    simp only [hba, ite_true, decide_eq_true_eq] at hup
    have hc := Frontier318Product.all_get hpairs hup.1
    simp only [checkPair, hup.2] at hc
    have hji := block_sound g hb ha hc rfl rfl
    have hsr := Frontier318Product.all_get hsym i.isLt
    have hsij := beq_iff_eq.mp (List.all_eq_true.mp hsr j.val (List.mem_range.mpr j.isLt))
    have hreq : FortyBoxArray.read g i j = FortyBoxArray.read g j i := hsij
    rw [hreq, hji, gramAt_symm i j]

/-! ### Fast elaboration-time recipe to generate the 146x146 `gRows` witness table -/

def buildEntry (a b m n : ℕ) (f0 f1 f2 f3 f4 : List (List ℤ)) : ℤ :=
  let la := (FrontierGramCollect.labels[a]?).getD []
  let lb := (FrontierGramCollect.labels[b]?).getD []
  let e0p1 := labelWeight la + labelWeight lb
  let d0 := m + n + e0p1 - 1
  let fm : ℤ := ((facLit[m]?).getD 0 : ℤ)
  let fn : ℤ := ((facLit[n]?).getD 0 : ℤ)
  let v0 := (((f0[m - 1]?).getD [])[n - 1]?).getD 0
  let v1 := (((f1[m - 1]?).getD [])[n - 1]?).getD 0
  let v2 := (((f2[m - 1]?).getD [])[n - 1]?).getD 0
  let v3 := (((f3[m - 1]?).getD [])[n - 1]?).getD 0
  let v4 := (((f4[m - 1]?).getD [])[n - 1]?).getD 0
  let s : ℤ :=
    (v0 * ((invFac35Lit[d0]?).getD 0 : ℤ)) * ((powThetaLit[e0p1]?).getD 0 : ℤ) +
    (v1 * ((invFac35Lit[d0 + 1]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 1]?).getD 0 : ℤ) +
    (v2 * ((invFac35Lit[d0 + 2]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 2]?).getD 0 : ℤ) +
    (v3 * ((invFac35Lit[d0 + 3]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 3]?).getD 0 : ℤ) +
    (v4 * ((invFac35Lit[d0 + 4]?).getD 0 : ℤ)) * ((powThetaLit[e0p1 + 4]?).getD 0 : ℤ)
  ((fm * fn) * s) / (K_lhs : ℤ)

def gRowsDef : Frontier318Linear.Rows :=
  let blocks : Array (Array (List (List ℤ) × List (List ℤ) × List (List ℤ) × List (List ℤ) × List (List ℤ))) :=
    Array.ofFn fun a : Fin 23 => Array.ofFn fun b : Fin 23 =>
      if a.val ≤ b.val then
        let la := (FrontierGramCollect.labels[a.val]?).getD []
        let lb := (FrontierGramCollect.labels[b.val]?).getD []
        let ma := ((labelRowsArr[a.val]?).getD []).length
        let mb := ((labelRowsArr[b.val]?).getD []).length
        let e0 : ℤ := ((labelWeight la + labelWeight lb : ℕ) : ℤ) - 1
        let G5 := (scatter e0 (profileTerms24 la lb)).2
        (pascalBlock ma mb G5.g0, pascalBlock ma mb G5.g1, pascalBlock ma mb G5.g2,
         pascalBlock ma mb G5.g3, pascalBlock ma mb G5.g4)
      else ([], [], [], [], [])
  Array.ofFn fun i : Fin 146 => Array.ofFn fun j : Fin 146 =>
    let a := (FrontierGramCollect.labelCodes[i.val]?).getD 0
    let b := (FrontierGramCollect.labelCodes[j.val]?).getD 0
    let m := (FrontierDetectors.row i).2
    let n := (FrontierDetectors.row j).2
    if a ≤ b then
      let (f0, f1, f2, f3, f4) := ((blocks[a]?).getD #[])[b]!
      buildEntry a b m n f0 f1 f2 f3 f4
    else
      let (f0, f1, f2, f3, f4) := ((blocks[b]?).getD #[])[a]!
      buildEntry b a n m f0 f1 f2 f3 f4

#print axioms provider_of_checks
end FrontierGFastPascal
