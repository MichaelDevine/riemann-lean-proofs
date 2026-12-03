/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Mixed zero means of the unmarked short detectors against the word values, under RH.
   For a cut `ψ H` with `0 < H` and `ψ H < 1/2`, a taper power `n + 1` and a valid word of at most
   four letters, the mean of detector times conjugate word value tends to the rational number
   `shortMixedWord H n q`. The analytic limit is the published one (`physicalWord`, stated for
   every cut below one half); this file redoes only the evaluation of its kernel integral, for
   the unmarked label and a general cut. The published evaluation is the case `H = 1/2`.
   The table is written as the proof produces it: a signed sum over the subsets `S` of the
   letters (the letters inside the detector), each term a product of spectator moments and a
   truncated corner sum `truncH`. -/
import ShortDetectors
import FrontierHomogeneousWords4
noncomputable section
open MeasureTheory Filter Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed FrontierWords
open FortyBoxGram.Physical Distinct67.WPD.MMAux
open FrontierMixedTable (WP corners cm)
open scoped BigOperators
namespace FrontierCubature
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### The corner sum at a general cut -/

/-- Corner sum at the cut `H` (in units of `ψ`): the integral of translated monomials against
`(1 - x / H)^j` on `x ≤ H`. `FrontierMixedTable.trunc` is the case `H = 1/2`. -/
def truncH (H : ℚ) (ws : List WP) (j : ℕ) : ℚ :=
  ((corners ws).map fun a => if a.1 ≤ H then
    a.2.2 * (j.factorial : ℚ) * (H - a.1) ^ (j + a.2.1) /
      (((j + a.2.1).factorial : ℚ) * H ^ j) else 0).sum

theorem trunc_integralH (H : ℚ) (hH : 0 < H) (ws : List WP) (j : ℕ) (hj : 0 < j) :
    ((H:ℝ)⁻¹) ^ j * boxInt ws j (H:ℝ) = (truncH H ws j : ℝ) := by
  have hH0 : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [boxInt_formula ws j hj]; unfold truncH
  generalize corners ws = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, mul_add, ih]
    congr 1
    by_cases h : a.1 ≤ H
    · rw [if_pos h]
      have h' : (a.1:ℝ) ≤ (H:ℝ) := by exact_mod_cast h
      rw [evalTerm, ramp, max_eq_left (sub_nonneg.mpr h')]
      push_cast
      rw [inv_pow]
      field_simp
    · rw [if_neg h, Rat.cast_zero]
      have h' : (H:ℝ) ≤ (a.1:ℝ) := by exact_mod_cast (le_of_not_ge h)
      rw [evalTerm, ramp, max_eq_right (sub_nonpos.mpr h'), zero_pow (by omega : j + a.2.1 ≠ 0)]
      ring

/-! ### The kernel of the unmarked detector at a general cut -/

/-- The clipped power `(1 - a / H)^j` of the active sum `a`, zero beyond `H`. -/
def capH (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (t : Fin d → ℝ) : ℝ :=
  H⁻¹ ^ j * ramp j H (active s t)

theorem active_cont {d : ℕ} (s : Fin d → Bool) : Continuous (active s) :=
  continuous_finsetSum _ fun i _ => by
    by_cases h : s i = true <;> simp [h] <;> fun_prop

theorem capH_cont (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) : Continuous (capH H s j) :=
  continuous_const.mul ((ramp_continuous j H).comp (active_cont s))

/-- One subset term of the kernel of the unmarked detector with taper power `j` at the cut `ψ H`. -/
def realPartH (H : ℝ) {d : ℕ} (j : ℕ) (s : Fin d → Bool) (t : Fin d → ℝ) : ℝ :=
  ((1 - (psi:ℝ) * markSum (fun i => !s i) t 1) ^ 2 / 2 - (psi:ℝ) ^ 2 * markSum (fun i => !s i) t 2) *
      capH H s j t +
    (1 - (psi:ℝ) * markSum (fun i => !s i) t 1) * ((psi:ℝ) * H / ((j:ℝ) + 1)) * capH H s (j + 1) t

theorem scaled_capH {H : ℝ} (hH : 0 < H) {d : ℕ} (S : Finset (Fin d)) (t : Fin d → ℝ) (j : ℕ)
    (hj : 0 < j) :
    cutoffPower ((psi:ℝ) * H) (FortyBoxMarked.Mixed.shared S (fun i => (psi:ℝ) * t i) 1) j =
      capH H (fun i => decide (i ∈ S)) j t := by
  rw [scaled_mark, pow_one]
  let s := fun i => decide (i ∈ S)
  have A : markSum s t 1 = active s t := by simp [markSum, active]
  change cutoffPower ((psi:ℝ) * H) ((psi:ℝ) * markSum s t 1) j = _
  rw [A]
  have hp : 0 < (psi:ℝ) := by norm_num [FrontierWords.psi]
  have iff' : ((psi:ℝ) * active s t ≤ (psi:ℝ) * H) ↔ active s t ≤ H := by
    constructor <;> intro h <;> nlinarith
  rw [cutoffPower, capH, ramp, if_congr iff' rfl rfl]
  by_cases h : active s t ≤ H
  · rw [if_pos h, max_eq_left (sub_nonneg.mpr h), ← mul_pow]
    congr 1
    field_simp
  · rw [if_neg h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), zero_pow hj.ne', mul_zero]

theorem part_agreesH {H : ℝ} (hH : 0 < H) {d : ℕ} (n : ℕ) (S : Finset (Fin d)) (t : Fin d → ℝ)
    (ht : ∀ i, 0 ≤ t i) :
    side ((psi:ℝ) * H) .empty n S (fun i => (psi:ℝ) * t i) =
      realPartH H (n + 1) (fun i => decide (i ∈ S)) t := by
  let u := fun i => (psi:ℝ) * t i
  have hp : 0 < (psi:ℝ) := by norm_num [FrontierWords.psi]
  have hθ : 0 < (psi:ℝ) * H := mul_pos hp hH
  have hs : 0 ≤ FortyBoxMarked.Mixed.shared S u 1 :=
    Finset.sum_nonneg fun i _ => pow_nonneg (mul_nonneg hp.le (ht i)) _
  have P : Pc (X ^ (n + 1)) ((psi:ℝ) * H) (FortyBoxMarked.Mixed.shared S u 1) =
      cutoffPower ((psi:ℝ) * H) (FortyBoxMarked.Mixed.shared S u 1) (n + 1) := by
    rw [← Pc_eq (by simp) hθ hs]; simp [Ptilde, cutoffPower, hs]
  have P' := P.trans (scaled_capH hH S t (n + 1) (by omega))
  have D : FrontierMarked.nativeFree ((psi:ℝ) * H) n (FortyBoxMarked.Mixed.shared S u 1) 0 =
      ((psi:ℝ) * H / (((n + 1 : ℕ) : ℝ) + 1)) * capH H (fun i => decide (i ∈ S)) (n + 1 + 1) t := by
    have hb : FortyBoxMixedMoments.betaCoef 0 (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      unfold FortyBoxMixedMoments.betaCoef
      rw [show 0 + (n + 1) + 1 = (n + 1) + 1 by omega, Nat.factorial_succ (n + 1)]
      have hf : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hn : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      simp
    unfold FrontierMarked.nativeFree
    rw [show 0 + (n + 1) + 1 = n + 1 + 1 by omega, scaled_capH hH S t _ (by omega), hb]
    ring
  have O : (fun i => decide (i ∈ Sᶜ)) = (fun i => !decide (i ∈ S)) := by funext i; simp
  change (∑ i : Fin 4, (allocations .empty (FortyBoxMarked.Mixed.shared S u) i).2 *
      FrontierMarked.computedFree ((psi:ℝ) * H) (allocations .empty (FortyBoxMarked.Mixed.shared S u) i).1 n
        (FortyBoxMarked.Mixed.shared S u 1) (FortyBoxMarked.Mixed.shared Sᶜ u 1)
        (FortyBoxMarked.Mixed.shared Sᶜ u 2)) = _
  simp only [allocations, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.succ_zero_eq_one, FrontierMarked.computedFree, P', D, realPartH]
  simp only [u, scaled_mark, O, pow_one]
  simp
  ring

/-- The kernel of the unmarked detector, as the signed sum of its subset terms. -/
def completeH (H : ℝ) {d : ℕ} (n : ℕ) (t : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1:ℝ) ^ S.card * realPartH H (n + 1) (fun i => decide (i ∈ S)) t

/-- The integral of the unmarked kernel at the cut `ψ H` against a product of channels. -/
def unsignedH (H : ℝ) {d : ℕ} (n : ℕ) (c : Fin d → ℕ) : ℝ :=
  ∫ u, cells (psi:ℝ) c u * FrontierMarked.externalKernel ((psi:ℝ) * H) .empty n u

theorem unsigned_completeH {H : ℝ} (hH : 0 < H) {d : ℕ} (n : ℕ) (c : Fin d → ℕ) :
    unsignedH H n c = rectangle d c (completeH H n) := by
  have hp : 0 < (psi:ℝ) := by norm_num [FrontierWords.psi]
  rw [unsignedH, product_dilate hp _ _ (ext_cont (mul_pos hp hH) _ _)]
  apply rectangle_nonnegative; intro t ht
  apply Finset.sum_congr rfl; intro S _
  exact congrArg (fun x => (-1:ℝ) ^ S.card * x) (part_agreesH hH n S t ht)

/-! ### Monomials in the spectator letters -/

/-- Exponent vector of `t i`. -/
def e1 {d : ℕ} (i : Fin d) : Fin d → ℕ := fun m => if i = m then 1 else 0
/-- Exponent vector of `t i * t k`. -/
def e2 {d : ℕ} (i k : Fin d) : Fin d → ℕ := fun m => (if i = m then 1 else 0) + (if k = m then 1 else 0)
/-- Exponent vector of `t i ^ 2`. -/
def e11 {d : ℕ} (i : Fin d) : Fin d → ℕ := fun m => if i = m then 2 else 0

theorem mon_zero {d : ℕ} (t : Fin d → ℝ) : mon (fun _ => 0) t = 1 := by simp [mon]

theorem mon_e1 {d : ℕ} (i : Fin d) (t : Fin d → ℝ) : mon (e1 i) t = t i := by
  simp only [mon, e1, Finset.prod_pow_boole, Finset.mem_univ, if_true]

theorem mon_e2 {d : ℕ} (i k : Fin d) (t : Fin d → ℝ) : mon (e2 i k) t = t i * t k := by
  simp only [mon, e2, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_boole, Finset.mem_univ,
    if_true]

theorem mon_e11 {d : ℕ} (i : Fin d) (t : Fin d → ℝ) : mon (e11 i) t = t i ^ 2 := by
  have h : ∀ m, t m ^ (if i = m then 2 else 0) = (t m ^ 2) ^ (if i = m then 1 else 0) := by
    intro m; split_ifs <;> simp
  simp only [mon, e11, h, Finset.prod_pow_boole, Finset.mem_univ, if_true]

theorem mon_cont {d : ℕ} (p : Fin d → ℕ) : Continuous (mon p) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

theorem selected_spec : ∀ (d : ℕ) (c p : Fin d → ℕ) (s : Fin d → Bool),
    (∀ i, s i = true → p i = 0) → selected d c p s = selected d c (fun _ => 0) s
  | 0, _, _, _, _ => rfl
  | d + 1, c, p, s, h => by
    simp only [selected]
    rw [selected_spec d _ _ _ (fun i hi => h i.succ hi)]
    by_cases h0 : s 0 = true
    · simp [h0, h 0 h0]
    · simp [h0]

/-- The integral of a spectator monomial times the clipped power of the active sum. -/
theorem atomH (H : ℚ) (hH : 0 < H) {d : ℕ} (c p : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (hp : ∀ i, s i = true → p i = 0) :
    rectangle d c (fun t => mon p t * capH (H:ℝ) s j t) =
      ((spectators d c p s * truncH H (selected d c (fun _ => 0) s) j : ℚ) : ℝ) := by
  have e : (fun t : Fin d → ℝ => mon p t * capH (H:ℝ) s j t) =
      fun t => ((H:ℝ)⁻¹) ^ j * (mon p t * ramp j (H:ℝ) (active s t)) := by
    funext t; unfold capH; ring
  rw [e, rectangle_scale, mon_mask, Rat.cast_mul, ← trunc_integralH H hH _ j hj,
    selected_spec d c p s hp]
  ring

theorem termH (H : ℚ) (hH : 0 < H) {d : ℕ} (c p : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ)
    (hj : 0 < j) (k : ℝ) (h : k = 0 ∨ ∀ i, s i = true → p i = 0) :
    rectangle d c (fun t => k * (mon p t * capH (H:ℝ) s j t)) =
      k * ((spectators d c p s * truncH H (selected d c (fun _ => 0) s) j : ℚ) : ℝ) := by
  rw [rectangle_scale]
  rcases h with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [atomH H hH c p s j hj h]

theorem atom_cont (H : ℝ) {d : ℕ} (p : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ) (k : ℝ) :
    Continuous (fun t => k * (mon p t * capH H s j t)) :=
  continuous_const.mul ((mon_cont p).mul (capH_cont H s j))

/-- Indicator of a spectator letter. -/
def indQ {d : ℕ} (s : Fin d → Bool) (i : Fin d) : ℚ := if s i = true then 0 else 1

theorem ind_cases {d : ℕ} (s : Fin d → Bool) (i : Fin d) (x : ℝ) :
    x * ((indQ s i : ℚ) : ℝ) = 0 ∨ ∀ m, s m = true → e1 i m = 0 := by
  by_cases h : s i = true
  · left; simp [indQ, h]
  · right; intro m hm
    have : i ≠ m := fun e => h (e ▸ hm)
    simp [e1, this]

theorem ind_cases11 {d : ℕ} (s : Fin d → Bool) (i : Fin d) (x : ℝ) :
    x * ((indQ s i : ℚ) : ℝ) = 0 ∨ ∀ m, s m = true → e11 i m = 0 := by
  by_cases h : s i = true
  · left; simp [indQ, h]
  · right; intro m hm
    have : i ≠ m := fun e => h (e ▸ hm)
    simp [e11, this]

theorem ind_cases2 {d : ℕ} (s : Fin d → Bool) (i k : Fin d) (x : ℝ) :
    x * ((indQ s i : ℚ) : ℝ) * ((indQ s k : ℚ) : ℝ) = 0 ∨ ∀ m, s m = true → e2 i k m = 0 := by
  by_cases h : s i = true
  · left; simp [indQ, h]
  · by_cases h' : s k = true
    · left; simp [indQ, h']
    · right; intro m hm
      have a : i ≠ m := fun e => h (e ▸ hm)
      have b : k ≠ m := fun e => h' (e ▸ hm)
      simp [e2, a, b]

theorem markSum_one {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) :
    markSum (fun i => !s i) t 1 = ∑ i, ((indQ s i : ℚ) : ℝ) * t i := by
  unfold markSum
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [indQ, h]

theorem markSum_two {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) :
    markSum (fun i => !s i) t 2 = ∑ i, ((indQ s i : ℚ) : ℝ) * t i ^ 2 := by
  unfold markSum
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [indQ, h]

/-! ### The four kinds of terms of a subset term -/

/-- Constant spectator term. -/
def piece0 (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : (Fin d → ℝ) → ℝ :=
  fun t => x * (mon (fun _ => 0) t * capH H s j t)
/-- Terms linear in one spectator letter. -/
def piece1 (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : (Fin d → ℝ) → ℝ :=
  fun t => ∑ i, (x * ((indQ s i : ℚ) : ℝ)) * (mon (e1 i) t * capH H s j t)
/-- Terms in two spectator letters (all ordered pairs, the diagonal included). -/
def piece2 (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : (Fin d → ℝ) → ℝ :=
  fun t => ∑ i, ∑ k, (x * ((indQ s i : ℚ) : ℝ) * ((indQ s k : ℚ) : ℝ)) * (mon (e2 i k) t * capH H s j t)
/-- Terms in the square of one spectator letter. -/
def piece3 (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : (Fin d → ℝ) → ℝ :=
  fun t => ∑ i, (x * ((indQ s i : ℚ) : ℝ)) * (mon (e11 i) t * capH H s j t)

theorem piece0_cont (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : Continuous (piece0 H s j x) :=
  atom_cont _ _ _ _ _
theorem piece1_cont (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : Continuous (piece1 H s j x) :=
  continuous_finsetSum _ fun _ _ => atom_cont _ _ _ _ _
theorem piece2_cont (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : Continuous (piece2 H s j x) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => atom_cont _ _ _ _ _
theorem piece3_cont (H : ℝ) {d : ℕ} (s : Fin d → Bool) (j : ℕ) (x : ℝ) : Continuous (piece3 H s j x) :=
  continuous_finsetSum _ fun _ _ => atom_cont _ _ _ _ _

/-- The subset term as a finite sum of spectator monomials times clipped powers. -/
theorem realPartH_expand (H : ℝ) {d : ℕ} (j : ℕ) (s : Fin d → Bool) (t : Fin d → ℝ) :
    realPartH H j s t =
      piece0 H s j (1 / 2) t + piece1 H s j (-(FrontierWords.psi:ℝ)) t +
      piece2 H s j ((FrontierWords.psi:ℝ) ^ 2 / 2) t + piece3 H s j (-(FrontierWords.psi:ℝ) ^ 2) t +
      piece0 H s (j + 1) ((FrontierWords.psi:ℝ) * H / ((j:ℝ) + 1)) t +
      piece1 H s (j + 1) (-((FrontierWords.psi:ℝ) * H / ((j:ℝ) + 1)) * (FrontierWords.psi:ℝ)) t := by
  set A := ∑ i, ((indQ s i : ℚ) : ℝ) * t i with hA
  set B := ∑ i, ((indQ s i : ℚ) : ℝ) * t i ^ 2 with hB
  have h1 (C x : ℝ) : (∑ i, (x * ((indQ s i : ℚ) : ℝ)) * (mon (e1 i) t * C)) = x * A * C := by
    simp only [mon_e1, hA, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 (C x : ℝ) : (∑ i, ∑ k, (x * ((indQ s i : ℚ) : ℝ) * ((indQ s k : ℚ) : ℝ)) *
      (mon (e2 i k) t * C)) = x * A ^ 2 * C := by
    rw [pow_two, hA, Finset.sum_mul_sum]
    simp only [mon_e2, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 (C x : ℝ) : (∑ i, (x * ((indQ s i : ℚ) : ℝ)) * (mon (e11 i) t * C)) = x * B * C := by
    simp only [mon_e11, hB, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [piece0, piece1, piece2, piece3]
  rw [h1, h2, h3, h1, mon_zero]
  unfold realPartH
  rw [markSum_one, markSum_two]
  ring

/-! ### The rational price of one subset term, and the table -/

/-- Rational value of the integral of one subset term over a product of channels. -/
def priceH (H : ℚ) {d : ℕ} (n : ℕ) (c : Fin d → ℕ) (s : Fin d → Bool) : ℚ :=
  let sp := fun p : Fin d → ℕ => spectators d c p s
  let T1 := truncH H (selected d c (fun _ => 0) s) (n + 1)
  let T2 := truncH H (selected d c (fun _ => 0) s) (n + 1 + 1)
  let ρ : ℚ := FrontierWords.psi * H / (((n + 1 : ℕ) : ℚ) + 1)
  1 / 2 * (sp (fun _ => 0) * T1) +
  (∑ i, (-FrontierWords.psi * indQ s i) * (sp (e1 i) * T1)) +
  (∑ i, ∑ k, (FrontierWords.psi ^ 2 / 2 * indQ s i * indQ s k) * (sp (e2 i k) * T1)) +
  (∑ i, (-FrontierWords.psi ^ 2 * indQ s i) * (sp (e11 i) * T1)) +
  ρ * (sp (fun _ => 0) * T2) +
  (∑ i, (-ρ * FrontierWords.psi * indQ s i) * (sp (e1 i) * T2))

theorem rect_add6 {d : ℕ} (c : Fin d → ℕ) (f0 f1 f2 f3 f4 f5 : (Fin d → ℝ) → ℝ)
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3)
    (h4 : Continuous f4) (h5 : Continuous f5) :
    rectangle d c (fun t => f0 t + f1 t + f2 t + f3 t + f4 t + f5 t) =
      rectangle d c f0 + rectangle d c f1 + rectangle d c f2 + rectangle d c f3 +
        rectangle d c f4 + rectangle d c f5 := by
  rw [rectangle_add c (fun t => f0 t + f1 t + f2 t + f3 t + f4 t) f5
      ((((h0.add h1).add h2).add h3).add h4) h5,
    rectangle_add c (fun t => f0 t + f1 t + f2 t + f3 t) f4 (((h0.add h1).add h2).add h3) h4,
    rectangle_add c (fun t => f0 t + f1 t + f2 t) f3 ((h0.add h1).add h2) h3,
    rectangle_add c (fun t => f0 t + f1 t) f2 (h0.add h1) h2,
    rectangle_add c f0 f1 h0 h1]

theorem int0 (H : ℚ) (hH : 0 < H) {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ) (hj : 0 < j)
    (x : ℝ) : rectangle d c (piece0 (H:ℝ) s j x) =
      x * ((spectators d c (fun _ => 0) s * truncH H (selected d c (fun _ => 0) s) j : ℚ) : ℝ) :=
  termH H hH c _ s j hj _ (Or.inr fun _ _ => rfl)

theorem int1 (H : ℚ) (hH : 0 < H) {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ) (hj : 0 < j)
    (x : ℝ) : rectangle d c (piece1 (H:ℝ) s j x) =
      ∑ i, (x * ((indQ s i : ℚ) : ℝ)) *
        ((spectators d c (e1 i) s * truncH H (selected d c (fun _ => 0) s) j : ℚ) : ℝ) := by
  unfold piece1
  rw [rect_sum c (fun i t => (x * ((indQ s i : ℚ) : ℝ)) * (mon (e1 i) t * capH (H:ℝ) s j t))
    (fun i => atom_cont _ _ _ _ _)]
  exact Finset.sum_congr rfl fun i _ => termH H hH c _ s j hj _ (ind_cases s i x)

theorem int3 (H : ℚ) (hH : 0 < H) {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ) (hj : 0 < j)
    (x : ℝ) : rectangle d c (piece3 (H:ℝ) s j x) =
      ∑ i, (x * ((indQ s i : ℚ) : ℝ)) *
        ((spectators d c (e11 i) s * truncH H (selected d c (fun _ => 0) s) j : ℚ) : ℝ) := by
  unfold piece3
  rw [rect_sum c (fun i t => (x * ((indQ s i : ℚ) : ℝ)) * (mon (e11 i) t * capH (H:ℝ) s j t))
    (fun i => atom_cont _ _ _ _ _)]
  exact Finset.sum_congr rfl fun i _ => termH H hH c _ s j hj _ (ind_cases11 s i x)

theorem int2 (H : ℚ) (hH : 0 < H) {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) (j : ℕ) (hj : 0 < j)
    (x : ℝ) : rectangle d c (piece2 (H:ℝ) s j x) =
      ∑ i, ∑ k, (x * ((indQ s i : ℚ) : ℝ) * ((indQ s k : ℚ) : ℝ)) *
        ((spectators d c (e2 i k) s * truncH H (selected d c (fun _ => 0) s) j : ℚ) : ℝ) := by
  unfold piece2
  rw [rect_sum c (fun i t => ∑ k, (x * ((indQ s i : ℚ) : ℝ) * ((indQ s k : ℚ) : ℝ)) *
      (mon (e2 i k) t * capH (H:ℝ) s j t))
    (fun i => continuous_finsetSum _ fun k _ => atom_cont _ _ _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rect_sum c (fun k t => (x * ((indQ s i : ℚ) : ℝ) * ((indQ s k : ℚ) : ℝ)) *
      (mon (e2 i k) t * capH (H:ℝ) s j t)) (fun k => atom_cont _ _ _ _ _)]
  exact Finset.sum_congr rfl fun k _ => termH H hH c _ s j hj _ (ind_cases2 s i k x)

theorem rect_realPartH (H : ℚ) (hH : 0 < H) {d : ℕ} (n : ℕ) (c : Fin d → ℕ) (s : Fin d → Bool) :
    rectangle d c (realPartH (H:ℝ) (n + 1) s) = (priceH H n c s : ℝ) := by
  have e : realPartH (H:ℝ) (n + 1) s = fun t => _ :=
    funext fun t => realPartH_expand (H:ℝ) (n + 1) s t
  rw [e, rect_add6 c _ _ _ _ _ _ (piece0_cont _ _ _ _) (piece1_cont _ _ _ _) (piece2_cont _ _ _ _)
    (piece3_cont _ _ _ _) (piece0_cont _ _ _ _) (piece1_cont _ _ _ _),
    int0 H hH c s _ (by omega), int1 H hH c s _ (by omega), int2 H hH c s _ (by omega),
    int3 H hH c s _ (by omega), int0 H hH c s _ (by omega), int1 H hH c s _ (by omega)]
  unfold priceH
  push_cast
  ring

theorem realPartH_cont (H : ℝ) {d : ℕ} (j : ℕ) (s : Fin d → Bool) : Continuous (realPartH H j s) := by
  have mc (s : Fin d → Bool) (p : ℕ) : Continuous (markSum s · p) :=
    continuous_finsetSum _ fun i _ => by
      by_cases h : s i = true <;> simp [h] <;> fun_prop
  have cp (k : ℕ) : Continuous (capH H s k) := capH_cont H s k
  unfold realPartH
  fun_prop (disch := assumption)

/-- The rational table entry: the unmarked detector of taper power `n + 1` at the cut `ψ H`
against the product of the channels `c`. -/
def shortMixedQ (H : ℚ) {d : ℕ} (n : ℕ) (c : Fin d → ℕ) : ℚ :=
  ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card * priceH H n c (fun i => decide (i ∈ S))

theorem joinH (H : ℚ) (hH : 0 < H) {d : ℕ} (n : ℕ) (c : Fin d → ℕ) :
    rectangle d c (completeH (H:ℝ) n) = (shortMixedQ H n c : ℝ) := by
  unfold completeH
  rw [rect_sum c (fun (S : Finset (Fin d)) t => (-1:ℝ) ^ S.card *
      realPartH (H:ℝ) (n + 1) (fun i => decide (i ∈ S)) t)
    (fun S => continuous_const.mul (realPartH_cont _ _ _))]
  simp_rw [rectangle_scale, rect_realPartH H hH]
  unfold shortMixedQ
  push_cast
  rfl

/-! ### Words -/

theorem perm_orthantH (H : ℝ) {d : ℕ} (c : Fin d → ℕ) (n : ℕ) (e : Equiv.Perm (Fin d)) :
    (∫ u in Set.Ici 0, cells (FrontierWords.psi:ℝ) (fun i => c (e i)) u *
      FrontierMarked.externalKernel ((FrontierWords.psi:ℝ) * H) .empty n u) = unsignedH H n c :=
  (full_of_orthant _ _).trans (perm_integral _ _ _ _ _ _)

theorem perm_averageH {H : ℝ} (hH : 0 < H) {d : ℕ} (c : Fin d → ℕ) (n : ℕ)
    (es : List (Equiv.Perm (Fin d))) :
    (∫ u in Set.Ici 0, (es.map fun e => cells (FrontierWords.psi:ℝ) (fun i => c (e i)) u).sum *
      FrontierMarked.externalKernel ((FrontierWords.psi:ℝ) * H) .empty n u) =
      (es.length:ℝ) * unsignedH H n c := by
  have hp : 0 < (FrontierWords.psi:ℝ) := by norm_num [FrontierWords.psi]
  let A := @FrontierMarked.externalKernel ((FrontierWords.psi:ℝ) * H) d .empty n
  have hc : Continuous A := ext_cont (mul_pos hp hH) _ _
  have hi (e : Equiv.Perm (Fin d)) :
      Integrable (fun u => cells (FrontierWords.psi:ℝ) (fun i => c (e i)) u * A u) :=
    cells_integrable hp _ hc
  have un (xs : List (Equiv.Perm (Fin d))) : Integrable (fun u =>
      (xs.map fun e => cells (FrontierWords.psi:ℝ) (fun i => c (e i)) u).sum * A u) := by
    induction xs with
    | nil => simp
    | cons a as ih => simpa [add_mul, Pi.add_def] using (hi a).add ih
  induction es with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [integral_add (hi a).integrableOn (un as).integrableOn, perm_orthantH, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- The limit of the mixed mean of the unmarked detector of taper power `n + 1` at the cut `ψ H`
against the word `q`, as the published kernel integral. -/
def wordIntegralH (H : ℝ) (n : ℕ) (q : List ℕ) : ℝ :=
  ∑ d ∈ Finset.range (WPB.wordDeg (word q) + 1),
    labelIntegral .empty (X ^ (n + 1)) ((FrontierWords.psi:ℝ) * H) d
      (((word q).kern.dilate (FrontierWords.psi:ℝ)).f d)

theorem singleton_valueH {H : ℝ} (hH : 0 < H) {d : ℕ} (n : ℕ) (q : List ℕ) (hv : valid q = true)
    (hd : q.length = d) (K : (Fin d → ℝ) → ℝ) (hs : (word q).kern = Kern.single d K)
    (c : Fin d → ℕ) (es : List (Equiv.Perm (Fin d))) (he : es.length = d.factorial)
    (hK : ∀ u, (FrontierWords.psi:ℝ)⁻¹ ^ d * K (fun i => u i / (FrontierWords.psi:ℝ)) =
      (es.map fun e => cells (FrontierWords.psi:ℝ) (fun i => c (e i)) u).sum) :
    wordIntegralH H n q = unsignedH H n c := by
  have hp : 0 < (FrontierWords.psi:ℝ) := by norm_num [FrontierWords.psi]
  have ht : 0 < (FrontierWords.psi:ℝ) * H := mul_pos hp hH
  have reg := WPB.word_kern_dilate_regular (FrontierWords.psi:ℝ) hp _ (admissible_valid hv).1
  unfold wordIntegralH
  rw [Finset.sum_eq_single d, FrontierMarked.externalIntegral ht .empty n (reg.reg _)]
  · simp only [hs, Kern.dilate, WPB.WK.single_f_self, hK]
    rw [perm_averageH hH, he]; field_simp
  · intro k _ hk
    rw [FrontierMarked.externalIntegral ht .empty n (reg.reg _)]
    simp [hs, Kern.dilate, WPB.WK.single_f_ne _ hk]
  · simp [degree, hd]

theorem normalized0H {H : ℝ} (hH : 0 < H) (n : ℕ) :
    wordIntegralH H n [] = rectangle 0 ![] (completeH H n) := by
  have Hk : (word []).kern = Kern.single 0 (fun _ => 1) := by
    ext d u; by_cases h : d = 0
    · subst d; simp [word, Word.kern, Kern.one_f, WPB.WK.single_f_self]
    · simp [word, Word.kern, Kern.one_f, WPB.WK.single_f_ne _ h, h]
  rw [← unsigned_completeH hH, singleton_valueH hH n [] (by decide) rfl _ Hk ![] perm0
    (by change perm0.length = (0:ℕ).factorial; decide)]
  intro u; simp [perm0, cells]

theorem normalized1H {H : ℝ} (hH : 0 < H) (n a : ℕ) (hv : valid [a] = true) :
    wordIntegralH H n [a] = rectangle 1 ![a] (completeH H n) := by
  rw [← unsigned_completeH hH, singleton_valueH hH n [a] hv rfl _ (kernel_one a) ![a] perm1
    (by change perm1.length = (1:ℕ).factorial; decide)]
  intro u; simp [perm1, cells, scaled]

theorem normalized2H {H : ℝ} (hH : 0 < H) (n a b : ℕ) (hv : valid [a, b] = true) :
    wordIntegralH H n [a, b] = rectangle 2 ![a, b] (completeH H n) := by
  rw [← unsigned_completeH hH, singleton_valueH hH n [a, b] hv rfl _ (kernel_two a b) ![a, b] perm2
    (by change perm2.length = (2:ℕ).factorial; decide)]
  intro u; simp [perm2, cells, scaled, Fin.prod_univ_succ, pairTaper]; ring

theorem normalized3H {H : ℝ} (hH : 0 < H) (n a b c : ℕ) (hv : valid [a, b, c] = true) :
    wordIntegralH H n [a, b, c] = rectangle 3 ![a, b, c] (completeH H n) := by
  rw [← unsigned_completeH hH, singleton_valueH hH n [a, b, c] hv rfl _ (kernel_three a b c)
    ![a, b, c] perm3 (by change perm3.length = (3:ℕ).factorial; decide)]
  intro u
  simp [perm3, cells, scaled, FrontierMarked.triple, Fin.prod_univ_succ, Equiv.swap_apply_def]; ring

theorem normalized4H {H : ℝ} (hH : 0 < H) (n a b c d : ℕ) (hv : valid [a, b, c, d] = true) :
    wordIntegralH H n [a, b, c, d] = rectangle 4 ![a, b, c, d] (completeH H n) := by
  rw [← unsigned_completeH hH, singleton_valueH hH n [a, b, c, d] hv rfl _ (kernel_four a b c d)
    ![a, b, c, d] perm4 (by change perm4.length = (4:ℕ).factorial; decide)]
  intro u
  simp [perm4, mk4, cells, scaled, FrontierMarked.quad, FrontierMarked.triple, Fin.prod_univ_four]
  ring

/-- The table entry of a word: the unmarked detector of taper power `n + 1` at the cut `ψ H`
against the word `q`. -/
def shortMixedWord (H : ℚ) (n : ℕ) (q : List ℕ) : ℚ :=
  shortMixedQ H n (fun i : Fin q.length => q.get i)

/-- The kernel integral of the unmarked detector at a general cut is the rational table entry, for
every valid word of at most four letters. -/
theorem word_agreementH (H : ℚ) (hH : 0 < H) (n : ℕ) (q : List ℕ) (hv : valid q = true)
    (hq : q.length ≤ 4) : wordIntegralH (H:ℝ) n q = (shortMixedWord H n q : ℝ) := by
  have hH' : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH
  match q, hv, hq with
  | [], _, _ =>
    rw [normalized0H hH' n, joinH H hH n ![]]
    exact congrArg (fun f : Fin 0 → ℕ => ((shortMixedQ H n f : ℚ) : ℝ)) (funext fun i => i.elim0)
  | [a], hv, _ =>
    rw [normalized1H hH' n a hv, joinH H hH n ![a]]
    exact congrArg (fun f : Fin 1 → ℕ => ((shortMixedQ H n f : ℚ) : ℝ))
      (funext fun i => by fin_cases i; rfl)
  | [a, b], hv, _ =>
    rw [normalized2H hH' n a b hv, joinH H hH n ![a, b]]
    exact congrArg (fun f : Fin 2 → ℕ => ((shortMixedQ H n f : ℚ) : ℝ))
      (funext fun i => by fin_cases i <;> rfl)
  | [a, b, c], hv, _ =>
    rw [normalized3H hH' n a b c hv, joinH H hH n ![a, b, c]]
    exact congrArg (fun f : Fin 3 → ℕ => ((shortMixedQ H n f : ℚ) : ℝ))
      (funext fun i => by fin_cases i <;> rfl)
  | [a, b, c, d], hv, _ =>
    rw [normalized4H hH' n a b c d hv, joinH H hH n ![a, b, c, d]]
    exact congrArg (fun f : Fin 4 → ℕ => ((shortMixedQ H n f : ℚ) : ℝ))
      (funext fun i => by fin_cases i <;> rfl)
  | _ :: _ :: _ :: _ :: _ :: _, _, hq => simp at hq; omega

#print axioms trunc_integralH
#print axioms part_agreesH
#print axioms unsigned_completeH
#print axioms realPartH_expand
#print axioms rect_realPartH
#print axioms joinH
#print axioms word_agreementH
end FrontierCubature

namespace Frontier580
open FrontierCubature FortyBoxMarked FortyBoxMarked.Mixed FortyBoxGram.Physical

/-- The cut of grade `c` in units of `ψ`: `1/2 - c/10`, that is `5 - c` bins. -/
def shortH (c : ℕ) : ℚ := 1 / 2 - (c : ℚ) / 10

theorem shortTheta_eq (c : ℕ) : shortTheta c = FrontierWords.psi * shortH c := rfl

theorem shortH_pos {c : ℕ} (hc : c ≤ 4) : 0 < shortH c := by
  interval_cases c <;> norm_num [shortH]

/-- RH-only mixed zero mean of a short detector against a valid word of at most four letters,
with its rational limit. -/
theorem short_mixed_word (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {q : List ℕ} (hv : valid q = true) (hq : q.length ≤ 4) :
    MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * star ((word q).eval (FrontierWords.psi:ℝ) T z)).re)
      ((shortMixedWord (shortH c) j.val q : ℚ) : ℝ) := by
  have hp : (0:ℝ) < (FrontierWords.psi:ℝ) := by norm_num [FrontierWords.psi]
  have h1 : (FrontierWords.psi:ℝ) < 1 := by norm_num [FrontierWords.psi]
  have a := admissible_valid hv
  have hθ : ((shortTheta c : ℚ) : ℝ) = (FrontierWords.psi:ℝ) * ((shortH c : ℚ) : ℝ) := by
    rw [shortTheta_eq]; push_cast; ring
  have key := physicalWord rh wt .empty (X ^ (j.val + 1)) (by simp) _ a.1 a.2
    (θ := ((shortTheta c : ℚ) : ℝ)) (ψ := (FrontierWords.psi:ℝ))
    (by exact_mod_cast shortTheta_pos hc)
    (by have h := (Rat.cast_lt (K := ℝ)).mpr (shortTheta_lt c); simpa using h) hp h1
    (short_gram rh wt hc j j) (fun d _ => nativeCond4 hp h1 hv hq d)
  rw [← word_agreementH (shortH c) (shortH_pos hc) j.val q hv hq]
  unfold wordIntegralH
  rw [← hθ]
  exact key

/-- The same against the word values of the 580 words: the entries of the mixed table of the
short detectors on the word columns. -/
theorem short_mixed_W4 (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) (k : N4) :
    MomentLimit wt.toHeightWeight (FortyBoxProjection.dot (shortDetector c j) (W4 k))
      ((shortMixedWord (shortH c) j.val (indexedWord4 k) : ℚ) : ℝ) :=
  short_mixed_word rh wt hc j (listed_valid4 (indexedWord4_mem k)) (length_le4 (indexedWord4_mem k))

#print axioms short_mixed_word
#print axioms short_mixed_W4
end Frontier580
end
