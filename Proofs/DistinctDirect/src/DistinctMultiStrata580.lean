/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Multi-stratum (`m = 1, 2, 3, 4, >= 5`) localizer cones, `PPTFHLF(2, 1)` mixed blocks,
   cluster extraction, and the exact both-window distinct-zero price theorem on the 580 words.
   Apache-2.0. -/
import PositivePartialTranspose
import SharedDistinctWindows
noncomputable section
open Distinct67 MeasureTheory Filter Topology FortyBoxProjection Matrix FrontierWords
open scoped BigOperators Matrix
namespace Frontier580
open Frontier318 (RawWord Pair Term Column sample weighted interpret value field word_value
  kernelTerms lfTerms cutTerms plusPair swap normal uGram kernel_value lf_value physical_entry
  sample_mul sample_swap Channel letters exponents physical_monomial directed taps tap_weight
  directed_mem padded_sum loc loc_len loc_value)
open JointSmoothStrata (Zero Obs mass term avg gate simplePart mass_pos kap_pos ordinary_limit
  summable_eventually simple_summable avg_sum count_summable)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ### 1. Multi-stratum localizer inequalities (`m >= 1`, arbitrary bounded multiplicity gate) -/

def flagged4g (g : ℕ → ℝ) (x : Bank4) (T : ℝ) (z : ℂ) : ℝ :=
  g (Zeta23.zeroMult z) * evalBank4 x (field psi T z)

theorem zero_nonneg4g (w : TMA.HeightWeight) (g : ℕ → ℝ) :
    MomentNonneg w (flagged4g g emptyBank4) := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht
  exact ⟨0, by simpa [flagged4g, eval_empty4] using
    (hasSum_zero (β := Zeta23.zetaZeroConfig.carrier) (α := ℝ)),
    neg_nonpos.mpr (mul_nonneg hε.le (dsc_nonneg_of_one_le ht))⟩

theorem localized_gen {ι κ : Type} [Fintype ι] [Fintype κ]
    (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (m : ℕ) (g : ℕ → ℝ) (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (hlow : ∀ k < m, g k = 0)
    (c : ι → Column) (hb : ∀ i, (c i).bin < 10) (hv : ∀ i, (c i).w ∈ FrontierWords.words)
    (u : κ → ι → ℚ) :
    MomentNonneg w (fun T z => g (Zeta23.zeroMult z) *
      ∑ i, ∑ j, ((uGram u i j) : ℝ) *
        (interpret (field FrontierWords.psi T z) (lfTerms m (c i) (c j))).re) := by
  classical
  let b : ι → Fin 10 := fun i => ⟨(c i).bin, hb i⟩
  let A : Matrix κ (Fin 10 × ι) ℝ := fun k p => if p.1 = b p.2 then u k p.2 else 0
  let H := A.conjTranspose * A
  let v := fun i => loc (c i).anti (c i).w
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hentry (p q : Fin 10 × ι) :
      H p q = if p.1 = b p.2 then (if q.1 = b q.2 then (uGram u p.2 q.2 : ℝ) else 0) else 0 := by
    change (∑ k, star (A k p) * A k q) = _
    by_cases hp : p.1 = b p.2 <;> by_cases hq : q.1 = b q.2 <;>
      simp [H, A, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hp, hq, uGram, Rat.cast_sum]
  let ψ : ℝ := FrontierWords.psi
  have hψ : 0 < ψ := by norm_num [ψ, FrontierWords.psi]
  have hψ1 : ψ < 1 := by norm_num [ψ, FrontierWords.psi]
  have pos := (inputs_of_RH rh).loc w FrontierBoxKernel.win hψ hψ1 letters
    (fun i => FrontierWords.letterRegular i.isLt) ι v (fun i => loc_len (hv i) _) H hH
    m g hmask hlow
  intro ε hε
  filter_upwards [pos (ε / 100) (by positivity), eventually_gt_atTop (1 : ℝ)] with T ⟨a, ha, he⟩ ht
  refine ⟨100 * a, (ha.mul_left 100).congr_fun (fun z => ?_), ?_⟩
  · let x := fun i => (v i).eval letters ψ T z
    let e := Mo FrontierBoxKernel.win ψ T z - ((m : ℕ) : ℂ) • ccStar FrontierBoxKernel.win
    have hp (i : ι) : x i = sample (field ψ T z) (normal (c i)) := by
      rw [show x i = _ from loc_value (hv i) (c i).anti ψ T z]
      cases h : (c i).anti <;> simp [normal, sample, value, h]
    have factor (p q : Fin 10 × ι) : H p q * (e p.1 q.1 * x p.2 * star (x q.2)).re =
        if p.1 = b p.2 then (if q.1 = b q.2 then
          (uGram u p.2 q.2 : ℝ) * (e p.1 q.1 * x p.2 * star (x q.2)).re else 0) else 0 := by
      rw [hentry]; split_ifs <;> simp
    have local_eq : locForm FrontierBoxKernel.win ψ T m H x z =
        ∑ i, ∑ j, (uGram u i j : ℝ) * (e (b i) (b j) * x i * star (x j)).re := by
      unfold locForm
      change (∑ p, ∑ q, H p q * (e p.1 q.1 * x p.2 * star (x q.2)).re) = _
      simp_rw [factor]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [padded_sum]; simp_rw [padded_sum]
    symm
    change 100 * (TMA.cw w.h T z * (g _ * locForm _ _ _ _ _ x _)) = _
    rw [local_eq]
    have form : 100 * (∑ i, ∑ j, (uGram u i j : ℝ) * (e (b i) (b j) * x i * star (x j)).re) =
        ∑ i, ∑ j, (uGram u i j : ℝ) *
          (interpret (field FrontierWords.psi T z) (lfTerms m (c i) (c j))).re := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hh := physical_entry hψ hψ1.le ht (z : ℂ) m (b i) (b j)
      change 100 * e (b i) (b j) = Frontier318.entry ψ T z m (c i).bin (c j).bin at hh
      rw [lf_value, ← hh, hp, hp]
      rw [show (100 : ℂ) * e (b i) (b j) * (sample (field ψ T z) (normal (c i)) * star (sample (field ψ T z) (normal (c j)))) =
        ((100 : ℝ) : ℂ) * (e (b i) (b j) * sample (field ψ T z) (normal (c i)) * star (sample (field ψ T z) (normal (c j)))) by
          push_cast; ring, Complex.re_ofReal_mul]
      ring
    rw [← form]; ring
  · linarith

theorem localized_mixed_gen {ι κ : Type} [Fintype ι] [Fintype κ]
    (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (m : ℕ) (g : ℕ → ℝ) (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (hlow : ∀ k < m, g k = 0)
    (c : ι → ℕ × Pair) (hb : ∀ i, (c i).1 < 10)
    (hv : ∀ i, valid ((c i).2.1 ++ (c i).2.2) = true)
    (u : κ → ι → ℚ) :
    MomentNonneg w (fun T z => g (Zeta23.zeroMult z) *
      ∑ i, ∑ j, ((uGram u i j) : ℝ) *
        (interpret (field FrontierWords.psi T z) (pairTerms m (c i) (c j))).re) := by
  classical
  let b : ι → Fin 10 := fun i => ⟨(c i).1, hb i⟩
  let A : Matrix κ (Fin 10 × ι) ℝ := fun k p => if p.1 = b p.2 then u k p.2 else 0
  let H := A.conjTranspose * A
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hentry (p q : Fin 10 × ι) :
      H p q = if p.1 = b p.2 then (if q.1 = b q.2 then (uGram u p.2 q.2 : ℝ) else 0) else 0 := by
    change (∑ k, star (A k p) * A k q) = _
    by_cases hp : p.1 = b p.2 <;> by_cases hq : q.1 = b q.2 <;>
      simp [H, A, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hp, hq, uGram, Rat.cast_sum]
  let ψ : ℝ := FrontierWords.psi
  have hψ : 0 < ψ := by norm_num [ψ, FrontierWords.psi]
  have hψ1 : ψ < 1 := by norm_num [ψ, FrontierWords.psi]
  have hlet (i : ι) : ∀ k ∈ (c i).2.1 ++ (c i).2.2, k < 20 := by
    have h := hv i
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1
  let P : ι → MvPolynomial Channel ℝ := fun i =>
    MvPolynomial.monomial (exponents ((c i).2.1 ++ (c i).2.2)) 1
  let vv : ι → ℝ → ℂ → ℂ := fun i T z => sample (field ψ T z) (c i).2
  have hnorm : ∀ i T (z : ℂ), ‖vv i T z‖ = ‖lpEval letters ψ T z (P i)‖ := by
    intro i T z
    rw [lpEval_word (hlet i)]
    exact norm_sample _ _
  have pos := Distinct67.WPA.loc_smooth_mixed rh w FrontierBoxKernel.win hψ hψ1 letters
    (fun i => FrontierWords.letterRegular i.isLt) ι P (fun i => lpLen_word (hv i)) vv hnorm H hH
    m g hmask hlow
  intro ε hε
  filter_upwards [pos (ε / 100) (by positivity), eventually_gt_atTop (1 : ℝ)] with T ⟨a, ha, he⟩ ht
  refine ⟨100 * a, (ha.mul_left 100).congr_fun (fun z => ?_), ?_⟩
  · let x := fun i => vv i T z
    let e := Mo FrontierBoxKernel.win ψ T z - ((m : ℕ) : ℂ) • ccStar FrontierBoxKernel.win
    have factor (p q : Fin 10 × ι) : H p q * (e p.1 q.1 * x p.2 * star (x q.2)).re =
        if p.1 = b p.2 then (if q.1 = b q.2 then
          (uGram u p.2 q.2 : ℝ) * (e p.1 q.1 * x p.2 * star (x q.2)).re else 0) else 0 := by
      rw [hentry]; split_ifs <;> simp
    have local_eq : locForm FrontierBoxKernel.win ψ T m H x z =
        ∑ i, ∑ j, (uGram u i j : ℝ) * (e (b i) (b j) * x i * star (x j)).re := by
      unfold locForm
      change (∑ p, ∑ q, H p q * (e p.1 q.1 * x p.2 * star (x q.2)).re) = _
      simp_rw [factor]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [padded_sum]; simp_rw [padded_sum]
    symm
    change 100 * (TMA.cw w.h T z * (g _ * locForm _ _ _ _ _ x _)) = _
    rw [local_eq]
    have form : 100 * (∑ i, ∑ j, (uGram u i j : ℝ) * (e (b i) (b j) * x i * star (x j)).re) =
        ∑ i, ∑ j, (uGram u i j : ℝ) *
          (interpret (field FrontierWords.psi T z) (pairTerms m (c i) (c j))).re := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hh := physical_entry hψ hψ1.le ht (z : ℂ) m (b i) (b j)
      change 100 * e (b i) (b j) = Frontier318.entry ψ T z m (c i).1 (c j).1 at hh
      rw [pair_value, ← hh]
      change 100 * ((uGram u i j : ℝ) * (e (b i) (b j) * sample (field ψ T z) (c i).2 *
        star (sample (field ψ T z) (c j).2)).re) = (uGram u i j : ℝ) *
        (100 * e (b i) (b j) * (sample (field ψ T z) (c i).2 * star (sample (field ψ T z) (c j).2))).re
      rw [show (100 : ℂ) * e (b i) (b j) * (sample (field ψ T z) (c i).2 * star (sample (field ψ T z) (c j).2)) =
        ((100 : ℝ) : ℂ) * (e (b i) (b j) * sample (field ψ T z) (c i).2 * star (sample (field ψ T z) (c j).2)) by
          push_cast; ring, Complex.re_ofReal_mul]
      ring
    rw [← form]; ring
  · linarith

/-! ### 2. `PPTFHLF(2, 1)` mixed column family (`dH = 2, dA = 1`) and `Block6` -/

def ppt21Columns (B : ℕ) : List (ℕ × Pair) := (List.range 10).flatMap (fun a =>
  let ws := words.filter (fun (w : RawWord) => decide (w.length ≤ 2 ∧ cost w ≤ min (9 - a) B))
  let vs := words.filter (fun (v : RawWord) => decide (v.length ≤ 1 ∧ cost v ≤ min a (10 - B)))
  ws.flatMap (fun w => vs.map (fun v => (a, (w, v)))))

theorem ppt21_bound {B : ℕ} {c : ℕ × Pair} (h : c ∈ ppt21Columns B) :
    c.1 < 10 ∧ c.2.1 ∈ words ∧ c.2.2 ∈ words ∧ c.2.1.length ≤ 2 ∧ c.2.2.length ≤ 1 ∧
      cost c.2.1 ≤ 9 - c.1 ∧ cost c.2.1 ≤ B ∧ cost c.2.2 ≤ c.1 ∧ cost c.2.2 ≤ 10 - B := by
  obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at ha
  obtain ⟨w, hw, hs'⟩ := List.mem_flatMap.mp hs
  obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp hs'
  simp only [List.mem_filter, decide_eq_true_eq] at hw hvm
  refine ⟨ha, hw.1, hvm.1, hw.2.1, hvm.2.1, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem ppt21_valid {B : ℕ} {c : ℕ × Pair} (h : c ∈ ppt21Columns B) :
    valid (c.2.1 ++ c.2.2) = true := by
  obtain ⟨_, hw, hvw, _, _, c1, _, c3, _⟩ := ppt21_bound h
  have v1 := listed_valid hw
  have v2 := listed_valid hvw
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at v1 v2 ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact v1.1 x hx
    · exact v2.1 x hx
  · simp only [cost, List.map_append, List.sum_append] at c1 c3 ⊢
    omega

theorem ppt21_permitted {B : ℕ} {p q : ℕ × Pair} (hp : p ∈ ppt21Columns B) (hq : q ∈ ppt21Columns B)
    (m : ℕ) {t : Term} (ht : t ∈ pairTerms m p q) : permitted4 t.2 := by
  obtain ⟨pb, _, _, pl1, pl2, pc1, pc2, pc3, pc4⟩ := ppt21_bound hp
  obtain ⟨qb, _, _, ql1, ql2, qc1, qc2, qc3, qc4⟩ := ppt21_bound hq
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ht
  simp only [kernelTerms, List.mem_append, List.mem_singleton] at hk'
  rcases hk' with (rfl | ha) | hb
  · simp [permitted4, plusPair, Frontier318.swap, cost, List.sum_append] at *; omega
  · obtain ⟨hba, c, hc, hh⟩ := directed_mem ha
    simp [permitted4, plusPair, Frontier318.swap, hc, cost, List.sum_append] at *; omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hba, c, hc, hh⟩ := directed_mem hv
    simp [permitted4, plusPair, Frontier318.swap, hc, cost, List.sum_append] at *; omega

def ppt12Columns (B : ℕ) : List (ℕ × Pair) := (List.range 10).flatMap (fun a =>
  let ws := words.filter (fun (w : RawWord) => decide (w.length ≤ 1 ∧ cost w ≤ min (9 - a) B))
  let vs := words.filter (fun (v : RawWord) => decide (v.length ≤ 2 ∧ cost v ≤ min a (10 - B)))
  ws.flatMap (fun w => vs.map (fun v => (a, (w, v)))))

theorem ppt12_bound {B : ℕ} {c : ℕ × Pair} (h : c ∈ ppt12Columns B) :
    c.1 < 10 ∧ c.2.1 ∈ words ∧ c.2.2 ∈ words ∧ c.2.1.length ≤ 1 ∧ c.2.2.length ≤ 2 ∧
      cost c.2.1 ≤ 9 - c.1 ∧ cost c.2.1 ≤ B ∧ cost c.2.2 ≤ c.1 ∧ cost c.2.2 ≤ 10 - B := by
  obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at ha
  obtain ⟨w, hw, hs'⟩ := List.mem_flatMap.mp hs
  obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp hs'
  simp only [List.mem_filter, decide_eq_true_eq] at hw hvm
  refine ⟨ha, hw.1, hvm.1, hw.2.1, hvm.2.1, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem ppt12_valid {B : ℕ} {c : ℕ × Pair} (h : c ∈ ppt12Columns B) :
    valid (c.2.1 ++ c.2.2) = true := by
  obtain ⟨_, hw, hvw, _, _, c1, _, c3, _⟩ := ppt12_bound h
  have v1 := listed_valid hw
  have v2 := listed_valid hvw
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at v1 v2 ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact v1.1 x hx
    · exact v2.1 x hx
  · simp only [cost, List.map_append, List.sum_append] at c1 c3 ⊢
    omega

theorem ppt12_permitted {B : ℕ} {p q : ℕ × Pair} (hp : p ∈ ppt12Columns B) (hq : q ∈ ppt12Columns B)
    (m : ℕ) {t : Term} (ht : t ∈ pairTerms m p q) : permitted4 t.2 := by
  obtain ⟨pb, _, _, pl1, pl2, pc1, pc2, pc3, pc4⟩ := ppt12_bound hp
  obtain ⟨qb, _, _, ql1, ql2, qc1, qc2, qc3, qc4⟩ := ppt12_bound hq
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ht
  simp only [kernelTerms, List.mem_append, List.mem_singleton] at hk'
  rcases hk' with (rfl | ha) | hb
  · simp [permitted4, plusPair, Frontier318.swap, cost, List.sum_append] at *; omega
  · obtain ⟨hba, c, hc, hh⟩ := directed_mem ha
    simp [permitted4, plusPair, Frontier318.swap, hc, cost, List.sum_append] at *; omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hba, c, hc, hh⟩ := directed_mem hv
    simp [permitted4, plusPair, Frontier318.swap, hc, cost, List.sum_append] at *; omega

inductive Block6 where
  | b5 (b : Block5)
  | ppt21 (B : ℕ) (u : Rows)
  | ppt12 (B : ℕ) (u : Rows)

def admissibleBlock6 : Block6 → Bool
  | .b5 b => admissibleBlock5 b
  | .ppt21 _ _ => true
  | .ppt12 _ _ => true

def scatter6 (D m : ℕ) (x : Bank4) : Block6 → Bank4
  | .b5 b => scatter5 D m x b
  | .ppt21 B u => expandG4 (ppt21Columns B) (gramAt D u) (pairTerms m) x
  | .ppt12 B u => expandG4 (ppt12Columns B) (gramAt D u) (pairTerms m) x

def assemble6 (D m : ℕ) (bs : List Block6) : Bank4 := bs.foldl (scatter6 D m) emptyBank4

def Z6 (D m : ℕ) (bs : List Block6) : Matrix N4 N4 ℝ := castM4 (symmBank4 (assemble6 D m bs))

theorem accept_cols4g (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (g : ℕ → ℝ) (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (x : Bank4)
    (hx : MomentNonneg w (flagged4g g x)) (cols : List Pair)
    (hc : ∀ a ∈ cols, ∀ b ∈ cols, ∀ t ∈ cutTerms a b, permitted4 t.2) (D : ℕ) (u : Rows) :
    MomentNonneg w (flagged4g g (expandG4 cols (gramAt D u) cutTerms x)) := by
  let Dk := expandG4 cols (gramAt D u) cutTerms emptyBank4
  let inc := fun x : Bank4 => expandG4 cols (gramAt D u) cutTerms x
  have expand_eq (L : ℕ → ℂ) (y : Bank4) : evalBank4 (inc y) L = evalBank4 y L +
      ∑ i : Fin cols.length, ∑ j : Fin cols.length, (gramAt D u i.val j.val : ℝ) *
      (interpret L (cutTerms (cols.get i) (cols.get j))).re :=
    expandG4_value _ _ _ hc _ _
  have nn (L : ℕ → ℂ) : 0 ≤ evalBank4 Dk L := by
    rw [show Dk = inc emptyBank4 from rfl, expand_eq, eval_empty4, zero_add]
    exact cut_nonneg_cols L cols D u
  have hsum (L : ℕ → ℂ) : evalBank4 (inc x) L = evalBank4 x L + evalBank4 Dk L := by
    rw [show Dk = inc emptyBank4 from rfl, expand_eq, expand_eq, eval_empty4, zero_add]
  obtain ⟨c, hlim⟩ := matrix_limit4 rh w (atCell4 Dk)
  have md : MomentNonneg w (flagged4g g Dk) := by
    intro ε hε
    filter_upwards [hlim 1 one_pos, eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, _⟩ ht
    have hpos (z : Zeta23.zetaZeroConfig.carrier) : 0 ≤ TMA.cw w.h T z * flagged4g g Dk T z :=
      mul_nonneg (TMA.cw_nonneg w T z) (mul_nonneg (hmask _).1 (nn _))
    have hsu : Summable (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * flagged4g g Dk T z) := by
      apply Summable.of_nonneg_of_le hpos _ hv.summable
      intro z
      rw [physicalForm4_eq (M := (atCell4 Dk : Matrix N4 N4 ℚ)) T (z : ℂ)]
      apply mul_le_mul_of_nonneg_left _ (TMA.cw_nonneg w T z)
      exact mul_le_of_le_one_left (nn _) (hmask _).2
    exact ⟨_, hsu.hasSum, (neg_nonpos.mpr (mul_nonneg hε.le (dsc_nonneg_of_one_le ht))).trans (tsum_nonneg hpos)⟩
  convert add_nonneg4 hx md using 1
  funext T z; change _ * evalBank4 (inc x) _ = _; rw [hsum, mul_add]; rfl

theorem accept_block6g (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (m : ℕ) (g : ℕ → ℝ) (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (hlow : ∀ k < m, g k = 0)
    (D : ℕ) (x : Bank4) (hx : MomentNonneg w (flagged4g g x))
    (b : Block6) (hb : admissibleBlock6 b = true) :
    MomentNonneg w (flagged4g g (scatter6 D m x b)) := by
  cases b with
  | ppt21 B u =>
    let cs := ppt21Columns B
    let c := cs.get
    have hm (i : Fin cs.length) : c i ∈ ppt21Columns B := List.get_mem ..
    have h := localized_mixed_gen rh w m g hmask hlow c (fun i => (ppt21_bound (hm i)).1)
      (fun i => ppt21_valid (hm i)) (fun (r : Fin u.size) (i : Fin cs.length) => rowCoeff D u r i.val)
    convert add_nonneg4 hx h using 1
    funext T z
    simp only [flagged4g, scatter6, expandG4_value (ppt21Columns B) (gramAt D u) (pairTerms m)
      (fun _ hi _ hj _ ht => ppt21_permitted hi hj _ ht), mul_add, gramAt_sum]
    rfl
  | ppt12 B u =>
    let cs := ppt12Columns B
    let c := cs.get
    have hm (i : Fin cs.length) : c i ∈ ppt12Columns B := List.get_mem ..
    have h := localized_mixed_gen rh w m g hmask hlow c (fun i => (ppt12_bound (hm i)).1)
      (fun i => ppt12_valid (hm i)) (fun (r : Fin u.size) (i : Fin cs.length) => rowCoeff D u r i.val)
    convert add_nonneg4 hx h using 1
    funext T z
    simp only [flagged4g, scatter6, expandG4_value (ppt12Columns B) (gramAt D u) (pairTerms m)
      (fun _ hi _ hj _ ht => ppt12_permitted hi hj _ ht), mul_add, gramAt_sum]
    rfl
  | b5 b5 =>
    cases b5 with
    | ppt B u =>
      let cs := pptColumns B
      let c := cs.get
      have hm (i : Fin cs.length) : c i ∈ pptColumns B := List.get_mem ..
      have h := localized_mixed_gen rh w m g hmask hlow c (fun i => (ppt_bound (hm i)).1)
        (fun i => ppt_valid (hm i)) (fun (r : Fin u.size) (i : Fin cs.length) => rowCoeff D u r i.val)
      convert add_nonneg4 hx h using 1
      funext T z
      simp only [flagged4g, scatter6, scatter5, expandG4_value (pptColumns B) (gramAt D u) (pairTerms m)
        (fun _ hi _ hj _ ht => ppt_permitted hi hj _ ht), mul_add, gramAt_sum]
      rfl
    | std b4 =>
      have hb4 : admissibleBlock4 b4 = true := hb
      obtain ⟨sh, u⟩ := b4
      cases sh with
      | cut4 s =>
        exact accept_cols4g rh w g hmask x hx (cut4Columns s)
          (fun _ ha _ hb' _ ht => cut4_permitted (of_decide_eq_true hb4) ha hb' ht) D u
      | lf4 B =>
        let cs := lfColumns4 B
        let c := cs.get
        have hm (i : Fin cs.length) : c i ∈ lfColumns4 B := List.get_mem ..
        have h := localized_gen rh w m g hmask hlow c (fun i => (column_bound4 (hm i)).1)
          (fun i => (column_bound4 (hm i)).2.1) (fun (r : Fin u.size) (i : Fin cs.length) => rowCoeff D u r i.val)
        convert add_nonneg4 hx h using 1
        funext T z
        simp only [flagged4g, scatter6, scatter5, scatter4, expandG4_value (lfColumns4 B) (gramAt D u) (lfTerms m)
          (fun _ hi _ hj _ ht => lf4_permitted (of_decide_eq_true hb4) hi hj _ ht), mul_add, gramAt_sum]
        rfl

theorem selected_bank6_gen (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (m : ℕ) (g : ℕ → ℝ) (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (hlow : ∀ k < m, g k = 0)
    (D : ℕ) (bs : List Block6) (hb : ∀ b ∈ bs, admissibleBlock6 b = true) :
    MomentNonneg w (flagged4g g (assemble6 D m bs)) := by
  have go (cs : List Block6) (x : Bank4) (hx : MomentNonneg w (flagged4g g x))
      (hc : ∀ b ∈ cs, admissibleBlock6 b = true) :
      MomentNonneg w (flagged4g g (cs.foldl (scatter6 D m) x)) := by
    induction cs generalizing x with
    | nil => exact hx
    | cons b bs ih =>
      exact ih _ (accept_block6g rh w m g hmask hlow D x hx b (hc b (by simp)))
        (fun d hd => hc d (List.mem_cons_of_mem _ hd))
  exact go bs emptyBank4 (zero_nonneg4g w g) hb

/-! ### 3. Bounded multiplicity-gate clusters on the 580 words -/

def gPart (g : ℕ → ℝ) (f : Obs) : Obs := fun T z => g (Zeta23.zeroMult z) * f T z

def S4g (g : ℕ → ℝ) (w : TMA.HeightWeight) (T : ℝ) (i j : N4) : ℝ :=
  avg w (gPart g (dot (W4 i) (W4 j))) T

theorem gPart_summable {g : ℕ → ℝ} (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    {w : TMA.HeightWeight} {f : Obs} {T : ℝ} (hf : Summable (term w f T)) :
    Summable (term w (gPart g f) T) := by
  refine Summable.of_norm_bounded hf.norm fun z => ?_
  simp only [term, gPart, norm_mul, Real.norm_eq_abs, abs_of_nonneg (TMA.cw_nonneg w T z),
    abs_of_nonneg (hmask _).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hmask _).2) (TMA.cw_nonneg w T z)

private theorem bound_cell_g (x y : ℂ) : |(x * star y).re| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := Complex.abs_re_le_norm (x * star y)
  rw [norm_mul, norm_star] at h
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]

theorem S4g_bounded (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    {g : ℕ → ℝ} (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (i j : N4) :
    ∀ᶠ T : ℝ in atTop, |S4g g w T i j| ≤ (ordinaryAt4 i i : ℝ) + (ordinaryAt4 j j : ℝ) + 2 := by
  let f := gPart g (dot (W4 i) (W4 j))
  let h : Obs := fun T z => energy (W4 i) T z + energy (W4 j) T z
  have ei : MomentLimit w (energy (W4 i)) (ordinaryAt4 i i : ℝ) := by rw [energy_eq]; exact ordinary_RH4_at rh w i i
  have ej : MomentLimit w (energy (W4 j)) (ordinaryAt4 j j : ℝ) := by rw [energy_eq]; exact ordinary_RH4_at rh w j j
  have hm := ei.add ej
  have hsum := summable_eventually (ordinary_RH4_at rh w i j)
  have hl := ordinary_limit hm
  filter_upwards [summable_eventually hm, hsum,
    hl.eventually (gt_mem_nhds (by linarith :
      (ordinaryAt4 i i : ℝ) + (ordinaryAt4 j j : ℝ) < (ordinaryAt4 i i : ℝ) + (ordinaryAt4 j j : ℝ) + 2)),
    eventually_gt_atTop (1 : ℝ)] with T hh hs hup ht
  have hg : Summable (term w f T) := gPart_summable hmask hs
  have point (z : Zero) : |term w f T z| ≤ term w h T z := by
    unfold term
    rw [abs_mul, abs_of_nonneg (TMA.cw_nonneg w T z)]
    apply mul_le_mul_of_nonneg_left _ (TMA.cw_nonneg w T z)
    simp only [f, h, gPart, dot, energy]
    rw [abs_mul, abs_of_nonneg (hmask _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hmask _).2).trans (bound_cell_g (W4 i T z) (W4 j T z))
  have upper := hg.tsum_le_tsum (fun z => (le_abs_self _).trans (point z)) hh
  have lower := hg.neg.tsum_le_tsum (fun z => (neg_le_abs _).trans (point z)) hh
  rw [tsum_neg] at lower
  change avg w h T < _ at hup
  change |(∑' z, term w f T z) / mass w T| ≤ _
  rw [abs_div, abs_of_pos (mass_pos w ht)]
  exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, upper⟩) (mass_pos w ht).le).trans hup.le

theorem extract4g (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    {g : ℕ → ℝ} (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ (s : NN4) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i j, Tendsto (fun n => S4g g w (t (φ n)) i j) atTop (𝓝 (s i j)) := by
  let b : NN4 := fun i j => (ordinaryAt4 i i : ℝ) + (ordinaryAt4 j j : ℝ) + 2
  have h : ∀ᶠ T : ℝ in atTop, ∀ i j, |S4g g w T i j| ≤ b i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => S4g_bounded rh w hmask i j
  have hb : ∀ᶠ n : ℕ in atTop, S4g g w (t n) ∈ Set.Icc (-b) b := by
    filter_upwards [ht.eventually h] with n hn
    exact ⟨fun i j => (abs_le.mp (hn i j)).1, fun i j => (abs_le.mp (hn i j)).2⟩
  obtain ⟨s, _, φ, hφ, hs⟩ := (isCompact_Icc (a := -b) (b := b)).tendsto_subseq' hb.frequently
  exact ⟨s, φ, hφ, fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs i) j⟩

theorem S4g_symmetric (g : ℕ → ℝ) (w : TMA.HeightWeight) (T : ℝ) (i j : N4) :
    S4g g w T i j = S4g g w T j i := by
  unfold S4g gPart
  rw [dot_symm (W4 i) (W4 j)]

theorem cluster_symmetric4g {g : ℕ → ℝ} {t : ℕ → ℝ} {s : NN4} (w : TMA.HeightWeight)
    (hs : ∀ i j, Tendsto (fun n => S4g g w (t n) i j) atTop (𝓝 (s i j))) :
    Matrix.IsHermitian (asMat4 s) := by
  ext i j
  change star (s j i) = s i j
  rw [star_trivial]
  exact tendsto_nhds_unique (hs j i) ((hs i j).congr' (Eventually.of_forall fun n => S4g_symmetric g w (t n) i j))

theorem average_formRg (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    {g : ℕ → ℝ} (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (M : Matrix N4 N4 ℝ) :
    ∀ᶠ T : ℝ in atTop, avg w (gPart g (physicalFormR M)) T = pairR M (S4g g w T) := by
  let f := fun (p : N4 × N4) => gPart g (dot (W4 p.1) (W4 p.2))
  let a := fun (p : N4 × N4) => M p.1 p.2
  have eq : gPart g (physicalFormR M) = fun T z => ∑ p : N4 × N4, a p * f p T z := by
    funext T z
    simp only [gPart, physicalFormR, Fintype.sum_prod_type, a, f, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hh : ∀ᶠ T : ℝ in atTop, ∀ p : N4 × N4, Summable (term w (f p) T) :=
    eventually_all.mpr fun p => (summable_eventually (ordinary_RH4_at rh w p.1 p.2)).mono
      (fun _ h => gPart_summable hmask h)
  filter_upwards [hh] with T h
  rw [eq, avg_sum w f a T h, Fintype.sum_prod_type]
  rfl

theorem g_clusterR {g : ℕ → ℝ} {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4g g w (t n) i j) atTop (𝓝 (s i j))) (M : Matrix N4 N4 ℝ) :
    Tendsto (fun n => avg w (gPart g (physicalFormR M)) (t n)) atTop (𝓝 (pairR M s)) := by
  have h : Tendsto (fun n => pairR M (S4g g w (t n))) atTop (𝓝 (pairR M s)) :=
    tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => (hs i j).const_mul _))
  exact h.congr' ((ht.eventually (average_formRg rh w hmask M)).mono (fun _ e => e.symm))

private theorem nonneg_at_g {t : ℕ → ℝ} {a : ℝ} {f : Obs} (w : TMA.HeightWeight)
    (h : MomentNonneg w f) (ht : Tendsto t atTop atTop)
    (ha : Tendsto (fun n => avg w f (t n)) atTop (𝓝 a)) : 0 ≤ a := by
  by_contra! hbad
  have hε : 0 < (-a / 2) * w.kap1 := mul_pos (by linarith) (kap_pos w)
  obtain ⟨n, ⟨v, hv, hb⟩, hav, htn⟩ :=
    ((ht.eventually (h _ hε)).and ((ha.eventually (gt_mem_nhds (by linarith : a < a / 2))).and
      (ht.eventually_gt_atTop 1))).exists
  have he : (∑' z, term w f (t n) z) = v := hv.tsum_eq
  change avg w f (t n) < a / 2 at hav
  rw [avg, he, div_lt_iff₀ (mass_pos w htn)] at hav
  unfold mass at hav
  linarith only [hav, hb]

theorem cluster_bank6_gen {g : ℕ → ℝ} {t : ℕ → ℝ} {s : NN4}
    (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (m : ℕ) (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (hlow : ∀ k < m, g k = 0)
    (D : ℕ) (bs : List Block6) (hb : ∀ b ∈ bs, admissibleBlock6 b = true)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4g g w (t n) i j) atTop (𝓝 (s i j))) :
    0 ≤ pairR (Z6 D m bs) s := by
  have hpos := selected_bank6_gen rh w m g hmask hlow D bs hb
  have hposR : MomentNonneg w (gPart g (physicalFormR (Z6 D m bs))) := by
    intro ε hε
    filter_upwards [hpos ε hε] with T ⟨v, hv, hv'⟩
    refine ⟨v, hv.congr_fun (fun z => ?_), hv'⟩
    have eqf : physicalFormR (Z6 D m bs) T z = evalBank4 (assemble6 D m bs) (field psi T z) := by
      rw [← eval_symm4]
      change (∑ i, ∑ j, (symmBank4 (assemble6 D m bs) i j : ℝ) * dot (W4 i) (W4 j) T z) = _
      rw [← physicalForm4_eq]; rfl
    simp only [gPart, flagged4g, eqf]
  exact nonneg_at_g w hposR ht (g_clusterR rh w hmask ht hs _)

theorem posSemidef_cluster4g {g : ℕ → ℝ} {t : ℕ → ℝ} {s : NN4}
    (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (hmask : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4g g w (t n) i j) atTop (𝓝 (s i j))) :
    (asMat4 s).PosSemidef := by
  apply pos_of_form4 (asMat4 s) (cluster_symmetric4g w hs)
  intro x
  let M : Matrix N4 N4 ℝ := fun i j => x i * x j
  have hfx : form x (asMat4 s) x = pairR M s := by
    simp only [form, pairR, asMat4, M]
  rw [hfx]
  have hlim := g_clusterR rh w hmask ht hs M
  have hnn : ∀ᶠ n in atTop, 0 ≤ avg w (gPart g (physicalFormR M)) (t n) := by
    filter_upwards [ht.eventually_gt_atTop 1] with n hn
    refine div_nonneg (tsum_nonneg fun z => mul_nonneg (TMA.cw_nonneg w (t n) z)
      (mul_nonneg (hmask _).1 ?_)) (mass_pos w hn).le
    have hsq : physicalFormR M (t n) z = energy (lin x W4) (t n) z := by
      simp only [physicalFormR, M, energy_eq, dot_lin, form]
    rw [hsq]; unfold energy; positivity
  exact ge_of_tendsto hlim hnn

/-! ### 4. Five-stratum (`1, 1/2, 1/3, 1/4, 0`) distinct-zero window theorem -/

def gate1 (m : ℕ) : ℝ := if m = 1 then 1 else 0
def gate2 (m : ℕ) : ℝ := if m = 2 then 1 else 0
def gate3 (m : ℕ) : ℝ := if m = 3 then 1 else 0
def gate4 (m : ℕ) : ℝ := if m = 4 then 1 else 0
def gate5ge (m : ℕ) : ℝ := if 5 ≤ m then 1 else 0

theorem gate1_mask (k : ℕ) : 0 ≤ gate1 k ∧ gate1 k ≤ 1 := by unfold gate1; split_ifs <;> norm_num
theorem gate2_mask (k : ℕ) : 0 ≤ gate2 k ∧ gate2 k ≤ 1 := by unfold gate2; split_ifs <;> norm_num
theorem gate3_mask (k : ℕ) : 0 ≤ gate3 k ∧ gate3 k ≤ 1 := by unfold gate3; split_ifs <;> norm_num
theorem gate4_mask (k : ℕ) : 0 ≤ gate4 k ∧ gate4 k ≤ 1 := by unfold gate4; split_ifs <;> norm_num
theorem gate5ge_mask (k : ℕ) : 0 ≤ gate5ge k ∧ gate5ge k ≤ 1 := by unfold gate5ge; split_ifs <;> norm_num

theorem gates_partition {m : ℕ} (hm : 1 ≤ m) :
    gate1 m + gate2 m + gate3 m + gate4 m + gate5ge m = 1 := by
  unfold gate1 gate2 gate3 gate4 gate5ge
  by_cases h1 : m = 1; · simp [h1]
  by_cases h2 : m = 2; · simp [h2]
  by_cases h3 : m = 3; · simp [h3]
  by_cases h4 : m = 4; · simp [h4]
  have h5 : 5 ≤ m := by omega
  simp [h1, h2, h3, h4, h5]

theorem inv_mult_lower {m : ℕ} (hm : 1 ≤ m) {w3 w4 : ℝ} (hw3 : w3 ≤ 1 / 3) (hw4 : w4 ≤ 1 / 4) :
    gate1 m + (1 / 2 : ℝ) * gate2 m + w3 * gate3 m + w4 * gate4 m ≤ 1 / (m : ℝ) := by
  unfold gate1 gate2 gate3 gate4
  by_cases h1 : m = 1; · simp [h1]
  by_cases h2 : m = 2; · simp [h2]
  by_cases h3 : m = 3; · simp [h3]; norm_num; linarith
  by_cases h4 : m = 4; · simp [h4]; norm_num; linarith
  simp only [h1, h2, h3, h4, ite_false, mul_zero, add_zero]
  positivity

theorem matrix_price_5strata (o s1 s2 s3 s4 h K Y1 Z2 Z3 Z4 Z5ge : Matrix N4 N4 ℝ)
    (w3 w4 c : ℝ)
    (hm1 : (selector4 + K - Y1).PosSemidef)
    (hp2 : ((1 / 2 : ℝ) • selector4 + K - Z2).PosSemidef)
    (hp3 : (w3 • selector4 + K - Z3).PosSemidef)
    (hp4 : (w4 • selector4 + K - Z4).PosSemidef)
    (hp5 : (K - Z5ge).PosSemidef)
    (sh : (s1 - h).PosSemidef)
    (hs2 : s2.PosSemidef) (hs3 : s3.PosSemidef) (hs4 : s4.PosSemidef)
    (hs5 : (o - s1 - s2 - s3 - s4).PosSemidef)
    (hcone : c ≤ (Y1 * s1).trace + (Z2 * s2).trace + (Z3 * s3).trace + (Z4 * s4).trace +
      (Z5ge * (o - s1 - s2 - s3 - s4)).trace) :
    -(K * o).trace + ((selector4 + K - Y1) * h).trace + c ≤
      s1 0 0 + (1 / 2 : ℝ) * s2 0 0 + w3 * s3 0 0 + w4 * s4 0 0 := by
  have p1 := FortyBoxJointSpectral.positive_trace_pair _ _ hm1 sh
  have p2 := FortyBoxJointSpectral.positive_trace_pair _ _ hp2 hs2
  have p3 := FortyBoxJointSpectral.positive_trace_pair _ _ hp3 hs3
  have p4 := FortyBoxJointSpectral.positive_trace_pair _ _ hp4 hs4
  have p5 := FortyBoxJointSpectral.positive_trace_pair _ _ hp5 hs5
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    selector4_trace] at p1 p2 p3 p4 p5 hcone ⊢
  linarith only [p1, p2, p3, p4, p5, hcone]

theorem first_entry4g (g : ℕ → ℝ) (w : TMA.HeightWeight) (T : ℝ) :
    S4g g w T 0 0 = (∑' z : Zero, TMA.cw w.h T z * g (Zeta23.zeroMult z)) / mass w T := by
  unfold S4g avg term gPart dot
  simp only [word_zero4, star_one, mul_one, Complex.one_re]

theorem s5_tendsto {t : ℕ → ℝ} {s1 s2 s3 s4 : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop)
    (hs1 : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s1 i j)))
    (hs2 : ∀ i j, Tendsto (fun n => S4g gate2 w (t n) i j) atTop (𝓝 (s2 i j)))
    (hs3 : ∀ i j, Tendsto (fun n => S4g gate3 w (t n) i j) atTop (𝓝 (s3 i j)))
    (hs4 : ∀ i j, Tendsto (fun n => S4g gate4 w (t n) i j) atTop (𝓝 (s4 i j)))
    (i j : N4) :
    Tendsto (fun n => S4g gate5ge w (t n) i j) atTop
      (𝓝 ((ordinaryAt4 i j : ℝ) - s1 i j - s2 i j - s3 i j - s4 i j)) := by
  have hl := ordinary_RH4_at rh w i j
  have ho : Tendsto (fun n => avg w (dot (W4 i) (W4 j)) (t n)) atTop (𝓝 (ordinaryAt4 i j : ℝ)) :=
    (ordinary_limit hl).comp ht
  apply ((((ho.sub (hs1 i j)).sub (hs2 i j)).sub (hs3 i j)).sub (hs4 i j)).congr'
  filter_upwards [ht.eventually (summable_eventually hl)] with n hn
  let Tn := t n
  have h1 := simple_summable hn
  have h2 := gPart_summable gate2_mask hn
  have h3 := gPart_summable gate3_mask hn
  have h4 := gPart_summable gate4_mask hn
  have h5 := gPart_summable gate5ge_mask hn
  have hsum : (∑' z, term w (dot (W4 i) (W4 j)) Tn z) =
      (∑' z, term w (simplePart (dot (W4 i) (W4 j))) Tn z) +
      (∑' z, term w (gPart gate2 (dot (W4 i) (W4 j))) Tn z) +
      (∑' z, term w (gPart gate3 (dot (W4 i) (W4 j))) Tn z) +
      (∑' z, term w (gPart gate4 (dot (W4 i) (W4 j))) Tn z) +
      (∑' z, term w (gPart gate5ge (dot (W4 i) (W4 j))) Tn z) := by
    have hs := (((h1.hasSum.add h2.hasSum).add h3.hasSum).add h4.hasSum).add h5.hasSum
    refine (hs.congr_fun fun z => ?_).tsum_eq
    have gp := gates_partition (Zeta23.zetaSeam.one_le_mult z z.2)
    have g1_eq : gate (z : ℂ) = gate1 (Zeta23.zeroMult z) := rfl
    change term w (dot (W4 i) (W4 j)) Tn z =
      term w (simplePart (dot (W4 i) (W4 j))) Tn z +
      term w (gPart gate2 (dot (W4 i) (W4 j))) Tn z +
      term w (gPart gate3 (dot (W4 i) (W4 j))) Tn z +
      term w (gPart gate4 (dot (W4 i) (W4 j))) Tn z +
      term w (gPart gate5ge (dot (W4 i) (W4 j))) Tn z
    simp only [term, simplePart, gPart, g1_eq]
    calc TMA.cw w.h Tn z * dot (W4 i) (W4 j) Tn z
      _ = TMA.cw w.h Tn z * ((gate1 (Zeta23.zeroMult z) + gate2 (Zeta23.zeroMult z) +
            gate3 (Zeta23.zeroMult z) + gate4 (Zeta23.zeroMult z) + gate5ge (Zeta23.zeroMult z)) *
            dot (W4 i) (W4 j) Tn z) := by rw [gp, one_mul]
      _ = _ := by ring
  change avg w (dot (W4 i) (W4 j)) Tn - S4 w Tn i j - S4g gate2 w Tn i j -
    S4g gate3 w Tn i j - S4g gate4 w Tn i j = S4g gate5ge w Tn i j
  simp only [S4, S4g, avg, hsum]
  ring

def weightedGate (w3 w4 : ℝ) (m : ℕ) : ℝ :=
  gate1 m + (1 / 2 : ℝ) * gate2 m + w3 * gate3 m + w4 * gate4 m

def SmoothWeightedLower (w3 w4 d : ℝ) : Prop :=
  ∀ w : BHB.Weight, ∀ δ > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zero => TMA.cw w.h T z * weightedGate w3 w4 (Zeta23.zeroMult z)) v ∧
      (d * w.kap1 - δ) * TMA.Dsc T ≤ v

theorem smoothWeighted_of_clusters4 (rh : RiemannHypothesis) (w3 w4 d : ℝ)
    (h : ∀ (w : BHB.Weight) (t : ℕ → ℝ) (s1 s2 s3 s4 : NN4), Tendsto t atTop atTop →
      (∀ i j, Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s1 i j))) →
      (∀ i j, Tendsto (fun n => S4g gate2 w.toHeightWeight (t n) i j) atTop (𝓝 (s2 i j))) →
      (∀ i j, Tendsto (fun n => S4g gate3 w.toHeightWeight (t n) i j) atTop (𝓝 (s3 i j))) →
      (∀ i j, Tendsto (fun n => S4g gate4 w.toHeightWeight (t n) i j) atTop (𝓝 (s4 i j))) →
      d ≤ s1 0 0 + (1 / 2 : ℝ) * s2 0 0 + w3 * s3 0 0 + w4 * s4 0 0) :
    SmoothWeightedLower w3 w4 d := by
  intro w δ hδ
  let hw := w.toHeightWeight
  let ε := δ / w.kap1
  have hk := kap_pos hw
  have hε : 0 < ε := div_pos hδ hk
  let F := fun T => S4 hw T 0 0 + (1 / 2 : ℝ) * S4g gate2 hw T 0 0 +
    w3 * S4g gate3 hw T 0 0 + w4 * S4g gate4 hw T 0 0
  have hl : ∀ᶠ T : ℝ in atTop, d - ε ≤ F T := by
    by_contra! bad
    have ex (n : ℕ) : ∃ T : ℝ, (n : ℝ) ≤ T ∧ F T < d - ε := frequently_atTop.mp bad n
    choose t huge low using ex
    have ht0 : Tendsto t atTop atTop := tendsto_atTop_mono huge tendsto_natCast_atTop_atTop
    obtain ⟨s1, φ1, hφ1, hs1_0⟩ := extract4 rh hw ht0
    have ht1 : Tendsto (t ∘ φ1) atTop atTop := ht0.comp hφ1.tendsto_atTop
    obtain ⟨s2, φ2, hφ2, hs2_0⟩ := extract4g rh hw gate2_mask ht1
    have ht2 : Tendsto (t ∘ φ1 ∘ φ2) atTop atTop := ht1.comp hφ2.tendsto_atTop
    obtain ⟨s3, φ3, hφ3, hs3_0⟩ := extract4g rh hw gate3_mask ht2
    have ht3 : Tendsto (t ∘ φ1 ∘ φ2 ∘ φ3) atTop atTop := ht2.comp hφ3.tendsto_atTop
    obtain ⟨s4, φ4, hφ4, hs4⟩ := extract4g rh hw gate4_mask ht3
    let ψ := φ1 ∘ φ2 ∘ φ3 ∘ φ4
    have ht4 : Tendsto (t ∘ ψ) atTop atTop := ht3.comp hφ4.tendsto_atTop
    have hs1 : ∀ i j, Tendsto (fun n => S4 hw ((t ∘ ψ) n) i j) atTop (𝓝 (s1 i j)) :=
      fun i j => (hs1_0 i j).comp (hφ2.comp (hφ3.comp hφ4)).tendsto_atTop
    have hs2 : ∀ i j, Tendsto (fun n => S4g gate2 hw ((t ∘ ψ) n) i j) atTop (𝓝 (s2 i j)) :=
      fun i j => (hs2_0 i j).comp (hφ3.comp hφ4).tendsto_atTop
    have hs3 : ∀ i j, Tendsto (fun n => S4g gate3 hw ((t ∘ ψ) n) i j) atTop (𝓝 (s3 i j)) :=
      fun i j => (hs3_0 i j).comp hφ4.tendsto_atTop
    have hF : Tendsto (fun n => F ((t ∘ ψ) n)) atTop
        (𝓝 (s1 0 0 + (1 / 2 : ℝ) * s2 0 0 + w3 * s3 0 0 + w4 * s4 0 0)) :=
      (((hs1 0 0).add ((hs2 0 0).const_mul _)).add ((hs3 0 0).const_mul _)).add
        ((hs4 0 0).const_mul _)
    have hi : s1 0 0 + (1 / 2 : ℝ) * s2 0 0 + w3 * s3 0 0 + w4 * s4 0 0 ≤ d - ε :=
      le_of_tendsto hF (Eventually.of_forall fun n => (low (ψ n)).le)
    have lo := h w (t ∘ ψ) s1 s2 s3 s4 ht4 hs1 hs2 hs3 hs4
    linarith only [lo, hi, hε]
  filter_upwards [hl, eventually_gt_atTop (1 : ℝ)] with T hT ht
  have ht0 : 0 < T := by linarith
  have hmass := mass_pos hw ht
  have hc := TMA.summable_cw rh hw ht0
  have h1 := count_summable rh hw ht0
  have hg (g : ℕ → ℝ) (hm : ∀ k, 0 ≤ g k ∧ g k ≤ 1) :
      Summable (fun z : Zero => TMA.cw hw.h T z * g (Zeta23.zeroMult z)) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (TMA.cw_nonneg hw T z) (hm _).1)
      (fun z => mul_le_of_le_one_right (TMA.cw_nonneg hw T z) (hm _).2) hc
  have h2 := hg gate2 gate2_mask
  have h3 := hg gate3 gate3_mask
  have h4 := hg gate4 gate4_mask
  have hsum : HasSum (fun z : Zero => TMA.cw hw.h T z * weightedGate w3 w4 (Zeta23.zeroMult z)) _ :=
    (((h1.hasSum.add (h2.hasSum.mul_left (1 / 2 : ℝ))).add
      (h3.hasSum.mul_left w3)).add (h4.hasSum.mul_left w4)).congr_fun fun z => by
        change TMA.cw hw.h T z * weightedGate w3 w4 (Zeta23.zeroMult z) =
          ((TMA.cw hw.h T z * gate z + (1 / 2 : ℝ) * (TMA.cw hw.h T z * gate2 (Zeta23.zeroMult z))) +
          w3 * (TMA.cw hw.h T z * gate3 (Zeta23.zeroMult z))) +
          w4 * (TMA.cw hw.h T z * gate4 (Zeta23.zeroMult z))
        simp only [weightedGate, gate, gate1]; ring
  have hF_eq : F T = (∑' z : Zero, TMA.cw hw.h T z * weightedGate w3 w4 (Zeta23.zeroMult z)) / mass hw T := by
    rw [hsum.tsum_eq]
    simp only [F, first_entry4, first_entry4g]
    ring
  have hraw : (d - ε) * mass hw T ≤ _ := (le_div_iff₀ hmass).mp (hF_eq ▸ hT)
  refine ⟨_, hsum.summable.hasSum, ?_⟩
  rw [hsum.summable.hasSum.tsum_eq] at *
  have hmass_eq : (d * w.kap1 - δ) * TMA.Dsc T = (d - ε) * mass hw T := by
    change (d * hw.kap1 - δ) * TMA.Dsc T = (d - δ / hw.kap1) * (hw.kap1 * TMA.Dsc T)
    field_simp [hk.ne']
  linarith [hraw, hmass_eq]

theorem costUpper_of_weighted (rh : RiemannHypothesis) {w3 w4 d : ℝ}
    (hw3 : w3 ≤ 1 / 3) (hw4 : w4 ≤ 1 / 4) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hs : SmoothWeightedLower w3 w4 d) :
    MarkedDistinctWindows.SmoothCostUpper 0 (1 - d) := by
  intro η hη
  have hδ : 0 < η / 3 := by positivity
  obtain ⟨w, hw, _⟩ := BHB.exists_weight hδ
  refine ⟨w.toHeightWeight, ?_⟩
  filter_upwards [hs w (η / 3) hδ, Distinct855.mass rh w.toHeightWeight (η / 3) hδ,
    eventually_gt_atTop (1 : ℝ)] with T ⟨sv, hsv, hlo⟩ ⟨mv, hmv, hhi⟩ hT
  have hds : 0 ≤ TMA.Dsc T := by unfold TMA.Dsc; positivity [Real.log_pos hT]
  have hm : mv ≤ (w.kap1 + η / 3) * TMA.Dsc T := by
    have h := (abs_le.mp hhi).2
    change mv - w.kap1 * 1 * TMA.Dsc T ≤ η / 3 * TMA.Dsc T at h
    linarith
  have hmv1 : HasSum (fun z : Zero => TMA.cw w.h T z * 1) mv :=
    hmv.congr_fun fun z => mul_one _
  have hdiff := hmv1.sub hsv
  have hpt (z : Zero) :
      TMA.cw w.h T z * MarkedDistinctWindows.cost 0 (Zeta23.zeroMult z) ≤
        TMA.cw w.h T z * 1 - TMA.cw w.h T z * weightedGate w3 w4 (Zeta23.zeroMult z) := by
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (TMA.cw_nonneg w.toHeightWeight T z)
    have h1m := Zeta23.zetaSeam.one_le_mult z z.2
    have hinv := inv_mult_lower h1m hw3 hw4
    simp only [MarkedDistinctWindows.cost, zero_mul, add_zero, weightedGate]
    linarith
  have hnn (z : Zero) : 0 ≤ TMA.cw w.h T z * MarkedDistinctWindows.cost 0 (Zeta23.zeroMult z) :=
    mul_nonneg (TMA.cw_nonneg w.toHeightWeight T z) (MarkedDistinctWindows.cost_nonneg le_rfl _)
  have hsum_c : Summable (fun z : Zero => TMA.cw w.h T z * MarkedDistinctWindows.cost 0 (Zeta23.zeroMult z)) :=
    Summable.of_nonneg_of_le hnn hpt hdiff.summable
  refine ⟨_, hsum_c.hasSum, ?_⟩
  have hle : (∑' z : Zero, TMA.cw w.h T z * MarkedDistinctWindows.cost 0 (Zeta23.zeroMult z)) ≤ mv - sv :=
    (hsum_c.tsum_le_tsum hpt hdiff.summable).trans hdiff.tsum_eq.le
  have hcoef : w.kap1 + η / 3 - (d * w.kap1 - η / 3) ≤ 1 - d + η := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hd1), mul_nonneg hd0 hδ.le]
  nlinarith only [hle, hm, hlo, mul_le_mul_of_nonneg_right hcoef hds]

theorem windows_of_5strata (rh : RiemannHypothesis) (v : Matrix Det N4 ℝ)
    (K Y1 Z2 Z3 Z4 Z5ge : Matrix N4 N4 ℝ) (w3 w4 c d : ℝ)
    (hw3 : w3 ≤ 1 / 3) (hw4 : w4 ≤ 1 / 4) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hm1 : (selector4 + K - Y1).PosSemidef)
    (hp2 : ((1 / 2 : ℝ) • selector4 + K - Z2).PosSemidef)
    (hp3 : (w3 • selector4 + K - Z3).PosSemidef)
    (hp4 : (w4 • selector4 + K - Z4).PosSemidef)
    (hp5 : (K - Z5ge).PosSemidef)
    (hcone : ∀ (w : BHB.Weight) (t : ℕ → ℝ) (s1 s2 s3 s4 : NN4), Tendsto t atTop atTop →
      (∀ i j, Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s1 i j))) →
      (∀ i j, Tendsto (fun n => S4g gate2 w.toHeightWeight (t n) i j) atTop (𝓝 (s2 i j))) →
      (∀ i j, Tendsto (fun n => S4g gate3 w.toHeightWeight (t n) i j) atTop (𝓝 (s3 i j))) →
      (∀ i j, Tendsto (fun n => S4g gate4 w.toHeightWeight (t n) i j) atTop (𝓝 (s4 i j))) →
      c ≤ (Y1 * asMat4 s1).trace + (Z2 * asMat4 s2).trace + (Z3 * asMat4 s3).trace +
        (Z4 * asMat4 s4).trace +
        (Z5ge * (ordinaryM4 - asMat4 s1 - asMat4 s2 - asMat4 s3 - asMat4 s4)).trace)
    (price : d ≤ -(K * ordinaryM4).trace + ((selector4 + K - Y1) * H4 physicalC4 v).trace + c) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (d - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (Zeta23.N0star T (2 * T) : ℝ)) ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (d - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ (Zeta23.N0star 0 T : ℝ)) := by
  refine MarkedDistinctWindows.both_windows_le rh (lam := 0) (c := 1 - d) (b := 0) (d := d)
    le_rfl (by linarith) (by linarith) ?_ ?_ (by linarith)
  · apply costUpper_of_weighted rh hw3 hw4 hd0 hd1
    apply smoothWeighted_of_clusters4 rh w3 w4 d
    intro w t s1 s2 s3 s4 ht hs1 hs2 hs3 hs4
    obtain ⟨_, sh⟩ := upper_and_projection4 rh w ht hs1 v
    have hs2p := posSemidef_cluster4g rh w.toHeightWeight gate2_mask ht hs2
    have hs3p := posSemidef_cluster4g rh w.toHeightWeight gate3_mask ht hs3
    have hs4p := posSemidef_cluster4g rh w.toHeightWeight gate4_mask ht hs4
    have hs5t := s5_tendsto rh w.toHeightWeight ht hs1 hs2 hs3 hs4
    have hs5p : (ordinaryM4 - asMat4 s1 - asMat4 s2 - asMat4 s3 - asMat4 s4).PosSemidef := by
      have h := posSemidef_cluster4g rh w.toHeightWeight gate5ge_mask ht hs5t
      convert h using 1
      ext i j; rfl
    exact price.trans (matrix_price_5strata ordinaryM4 (asMat4 s1) (asMat4 s2) (asMat4 s3) (asMat4 s4)
      (H4 physicalC4 v) K Y1 Z2 Z3 Z4 Z5ge w3 w4 c hm1 hp2 hp3 hp4 hp5 sh hs2p hs3p hs4p hs5p
      (hcone w t s1 s2 s3 s4 ht hs1 hs2 hs3 hs4))
  · intro ε hε
    refine ⟨0, fun T _ => ?_⟩
    have h1 : (0 - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)

#print axioms windows_of_5strata

end Frontier580
end
