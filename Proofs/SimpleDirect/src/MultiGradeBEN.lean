/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Short-detector blocks (multi-grade BEN and PPT-DET) as reward certificates. CONDITIONAL LAYER.

   The theorems of this file are proved, but each of them takes as a hypothesis a
   `ShortDetectorInputs` statement: a finite family of fields `d` that vanish at the repeated
   zeros, together with the limits of the zero means of `d` against `d` and of `d` against the
   probe columns. NOTHING in this file, and nothing in the modules it imports, proves such a
   statement for any family of short detectors. Until those limits are proved for a concrete
   family with concrete tables `G`, `C`, a certificate that uses a nonzero reward from this file is
   a conditional result and not a theorem under RH alone.

   Content. For probe columns `x`, real rows `u r` and any real trial matrix `V`, the observable
     ρ = ∑ r, 2 Re((u r · x) conj((V u r) · d)) − |(V u r) · d|²
   is at most `|u r · x|²` summed over the rows at every simple zero and at most zero at every
   repeated zero, and its zero mean tends to `∑ r, 2 (V u r)ᵀ C (u r) − (V u r)ᵀ G (V u r)`.
   Two column families turn the sum of squares into a pair of matrices on the 580 words:
   BEN columns (the word values and the conjugates of selected word values), whose squares have
   Hermitian part `benS` and forward part `benW`; and mixed columns `A_w conj A_v` of any list
   of word pairs (the PPT-DET columns), whose squares are the cut block on that list. -/
import PositivePartialTranspose
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection Matrix FrontierWords
open scoped BigOperators Matrix
namespace Frontier580
open JointSmoothStrata (Zero Obs gate simplePart)
open Frontier318 (RawWord Pair Term sample value field word_value cutTerms interpret uGram)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### The hypotheses -/

/-- Hypotheses on a finite family of short detectors `d` and a finite family of probe columns `x`:
every detector vanishes at every zero that is not simple, the real zero mean of detector against
detector tends to `G`, and the real zero mean of detector against column tends to `C`.
These are assumptions. No instance is proved in this development. -/
structure ShortDetectorInputs {J K : Type} [Fintype J] [Fintype K] (w : TMA.HeightWeight)
    (d : J → Field) (x : K → Field) (G : Matrix J J ℝ) (C : Matrix J K ℝ) : Prop where
  vanish : ∀ (j : J) (T : ℝ) (z : Zero), Zeta23.zeroMult z ≠ 1 → d j T z = 0
  gram : ∀ i j, MomentLimit w (dot (d i) (d j)) (G i j)
  mixed : ∀ j k, MomentLimit w (dot (d j) (x k)) (C j k)

/-- The limit of the reward of one row `u` against the detector combination `V u`. -/
def rewardConst {J K : Type} [Fintype J] [Fintype K] (G : Matrix J J ℝ) (C V : Matrix J K ℝ)
    (u : K → ℝ) : ℝ :=
  2 * form (V *ᵥ u) C u - form (V *ᵥ u) G (V *ᵥ u)

section abstract
variable {J K : Type} [Fintype J] [Fintype K] {w : TMA.HeightWeight}
  {d : J → Field} {x : K → Field} {G : Matrix J J ℝ} {C : Matrix J K ℝ}

theorem row_reward_limit (hd : ShortDetectorInputs w d x G C) (u : K → ℝ) (v : J → ℝ) :
    MomentLimit w (reward (lin u x) (lin v d)) (2 * form v C u - form v G v) := by
  have hc := lin_moment w v u d x C hd.mixed
  have hg := lin_moment w v v d d G hd.gram
  have h := (hc.const_mul 2).add (hg.const_mul (-1))
  rw [show 2 * form v C u - form v G v = 2 * form v C u + -1 * form v G v by ring]
  apply h.congr
  intro T z
  simp only [reward, dot, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.star_def]
  ring

theorem row_reward_le (hd : ShortDetectorInputs w d x G C) (u : K → ℝ) (v : J → ℝ) (T : ℝ)
    (z : Zero) : reward (lin u x) (lin v d) T z ≤ gate z * ‖lin u x T z‖ ^ 2 :=
  JointSmoothStrata.reward_le (lin u x) (lin v d) T z (fun hz => by
    apply Finset.sum_eq_zero
    intro j _
    rw [hd.vanish j T z hz, mul_zero])

/-- Reward certificate from any column family whose sum of squares over the rows is the pointwise
form of a pair `(S, W)`. -/
theorem SimpleReward.of_columns {R : Type} [Fintype R] (hd : ShortDetectorInputs w d x G C)
    (u : R → K → ℝ) (V : Matrix J K ℝ) (S W : Matrix N4 N4 ℝ)
    (hform : ∀ (T : ℝ) (z : ℂ), (∑ r, ‖lin (u r) x T z‖ ^ 2) = pointForm S W T z) :
    SimpleReward w S W (fun T z => ∑ r, reward (lin (u r) x) (lin (V *ᵥ u r) d) T z)
      (∑ r, rewardConst G C V (u r)) where
  le := fun T z => by
    rw [← hform T z, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => row_reward_le hd (u r) (V *ᵥ u r) T z
  lim := by
    unfold rewardConst
    exact MomentLimit.sum Finset.univ fun r _ => row_reward_limit hd (u r) (V *ᵥ u r)

end abstract

/-! ### BEN columns: word values and conjugated word values -/

/-- BEN columns: the 580 word values, then the conjugates of the word values listed by `φ`. -/
def benCol {F : Type} (φ : F → N4) : N4 ⊕ F → Field
  | .inl i => W4 i
  | .inr f => fun T z => star (W4 (φ f) T z)

/-- Coefficients of a BEN row on the word values. -/
def benA {F : Type} (u : N4 ⊕ F → ℝ) : N4 → ℝ := fun i => u (.inl i)
/-- Coefficients of a BEN row on the conjugated word values, collected by word. -/
def benB {F : Type} [Fintype F] (φ : F → N4) (u : N4 ⊕ F → ℝ) : N4 → ℝ :=
  fun j => ∑ f, if φ f = j then u (.inr f) else 0

/-- Hermitian matrix of a family of BEN rows. -/
def benS {F R : Type} [Fintype F] [Fintype R] (φ : F → N4) (u : R → N4 ⊕ F → ℝ) :
    Matrix N4 N4 ℝ := fun i j =>
  ∑ r, (benA (u r) i * benA (u r) j + benB φ (u r) i * benB φ (u r) j)
/-- Forward matrix of a family of BEN rows. -/
def benW {F R : Type} [Fintype F] [Fintype R] (φ : F → N4) (u : R → N4 ⊕ F → ℝ) :
    Matrix N4 N4 ℝ := fun i j =>
  ∑ r, (benA (u r) i * benB φ (u r) j + benB φ (u r) i * benA (u r) j)

theorem push_sum {F : Type} [Fintype F] (φ : F → N4) (c : F → ℝ) (g : N4 → ℝ) :
    (∑ f, c f * g (φ f)) = ∑ j, (∑ f, if φ f = j then c f else 0) * g j :=
  calc (∑ f, c f * g (φ f)) = ∑ f, ∑ j, if φ f = j then c f * g j else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp [Finset.sum_ite_eq]
    _ = ∑ j, ∑ f, if φ f = j then c f * g j else 0 := Finset.sum_comm
    _ = ∑ j, (∑ f, if φ f = j then c f else 0) * g j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp

theorem ben_re {F : Type} [Fintype F] (φ : F → N4) (u : N4 ⊕ F → ℝ) (T : ℝ) (z : ℂ) :
    (lin u (benCol φ) T z).re = ∑ i, (benA u i + benB φ u i) * (W4 i T z).re := by
  have h : (lin u (benCol φ) T z).re =
      (∑ i, u (.inl i) * (W4 i T z).re) + ∑ f, u (.inr f) * (W4 (φ f) T z).re := by
    simp only [lin, Fintype.sum_sum_type, benCol, Complex.add_re, Complex.re_sum,
      Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
  rw [h, push_sum φ (fun f => u (.inr f)) (fun j => (W4 j T z).re), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [benA, benB]; ring

theorem ben_im {F : Type} [Fintype F] (φ : F → N4) (u : N4 ⊕ F → ℝ) (T : ℝ) (z : ℂ) :
    (lin u (benCol φ) T z).im = ∑ i, (benA u i - benB φ u i) * (W4 i T z).im := by
  have h : (lin u (benCol φ) T z).im =
      (∑ i, u (.inl i) * (W4 i T z).im) - ∑ f, u (.inr f) * (W4 (φ f) T z).im := by
    simp only [lin, Fintype.sum_sum_type, benCol, Complex.add_im, Complex.im_sum,
      Complex.im_ofReal_mul, Complex.star_def, Complex.conj_im, mul_neg, Finset.sum_neg_distrib]
    ring
  rw [h, push_sum φ (fun f => u (.inr f)) (fun j => (W4 j T z).im), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [benA, benB]; ring

theorem ben_algebra (a b X Y : N4 → ℝ) :
    (∑ i, (a i + b i) * X i) ^ 2 + (∑ i, (a i - b i) * Y i) ^ 2 =
      ∑ i, ∑ j, ((a i * a j + b i * b j) * (X i * X j + Y i * Y j) +
        (a i * b j + b i * a j) * (X i * X j - Y i * Y j)) := by
  rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The squares of a family of BEN rows are the pointwise form of `(benS, benW)`. -/
theorem ben_form {F R : Type} [Fintype F] [Fintype R] (φ : F → N4) (u : R → N4 ⊕ F → ℝ)
    (T : ℝ) (z : ℂ) :
    (∑ r, ‖lin (u r) (benCol φ) T z‖ ^ 2) = pointForm (benS φ u) (benW φ u) T z := by
  let X : N4 → ℝ := fun i => (W4 i T z).re
  let Y : N4 → ℝ := fun i => (W4 i T z).im
  let g : R → N4 → N4 → ℝ := fun r i j =>
    (benA (u r) i * benA (u r) j + benB φ (u r) i * benB φ (u r) j) * (X i * X j + Y i * Y j) +
      (benA (u r) i * benB φ (u r) j + benB φ (u r) i * benA (u r) j) * (X i * X j - Y i * Y j)
  have hN (i j : N4) : hermW (field psi T z) (indexedWord4 i) (indexedWord4 j) =
      X i * X j + Y i * Y j := by
    simp only [hermW, X, Y, W4, word_value, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hB (i j : N4) : fwdW (field psi T z) (indexedWord4 i) (indexedWord4 j) =
      X i * X j - Y i * Y j := by
    simp only [fwdW, X, Y, W4, word_value, Complex.mul_re]
  have hrow (r : R) : ‖lin (u r) (benCol φ) T z‖ ^ 2 = ∑ i, ∑ j, g r i j := by
    rw [Complex.sq_norm, Complex.normSq_apply, ben_re, ben_im]
    have := ben_algebra (benA (u r)) (benB φ (u r)) X Y
    simp only [pow_two] at this
    exact this
  calc (∑ r, ‖lin (u r) (benCol φ) T z‖ ^ 2) = ∑ r, ∑ i, ∑ j, g r i j :=
        Finset.sum_congr rfl fun r _ => hrow r
    _ = ∑ i, ∑ r, ∑ j, g r i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ r, g r i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = pointForm (benS φ u) (benW φ u) T z := by
        simp only [pointForm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hN, hB]
        simp only [benS, benW, Finset.sum_mul, ← Finset.sum_add_distrib, g]

/-- Reward certificate of a family of BEN rows, conditional on the short-detector inputs for the
BEN columns. The matrices `benS` and `benW` join the simple-zero pair `(S_S, W_S)`. -/
theorem SimpleReward.of_ben {J F R : Type} [Fintype J] [Fintype F] [Fintype R]
    {w : TMA.HeightWeight} (φ : F → N4) {d : J → Field} {G : Matrix J J ℝ}
    {C : Matrix J (N4 ⊕ F) ℝ} (hd : ShortDetectorInputs w d (benCol φ) G C)
    (u : R → N4 ⊕ F → ℝ) (V : Matrix J (N4 ⊕ F) ℝ) :
    SimpleReward w (benS φ u) (benW φ u)
      (fun T z => ∑ r, reward (lin (u r) (benCol φ)) (lin (V *ᵥ u r) d) T z)
      (∑ r, rewardConst G C V (u r)) :=
  SimpleReward.of_columns hd u V _ _ (ben_form φ u)

theorem benS_symm {F R : Type} [Fintype F] [Fintype R] (φ : F → N4) (u : R → N4 ⊕ F → ℝ)
    (i j : N4) : benS φ u i j = benS φ u j i := by
  simp only [benS]; exact Finset.sum_congr rfl fun r _ => by ring

theorem benW_symm {F R : Type} [Fintype F] [Fintype R] (φ : F → N4) (u : R → N4 ⊕ F → ℝ)
    (i j : N4) : benW φ u i j = benW φ u j i := by
  simp only [benW]; exact Finset.sum_congr rfl fun r _ => by ring

/-! ### Mixed columns of a list of word pairs (PPT-DET) -/

/-- Mixed column of the word pair `(w, v)`: the value `A_w * conj A_v`. -/
def cutCol (cols : List Pair) : Fin cols.length → Field :=
  fun k T z => sample (field psi T z) (cols.get k)

/-- Real coefficients of the integer factor rows `u` at scale `D` on `n` columns. -/
def rowR (D : ℕ) (u : Rows) (n : ℕ) (r : Fin u.size) : Fin n → ℝ :=
  fun k => (rowCoeff D u r k.val : ℝ)

/-- The real matrix of the cut block of the rows `u` on an arbitrary list of word pairs. -/
def cutS (cols : List Pair) (D : ℕ) (u : Rows) : Matrix N4 N4 ℝ :=
  castM4 (symmBank4 (expandG4 cols (gramAt D u) cutTerms emptyBank4))

theorem gram_square {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → ℚ) (x : ι → ℂ) :
    (∑ i, ∑ j, (uGram a i j : ℝ) * (x i * star (x j)).re) =
      ∑ r, ‖∑ i, ((a r i : ℝ) : ℂ) * x i‖ ^ 2 := by
  let f := fun (r : κ) (i : ι) (j : ι) => (a r i : ℝ) * (a r j : ℝ) * (x i * star (x j)).re
  have split (r : κ) : ‖∑ i, ((a r i : ℝ) : ℂ) * x i‖ ^ 2 = ∑ i, ∑ j, f r i j := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [f, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  calc (∑ i, ∑ j, (uGram a i j : ℝ) * (x i * star (x j)).re) = ∑ i, ∑ j, ∑ r, f r i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [uGram, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, f]
    _ = ∑ i, ∑ r, ∑ j, f r i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, f r i j := Finset.sum_comm
    _ = ∑ r, ‖∑ i, ((a r i : ℝ) : ℂ) * x i‖ ^ 2 := Finset.sum_congr rfl fun r _ => (split r).symm

/-- The squares of the rows on the mixed columns of a list of word pairs are the pointwise form of
the cut block on that list. Every product word must be among the 580 words. -/
theorem cut_form (cols : List Pair)
    (hc : ∀ a ∈ cols, ∀ b ∈ cols, ∀ t ∈ cutTerms a b, permitted4 t.2) (D : ℕ) (u : Rows)
    (T : ℝ) (z : ℂ) :
    (∑ r : Fin u.size, ‖lin (rowR D u cols.length r) (cutCol cols) T z‖ ^ 2) =
      pointForm (cutS cols D u) 0 T z := by
  have h1 : pointForm (cutS cols D u) 0 T z =
      evalBank4 (expandG4 cols (gramAt D u) cutTerms emptyBank4) (field psi T z) := by
    rw [← eval_symm4]
    simp only [pointForm, cutS, castM4, Matrix.zero_apply, zero_mul, add_zero, evalMatrix4,
      sample, hermW]
  rw [h1, expandG4_value cols (gramAt D u) cutTerms hc, eval_empty4, zero_add]
  simp only [gramAt_sum, cut_value]
  rw [gram_square]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [lin, rowR, cutCol]

/-- Reward certificate of a cut block on a list of word pairs, conditional on the short-detector
inputs for its mixed columns. The matrix `cutS` joins the simple-zero matrix `S_S`. -/
theorem SimpleReward.of_cut {J : Type} [Fintype J] {w : TMA.HeightWeight} (cols : List Pair)
    (hc : ∀ a ∈ cols, ∀ b ∈ cols, ∀ t ∈ cutTerms a b, permitted4 t.2)
    {d : J → Field} {G : Matrix J J ℝ} {C : Matrix J (Fin cols.length) ℝ}
    (hd : ShortDetectorInputs w d (cutCol cols) G C) (D : ℕ) (u : Rows)
    (V : Matrix J (Fin cols.length) ℝ) :
    SimpleReward w (cutS cols D u) 0
      (fun T z => ∑ r : Fin u.size, reward (lin (rowR D u cols.length r) (cutCol cols))
        (lin (V *ᵥ rowR D u cols.length r) d) T z)
      (∑ r : Fin u.size, rewardConst G C V (rowR D u cols.length r)) :=
  SimpleReward.of_columns hd _ V _ _ (cut_form cols hc D u)

theorem cutS_symm (cols : List Pair) (D : ℕ) (u : Rows) (i j : N4) :
    cutS cols D u i j = cutS cols D u j i := by
  simp only [cutS, castM4, symmBank4]; ring_nf

/-- The mixed columns of the PPT-DET block with forward cost `c`: pairs `(w, v)` of words of at
most one letter with `cost w ≤ 10 - c` and `cost v ≤ c`, in the order of the certificate. -/
def detColumns (c : ℕ) : List Pair :=
  (words.filter (fun (w : RawWord) => decide (w.length ≤ 1 ∧ cost w ≤ 10 - c))).flatMap (fun w =>
    (words.filter (fun (v : RawWord) => decide (v.length ≤ 1 ∧ cost v ≤ c))).map (fun v => (w, v)))

theorem det_permitted {c : ℕ} (hc : c ≤ 10) {a b : Pair} (ha : a ∈ detColumns c)
    (hb : b ∈ detColumns c) {t : Term} (ht : t ∈ cutTerms a b) : permitted4 t.2 := by
  obtain ⟨w1, hw1, h1⟩ := List.mem_flatMap.mp ha
  obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp h1
  obtain ⟨w2, hw2, h2⟩ := List.mem_flatMap.mp hb
  obtain ⟨v2, hv2, rfl⟩ := List.mem_map.mp h2
  simp only [List.mem_filter, decide_eq_true_eq] at hw1 hv1 hw2 hv2
  simp only [cutTerms, List.mem_singleton] at ht
  subst ht
  simp [permitted4, cost, List.sum_append] at *
  omega

/-! ### Combining certificates -/

theorem SimpleReward.congr {w : TMA.HeightWeight} {S W S' W' : Matrix N4 N4 ℝ} {ρ : Obs}
    {c c' : ℝ} (h : SimpleReward w S W ρ c) (hS : S = S') (hW : W = W') (hc : c = c') :
    SimpleReward w S' W' ρ c' := by
  subst hS hW hc; exact h

theorem SimpleReward.zero (w : TMA.HeightWeight) : SimpleReward w 0 0 (fun _ _ => 0) 0 where
  le := fun T z => by simp [pointForm]
  lim := MomentLimit.zero

/-- A finite sum of reward certificates. -/
theorem SimpleReward.sum {ι : Type} [DecidableEq ι] (s : Finset ι) {w : TMA.HeightWeight}
    {S W : ι → Matrix N4 N4 ℝ} {ρ : ι → Obs} {c : ι → ℝ}
    (h : ∀ i ∈ s, SimpleReward w (S i) (W i) (ρ i) (c i)) :
    SimpleReward w (∑ i ∈ s, S i) (∑ i ∈ s, W i) (fun T z => ∑ i ∈ s, ρ i T z) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact SimpleReward.zero w
  | insert a s ha ih =>
    have h3 := (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp only [Finset.sum_insert ha]
    exact h3

/-! ### Control: the published detectors satisfy the hypothesis structure -/

/-- Control. The 146 detectors of the published proof and the 580 word columns satisfy
`ShortDetectorInputs` under RH, with the published Gram table and the degree-four mixed table.
No short detector and no conjugated or mixed column is involved. -/
theorem published_inputs (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight FrontierDetectors.detector W4 FrontierClusters.gramM
      physicalC4 where
  vanish := fun j T z hz => by
    simp [FrontierDetectors.detector, FortyBoxMarked.Mixed.physicalDetector,
      BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one z hz]
  gram := FrontierDetectors.actual_gram rh w
  mixed := actual_mixedAt4 rh w

/-! ### The assembled price theorem with one BEN family and one PPT-DET family -/

/-- CONDITIONAL on the two `ShortDetectorInputs` hypotheses `hb` and `hmx`.
Blocks of all four types; the pointwise forward cone on both strata (`S_R, W_R` and `S_S, W_S`);
one family of BEN rows `ub` with trial matrix `Vb`; one cut block `um` on the word pairs `cols`
with trial matrix `Vm`. The BEN matrices join the simple-zero pair, the cut block joins `S_S`, and
the two reward constants are added to the price. Further families are added in the same way with
`SimpleReward.add`. -/
theorem windows_of_price_short5 (rh : RiemannHypothesis) (D : ℕ) (ys zs : List Block5)
    (hy : ∀ b ∈ ys, admissibleBlock5 b = true) (hz : ∀ b ∈ zs, admissibleBlock5 b = true)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (hPS : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SS i j + WS i j) * (x i * x j))
    (hQS : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SS i j - WS i j) * (y i * y j))
    {Jb Fb Rb : Type} [Fintype Jb] [Fintype Fb] [Fintype Rb] (φ : Fb → N4) (db : Jb → Field)
    (Gb : Matrix Jb Jb ℝ) (Cb : Matrix Jb (N4 ⊕ Fb) ℝ)
    (hb : ∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight db (benCol φ) Gb Cb)
    (ub : Rb → N4 ⊕ Fb → ℝ) (Vb : Matrix Jb (N4 ⊕ Fb) ℝ)
    {Jm : Type} [Fintype Jm] (cols : List Pair)
    (hc : ∀ a ∈ cols, ∀ b ∈ cols, ∀ t ∈ cutTerms a b, permitted4 t.2)
    (dm : Jm → Field) (Gm : Matrix Jm Jm ℝ) (Cm : Matrix Jm (Fin cols.length) ℝ)
    (hmx : ∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight dm (cutCol cols) Gm Cm)
    (um : Rows) (Vm : Matrix Jm (Fin cols.length) ℝ)
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum (WS + benW φ ub) u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length →
      classSum WR u = classSum (WS + benW φ ub) u)
    (v : Matrix Det N4 ℝ) (p : Matrix N4 N4 ℝ) (hp : p.PosSemidef)
    (hm : (selector4 + (Z5 D zs + (SR + LfwdS WR)) + p -
      (Y5 D ys + ((SS + benS φ ub + cutS cols D um) + LfwdS (WS + benW φ ub)))).PosSemidef)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + (Z5 D zs + (SR + LfwdS WR)) + p) * ordinaryM4).trace +
      ((selector4 + (Z5 D zs + (SR + LfwdS WR)) + p -
        (Y5 D ys + ((SS + benS φ ub + cutS cols D um) + LfwdS (WS + benW φ ub)))) *
          H4 physicalC4 v).trace +
      ((∑ r, rewardConst Gb Cb Vb (ub r)) +
        ∑ r : Fin um.size, rewardConst Gm Cm Vm (rowR D um cols.length r))) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id := by
  have hS : ∀ w : BHB.Weight, SimpleReward w.toHeightWeight (SS + benS φ ub + cutS cols D um)
      (WS + benW φ ub) _ ((∑ r, rewardConst Gb Cb Vb (ub r)) +
        ∑ r : Fin um.size, rewardConst Gm Cm Vm (rowR D um cols.length r)) := fun w =>
    (((SimpleReward.of_cone _ SS WS hPS hQS).add (SimpleReward.of_ben φ (hb w) ub Vb)).add
      (SimpleReward.of_cut cols hc (hmx w) D um Vm)).congr rfl (add_zero _) (by rw [zero_add])
  exact windows_of_price_reward5 rh D ys zs hy hz SR WR _ _ hPR hQR _ _ hS supR supS out v p hp
    hm q hq0 hq1 price

#print axioms row_reward_limit
#print axioms row_reward_le
#print axioms SimpleReward.of_columns
#print axioms ben_form
#print axioms SimpleReward.of_ben
#print axioms gram_square
#print axioms cut_form
#print axioms SimpleReward.of_cut
#print axioms det_permitted
#print axioms SimpleReward.sum
#print axioms published_inputs
#print axioms windows_of_price_short5
end Frontier580
end
