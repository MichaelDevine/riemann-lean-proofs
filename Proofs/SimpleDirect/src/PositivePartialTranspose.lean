/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Mixed-orientation localizer blocks (PPTFHLF) on the 580 words, under RH.
   A mixed column is a bin together with a pair of words `(w, v)`; its value at a zero is
   `A_w * conj A_v`. Its absolute value is that of the single word `w ++ v`, so the smoothed
   localizer inequality for mixed vectors (`loc_smooth_mixed`, the generalized form of the public
   `loc_smooth_aux`) applies whenever `cost w + cost v ≤ 10`. This gives the localized inequality
   for any family of mixed columns, the acceptance of a mixed block into the 580 by 580 bank, and
   the two structural cone inequalities for any pair of banks with nonnegative flagged means.
   The columns of `pptColumns B` are those of `exact_ppt_fhlf_adjoint_arb` (dH = dA = 1). -/
import MixedLocalizer
import CrossStratumOutDegree
noncomputable section
open Distinct67 MeasureTheory Filter Topology FrontierWords
open scoped BigOperators
namespace Frontier580
open Frontier318 (RawWord Pair Term sample weighted interpret value field word_value kernelTerms
  plusPair swap flag mu uGram entry kernel_value physical_entry sample_mul sample_swap
  Channel letters exponents physical_monomial directed taps tap_weight directed_mem)
open JointSmoothStrata (avg term simplePart gate)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ### Terms of a pair of mixed columns -/

/-- Localizer terms of two mixed columns `(bin, (w, v))`. -/
def pairTerms (m : ℕ) (a b : ℕ × Pair) : List Term :=
  (kernelTerms m a.1 b.1).map (fun t => (t.1, plusPair t.2 (plusPair a.2 (swap b.2))))

theorem pair_value (T : ℝ) (z : ℂ) (m : ℕ) (a b : ℕ × Pair) :
    interpret (field FrontierWords.psi T z) (pairTerms m a b) =
      entry FrontierWords.psi T z m a.1 b.1 *
      (sample (field FrontierWords.psi T z) a.2 * star (sample (field FrontierWords.psi T z) b.2)) := by
  let L := field FrontierWords.psi T z
  have h (v : List Term) (p : Pair) :
      interpret L (v.map (fun t => (t.1, plusPair t.2 p))) = interpret L v * sample L p := by
    induction v with
    | nil => simp [interpret]
    | cons c v ih =>
      simp only [interpret, List.map_cons, List.sum_cons, add_mul] at ih ⊢
      rw [ih]; simp [weighted, sample_mul, mul_assoc]
  rw [pairTerms, h, sample_mul, sample_swap]
  rw [show interpret L (kernelTerms m a.1 b.1) = _ from kernel_value T z m a.1 b.1]

/-! ### A valid word as a letter monomial -/

theorem lpEval_word {u : RawWord} (hu : ∀ i ∈ u, i < 20) (ψ T : ℝ) (z : ℂ) :
    lpEval letters ψ T z (MvPolynomial.monomial (exponents u) 1) = value (field ψ T z) u := by
  have h := WPA.monoWord_eval' letters ψ T z (exponents u)
  rw [physical_monomial hu, word_value] at h
  simp [lpEval, MvPolynomial.aeval_monomial, h]

theorem lpLen_word {u : RawWord} (hv : valid u = true) :
    lpLenLE letters (MvPolynomial.monomial (exponents u) (1 : ℝ)) 1 := by
  intro m hm
  have h : exponents u = m := by simpa using hm
  subst m
  have hc := hv
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  rw [← WPA.monoWord_len', physical_monomial hc.1]
  exact (admissible_valid hv).2

theorem norm_sample (L : ℕ → ℂ) (p : Pair) : ‖sample L p‖ = ‖value L (p.1 ++ p.2)‖ := by
  rw [sample, norm_mul, norm_star, value_append, norm_mul]

/-! ### The localized inequality for mixed columns -/

/-- RH positivity of the compressed ten-bin localizer on mixed columns. Each column is a bin below
ten and a pair of words whose concatenation is a valid word (letters below 20, total cost at most
ten). `Frontier318.localized` is the case where one word of each pair is empty. -/
theorem localized_mixed {ι κ : Type} [Fintype ι] [Fintype κ]
    (rh : RiemannHypothesis) (w : TMA.HeightWeight) (repeated : Bool)
    (c : ι → ℕ × Pair) (hb : ∀ i, (c i).1 < 10)
    (hv : ∀ i, valid ((c i).2.1 ++ (c i).2.2) = true)
    (u : κ → ι → ℚ) :
    MomentNonneg w (fun T z => flag repeated (Zeta23.zeroMult z) *
      ∑ i, ∑ j, ((uGram u i j) : ℝ) *
        (interpret (field FrontierWords.psi T z) (pairTerms (mu repeated) (c i) (c j))).re) := by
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
  have hmask (m : ℕ) : 0 ≤ flag repeated m ∧ flag repeated m ≤ 1 := by
    unfold flag; split_ifs <;> norm_num
  have hlow (m : ℕ) (h : m < mu repeated) : flag repeated m = 0 := by
    cases repeated <;> simp [flag, mu] at * <;> omega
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
    (mu repeated) (flag repeated) hmask hlow
  intro ε hε
  filter_upwards [pos (ε / 100) (by positivity), eventually_gt_atTop (1 : ℝ)] with T ⟨a, ha, he⟩ ht
  refine ⟨100 * a, (ha.mul_left 100).congr_fun (fun z => ?_), ?_⟩
  · let x := fun i => vv i T z
    let e := Mo FrontierBoxKernel.win ψ T z - ((mu repeated : ℕ) : ℂ) • ccStar FrontierBoxKernel.win
    have factor (p q : Fin 10 × ι) : H p q * (e p.1 q.1 * x p.2 * star (x q.2)).re =
        if p.1 = b p.2 then (if q.1 = b q.2 then
          (uGram u p.2 q.2 : ℝ) * (e p.1 q.1 * x p.2 * star (x q.2)).re else 0) else 0 := by
      rw [hentry]; split_ifs <;> simp
    have local_eq : locForm FrontierBoxKernel.win ψ T (mu repeated) H x z =
        ∑ i, ∑ j, (uGram u i j : ℝ) * (e (b i) (b j) * x i * star (x j)).re := by
      unfold locForm
      change (∑ p, ∑ q, H p q * (e p.1 q.1 * x p.2 * star (x q.2)).re) = _
      simp_rw [factor]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Frontier318.padded_sum]; simp_rw [Frontier318.padded_sum]
    symm
    change 100 * (TMA.cw w.h T z * (flag repeated _ * locForm _ _ _ _ _ x _)) = _
    rw [local_eq]
    have form : 100 * (∑ i, ∑ j, (uGram u i j : ℝ) * (e (b i) (b j) * x i * star (x j)).re) =
        ∑ i, ∑ j, (uGram u i j : ℝ) *
          (interpret (field FrontierWords.psi T z) (pairTerms (mu repeated) (c i) (c j))).re := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hh := physical_entry hψ hψ1.le ht (z : ℂ) (mu repeated) (b i) (b j)
      change 100 * e (b i) (b j) = entry ψ T z (mu repeated) (c i).1 (c j).1 at hh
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

/-! ### The PPTFHLF column family and its block -/

/-- Mixed columns of the PPTFHLF block with parameter `B`: per bin `a`, pairs `(w, v)` of words of
at most one letter with `cost w ≤ min (9 - a) B` and `cost v ≤ min a (10 - B)`. -/
def pptColumns (B : ℕ) : List (ℕ × Pair) := (List.range 10).flatMap (fun a =>
  let ws := words.filter (fun (w : RawWord) => decide (w.length ≤ 1 ∧ cost w ≤ min (9 - a) B))
  let vs := words.filter (fun (v : RawWord) => decide (v.length ≤ 1 ∧ cost v ≤ min a (10 - B)))
  ws.flatMap (fun w => vs.map (fun v => (a, (w, v)))))

theorem ppt_bound {B : ℕ} {c : ℕ × Pair} (h : c ∈ pptColumns B) :
    c.1 < 10 ∧ c.2.1 ∈ words ∧ c.2.2 ∈ words ∧ c.2.1.length ≤ 1 ∧ c.2.2.length ≤ 1 ∧
      cost c.2.1 ≤ 9 - c.1 ∧ cost c.2.1 ≤ B ∧ cost c.2.2 ≤ c.1 ∧ cost c.2.2 ≤ 10 - B := by
  obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at ha
  obtain ⟨w, hw, hs'⟩ := List.mem_flatMap.mp hs
  obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp hs'
  simp only [List.mem_filter, decide_eq_true_eq] at hw hvm
  refine ⟨ha, hw.1, hvm.1, hw.2.1, hvm.2.1, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem ppt_valid {B : ℕ} {c : ℕ × Pair} (h : c ∈ pptColumns B) :
    valid (c.2.1 ++ c.2.2) = true := by
  obtain ⟨hb, hw, hvw, _, _, c1, _, c3, _⟩ := ppt_bound h
  have v1 := listed_valid hw
  have v2 := listed_valid hvw
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at v1 v2 ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact v1.1 x hx
    · exact v2.1 x hx
  · simp only [cost, List.map_append, List.sum_append] at c1 c3 ⊢
    omega

theorem ppt_permitted {B : ℕ} {p q : ℕ × Pair} (hp : p ∈ pptColumns B) (hq : q ∈ pptColumns B)
    (m : ℕ) {t : Term} (ht : t ∈ pairTerms m p q) : permitted4 t.2 := by
  obtain ⟨pb, _, _, pl1, pl2, pc1, pc2, pc3, pc4⟩ := ppt_bound hp
  obtain ⟨qb, _, _, ql1, ql2, qc1, qc2, qc3, qc4⟩ := ppt_bound hq
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ht
  simp only [kernelTerms, List.mem_append, List.mem_singleton] at hk'
  rcases hk' with (rfl | ha) | hb
  · simp [permitted4, plusPair, swap, cost, List.sum_append] at *; omega
  · obtain ⟨hba, c, hc, hh⟩ := directed_mem ha
    simp [permitted4, plusPair, swap, hc, cost, List.sum_append] at *; omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hba, c, hc, hh⟩ := directed_mem hv
    simp [permitted4, plusPair, swap, hc, cost, List.sum_append] at *; omega

/-- Accepting a PPTFHLF block into a bank with nonnegative flagged mean. -/
theorem accept_ppt4 (rh : RiemannHypothesis) (w : TMA.HeightWeight) (rep : Bool) (x : Bank4)
    (hx : MomentNonneg w (flagged4 rep x)) (B : ℕ) (D : ℕ) (u : Rows) :
    MomentNonneg w (flagged4 rep (expandG4 (pptColumns B) (gramAt D u) (pairTerms (mu rep)) x)) := by
  let cs := pptColumns B
  let c := cs.get
  have hm (i : Fin cs.length) : c i ∈ pptColumns B := List.get_mem ..
  have h := localized_mixed rh w rep c (fun i => (ppt_bound (hm i)).1) (fun i => ppt_valid (hm i))
    (fun (r : Fin u.size) (i : Fin cs.length) => rowCoeff D u r i.val)
  convert add_nonneg4 hx h using 1
  funext T z
  simp only [flagged4, expandG4_value (pptColumns B) (gramAt D u) (pairTerms (mu rep))
    (fun _ hi _ hj _ ht => ppt_permitted hi hj _ ht), mul_add, gramAt_sum]
  rfl

/-! ### Cones from any pair of banks with nonnegative flagged means -/

private theorem nonneg_at' {t : ℕ → ℝ} {a : ℝ} {f : JointSmoothStrata.Obs} (w : TMA.HeightWeight)
    (h : MomentNonneg w f) (ht : Tendsto t atTop atTop)
    (ha : Tendsto (fun n => avg w f (t n)) atTop (𝓝 a)) : 0 ≤ a := by
  by_contra! hbad
  have hε : 0 < (-a / 2) * w.kap1 := mul_pos (by linarith) (JointSmoothStrata.kap_pos w)
  obtain ⟨n, ⟨v, hv, hb⟩, hav, htn⟩ :=
    ((ht.eventually (h _ hε)).and ((ha.eventually (gt_mem_nhds (by linarith : a < a / 2))).and
      (ht.eventually_gt_atTop 1))).exists
  have he : (∑' z, term w f (t n) z) = v := hv.tsum_eq
  change avg w f (t n) < a / 2 at hav
  rw [avg, he, div_lt_iff₀ (JointSmoothStrata.mass_pos w htn)] at hav
  unfold JointSmoothStrata.mass at hav
  linarith only [hav, hb]

private theorem sub_average' (w : TMA.HeightWeight) (f g : JointSmoothStrata.Obs) (T : ℝ)
    (hf : Summable (term w f T)) (hg : Summable (term w g T)) :
    avg w (fun t z => f t z - g t z) T = avg w f T - avg w g T := by
  have h := hf.hasSum.sub hg.hasSum
  have he : (∑' z, term w (fun t z => f t z - g t z) T z) = (∑' z, term w f T z) - (∑' z, term w g T z) :=
    (h.congr_fun (fun z => by simp only [term, mul_sub])).tsum_eq
  simp only [avg, he, sub_div]

/-- Both structural cones for any two banks whose flagged means are nonnegative: `yb` on the simple
zeros and `zb` on the repeated zeros. Banks built by `accept_cut4`, `accept_lf4` and `accept_ppt4`
in any order qualify. -/
theorem cluster_of_flagged4 {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (yb zb : Bank4) (hy : MomentNonneg w (flagged4 false yb)) (hz : MomentNonneg w (flagged4 true zb))
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) :
    0 ≤ (∑ i, ∑ j, (symmBank4 yb i j : ℝ) * s i j) ∧
    0 ≤ (∑ i, ∑ j, (symmBank4 zb i j : ℝ) * ((ordinaryAt4 i j : ℝ) - s i j)) := by
  have hY : MomentNonneg w (fun T z => simpleGate z * physicalForm4 (symmBank4 yb) T z) := by
    intro ε hε
    filter_upwards [hy ε hε] with T ⟨v, hv, hv'⟩
    refine ⟨v, hv.congr_fun (fun z => ?_), hv'⟩
    rw [physicalForm4_eq, eval_symm4]; rfl
  have hZ : MomentNonneg w (fun T z => (1 - simpleGate z) * physicalForm4 (symmBank4 zb) T z) := by
    intro ε hε
    filter_upwards [hz ε hε] with T ⟨v, hv, hv'⟩
    refine ⟨v, hv.congr_fun (fun z => ?_), hv'⟩
    rw [physicalForm4_eq, eval_symm4]
    change _ * ((1 - simpleGate _) * _) = _ * ((flag true (Zeta23.zeroMult z)) * _)
    have hh := Zeta23.zetaSeam.one_le_mult z z.2
    have eq : 1 - simpleGate (z : ℂ) = flag true (Zeta23.zeroMult z) := by
      simp only [simpleGate, flag, ite_true]
      by_cases hh1 : Zeta23.zeroMult z = 1
      · simp [hh1]
      · have hh2 : 2 ≤ Zeta23.zeroMult z := by omega
        simp [hh1, hh2]
    rw [eq]
  constructor
  · exact nonneg_at' w hY ht (simple_cluster4 rh w ht hs _)
  · let Zq := symmBank4 zb
    let f := physicalForm4 Zq
    have hl := matrix_limit_at4 rh w Zq
    have hu : Tendsto (fun n => avg w f (t n)) atTop (𝓝 (pairWith4 Zq ordinaryR4)) :=
      (JointSmoothStrata.ordinary_limit hl).comp ht
    have hr : Tendsto (fun n => avg w (fun T z => (1 - simpleGate z) * f T z) (t n)) atTop
        (𝓝 (pairWith4 Zq ordinaryR4 - pairWith4 Zq s)) := by
      apply (hu.sub (simple_cluster4 rh w ht hs Zq)).congr'
      filter_upwards [ht.eventually (JointSmoothStrata.summable_eventually hl)] with n hn
      rw [← sub_average' w _ _ _ hn (JointSmoothStrata.simple_summable hn)]
      have e : (fun T z => f T z - simplePart f T z) = fun T z => (1 - simpleGate z) * f T z := by
        funext T z; change f T z - simpleGate z * f T z = _; ring
      rw [e]
    have pos := nonneg_at' w hZ ht hr
    simpa only [pairWith4, ordinaryR4, mul_sub, Finset.sum_sub_distrib] using pos

/-! ### Block lists with all four block types, and the joint price theorems -/

/-- A degree-four block (FHLF2, LF3 or VB4) or a PPTFHLF block with parameter `B`. -/
inductive Block5 where
  | std (b : Block4)
  | ppt (B : ℕ) (u : Rows)

def admissibleBlock5 : Block5 → Bool
  | .std b => admissibleBlock4 b
  | .ppt _ _ => true

def scatter5 (D m : ℕ) (x : Bank4) : Block5 → Bank4
  | .std b => scatter4 D m x b
  | .ppt B u => expandG4 (pptColumns B) (gramAt D u) (pairTerms m) x

def assemble5 (D m : ℕ) (bs : List Block5) : Bank4 := bs.foldl (scatter5 D m) emptyBank4

/-- A list of standard blocks assembles to the degree-four bank. -/
theorem assemble5_std (D m : ℕ) (bs : List Block4) :
    assemble5 D m (bs.map Block5.std) = assemble4 D m bs := by
  unfold assemble5 assemble4
  generalize emptyBank4 = x
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem selected_bank5 (rh : RiemannHypothesis) (w : TMA.HeightWeight) (rep : Bool) (D : ℕ)
    (bs : List Block5) (hb : ∀ b ∈ bs, admissibleBlock5 b = true) :
    MomentNonneg w (flagged4 rep (assemble5 D (mu rep) bs)) := by
  have go (cs : List Block5) (x : Bank4) (hx : MomentNonneg w (flagged4 rep x))
      (hc : ∀ b ∈ cs, admissibleBlock5 b = true) :
      MomentNonneg w (flagged4 rep (cs.foldl (scatter5 D (mu rep)) x)) := by
    induction cs generalizing x with
    | nil => exact hx
    | cons b bs ih =>
      apply ih _ _ (fun d h => hc d (List.mem_cons_of_mem _ h))
      have a := hc b (by simp)
      cases b with
      | ppt B u => exact accept_ppt4 rh w rep x hx B D u
      | std b =>
        have a' : admissibleBlock4 b = true := a
        obtain ⟨sh, u⟩ := b
        cases sh with
        | cut4 s => exact accept_cut4 rh w rep x hx _ (of_decide_eq_true a') D _
        | lf4 B => exact accept_lf4 rh w rep x hx _ (of_decide_eq_true a') D _
  exact go bs emptyBank4 (zero_nonneg4 w rep) hb

/-- The structural matrices of lists of blocks of all four types at row scale `D`. -/
def Y5 (D : ℕ) (ys : List Block5) : Matrix N4 N4 ℝ := castM4 (symmBank4 (assemble5 D 1 ys))
def Z5 (D : ℕ) (zs : List Block5) : Matrix N4 N4 ℝ := castM4 (symmBank4 (assemble5 D 2 zs))

theorem structural_cluster5 {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (D : ℕ) (ys zs : List Block5)
    (hy : ∀ b ∈ ys, admissibleBlock5 b = true) (hz : ∀ b ∈ zs, admissibleBlock5 b = true)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) :
    0 ≤ (∑ i, ∑ j, (symmBank4 (assemble5 D 1 ys) i j : ℝ) * s i j) ∧
    0 ≤ (∑ i, ∑ j, (symmBank4 (assemble5 D 2 zs) i j : ℝ) * ((ordinaryAt4 i j : ℝ) - s i j)) :=
  cluster_of_flagged4 rh w _ _ (selected_bank5 rh w false D ys hy) (selected_bank5 rh w true D zs hz) ht hs

/-- The price theorem for blocks of all four types (FHLF2, LF3, VB4, PPTFHLF). -/
theorem windows_of_price5 (rh : RiemannHypothesis) (D : ℕ) (ys zs : List Block5)
    (hy : ∀ b ∈ ys, admissibleBlock5 b = true) (hz : ∀ b ∈ zs, admissibleBlock5 b = true)
    (v : Matrix Det N4 ℝ) (p : Matrix N4 N4 ℝ) (hp : p.PosSemidef)
    (hm : (selector4 + Z5 D zs + p - Y5 D ys).PosSemidef)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + Z5 D zs + p) * ordinaryM4).trace +
      ((selector4 + Z5 D zs + p - Y5 D ys) * H4 physicalC4 v).trace) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id := by
  apply windows_of_cones4 rh v p _ _ hp hm ?_ q hq0 hq1 price
  intro w t s ht hs
  obtain ⟨os, _⟩ := upper_and_projection4 rh w ht hs v
  obtain ⟨yc, zc⟩ := structural_cluster5 rh w.toHeightWeight D ys zs hy hz ht hs
  rw [trace_symmetric4 _ (asMat4 s) (cluster_symmetric4 w.toHeightWeight hs),
    trace_symmetric4 _ (ordinaryM4 - asMat4 s) os.isHermitian]
  have e1 : (∑ i, ∑ j, Y5 D ys i j * asMat4 s i j) =
      ∑ i, ∑ j, (symmBank4 (assemble5 D 1 ys) i j : ℝ) * s i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Y5, castM4, asMat4]
  have e2 : (∑ i, ∑ j, Z5 D zs i j * (ordinaryM4 - asMat4 s) i j) =
      ∑ i, ∑ j, (symmBank4 (assemble5 D 2 zs) i j : ℝ) * ((ordinaryAt4 i j : ℝ) - s i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Z5, castM4, asMat4, ordinaryM4]
  rw [e1, e2]
  exact add_nonneg yc zc

/-- The general price theorem of this layer. Blocks of all four types; on the repeated zeros a
pair `(S_R, W_R)` with the pointwise cone conditions; on the simple zeros a pair `(S_S, W_S)` with
a reward certificate `(ρ, c)` for every height weight. The forward coefficients cancel on product
classes of cost above ten and agree between the strata on classes of cost at most ten with at
least five letters. The constant `c` is added to the price. -/
theorem windows_of_price_reward5 (rh : RiemannHypothesis) (D : ℕ) (ys zs : List Block5)
    (hy : ∀ b ∈ ys, admissibleBlock5 b = true) (hz : ∀ b ∈ zs, admissibleBlock5 b = true)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (ρ : JointSmoothStrata.Obs) (c : ℝ)
    (hS : ∀ w : BHB.Weight, SimpleReward w.toHeightWeight SS WS ρ c)
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum WS u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length → classSum WR u = classSum WS u)
    (v : Matrix Det N4 ℝ) (p : Matrix N4 N4 ℝ) (hp : p.PosSemidef)
    (hm : (selector4 + (Z5 D zs + (SR + LfwdS WR)) + p - (Y5 D ys + (SS + LfwdS WS))).PosSemidef)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + (Z5 D zs + (SR + LfwdS WR)) + p) * ordinaryM4).trace +
      ((selector4 + (Z5 D zs + (SR + LfwdS WR)) + p - (Y5 D ys + (SS + LfwdS WS))) * H4 physicalC4 v).trace + c) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id := by
  apply windows_of_cones_affine4 rh v p _ _ c hp hm ?_ q hq0 hq1 price
  intro w t s ht hs
  obtain ⟨os, _⟩ := upper_and_projection4 rh w ht hs v
  obtain ⟨yc, zc⟩ := structural_cluster5 rh w.toHeightWeight D ys zs hy hz ht hs
  have fc := forward_cluster_sym4 rh w.toHeightWeight SR WR SS WS hPR hQR ρ c (hS w) supR supS out ht hs
  rw [trace_symmetric4 _ (asMat4 s) (cluster_symmetric4 w.toHeightWeight hs),
    trace_symmetric4 _ (ordinaryM4 - asMat4 s) os.isHermitian]
  have e1 : (∑ i, ∑ j, (Y5 D ys + (SS + LfwdS WS)) i j * asMat4 s i j) =
      (∑ i, ∑ j, (symmBank4 (assemble5 D 1 ys) i j : ℝ) * s i j) + pairR (SS + LfwdS WS) s := by
    rw [pairR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Y5, castM4, asMat4]; ring
  have e2 : (∑ i, ∑ j, (Z5 D zs + (SR + LfwdS WR)) i j * (ordinaryM4 - asMat4 s) i j) =
      (∑ i, ∑ j, (symmBank4 (assemble5 D 2 zs) i j : ℝ) * ((ordinaryAt4 i j : ℝ) - s i j)) +
        (pairR (SR + LfwdS WR) ordinaryR4 - pairR (SR + LfwdS WR) s) := by
    rw [pairR, pairR, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Z5, castM4, asMat4, ordinaryM4, ordinaryR4]; ring
  rw [e1, e2]
  linarith

/-- The price theorem for blocks of all four types together with the forward regrouping cone
(pointwise cone conditions on both strata, no reward). -/
theorem windows_of_price_joint5 (rh : RiemannHypothesis) (D : ℕ) (ys zs : List Block5)
    (hy : ∀ b ∈ ys, admissibleBlock5 b = true) (hz : ∀ b ∈ zs, admissibleBlock5 b = true)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (hPS : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SS i j + WS i j) * (x i * x j))
    (hQS : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SS i j - WS i j) * (y i * y j))
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum WS u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length → classSum WR u = classSum WS u)
    (v : Matrix Det N4 ℝ) (p : Matrix N4 N4 ℝ) (hp : p.PosSemidef)
    (hm : (selector4 + (Z5 D zs + (SR + LfwdS WR)) + p - (Y5 D ys + (SS + LfwdS WS))).PosSemidef)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + (Z5 D zs + (SR + LfwdS WR)) + p) * ordinaryM4).trace +
      ((selector4 + (Z5 D zs + (SR + LfwdS WR)) + p - (Y5 D ys + (SS + LfwdS WS))) * H4 physicalC4 v).trace) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id :=
  windows_of_price_reward5 rh D ys zs hy hz SR WR SS WS hPR hQR (fun _ _ => 0) 0
    (fun w => SimpleReward.of_cone _ SS WS hPS hQS) supR supS out v p hp hm q hq0 hq1
    (by rw [add_zero]; exact price)

#print axioms localized_mixed
#print axioms accept_ppt4
#print axioms cluster_of_flagged4
#print axioms assemble5_std
#print axioms selected_bank5
#print axioms windows_of_price5
#print axioms windows_of_price_reward5
#print axioms windows_of_price_joint5
end Frontier580
end
