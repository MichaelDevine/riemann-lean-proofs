/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The forward (non-Hermitian) regrouping cone on the clusters of the 580 words, under RH.
   For two pairs of real matrices `(S_R, W_R)` and `(S_S, W_S)` that satisfy the pointwise cone
   conditions of `forward_pointwise`, whose forward coefficients cancel on every product class of
   cost above ten and agree between the two strata on every product class of cost at most ten
   and more than four letters, every cluster `s` of simple-zero Gram matrices satisfies
     0 ≤ ⟨S_S + L(W_S), s⟩ + ⟨S_R + L(W_R), o − s⟩,
   where `o` is the ordinary table and `L(W)` moves the in-degree forward coefficients to the
   column of the empty word. The only analytic inputs are the word means of the public library:
   the mean of a single word of at least two letters vanishes, because word kernels are
   homogeneous. Also: the price theorem for an arbitrary cone that holds on all clusters. -/
import NonHermitianRegrouping
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection Matrix MeasureTheory FrontierWords
open scoped BigOperators Matrix
namespace Frontier580
open JointSmoothStrata (Zero Obs mass term avg gate simplePart mass_pos kap_pos ordinary_limit
  summable_eventually simple_summable avg_sum)
open Frontier318 (RawWord sorted value field word_value)
set_option maxRecDepth 100000

/-! ### Word kernels are homogeneous -/

theorem single_mul_single_ne (F : (Fin 1 → ℝ) → ℝ) {n : ℕ} (G : (Fin n → ℝ) → ℝ) {r : ℕ}
    (hr : r ≠ n + 1) (u : Fin r → ℝ) : (Kern.single 1 F * Kern.single n G).f r u = 0 := by
  rw [Kern.mul_f]
  apply Finset.sum_eq_zero; intro S _
  by_cases h : S.card = 1
  · have h2 : Sᶜ.card ≠ n := by
      have z := Finset.card_add_card_compl S
      simp only [Fintype.card_fin, h] at z; omega
    rw [WPB.WK.single_f_ne _ h2, mul_zero]
  · rw [WPB.WK.single_f_ne _ h, zero_mul]

/-- The kernel of a word lives in the single degree equal to its number of letters. -/
theorem word_kern_single (q : List ℕ) :
    ∃ K : (Fin q.length → ℝ) → ℝ, (word q).kern = Kern.single q.length K := by
  induction q with
  | nil =>
    refine ⟨fun _ => 1, ?_⟩
    ext d u
    by_cases h : d = 0
    · subst d; simp [word, Word.kern, Kern.one_f, WPB.WK.single_f_self]
    · simp [word, Word.kern, Kern.one_f, WPB.WK.single_f_ne _ h, h]
  | cons c cs ih =>
    obtain ⟨K, hK⟩ := ih
    have hl : (letter c).kern = Kern.single 1 (fun y => taper c (y 0)) := by
      simp [letter, Letter.kern]
    refine ⟨(Kern.single 1 (fun y => taper c (y 0)) * Kern.single cs.length K).f (cs.length + 1), ?_⟩
    rw [show word (c :: cs) = letter c ::ₘ word cs from rfl, WPB.WK.word_kern_cons, hK, hl]
    ext r u
    by_cases hr : r = cs.length + 1
    · subst hr
      exact (WPB.WK.single_f_self _ u).symm
    · rw [single_mul_single_ne _ _ hr]
      exact (WPB.WK.single_f_ne _ hr u).symm

/-- Under RH the zero mean of the real part of a single valid word of at least two letters
vanishes. -/
theorem forward_mean_zero (rh : RiemannHypothesis) (w : TMA.HeightWeight) {u : List ℕ}
    (hv : valid u = true) (hl : 2 ≤ u.length) :
    MomentLimit w (fun T z => ((word u).eval (psi:ℝ) T z).re) 0 := by
  obtain ⟨ru, lu⟩ := admissible_valid hv
  obtain ⟨r0, l0⟩ := admissible_valid (show valid [] = true by decide)
  have h := word_mean rh w (show (0:ℝ) < (psi:ℝ) by norm_num [psi]) (show (psi:ℝ) < 1 by norm_num [psi])
    (word u) (word []) ru r0 lu l0
  obtain ⟨K, hK⟩ := word_kern_single u
  have hd : (Kern.single u.length K).dilate (psi:ℝ) =
      Kern.single u.length (fun x => (psi:ℝ)⁻¹ ^ u.length * K (fun i => x i / (psi:ℝ))) := by
    ext r x
    by_cases hr : r = u.length
    · subst hr; simp [Kern.dilate, WPB.WK.single_f_self]
    · simp [Kern.dilate, WPB.WK.single_f_ne _ hr]
  have hp : pairing ((word u).kern.dilate (psi:ℝ)) ((word []).kern.dilate (psi:ℝ)) = 0 := by
    rw [physical0, hK, hd]
    exact JointMarginalMoments.separated_pairing _ _ (by omega) (by omega) (by omega)
  rw [hp] at h
  have e : (fun (T : ℝ) (z : ℂ) => ((word u).eval (psi:ℝ) T z * star ((word []).eval (psi:ℝ) T z)).re) =
      fun T z => ((word u).eval (psi:ℝ) T z).re := by
    funext T z
    simp [FrontierWords.word, Word.eval]
  rw [e] at h
  exact h

/-! ### Product classes of pairs of words -/

/-- The product class of a pair of the 580 words: the sorted concatenation. -/
def prodKey (i j : N4) : RawWord := sorted (indexedWord4 i ++ indexedWord4 j)

/-- The pair is in degree: its product word is one of the 580 words. -/
def inDeg (i j : N4) : Prop :=
  (indexedWord4 i).length + (indexedWord4 j).length ≤ 4 ∧
    cost (indexedWord4 i) + cost (indexedWord4 j) ≤ 10

instance (i j : N4) : Decidable (inDeg i j) := by unfold inDeg; infer_instance

theorem prodKey_perm (i j : N4) : (prodKey i j).Perm (indexedWord4 i ++ indexedWord4 j) :=
  List.mergeSort_perm _ _

theorem prodKey_length (i j : N4) :
    (prodKey i j).length = (indexedWord4 i).length + (indexedWord4 j).length := by
  rw [(prodKey_perm i j).length_eq, List.length_append]

theorem prodKey_cost (i j : N4) :
    cost (prodKey i j) = cost (indexedWord4 i) + cost (indexedWord4 j) := by
  have h : cost (prodKey i j) = cost (indexedWord4 i ++ indexedWord4 j) :=
    ((prodKey_perm i j).map weight).sum_eq
  rw [h]; simp [cost, List.map_append, List.sum_append]

theorem inDeg_iff (i j : N4) : inDeg i j ↔ (prodKey i j).length ≤ 4 ∧ cost (prodKey i j) ≤ 10 := by
  rw [prodKey_length, prodKey_cost]; rfl

/-- Sum of the coefficients of a matrix over one product class (ordered pairs). -/
def classSum (W : Matrix N4 N4 ℝ) (u : RawWord) : ℝ :=
  ∑ i, ∑ j, if prodKey i j = u then W i j else 0

/-- The in-degree forward coefficients, moved to the column of the empty word. -/
def Lfwd (W : Matrix N4 N4 ℝ) : Matrix N4 N4 ℝ := fun k l =>
  if l = 0 then ∑ i, ∑ j,
    if inDeg i j ∧ index4 (indexedWord4 i ++ indexedWord4 j) = k then W i j else 0 else 0

def badPairs : Finset (N4 × N4) := Finset.univ.filter (fun p => ¬ inDeg p.1 p.2)
def badKeys : Finset RawWord := badPairs.image (fun p => prodKey p.1 p.2)
/-- Product classes of cost at most ten that are not among the 580 words. -/
def outKeys : Finset RawWord := badKeys.filter (fun u => cost u ≤ 10)

theorem badKey_not_in {u : RawWord} (hu : u ∈ badKeys) : ¬ (u.length ≤ 4 ∧ cost u ≤ 10) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  have hb : ¬ inDeg p.1 p.2 := (Finset.mem_filter.mp hp).2
  rwa [inDeg_iff] at hb

theorem outKey_length {u : RawWord} (hu : u ∈ outKeys) : 5 ≤ u.length := by
  obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hu
  have := badKey_not_in hb
  by_contra h
  exact this ⟨by omega, hc⟩

theorem outKey_valid {u : RawWord} (hu : u ∈ outKeys) : valid u = true := by
  obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hu
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
  have h1 := listed_valid4 (indexedWord4_mem p.1)
  have h2 := listed_valid4 (indexedWord4_mem p.2)
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  refine ⟨fun x hx => ?_, hc⟩
  have hx' : x ∈ indexedWord4 p.1 ++ indexedWord4 p.2 := (prodKey_perm p.1 p.2).mem_iff.mp hx
  rcases List.mem_append.mp hx' with h | h
  · exact h1.1 x h
  · exact h2.1 x h

/-- The in-degree part of the forward pairing is a Hermitian form against the empty word. -/
theorem fwd_in (L : ℕ → ℂ) (W : Matrix N4 N4 ℝ) :
    (∑ i, ∑ j, if inDeg i j then W i j * fwdW L (indexedWord4 i) (indexedWord4 j) else 0) =
      ∑ k, ∑ l, Lfwd W k l * hermW L (indexedWord4 k) (indexedWord4 l) := by
  have hR : ∀ k : N4, (∑ l, Lfwd W k l * hermW L (indexedWord4 k) (indexedWord4 l)) =
      ∑ i, ∑ j, (if inDeg i j ∧ index4 (indexedWord4 i ++ indexedWord4 j) = k then W i j else 0) *
        hermW L (indexedWord4 k) (indexedWord4 0) := by
    intro k
    rw [Finset.sum_eq_single (0 : N4)]
    · simp only [Lfwd, if_true, Finset.sum_mul]
    · intro l _ hl; simp only [Lfwd, if_neg hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hR]
  have swap : (∑ k, ∑ i, ∑ j,
      (if inDeg i j ∧ index4 (indexedWord4 i ++ indexedWord4 j) = k then W i j else 0) *
        hermW L (indexedWord4 k) (indexedWord4 0)) =
      ∑ i, ∑ j, ∑ k,
        (if inDeg i j ∧ index4 (indexedWord4 i ++ indexedWord4 j) = k then W i j else 0) *
          hermW L (indexedWord4 k) (indexedWord4 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : inDeg i j
  · rw [if_pos h, Finset.sum_eq_single (index4 (indexedWord4 i ++ indexedWord4 j))]
    · rw [if_pos ⟨h, rfl⟩, fwdW_indexed L _ _ h.1 h.2]
    · intro k _ hk; rw [if_neg (fun hh => hk hh.2.symm), zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun k _ => by rw [if_neg (fun hh => h hh.1), zero_mul]).symm

/-- The out-of-degree part of the forward pairing, regrouped by product class. -/
theorem fwd_out (L : ℕ → ℂ) (W : Matrix N4 N4 ℝ) :
    (∑ i, ∑ j, if inDeg i j then 0 else W i j * fwdW L (indexedWord4 i) (indexedWord4 j)) =
      ∑ u ∈ badKeys, classSum W u * (value L u).re := by
  have hval (p : N4 × N4) : fwdW L (indexedWord4 p.1) (indexedWord4 p.2) =
      (value L (prodKey p.1 p.2)).re := by
    rw [fwdW_eq_append, prodKey, value_sorted]
  have h1 : (∑ i, ∑ j, if inDeg i j then 0 else W i j * fwdW L (indexedWord4 i) (indexedWord4 j)) =
      ∑ p ∈ badPairs, W p.1 p.2 * (value L (prodKey p.1 p.2)).re := by
    rw [badPairs, Finset.sum_filter, ← Finset.sum_product']
    simp only [Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : inDeg p.1 p.2
    · simp [h]
    · simp [h, hval p]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun p : N4 × N4 => prodKey p.1 p.2)
    (t := badKeys) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hnb := badKey_not_in hu
  have hcs : classSum W u = ∑ p ∈ badPairs.filter (fun p => prodKey p.1 p.2 = u), W p.1 p.2 := by
    rw [classSum, ← Finset.sum_product', Finset.sum_filter]
    simp only [Finset.univ_product_univ]
    rw [badPairs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hk : prodKey p.1 p.2 = u
    · have hb : ¬ inDeg p.1 p.2 := by rw [inDeg_iff, hk]; exact hnb
      simp [hk, hb]
    · simp [hk]
  rw [hcs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.mp hp).2]

/-- Splitting of the forward pairing into its in-degree and regrouped out-of-degree parts. -/
theorem fwd_split (L : ℕ → ℂ) (W : Matrix N4 N4 ℝ) :
    (∑ i, ∑ j, W i j * fwdW L (indexedWord4 i) (indexedWord4 j)) =
      (∑ k, ∑ l, Lfwd W k l * hermW L (indexedWord4 k) (indexedWord4 l)) +
        ∑ u ∈ badKeys, classSum W u * (value L u).re := by
  rw [← fwd_in, ← fwd_out, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : inDeg i j <;> simp [h]

/-! ### Real-coefficient physical forms on the 580 words -/

def physicalFormR (M : Matrix N4 N4 ℝ) (T : ℝ) (z : ℂ) : ℝ :=
  ∑ i, ∑ j, M i j * dot (W4 i) (W4 j) T z
def pairR (M : Matrix N4 N4 ℝ) (s : NN4) : ℝ := ∑ i, ∑ j, M i j * s i j

theorem physicalFormR_eq (M : Matrix N4 N4 ℝ) (T : ℝ) (z : ℂ) :
    physicalFormR M T z =
      ∑ i, ∑ j, M i j * hermW (field psi T z) (indexedWord4 i) (indexedWord4 j) := by
  simp only [physicalFormR, dot, W4, hermW, word_value]

theorem matrix_limit_atR (rh : RiemannHypothesis) (w : TMA.HeightWeight) (M : Matrix N4 N4 ℝ) :
    MomentLimit w (physicalFormR M) (pairR M ordinaryR4) :=
  MomentLimit.sum Finset.univ fun i _ => MomentLimit.sum Finset.univ fun j _ =>
    (ordinary_RH4_at rh w i j).const_mul (M i j)

theorem average_formR (rh : RiemannHypothesis) (w : TMA.HeightWeight) (M : Matrix N4 N4 ℝ) :
    ∀ᶠ T : ℝ in atTop, avg w (simplePart (physicalFormR M)) T = pairR M (S4 w T) := by
  let f := fun (p : N4 × N4) => simplePart (dot (W4 p.1) (W4 p.2))
  let a := fun (p : N4 × N4) => M p.1 p.2
  have eq : simplePart (physicalFormR M) = fun T z => ∑ p : N4 × N4, a p * f p T z := by
    funext T z
    simp only [simplePart, physicalFormR, Fintype.sum_prod_type, a, f, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hh : ∀ᶠ T : ℝ in atTop, ∀ p : N4 × N4, Summable (term w (f p) T) :=
    eventually_all.mpr fun p => (summable_eventually (ordinary_RH4_at rh w p.1 p.2)).mono
      (fun _ h => simple_summable h)
  filter_upwards [hh] with T h
  rw [eq, avg_sum w f a T h, Fintype.sum_prod_type]
  rfl

theorem simple_clusterR {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) (M : Matrix N4 N4 ℝ) :
    Tendsto (fun n => avg w (simplePart (physicalFormR M)) (t n)) atTop (𝓝 (pairR M s)) := by
  have h : Tendsto (fun n => pairR M (S4 w (t n))) atTop (𝓝 (pairR M s)) :=
    tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => (hs i j).const_mul _))
  exact h.congr' ((ht.eventually (average_formR rh w M)).mono (fun _ e => e.symm))

private theorem sub_average (w : TMA.HeightWeight) (f g : Obs) (T : ℝ)
    (hf : Summable (term w f T)) (hg : Summable (term w g T)) :
    avg w (fun t z => f t z - g t z) T = avg w f T - avg w g T := by
  have h := hf.hasSum.sub hg.hasSum
  have he : (∑' z, term w (fun t z => f t z - g t z) T z) = (∑' z, term w f T z) - (∑' z, term w g T z) :=
    (h.congr_fun (fun z => by simp only [term, mul_sub])).tsum_eq
  simp only [avg, he, sub_div]

private theorem add_average (w : TMA.HeightWeight) (f g : Obs) (T : ℝ)
    (hf : Summable (term w f T)) (hg : Summable (term w g T)) :
    avg w (fun t z => f t z + g t z) T = avg w f T + avg w g T := by
  have h := hf.hasSum.add hg.hasSum
  have he : (∑' z, term w (fun t z => f t z + g t z) T z) = (∑' z, term w f T z) + (∑' z, term w g T z) :=
    (h.congr_fun (fun z => by simp only [term, mul_add])).tsum_eq
  simp only [avg, he, add_div]

/-- The repeated-zero part of a real form on a cluster. -/
theorem repeat_clusterR {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) (M : Matrix N4 N4 ℝ) :
    Tendsto (fun n => avg w (fun T z => physicalFormR M T z - simplePart (physicalFormR M) T z) (t n))
      atTop (𝓝 (pairR M ordinaryR4 - pairR M s)) := by
  have hl := matrix_limit_atR rh w M
  have hu : Tendsto (fun n => avg w (physicalFormR M) (t n)) atTop (𝓝 (pairR M ordinaryR4)) :=
    (ordinary_limit hl).comp ht
  apply (hu.sub (simple_clusterR rh w ht hs M)).congr'
  filter_upwards [ht.eventually (summable_eventually hl)] with n hn
  rw [← sub_average w _ _ _ hn (simple_summable hn)]

/-! ### Symmetrized regrouping matrix -/

/-- Symmetrized in-degree forward matrix: half of each regrouped coefficient in the column of the
empty word and half in its row. This is the matrix `L` of the certificate. -/
def LfwdS (W : Matrix N4 N4 ℝ) : Matrix N4 N4 ℝ := fun k l => (Lfwd W k l + Lfwd W l k) / 2

theorem LfwdS_symm (W : Matrix N4 N4 ℝ) (k l : N4) : LfwdS W k l = LfwdS W l k := by
  simp only [LfwdS]; ring

theorem pairR_add (A B : Matrix N4 N4 ℝ) (s : NN4) : pairR (A + B) s = pairR A s + pairR B s := by
  simp only [pairR, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Against a symmetric table the symmetrized and the one-column regrouping matrices pair equally. -/
theorem pairR_LfwdS (S W : Matrix N4 N4 ℝ) (s : NN4) (hs : ∀ i j, s i j = s j i) :
    pairR (S + LfwdS W) s = pairR (S + Lfwd W) s := by
  have e2 : (∑ i, ∑ j, Lfwd W j i * s i j) = ∑ i, ∑ j, Lfwd W i j * s i j :=
    calc (∑ i, ∑ j, Lfwd W j i * s i j) = ∑ j, ∑ i, Lfwd W j i * s i j := Finset.sum_comm
      _ = ∑ i, ∑ j, Lfwd W i j * s i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
  have e1 : pairR (LfwdS W) s =
      (∑ i, ∑ j, Lfwd W i j * s i j) / 2 + (∑ i, ∑ j, Lfwd W j i * s i j) / 2 := by
    simp only [pairR, LfwdS, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [pairR_add, pairR_add, e1, e2]
  simp only [pairR]; ring

theorem ordinaryR4_symm (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i j : N4) :
    ordinaryR4 i j = ordinaryR4 j i :=
  congrFun (congrFun (ordinary_transpose4 rh w) j) i

theorem cluster_symm4 {t : ℕ → ℝ} {s : NN4} (w : TMA.HeightWeight)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) (i j : N4) : s i j = s j i := by
  have h := (cluster_symmetric4 w hs).apply j i
  simpa using h

/-! ### Reward certificates on the simple zeros -/

/-- Pointwise value of a pair `(S, W)` of real matrices: the Hermitian entries of the 580 word
values weighted by `S` plus the forward entries weighted by `W`. -/
def pointForm (S W : Matrix N4 N4 ℝ) : Obs := fun T z =>
  ∑ i, ∑ j, (S i j * hermW (field psi T z) (indexedWord4 i) (indexedWord4 j) +
    W i j * fwdW (field psi T z) (indexedWord4 i) (indexedWord4 j))

/-- A reward certificate for the pair `(S, W)` on the simple zeros: an observable `ρ` that at every
zero is at most the simple part of the pointwise form of `(S, W)`, and whose zero mean tends to
`c`. With `ρ = 0` and `c = 0` this says that the form is nonnegative at every simple zero. -/
structure SimpleReward (w : TMA.HeightWeight) (S W : Matrix N4 N4 ℝ) (ρ : Obs) (c : ℝ) : Prop where
  le : ∀ (T : ℝ) (z : Zero), ρ T z ≤ gate z * pointForm S W T z
  lim : MomentLimit w ρ c

theorem gate_nonneg (z : ℂ) : 0 ≤ gate z := by unfold gate; split_ifs <;> norm_num

/-- A pair satisfying the pointwise cone conditions carries the zero reward. -/
theorem SimpleReward.of_cone (w : TMA.HeightWeight) (S W : Matrix N4 N4 ℝ)
    (hP : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (S i j + W i j) * (x i * x j))
    (hQ : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (S i j - W i j) * (y i * y j)) :
    SimpleReward w S W (fun _ _ => 0) 0 where
  le := fun T z => mul_nonneg (gate_nonneg z) (forward_pointwise (field psi T z) S W hP hQ)
  lim := MomentLimit.zero

theorem pointForm_add (S₁ W₁ S₂ W₂ : Matrix N4 N4 ℝ) (T : ℝ) (z : ℂ) :
    pointForm (S₁ + S₂) (W₁ + W₂) T z = pointForm S₁ W₁ T z + pointForm S₂ W₂ T z := by
  simp only [pointForm, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Reward certificates add: matrices, observables and constants. -/
theorem SimpleReward.add {w : TMA.HeightWeight} {S₁ W₁ S₂ W₂ : Matrix N4 N4 ℝ} {ρ₁ ρ₂ : Obs}
    {c₁ c₂ : ℝ} (h₁ : SimpleReward w S₁ W₁ ρ₁ c₁) (h₂ : SimpleReward w S₂ W₂ ρ₂ c₂) :
    SimpleReward w (S₁ + S₂) (W₁ + W₂) (fun T z => ρ₁ T z + ρ₂ T z) (c₁ + c₂) where
  le := fun T z => by
    rw [pointForm_add, mul_add]
    exact add_le_add (h₁.le T z) (h₂.le T z)
  lim := h₁.lim.add h₂.lim

/-! ### The forward cone on a cluster -/

/-- The forward regrouping cone with a reward on the simple zeros. `S_R, W_R` act on the repeated
zeros and satisfy the pointwise cone conditions; `S_S, W_S` act on the simple zeros and carry a
reward certificate `(ρ, c)`. The forward coefficients of each pair cancel on every product class of
cost above ten, and they agree between the two pairs on every product class of cost at most ten
with at least five letters. Conclusion: the joint pairing with every cluster is at least `c`. -/
theorem forward_cluster_reward4 {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (ρ : Obs) (c : ℝ) (hS : SimpleReward w SS WS ρ c)
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum WS u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length → classSum WR u = classSum WS u)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) :
    c ≤ pairR (SS + Lfwd WS) s + (pairR (SR + Lfwd WR) ordinaryR4 - pairR (SR + Lfwd WR) s) := by
  set MS := SS + Lfwd WS
  set MR := SR + Lfwd WR
  let outObs : Obs := fun T z => ∑ u ∈ outKeys, classSum WR u * ((word u).eval (psi:ℝ) T z).re
  have hout : MomentLimit w outObs 0 := by
    have h := MomentLimit.sum outKeys (fun u hu =>
      (forward_mean_zero rh w (outKey_valid hu) (by have := outKey_length hu; omega)).const_mul (classSum WR u))
    simpa only [mul_zero, Finset.sum_const_zero] using h
  -- the pointwise identity for one stratum
  have key (S W : Matrix N4 N4 ℝ) (hsup : ∀ u : RawWord, 10 < cost u → classSum W u = 0)
      (T : ℝ) (z : ℂ) :
      pointForm S W T z = physicalFormR (S + Lfwd W) T z +
        ∑ u ∈ outKeys, classSum W u * ((word u).eval (psi:ℝ) T z).re := by
    have hsplit := fwd_split (field psi T z) W
    have hbad : (∑ u ∈ badKeys, classSum W u * (value (field psi T z) u).re) =
        ∑ u ∈ outKeys, classSum W u * ((word u).eval (psi:ℝ) T z).re := by
      rw [outKeys, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hc : cost u ≤ 10
      · rw [if_pos hc, word_value]
      · rw [if_neg hc, hsup u (by omega), zero_mul]
    rw [physicalFormR_eq, ← hbad]
    simp only [pointForm, Finset.sum_add_distrib, Matrix.add_apply, add_mul]
    rw [hsplit]; ring
  let G : Obs := fun T z => (simplePart (physicalFormR MS) T z +
    ((physicalFormR MR T z - simplePart (physicalFormR MR) T z) + outObs T z)) - ρ T z
  have hG : ∀ (T : ℝ) (z : Zero), 0 ≤ G T z := by
    intro T z
    have hS' := hS.le T z
    have hR : 0 ≤ pointForm SR WR T z := forward_pointwise (field psi T z) SR WR hPR hQR
    rw [key SS WS supS T z] at hS'
    rw [key SR WR supR T z] at hR
    have heq : (∑ u ∈ outKeys, classSum WS u * ((word u).eval (psi:ℝ) T z).re) = outObs T z := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [out u (Finset.mem_filter.mp hu).2 (outKey_length hu)]
    rw [heq] at hS'
    change ρ T z ≤ gate (z:ℂ) * (physicalFormR MS T z + outObs T z) at hS'
    change 0 ≤ physicalFormR MR T z + outObs T z at hR
    change 0 ≤ (gate (z:ℂ) * physicalFormR MS T z +
      ((physicalFormR MR T z - gate (z:ℂ) * physicalFormR MR T z) + outObs T z)) - ρ T z
    by_cases hz : Zeta23.zeroMult z = 1
    · simp only [gate, hz, if_true, one_mul] at hS' ⊢; linarith
    · simp only [gate, hz, if_false, zero_mul] at hS' ⊢; linarith
  -- limits of the four parts along the cluster
  have hlS := simple_clusterR rh w ht hs MS
  have hlR := repeat_clusterR rh w ht hs MR
  have hlO : Tendsto (fun n => avg w outObs (t n)) atTop (𝓝 0) := (ordinary_limit hout).comp ht
  have hlρ : Tendsto (fun n => avg w ρ (t n)) atTop (𝓝 c) := (ordinary_limit hS.lim).comp ht
  have hlim : Tendsto (fun n => avg w G (t n)) atTop
      (𝓝 ((pairR MS s + ((pairR MR ordinaryR4 - pairR MR s) + 0)) - c)) := by
    apply ((hlS.add (hlR.add hlO)).sub hlρ).congr'
    have sS := summable_eventually (matrix_limit_atR rh w MS)
    have sR := summable_eventually (matrix_limit_atR rh w MR)
    have sO := summable_eventually hout
    have sρ := summable_eventually hS.lim
    filter_upwards [ht.eventually sS, ht.eventually sR, ht.eventually sO, ht.eventually sρ] with n hS' hR hO hρ
    have h1 : Summable (term w (simplePart (physicalFormR MS)) (t n)) := simple_summable hS'
    have h2 : Summable (term w (fun T z => physicalFormR MR T z - simplePart (physicalFormR MR) T z) (t n)) := by
      have := hR.sub (simple_summable hR)
      refine this.congr fun z => ?_
      simp only [term, mul_sub]
    have h3 : Summable (term w (fun T z => (physicalFormR MR T z - simplePart (physicalFormR MR) T z) +
        outObs T z) (t n)) := by
      have := h2.add hO
      refine this.congr fun z => ?_
      simp only [term, mul_add]
    have h4 : Summable (term w (fun T z => simplePart (physicalFormR MS) T z +
        ((physicalFormR MR T z - simplePart (physicalFormR MR) T z) + outObs T z)) (t n)) := by
      have := h1.add h3
      refine this.congr fun z => ?_
      simp only [term, mul_add]
    rw [← add_average w _ _ _ h2 hO, ← add_average w _ _ _ h1 h3, ← sub_average w _ _ _ h4 hρ]
  have hnn : ∀ᶠ n in atTop, 0 ≤ avg w G (t n) := by
    filter_upwards [ht.eventually_gt_atTop 1] with n hn
    exact div_nonneg (tsum_nonneg fun z => mul_nonneg (TMA.cw_nonneg w (t n) z) (hG _ z))
      (mass_pos w hn).le
  have := ge_of_tendsto hlim hnn
  linarith

/-- The forward regrouping cone. `S_R, W_R` act on the repeated zeros and `S_S, W_S` on the simple
zeros. Hypotheses: the pointwise cone conditions for both pairs; the forward coefficients of each
pair cancel on every product class of cost above ten; and they agree between the two pairs on
every product class of cost at most ten with at least five letters. -/
theorem forward_cluster4 {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (hPS : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SS i j + WS i j) * (x i * x j))
    (hQS : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SS i j - WS i j) * (y i * y j))
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum WS u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length → classSum WR u = classSum WS u)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) :
    0 ≤ pairR (SS + Lfwd WS) s + (pairR (SR + Lfwd WR) ordinaryR4 - pairR (SR + Lfwd WR) s) :=
  forward_cluster_reward4 rh w SR WR SS WS hPR hQR _ 0 (SimpleReward.of_cone w SS WS hPS hQS)
    supR supS out ht hs

/-- The forward cone with a reward, stated with the symmetrized regrouping matrices. -/
theorem forward_cluster_sym4 {t : ℕ → ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (ρ : Obs) (c : ℝ) (hS : SimpleReward w SS WS ρ c)
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum WS u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length → classSum WR u = classSum WS u)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) :
    c ≤ pairR (SS + LfwdS WS) s + (pairR (SR + LfwdS WR) ordinaryR4 - pairR (SR + LfwdS WR) s) := by
  have ss := cluster_symm4 w hs
  rw [pairR_LfwdS SS WS s ss, pairR_LfwdS SR WR ordinaryR4 (ordinaryR4_symm rh w),
    pairR_LfwdS SR WR s ss]
  exact forward_cluster_reward4 rh w SR WR SS WS hPR hQR ρ c hS supR supS out ht hs

/-! ### The price theorem for an arbitrary cone on clusters -/

theorem matrix_price_affine4 (o s h y z p : Matrix N4 N4 ℝ) (c : ℝ) (oo : o 0 0 = 1)
    (p0 : p.PosSemidef) (m0 : (selector4 + z + p - y).PosSemidef)
    (os : (o - s).PosSemidef) (sh : (s - h).PosSemidef)
    (yz : c ≤ (y * s).trace + (z * (o - s)).trace) :
    1 - ((selector4 + z + p) * o).trace + ((selector4 + z + p - y) * h).trace + c ≤ s 0 0 := by
  have pm := FortyBoxJointSpectral.positive_trace_pair _ _ m0 sh
  have pp := FortyBoxJointSpectral.positive_trace_pair _ _ p0 os
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_add,
    selector4_trace, oo] at pm pp yz ⊢
  linarith only [pm, pp, yz]

theorem matrix_price_joint4 (o s h y z p : Matrix N4 N4 ℝ) (oo : o 0 0 = 1)
    (p0 : p.PosSemidef) (m0 : (selector4 + z + p - y).PosSemidef)
    (os : (o - s).PosSemidef) (sh : (s - h).PosSemidef)
    (yz : 0 ≤ (y * s).trace + (z * (o - s)).trace) :
    1 - ((selector4 + z + p) * o).trace + ((selector4 + z + p - y) * h).trace ≤ s 0 0 := by
  have h := matrix_price_affine4 o s h y z p 0 oo p0 m0 os sh yz
  rwa [add_zero] at h

/-- The price theorem for any pair of real matrices `(y, z)` whose joint pairing with every cluster
is at least `c`. The constant `c` enters the price additively. -/
theorem windows_of_cones_affine4 (rh : RiemannHypothesis) (v : Matrix Det N4 ℝ)
    (p y z : Matrix N4 N4 ℝ) (c : ℝ)
    (hp : p.PosSemidef) (hm : (selector4 + z + p - y).PosSemidef)
    (hcone : ∀ (w : BHB.Weight) (t : ℕ → ℝ) (s : NN4), Tendsto t atTop atTop →
      (∀ i j, Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s i j))) →
      c ≤ (y * asMat4 s).trace + (z * (ordinaryM4 - asMat4 s)).trace)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + z + p) * ordinaryM4).trace +
      ((selector4 + z + p - y) * H4 physicalC4 v).trace + c) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id := by
  apply MarkedSimpleWindows.both_windows hq0 hq1
  apply MarkedSimpleWindows.repeatUpper_of_simple rh hq0 hq1
  apply smooth_of_clusters4 rh q
  intro w t s ht hs
  obtain ⟨os, sh⟩ := upper_and_projection4 rh w ht hs v
  exact price.trans (matrix_price_affine4 ordinaryM4 (asMat4 s) _ _ _ _ c empty_mass4 hp hm os sh
    (hcone w t s ht hs))

/-- The price theorem for any pair of real matrices `(y, z)` whose joint pairing with every cluster
is nonnegative. The structural blocks, the forward cone, or any sum of valid cones can be used. -/
theorem windows_of_cones4 (rh : RiemannHypothesis) (v : Matrix Det N4 ℝ) (p y z : Matrix N4 N4 ℝ)
    (hp : p.PosSemidef) (hm : (selector4 + z + p - y).PosSemidef)
    (hcone : ∀ (w : BHB.Weight) (t : ℕ → ℝ) (s : NN4), Tendsto t atTop atTop →
      (∀ i j, Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s i j))) →
      0 ≤ (y * asMat4 s).trace + (z * (ordinaryM4 - asMat4 s)).trace)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + z + p) * ordinaryM4).trace +
      ((selector4 + z + p - y) * H4 physicalC4 v).trace) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id :=
  windows_of_cones_affine4 rh v p y z 0 hp hm hcone q hq0 hq1 (by rw [add_zero]; exact price)

/-- The price theorem for the degree-four blocks together with the forward regrouping cone. The
regrouped forward coefficients enter through the symmetric matrices `LfwdS`. -/
theorem windows_of_price_forward4 (rh : RiemannHypothesis) (D : ℕ) (ys zs : List Block4)
    (hy : ∀ b ∈ ys, admissibleBlock4 b = true) (hz : ∀ b ∈ zs, admissibleBlock4 b = true)
    (SR WR SS WS : Matrix N4 N4 ℝ)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SR i j + WR i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SR i j - WR i j) * (y i * y j))
    (hPS : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (SS i j + WS i j) * (x i * x j))
    (hQS : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (SS i j - WS i j) * (y i * y j))
    (supR : ∀ u : RawWord, 10 < cost u → classSum WR u = 0)
    (supS : ∀ u : RawWord, 10 < cost u → classSum WS u = 0)
    (out : ∀ u : RawWord, cost u ≤ 10 → 5 ≤ u.length → classSum WR u = classSum WS u)
    (v : Matrix Det N4 ℝ) (p : Matrix N4 N4 ℝ) (hp : p.PosSemidef)
    (hm : (selector4 + (Z4 D zs + (SR + LfwdS WR)) + p - (Y4 D ys + (SS + LfwdS WS))).PosSemidef)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤ 1 - ((selector4 + (Z4 D zs + (SR + LfwdS WR)) + p) * ordinaryM4).trace +
      ((selector4 + (Z4 D zs + (SR + LfwdS WR)) + p - (Y4 D ys + (SS + LfwdS WS))) * H4 physicalC4 v).trace) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id := by
  apply windows_of_cones4 rh v p _ _ hp hm ?_ q hq0 hq1 price
  intro w t s ht hs
  obtain ⟨os, _⟩ := upper_and_projection4 rh w ht hs v
  obtain ⟨yc, zc⟩ := structural_cluster4 rh w.toHeightWeight D ys zs hy hz ht hs
  have fc := forward_cluster_sym4 rh w.toHeightWeight SR WR SS WS hPR hQR _ 0
    (SimpleReward.of_cone _ SS WS hPS hQS) supR supS out ht hs
  rw [trace_symmetric4 _ (asMat4 s) (cluster_symmetric4 w.toHeightWeight hs),
    trace_symmetric4 _ (ordinaryM4 - asMat4 s) os.isHermitian]
  have e1 : (∑ i, ∑ j, (Y4 D ys + (SS + LfwdS WS)) i j * asMat4 s i j) =
      (∑ i, ∑ j, (symmBank4 (assemble4 D 1 ys) i j : ℝ) * s i j) + pairR (SS + LfwdS WS) s := by
    rw [pairR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Y4, castM4, asMat4]; ring
  have e2 : (∑ i, ∑ j, (Z4 D zs + (SR + LfwdS WR)) i j * (ordinaryM4 - asMat4 s) i j) =
      (∑ i, ∑ j, (symmBank4 (assemble4 D 2 zs) i j : ℝ) * ((ordinaryAt4 i j : ℝ) - s i j)) +
        (pairR (SR + LfwdS WR) ordinaryR4 - pairR (SR + LfwdS WR) s) := by
    rw [pairR, pairR, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Z4, castM4, asMat4, ordinaryM4, ordinaryR4]; ring
  rw [e1, e2]
  linarith

#print axioms word_kern_single
#print axioms forward_mean_zero
#print axioms fwd_split
#print axioms pairR_LfwdS
#print axioms SimpleReward.of_cone
#print axioms SimpleReward.add
#print axioms forward_cluster_reward4
#print axioms forward_cluster4
#print axioms forward_cluster_sym4
#print axioms windows_of_cones_affine4
#print axioms windows_of_cones4
#print axioms windows_of_price_forward4
end Frontier580
end
