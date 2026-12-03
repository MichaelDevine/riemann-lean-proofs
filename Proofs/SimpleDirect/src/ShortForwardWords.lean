/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Forward means of the short detectors against the word values, and the BEN inputs, under RH.
   For the unmarked short detector of grade `c ≤ 4` and taper power `n + 1` (cut `ψ H`,
   `H = 1/2 - c/10`) and a valid word `q` of at most four letters and cost at most `c`, the mean
   of `Re (d · A_q)` over the zeros (no conjugation) tends to the rational `shortForwardWord H n q`:
   * one letter `a`: `-(1 + ψ H / (n + 2)) ψ m₁(a) + ψ² m₂(a) / 2`;
   * two letters `a, b`: `ψ² m₁(a) m₁(b)`;
   * three or four letters: `0`;
   * the empty word: the Hermitian value (the word value is `1`),
   where `m_k(a)` is the `k`-th moment of the channel `a` (`FrontierMixedTable.cm`).
   The kernel limits are those of `ShortForwardKernel`; this file evaluates their integrals for
   the word kernels and assembles the `mixed` field of `ShortDetectorInputs` for the BEN columns
   (the 580 word values, then the conjugated word values of the nonempty words of cost at most
   `c`). -/
import ShortForwardKernel
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open FrontierWords
open FrontierMixedTable (cm)
open scoped BigOperators
namespace FrontierCubature
set_option maxRecDepth 100000

/-! ### Monomial integrals against products of channels -/

theorem selected_false : ∀ (d : ℕ) (c p : Fin d → ℕ), selected d c p (fun _ => false) = []
  | 0, _, _ => rfl
  | d + 1, c, p => by simp [selected, selected_false d]

/-- The integral of a monomial against a product of channels is the product of the channel
moments. -/
theorem rect_mon {d : ℕ} (c p : Fin d → ℕ) :
    rectangle d c (mon p) = (spectators d c p (fun _ => false) : ℝ) := by
  have h := mon_mask c p (fun _ => false) 1 0
  rw [selected_false] at h
  simpa [ramp, boxInt] using h

theorem int_cells {d : ℕ} (c : Fin d → ℕ) (F : (Fin d → ℝ) → ℝ) (hF : Continuous F) :
    ∫ u in Set.Ici 0, cells (psi:ℝ) c u * F u = rectangle d c (fun v => F (fun i => (psi:ℝ) * v i)) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  rw [full_of_orthant, product_dilate hp c F hF]

theorem word1_lin (a : ℕ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), cells (psi:ℝ) ![a] x * x 0 = (psi:ℝ) * (cm a 1 : ℝ) := by
  rw [int_cells ![a] (fun x => x 0) (continuous_apply 0)]
  have e : (fun v : Fin 1 → ℝ => (psi:ℝ) * v 0) = fun v => (psi:ℝ) * mon (e1 0) v := by
    funext v; rw [mon_e1]
  rw [e, rectangle_scale, rect_mon]
  simp [spectators, e1]

theorem word1_quad (a : ℕ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), cells (psi:ℝ) ![a] x * (x 0 * (x 0 / 2 - 1)) =
      (psi:ℝ) ^ 2 / 2 * (cm a 2 : ℝ) - (psi:ℝ) * (cm a 1 : ℝ) := by
  rw [int_cells ![a] (fun x => x 0 * (x 0 / 2 - 1)) (by fun_prop)]
  have e : (fun v : Fin 1 → ℝ => (psi:ℝ) * v 0 * ((psi:ℝ) * v 0 / 2 - 1)) =
      fun v => (psi:ℝ) ^ 2 / 2 * mon (e11 0) v + -(psi:ℝ) * mon (e1 0) v := by
    funext v; rw [mon_e1, mon_e11]; ring
  rw [e, rectangle_add ![a] (fun v => (psi:ℝ) ^ 2 / 2 * mon (e11 0) v)
    (fun v => -(psi:ℝ) * mon (e1 0) v) (continuous_const.mul (mon_cont _))
    (continuous_const.mul (mon_cont _)), rectangle_scale, rectangle_scale, rect_mon, rect_mon]
  simp [spectators, e1, e11]
  ring

theorem word2_pair (a b : ℕ) :
    ∫ x in Set.Ici (0 : Fin 2 → ℝ), cells (psi:ℝ) ![a, b] x * (x 0 * x 1) =
      (psi:ℝ) ^ 2 * (cm a 1 : ℝ) * (cm b 1 : ℝ) := by
  rw [int_cells ![a, b] (fun x => x 0 * x 1) (by fun_prop)]
  have e : (fun v : Fin 2 → ℝ => (psi:ℝ) * v 0 * ((psi:ℝ) * v 1)) =
      fun v => (psi:ℝ) ^ 2 * mon (e2 0 1) v := by
    funext v; rw [mon_e2]; ring
  rw [e, rectangle_scale, rect_mon]
  simp [spectators, e2]
  ring

/-! ### The kernels of one- and two-letter words -/

theorem kern1_eq (a : ℕ) :
    ((word [a]).kern.dilate (psi:ℝ)).f 1 = fun u => cells (psi:ℝ) ![a] u := by
  funext u
  rw [kernel_one]
  simp [Kern.dilate, WPB.WK.single_f_self, cells, scaled]

theorem kern2_eq (a b : ℕ) :
    ((word [a, b]).kern.dilate (psi:ℝ)).f 2 =
      fun u => cells (psi:ℝ) ![a, b] u + cells (psi:ℝ) ![b, a] u := by
  funext u
  rw [kernel_two]
  simp [Kern.dilate, WPB.WK.single_f_self, cells, scaled, Fin.prod_univ_succ, pairTaper]
  ring

end FrontierCubature

namespace Frontier580
open FrontierCubature

/-! ### Words -/

/-- The forward mean against a word whose kernel has a single component. -/
theorem forward_word_single (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {q : List ℕ} (hv : valid q = true) {d : ℕ} (hd : q.length = d)
    {K : (Fin d → ℝ) → ℝ} (hs : (word q).kern = Kern.single d K) {v : ℝ}
    (hmain : ForwardKernelLimit wt c j d (((word q).kern.dilate (psi:ℝ)).f d) v) :
    MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * (word q).eval (psi:ℝ) T z).re) v := by
  have key := forward_word_of_kernels rh wt hc j hv (fun r => if r = d then v else 0)
    (fun r _ => by
      by_cases h : r = d
      · subst h
        rw [if_pos rfl]
        exact hmain
      · rw [if_neg h]
        have h0 : ((word q).kern.dilate (psi:ℝ)).f r = fun _ => 0 := by
          funext u
          simp [hs, Kern.dilate, WPB.WK.single_f_ne _ h]
        rw [h0]
        exact forward_kernel_zero wt c j r)
  rw [Finset.sum_ite_eq' (Finset.range (WPB.wordDeg (word q) + 1)) d (fun _ => v),
    if_pos (by rw [degree, hd]; exact Finset.mem_range.mpr (Nat.lt_succ_self d))] at key
  exact key

/-- The rational table of the forward means: the unmarked detector of taper power `n + 1` at the
cut `ψ H` against the unconjugated word `q`. -/
def shortForwardWord (H : ℚ) (n : ℕ) : List ℕ → ℚ
  | [] => shortMixedWord H n []
  | [a] => -(1 + psi * H / ((n:ℚ) + 2)) * (psi * cm a 1) + psi ^ 2 / 2 * cm a 2
  | [a, b] => psi ^ 2 * cm a 1 * cm b 1
  | _ => 0

/-- Support bound of the dilated kernel of a word of cost at most `c`. -/
theorem word_support {c : ℕ} {q : List ℕ} (hv : valid q = true) (hcost : cost q ≤ c) (r : ℕ)
    (u : Fin r → ℝ) (hu : ((word q).kern.dilate (psi:ℝ)).f r u ≠ 0) :
    ∑ i, u i ≤ (psi:ℝ) * ((c:ℝ) / 10) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  have h := WPB.word_kern_lenLE (psi:ℝ) hp _ (admissible_valid hv).1 r u hu
  rw [word_len] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcost) (by norm_num)

theorem theta_add (c : ℕ) :
    ((shortTheta c : ℚ) : ℝ) + (psi:ℝ) * ((c:ℝ) / 10) < 1 / 2 := by
  have e : ((shortTheta c : ℚ) : ℝ) + (psi:ℝ) * ((c:ℝ) / 10) = (psi:ℝ) / 2 := by
    simp only [shortTheta]
    push_cast
    ring
  rw [e]
  norm_num [psi]

theorem one_le_of_cost {c : ℕ} {a : ℕ} {q : List ℕ} (hcost : cost (a :: q) ≤ c) : 1 ≤ c := by
  simp only [cost, List.map_cons, List.sum_cons, weight] at hcost
  omega

/-- Forward mean of a short detector against a valid word of at most four letters and cost at
most the grade. -/
theorem short_forward_word (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {q : List ℕ} (hv : valid q = true) (hq : q.length ≤ 4) (hcost : cost q ≤ c) :
    MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * (word q).eval (psi:ℝ) T z).re)
      ((shortForwardWord (shortH c) j.val q : ℚ) : ℝ) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  have reg := WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible_valid hv).1
  have hKR := word_support hv hcost
  match q, hv, hq, hcost, reg, hKR with
  | [], hv, _, _, _, _ =>
    have h := short_mixed_word rh wt hc j hv (by simp)
    refine MomentLimit.congr (fun T z => ?_) h
    simp [word, Word.eval]
  | [a], hv, _, hcost, reg, hKR =>
    have hc1 : 1 ≤ c := one_le_of_cost hcost
    have hR : (0:ℝ) < (psi:ℝ) * ((c:ℝ) / 10) :=
      mul_pos hp (div_pos (by exact_mod_cast hc1) (by norm_num))
    have h1 := forward_kernel_one rh wt hc j _ (reg.reg 1) hR (hKR 1) (theta_add c)
    have hval : (∫ x in Set.Ici (0 : Fin 1 → ℝ),
          ((word [a]).kern.dilate (psi:ℝ)).f 1 x * (x 0 * (x 0 / 2 - 1))) -
        ((shortTheta c : ℚ) : ℝ) / ((j.val : ℝ) + 2) *
          ∫ x in Set.Ici (0 : Fin 1 → ℝ), ((word [a]).kern.dilate (psi:ℝ)).f 1 x * x 0 =
        ((shortForwardWord (shortH c) j.val [a] : ℚ) : ℝ) := by
      simp only [kern1_eq]
      rw [word1_quad, word1_lin, shortTheta_eq]
      simp only [shortForwardWord]
      push_cast
      ring
    rw [hval] at h1
    exact forward_word_single rh wt hc j hv rfl (kernel_one a) h1
  | [a, b], hv, _, hcost, reg, hKR =>
    have hc1 : 1 ≤ c := one_le_of_cost hcost
    have hR : (0:ℝ) < (psi:ℝ) * ((c:ℝ) / 10) :=
      mul_pos hp (div_pos (by exact_mod_cast hc1) (by norm_num))
    have h1 := forward_kernel_two rh wt hc j _ (reg.reg 2) (reg.symm 2) hR (hKR 2) (theta_add c)
    have hval : (2:ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin 2 → ℝ),
          ((word [a, b]).kern.dilate (psi:ℝ)).f 2 x * (x 0 * x 1) =
        ((shortForwardWord (shortH c) j.val [a, b] : ℚ) : ℝ) := by
      simp only [kern2_eq]
      have hi1 : IntegrableOn (fun x : Fin 2 → ℝ => cells (psi:ℝ) ![a, b] x * (x 0 * x 1))
          (Set.Ici 0) := (cells_integrable hp _ (by fun_prop)).integrableOn
      have hi2 : IntegrableOn (fun x : Fin 2 → ℝ => cells (psi:ℝ) ![b, a] x * (x 0 * x 1))
          (Set.Ici 0) := (cells_integrable hp _ (by fun_prop)).integrableOn
      have e : (fun x : Fin 2 → ℝ =>
          (cells (psi:ℝ) ![a, b] x + cells (psi:ℝ) ![b, a] x) * (x 0 * x 1)) =
          fun x => cells (psi:ℝ) ![a, b] x * (x 0 * x 1) + cells (psi:ℝ) ![b, a] x * (x 0 * x 1) := by
        funext x; ring
      rw [e, integral_add hi1 hi2, word2_pair, word2_pair]
      simp only [shortForwardWord]
      push_cast
      ring
    rw [hval] at h1
    exact forward_word_single rh wt hc j hv rfl (kernel_two a b) h1
  | [a, b, c'], hv, _, hcost, reg, hKR =>
    have hc1 : 1 ≤ c := one_le_of_cost hcost
    have hR : (0:ℝ) < (psi:ℝ) * ((c:ℝ) / 10) :=
      mul_pos hp (div_pos (by exact_mod_cast hc1) (by norm_num))
    obtain ⟨A, hA⟩ := (reg.reg 3).bdd
    have h1 := forward_kernel_ge_three rh wt hc j (le_refl 3) _ hA hR (hKR 3) (theta_add c)
    have h2 := forward_word_single rh wt hc j hv rfl (kernel_three a b c') h1
    simpa [shortForwardWord] using h2
  | [a, b, c', d'], hv, _, hcost, reg, hKR =>
    have hc1 : 1 ≤ c := one_le_of_cost hcost
    have hR : (0:ℝ) < (psi:ℝ) * ((c:ℝ) / 10) :=
      mul_pos hp (div_pos (by exact_mod_cast hc1) (by norm_num))
    obtain ⟨A, hA⟩ := (reg.reg 4).bdd
    have h1 := forward_kernel_ge_three rh wt hc j (by norm_num : 3 ≤ 4) _ hA hR (hKR 4)
      (theta_add c)
    have h2 := forward_word_single rh wt hc j hv rfl (kernel_four a b c' d') h1
    simpa [shortForwardWord] using h2
  | _ :: _ :: _ :: _ :: _ :: _, _, hq, _, _, _ => simp at hq; omega

/-! ### The BEN inputs -/

/-- The forward words of grade `c`: the nonempty words of cost at most `c`, in the order of the
580 words. -/
def benWords (c : ℕ) : List N4 :=
  (List.finRange 580).filter (fun i => decide (i.val ≠ 0 ∧ FrontierWords.cost (indexedWord4 i) ≤ c))

/-- The rational mixed table of the short detectors of grade `c` on the BEN columns: the 580 word
values, then the conjugated word values of `benWords c`. -/
def benMixedQ (c : ℕ) : Matrix (Fin 6) (N4 ⊕ Fin (benWords c).length) ℚ := fun j k =>
  match k with
  | .inl i => shortMixedWord (shortH c) j.val (indexedWord4 i)
  | .inr f => shortForwardWord (shortH c) j.val (indexedWord4 ((benWords c).get f))

theorem benWords_cost (c : ℕ) (f : Fin (benWords c).length) :
    FrontierWords.cost (indexedWord4 ((benWords c).get f)) ≤ c := by
  have h := List.get_mem (benWords c) f
  unfold benWords at h
  have h2 := (List.mem_filter.mp h).2
  exact (of_decide_eq_true h2).2

/-- The inputs of the BEN block of grade `c ≤ 4` under RH: the short detectors vanish at
repeated zeros, their Gram means tend to `shortGramQ c` and their mixed means against the BEN
columns tend to `benMixedQ c`. -/
theorem short_ben_inputs (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4) :
    ShortDetectorInputs wt.toHeightWeight (shortDetector c) (benCol (benWords c).get)
      (castM4 (shortGramQ c)) (castM4 (benMixedQ c)) where
  vanish := fun j T z hz => short_vanish c j T z hz
  gram := fun i j => short_gram rh wt hc i j
  mixed := by
    intro j k
    cases k with
    | inl i => exact short_mixed_W4 rh wt hc j i
    | inr f =>
      have h := short_forward_word rh wt hc j
        (listed_valid4 (indexedWord4_mem ((benWords c).get f)))
        (length_le4 (indexedWord4_mem ((benWords c).get f))) (benWords_cost c f)
      exact MomentLimit.congr (fun T z => (dot_conj_eq _ _ T z).symm) h

#print axioms short_forward_word
#print axioms short_ben_inputs
end Frontier580
end
