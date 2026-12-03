/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Three reductions for the mean of `Re (d · conj A_a · A_b)` (short detector, one conjugated
   letter, one forward letter), under RH.
   1. `mollifier_main_tendsto`: the main term of the short mollifier alone tends to the rational
      `shortMixedWord (shortH c) n []` (archive: `marked_limit` at the empty label; the integral
      is the one evaluated for the empty word).
   2. `pLetter c`: the public letter of type `A` with the kernel of the channel `c`. It has the
      same kernel as the von Mangoldt letter `letter c` but no prime powers, and its value is the
      squarefree kernel polynomial (`pLetter_eval`). Two regular words with the same kernel have
      values whose difference has mean square zero (`word_diff_zero`, four uses of the public
      `word_mean`).
   3. `triple_letters`: hence both letters may be replaced by their prime polynomials, by
      Cauchy-Schwarz against the detector alone (`|A conj B| = |A B|`). -/
import ShortMixedTendsto
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open FrontierWords
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
open FrontierCubature
set_option maxRecDepth 100000

/-! ### The main term of the mollifier alone -/

theorem mollifier_main_tendsto (n : ℕ) {c : ℕ} (hc : c ≤ 4) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ 2 *
      ∑ m ∈ Krange ((shortTheta c : ℚ) : ℝ) T,
        molB n ((shortTheta c : ℚ) : ℝ) T m * WPD.MMAux.cexp T m 1) atTop
      (𝓝 ((shortMixedWord (shortH c) n [] : ℚ) : ℝ)) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  set θ : ℝ := ((shortTheta c : ℚ) : ℝ) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; exact_mod_cast shortTheta_pos hc
  have hθH : θ = (psi:ℝ) * ((shortH c : ℚ) : ℝ) := by
    rw [hθdef, shortTheta_eq]; push_cast; ring
  have hv0 : valid ([] : List ℕ) = true := by decide
  have reg := WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible_valid hv0).1
  set K : (Fin 0 → ℝ) → ℝ := ((word []).kern.dilate (psi:ℝ)).f 0 with hKdef
  have Hk : (word []).kern = Kern.single 0 (fun _ => 1) := by
    ext d u
    by_cases h : d = 0
    · subst d; simp [word, Word.kern, Kern.one_f, WPB.WK.single_f_self]
    · simp [word, Word.kern, Kern.one_f, WPB.WK.single_f_ne _ h, h]
  have hK0 : K 0 = 1 := by
    rw [hKdef, Hk]
    simp [Kern.dilate, WPB.WK.single_f_self]
  have hlim := marked_limit .empty (X ^ (n + 1)) (by simp) hθ 0 K (reg.reg 0) (reg.symm 0)
  have hval : ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, ((Nat.factorial r : ℕ) : ℝ)⁻¹ *
      ∫ x in Set.Ici (0 : Fin (0 + r) → ℝ), weightedGr .empty (X ^ (n + 1)) θ K r x =
      ((shortMixedWord (shortH c) n [] : ℚ) : ℝ) := by
    rw [← word_agreementH (shortH c) (shortH_pos hc) n [] hv0 (by simp)]
    unfold wordIntegralH
    rw [degree, List.length_nil, Finset.sum_range_one, ← hθH]
    rfl
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [MM_eq_sum (x := markedCoeff .empty (X ^ (n + 1)) θ T) (a := WPD.kernCoef 0 K T)
    (Sx := Krange θ T) (Sa := {1})
    (fun k hk => molB_supp (n := n) hT (left_ne_zero_of_mul
      (show WPD.molCoef (X ^ (n + 1)) θ T k * Label.weight .empty (Real.log T) k ≠ 0 from hk)))
    (fun m hm => by
      rw [WPD.DeltaAux.kernCoef_zero_eq] at hm
      split_ifs at hm with h
      · simp [h]
      · exact absurd rfl hm)]
  congr 1
  rw [Finset.sum_singleton, WPD.DeltaAux.kernCoef_zero_eq, if_pos rfl, hK0]
  simp only [Nat.cast_one, div_one, one_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ckn_one_right]
  unfold markedCoeff molB
  simp [Label.weight]

/-! ### Prime-only letters -/

/-- The prime-only letter of the channel `c`: the public letter of type `A` with the kernel of
the von Mangoldt letter. -/
def pLetter (c : ℕ) : Letter := Letter.A 1 (fun u => taper c (u 0)) (right c)

theorem pLetter_regular {c : ℕ} (hc : c < 20) : (pLetter c).Regular := by
  have H : ((c / 2 : ℕ) : ℝ) + 1 ≤ 10 := by exact_mod_cast (show c / 2 + 1 ≤ 10 by omega)
  change 1 ≤ 1 ∧ 0 < right c ∧ right c ≤ 1 ∧ FnRegular (fun u : Fin 1 → ℝ => taper c (u 0)) ∧
    FnSymm (fun u : Fin 1 → ℝ => taper c (u 0)) ∧
    ∀ u : Fin 1 → ℝ, taper c (u 0) ≠ 0 → (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ right c
  refine ⟨le_rfl, by unfold right; positivity, by unfold right; linarith, taperRegular c, ?_, ?_⟩
  · intro σ u
    change taper c ((u ∘ σ) 0) = taper c (u 0)
    rw [Function.comp_apply, Fin.eq_zero (σ 0)]
  · intro u hu
    have h := supports c (u 0) hu
    refine ⟨fun i => ?_, ?_⟩
    · rw [Fin.eq_zero i]
      exact (show 0 ≤ left c by unfold left; positivity).trans h.1
    · rw [Fin.sum_univ_one]
      exact h.2.le

theorem kern1_support (c : ℕ) (u : Fin 1 → ℝ)
    (hu : ((word [c]).kern.dilate (psi:ℝ)).f 1 u ≠ 0) : ∑ i, u i ≤ (psi:ℝ) * right c := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  rw [kern1_eq] at hu
  have h2 : taper c (u 0 / (psi:ℝ)) ≠ 0 := by
    intro h0
    apply hu
    simp [cells, FrontierCubature.scaled, h0]
  have h3 := (supports c _ h2).2
  rw [Fin.sum_univ_one]
  rw [div_lt_iff₀ hp] at h3
  linarith

/-- The value of the prime-only letter is the squarefree kernel polynomial of the channel. -/
theorem pLetter_eval (c : ℕ) {T : ℝ} (hT : 1 < T) (z : ℂ) :
    (pLetter c).eval (psi:ℝ) T z =
      WPD.Xpoly (WPD.kernCoef 1 (((word [c]).kern.dilate (psi:ℝ)).f 1) T) z := by
  have hT0 : (0:ℝ) < T := by linarith
  set X : ℝ := T ^ ((psi:ℝ) * right c) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hT0.le _
  rw [WPD.XuAux.Xpoly_eq_sum (S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime) (fun m hm => by
    obtain ⟨hpm, hmem⟩ := kern_supp_prime (kern1_support c) hT hm
    exact Finset.mem_filter.mpr ⟨hmem, hpm⟩)]
  change (∑ p ∈ primeTuples 1 X,
    (((∏ i, un T (p i)) * ((psi:ℝ)⁻¹ ^ 1 * taper c (un T (p 0) / (psi:ℝ))) : ℝ) : ℂ) *
      ((∏ i, p i : ℕ) : ℂ) ^ (-z)) = _
  refine Finset.sum_bij (fun p _ => p 0) ?_ ?_ ?_ ?_
  · intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    rw [Fintype.mem_piFinset] at hmem
    exact hmem 0
  · intro p _ p' _ h
    funext i
    rw [Fin.eq_zero i]
    exact h
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    refine ⟨fun _ => q, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => hq, Subsingleton.strictMono _, ?_⟩
    rw [Fin.prod_univ_one]
    exact (by exact_mod_cast (Finset.mem_Icc.mp hq1).2 : (q:ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
      (Nat.floor_le hX0)
  · intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    rw [Fintype.mem_piFinset] at hmem
    have hpp := (Finset.mem_filter.mp (hmem 0)).2
    rw [kern_one_prime _ T hpp, kern1_eq]
    simp only [Fin.prod_univ_one, pow_one, cells, FrontierCubature.scaled, Matrix.cons_val_zero]

/-- Two regular words with the same kernel: the difference of their values has mean square
zero over the zeros. -/
theorem word_diff_zero (rh : RiemannHypothesis) (w : TMA.HeightWeight) (A C : Word)
    (hA : A.Regular) (hC : C.Regular) (hlA : A.len ≤ 1) (hlC : C.len ≤ 1) (hk : A.kern = C.kern) :
    MomentLimit w (fun T z => ‖A.eval (psi:ℝ) T z - C.eval (psi:ℝ) T z‖ ^ 2) 0 := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  have h1 : (psi:ℝ) < 1 := by norm_num [psi]
  have hAA := word_mean rh w hp h1 A A hA hA hlA hlA
  have hAC := word_mean rh w hp h1 A C hA hC hlA hlC
  have hCA := word_mean rh w hp h1 C A hC hA hlC hlA
  have hCC := word_mean rh w hp h1 C C hC hC hlC hlC
  rw [hk] at hAA hAC hCA
  have hsum := ((hAA.add (hAC.const_mul (-1))).add (hCA.const_mul (-1))).add hCC
  have e : pairing (C.kern.dilate (psi:ℝ)) (C.kern.dilate (psi:ℝ)) +
      -1 * pairing (C.kern.dilate (psi:ℝ)) (C.kern.dilate (psi:ℝ)) +
      -1 * pairing (C.kern.dilate (psi:ℝ)) (C.kern.dilate (psi:ℝ)) +
      pairing (C.kern.dilate (psi:ℝ)) (C.kern.dilate (psi:ℝ)) = 0 := by ring
  rw [e] at hsum
  refine MomentLimit.congr (fun T z => ?_) hsum
  rw [← WPD.DeltaAux.re_mul_star_self]
  simp only [star_sub, sub_mul, mul_sub, Complex.sub_re]
  ring

/-! ### From letters to prime polynomials in the triple mean -/

theorem two_len {a b : ℕ} (hcost : cost [a] + cost [b] ≤ 10) : right a + right b ≤ 1 := by
  simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight,
    add_zero] at hcost
  have h : ((a / 2 : ℕ) : ℝ) + 1 + (((b / 2 : ℕ) : ℝ) + 1) ≤ 10 := by exact_mod_cast hcost
  unfold right
  linarith

/-- Both letters of the triple mean may be replaced by their prime polynomials. -/
theorem triple_letters (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {a b : ℕ} (ha : a < 20) (hb : b < 20) (hcost : cost [a] + cost [b] ≤ 10) {v : ℝ}
    (hmain : MomentLimit wt.toHeightWeight (fun T z => (shortDetector c j T z *
      star (WPD.Xpoly (WPD.kernCoef 1 (((word [a]).kern.dilate (psi:ℝ)).f 1) T) z) *
      WPD.Xpoly (WPD.kernCoef 1 (((word [b]).kern.dilate (psi:ℝ)).f 1) T) z).re) v) :
    MomentLimit wt.toHeightWeight (fun T z => (shortDetector c j T z *
      star ((word [a]).eval (psi:ℝ) T z) * (word [b]).eval (psi:ℝ) T z).re) v := by
  have hlen := two_len hcost
  set WJJ : Word := letter a ::ₘ letter b ::ₘ 0 with hWJJ
  set WJP : Word := letter a ::ₘ pLetter b ::ₘ 0 with hWJP
  set WPP : Word := pLetter a ::ₘ pLetter b ::ₘ 0 with hWPP
  have rJJ : WJJ.Regular := by
    intro L hL
    rcases Multiset.mem_cons.mp hL with h | h
    · rw [h]; exact letterRegular ha
    · rw [Multiset.mem_singleton.mp h]; exact letterRegular hb
  have rJP : WJP.Regular := by
    intro L hL
    rcases Multiset.mem_cons.mp hL with h | h
    · rw [h]; exact letterRegular ha
    · rw [Multiset.mem_singleton.mp h]; exact pLetter_regular hb
  have rPP : WPP.Regular := by
    intro L hL
    rcases Multiset.mem_cons.mp hL with h | h
    · rw [h]; exact pLetter_regular ha
    · rw [Multiset.mem_singleton.mp h]; exact pLetter_regular hb
  have lJJ : WJJ.len ≤ 1 := by
    have : WJJ.len = right a + right b := by simp [hWJJ, Word.len, letter, Letter.len]
    rw [this]; exact hlen
  have lJP : WJP.len ≤ 1 := by
    have : WJP.len = right a + right b := by simp [hWJP, Word.len, letter, pLetter, Letter.len]
    rw [this]; exact hlen
  have lPP : WPP.len ≤ 1 := by
    have : WPP.len = right a + right b := by simp [hWPP, Word.len, pLetter, Letter.len]
    rw [this]; exact hlen
  have kJJ : WJJ.kern = WJP.kern := by
    simp only [hWJJ, hWJP, Word.kern, Multiset.map_cons]
    rfl
  have kJP : WJP.kern = WPP.kern := by
    simp only [hWJP, hWPP, Word.kern, Multiset.map_cons]
    rfl
  have d1 := word_diff_zero rh wt.toHeightWeight WJJ WJP rJJ rJP lJJ lJP kJJ
  have d2 := word_diff_zero rh wt.toHeightWeight WJP WPP rJP rPP lJP lPP kJP
  have hG : MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * star (shortDetector c j T z)).re)
      ((shortGramQ c j j : ℚ) : ℝ) :=
    MomentLimit.congr (fun T z => rfl) (short_gram rh wt hc j j)
  -- the two error fields
  have hg1 : MomentLimit wt.toHeightWeight (fun T z =>
      (((word [a]).eval (psi:ℝ) T z * star ((word [b]).eval (psi:ℝ) T z -
          WPD.Xpoly (WPD.kernCoef 1 (((word [b]).kern.dilate (psi:ℝ)).f 1) T) z)) *
        star ((word [a]).eval (psi:ℝ) T z * star ((word [b]).eval (psi:ℝ) T z -
          WPD.Xpoly (WPD.kernCoef 1 (((word [b]).kern.dilate (psi:ℝ)).f 1) T) z))).re) 0 := by
    refine WPD.DeltaAux.momentLimit_congr_ev ?_ d1
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
    rw [WPD.DeltaAux.re_mul_star_self, norm_mul, norm_star, ← norm_mul, mul_sub,
      ← pLetter_eval b hT z]
    congr 2
    simp [hWJJ, hWJP, word, Word.eval]
  have hg2 : MomentLimit wt.toHeightWeight (fun T z =>
      ((((word [a]).eval (psi:ℝ) T z -
          WPD.Xpoly (WPD.kernCoef 1 (((word [a]).kern.dilate (psi:ℝ)).f 1) T) z) *
          star (WPD.Xpoly (WPD.kernCoef 1 (((word [b]).kern.dilate (psi:ℝ)).f 1) T) z)) *
        star (((word [a]).eval (psi:ℝ) T z -
          WPD.Xpoly (WPD.kernCoef 1 (((word [a]).kern.dilate (psi:ℝ)).f 1) T) z) *
          star (WPD.Xpoly (WPD.kernCoef 1 (((word [b]).kern.dilate (psi:ℝ)).f 1) T) z))).re) 0 := by
    refine WPD.DeltaAux.momentLimit_congr_ev ?_ d2
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
    rw [WPD.DeltaAux.re_mul_star_self, norm_mul, norm_star, ← norm_mul, sub_mul,
      ← pLetter_eval b hT z, ← pLetter_eval a hT z]
    congr 2
    simp [hWJP, hWPP, word, Word.eval]
  have c1 := WPD.DeltaAux.cross_zero wt.toHeightWeight hG hg1
  have c2 := WPD.DeltaAux.cross_zero wt.toHeightWeight hG hg2
  have hsum := (hmain.add c1).add c2
  rw [add_zero, add_zero] at hsum
  refine MomentLimit.congr (fun T z => ?_) hsum
  rw [← Complex.add_re, ← Complex.add_re]
  congr 1
  simp only [star_mul', star_star, star_sub]
  ring

#print axioms mollifier_main_tendsto
#print axioms pLetter_eval
#print axioms word_diff_zero
#print axioms triple_letters
end Frontier580
end
