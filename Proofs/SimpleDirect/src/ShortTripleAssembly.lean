/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Assembly: for the short detector `d` of grade `c ≤ 4`, a channel `a` of cost at most `10 - c`
   and a channel `b` of cost at most `c`, the mean of `Re (d · conj A_a · A_b)` over the zeros
   tends to `tripleValue` (kernels of the two letters, mollifier-alone limit
   `shortMixedWord (shortH c) j []`), under RH. -/
import ShortTriplePrimes
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open FrontierWords
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
open FrontierCubature
set_option maxRecDepth 100000

theorem valid_one_lt {a : ℕ} (hv : valid [a] = true) : a < 20 := by
  simp [valid] at hv
  exact hv.1

theorem right_le_one {a : ℕ} (ha : a < 20) : right a ≤ 1 := by
  have H : ((a / 2 : ℕ) : ℝ) + 1 ≤ 10 := by exact_mod_cast (show a / 2 + 1 ≤ 10 by omega)
  unfold right
  linarith

/-- The triple mean with both letters replaced by their prime polynomials. -/
theorem triple_primes (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {a b : ℕ} (hva : valid [a] = true) (hvb : valid [b] = true)
    (hca : cost [a] ≤ 10 - c) (hcb : cost [b] ≤ c) :
    MomentLimit wt.toHeightWeight (fun T z => (shortDetector c j T z *
      star (WPD.Xpoly (WPD.kernCoef 1 (((word [a]).kern.dilate (psi:ℝ)).f 1) T) z) *
      WPD.Xpoly (WPD.kernCoef 1 (((word [b]).kern.dilate (psi:ℝ)).f 1) T) z).re)
      (tripleValue j.val ((shortTheta c : ℚ) : ℝ) (((word [b]).kern.dilate (psi:ℝ)).f 1)
        (((word [a]).kern.dilate (psi:ℝ)).f 1) ((shortMixedWord (shortH c) j.val [] : ℚ) : ℝ)) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  have hp1 : (psi:ℝ) < 1 := by norm_num [psi]
  set θ : ℝ := ((shortTheta c : ℚ) : ℝ) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; exact_mod_cast shortTheta_pos hc
  set Kv : (Fin 1 → ℝ) → ℝ := ((word [b]).kern.dilate (psi:ℝ)).f 1 with hKvdef
  set Kw : (Fin 1 → ℝ) → ℝ := ((word [a]).kern.dilate (psi:ℝ)).f 1 with hKwdef
  have regv := WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible_valid hvb).1
  have regw := WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible_valid hva).1
  have hKv : FnRegular Kv := regv.reg 1
  have hKw : FnRegular Kw := regw.reg 1
  obtain ⟨Av, hAv⟩ := hKv.bdd
  obtain ⟨Aw, hAw⟩ := hKw.bdd
  have hAv0 : 0 ≤ Av := (abs_nonneg _).trans (hAv 0)
  have hAw0 : 0 ≤ Aw := (abs_nonneg _).trans (hAw 0)
  set R : ℝ := (psi:ℝ) * ((c:ℝ) / 10) with hRdef
  set h : ℝ := (psi:ℝ) * (((10 - c : ℕ) : ℝ) / 10) with hhdef
  have hc1 : 1 ≤ c := one_le_of_cost hcb
  have hR : 0 < R := mul_pos hp (div_pos (by exact_mod_cast hc1) (by norm_num))
  have hh : 0 < h :=
    mul_pos hp (div_pos (by exact_mod_cast (show 0 < 10 - c by omega)) (by norm_num))
  have hKvR : ∀ u, Kv u ≠ 0 → ∑ i, u i ≤ R := word_support hvb hcb 1
  have hKwh : ∀ u, Kw u ≠ 0 → ∑ i, u i ≤ h := word_support hva hca 1
  have hθR : θ + R < 1 / 2 := theta_add c
  have hRh : R + h < 1 := by
    have e : R + h = (psi:ℝ) := by
      have hsub : ((10 - c : ℕ) : ℝ) = 10 - (c:ℝ) := by
        rw [Nat.cast_sub (by omega : c ≤ 10)]; norm_num
      rw [hRdef, hhdef, hsub]; ring
    rw [e]; exact hp1
  have hR1 : R ≤ 1 := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  let b : ℝ → ℕ → ℝ := fun T => molB j.val θ T
  let f : ℝ → ℕ → ℝ := fun T => bigCoef (T ^ cutExp2 T) (WPD.kernCoef 1 Kv T)
  have hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1 - un T k / θ := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT k hk
    exact abs_molB_le _ hθ hT hk
  have hb1 : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT k hk
    exact abs_molB_le_one _ hθ hT hk
  have hbsq : ∀ᶠ T : ℝ in atTop, ∀ k, b T k ≠ 0 → Squarefree k :=
    Eventually.of_forall fun T k hk => molB_squarefree hk
  have hfsq : ∀ᶠ T : ℝ in atTop, ∀ m, f T m ≠ 0 → Squarefree m :=
    Eventually.of_forall fun T m hm =>
      (WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1).1
  have hfbd : ∀ᶠ T : ℝ in atTop, ∀ m, |f T m| ≤ Av * ∏ p ∈ m.primeFactors, un T p := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT m
    exact (abs_bigCoef_le _ _ m).trans (WPD.DeltaAux.abs_kernCoef_le hAv0 hAv hT m)
  have hfA : ∀ᶠ T : ℝ in atTop, ∀ m, |f T m| ≤ Av := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT m
    exact (abs_bigCoef_le _ _ m).trans (abs_kernCoef_le_const hAv0 hAv hKvR hR1 hT m)
  have hfsupp : ∀ᶠ T : ℝ in atTop, ∀ m, f T m ≠ 0 →
      m.primeFactors.card = 1 ∧ ∀ p ∈ m.primeFactors, T ^ cutExp2 T ≤ (p:ℝ) :=
    Eventually.of_forall fun T m hm =>
      ⟨(WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1).2, (bigCoef_ne_zero hm).2⟩
  obtain ⟨R', M', hcond⟩ := nativeCond4 hp hp1 hva (by simp) 1
  have hMM := tripleMM_tendsto j.val hθ hθ1 hR.le hR1 hh.le hh1 Kv Kw hKv hKw hKvR hKwh cutExp2
    cutExp2_zero (mollifier_main_tendsto j.val hc)
  have hSF := squarefree_mixed_limit rh wt hθ hR.le hθR b f hAv0 hb hbsq hfsq hfbd hp hp1 R' M'
    (fun T => WPD.kernCoef 1 Kw T) hcond hMM
  have hColSq := collision_sq_zero rh wt hθ hR.le hθR 1 b f hAv0 cutExp2 cutExp2_saving hb1 hfsq
    hfbd hfA hfsupp
  -- Gram limit of the conjugated prime polynomial
  have ha20 : a < 20 := valid_one_lt hva
  set WP : Word := pLetter a ::ₘ 0 with hWP
  have hW : WP.Regular := by
    intro L hL
    rw [Multiset.mem_singleton.mp hL]
    exact pLetter_regular ha20
  have hl : WP.len ≤ 1 := by
    have : WP.len = right a := by simp [hWP, Word.len, pLetter, Letter.len]
    rw [this]; exact right_le_one ha20
  have hWeval : ∀ (T : ℝ) (z : ℂ), WP.eval (psi:ℝ) T z = (pLetter a).eval (psi:ℝ) T z := by
    intro T z
    simp [hWP, Word.eval]
  have hPa : MomentLimit wt.toHeightWeight (fun T z =>
      (WPD.Xpoly (WPD.kernCoef 1 Kw T) z * star (WPD.Xpoly (WPD.kernCoef 1 Kw T) z)).re)
      (pairing (WP.kern.dilate (psi:ℝ)) (WP.kern.dilate (psi:ℝ))) := by
    refine WPD.DeltaAux.momentLimit_congr_ev ?_
      (word_mean rh wt.toHeightWeight hp hp1 WP WP hW hW hl hl)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
    rw [hWeval, pLetter_eval a hT z]
  have hCol := WPD.DeltaAux.cross_zero wt.toHeightWeight hPa
    (MomentLimit.congr (fun T z => (WPD.DeltaAux.re_mul_star_self _).symm) hColSq)
  have hG : MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * star (shortDetector c j T z)).re)
      ((shortGramQ c j j : ℚ) : ℝ) :=
    MomentLimit.congr (fun T z => rfl) (short_gram rh wt hc j j)
  have hTiny := triple_tiny_zero rh wt.toHeightWeight hG hAv0 hAw0 hAv hAw hR hh hRh hKvR hKwh
    cutExp2 cutExp2_sq
  have hsum := (hSF.add hCol).add hTiny
  rw [add_zero, add_zero] at hsum
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ hsum
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
  have hd : shortDetector c j T z = deriv riemannZeta z *
      (∑ k ∈ Krange θ T, ((b T k : ℝ) : ℂ) * (k : ℂ) ^ (-z)) / (Real.log T : ℂ) := by
    unfold shortDetector physicalDetector
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [bcoefP_eq_molB j.val hθ hT hk]
    simp [Label.weight, b]
  have hkm : ∀ n, WPD.kernCoef 1 Kv T n ≠ 0 → n ∈ Krange R T := fun n hn =>
    WPD.XuAux.kernCoef_mem_Icc hKvR hT hn
  have hXk : WPD.Xpoly (WPD.kernCoef 1 Kv T) z =
      ∑ m ∈ Krange R T, ((WPD.kernCoef 1 Kv T m : ℝ) : ℂ) * (m : ℂ) ^ (-z) :=
    WPD.XuAux.Xpoly_eq_sum hkm z
  have hXt : WPD.Xpoly (tinyCoef (T ^ cutExp2 T) (WPD.kernCoef 1 Kv T)) z =
      ∑ m ∈ Krange R T, ((tinyCoef (T ^ cutExp2 T) (WPD.kernCoef 1 Kv T) m : ℝ) : ℂ) *
        (m : ℂ) ^ (-z) :=
    WPD.XuAux.Xpoly_eq_sum (fun n hn => hkm n (tinyCoef_ne_zero hn).1) z
  have hsplit : ∑ m ∈ Krange R T, ((WPD.kernCoef 1 Kv T m : ℝ) : ℂ) * (m : ℂ) ^ (-z) =
      (∑ m ∈ Krange R T, ((f T m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) +
        ∑ m ∈ Krange R T, ((tinyCoef (T ^ cutExp2 T) (WPD.kernCoef 1 Kv T) m : ℝ) : ℂ) *
          (m : ℂ) ^ (-z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    exact (big_add_tiny _ _ m).symm
  have hps := product_split (θ := θ) (R := R) hT.le (b T) (f T) z
  rw [re_mul_star_comm (WPD.Xpoly (WPD.kernCoef 1 Kw T) z), ← Complex.add_re, ← Complex.add_re]
  congr 1
  rw [hXt, hXk, hsplit, hd]
  linear_combination (-(deriv riemannZeta z / (Real.log T : ℂ)) *
    star (WPD.Xpoly (WPD.kernCoef 1 Kw T) z)) * hps

/-- The triple mean for the letters themselves. -/
theorem triple_word (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {a b : ℕ} (hva : valid [a] = true) (hvb : valid [b] = true)
    (hca : cost [a] ≤ 10 - c) (hcb : cost [b] ≤ c) :
    MomentLimit wt.toHeightWeight (fun T z => (shortDetector c j T z *
      star ((word [a]).eval (psi:ℝ) T z) * (word [b]).eval (psi:ℝ) T z).re)
      (tripleValue j.val ((shortTheta c : ℚ) : ℝ) (((word [b]).kern.dilate (psi:ℝ)).f 1)
        (((word [a]).kern.dilate (psi:ℝ)).f 1) ((shortMixedWord (shortH c) j.val [] : ℚ) : ℝ)) :=
  triple_letters rh wt hc j (valid_one_lt hva) (valid_one_lt hvb)
    (by have := hca; have := hcb; omega) (triple_primes rh wt hc j hva hvb hca hcb)

#print axioms triple_primes
#print axioms triple_word
end Frontier580
end
