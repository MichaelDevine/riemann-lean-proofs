/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   RH-only mixed zero mean for all 318 actual sharp products and all valid
   one- and two-prime labelled monomial detectors. -/
import FrontierCubicBV
import FrontierMarkedRadial
import GramBoardAgreement
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial
open scoped BigOperators
namespace FrontierWords
theorem length_le {q : List ℕ} (hq : q∈words) : q.length≤3 := by
  have h : words.all (fun w=>decide (w.length≤3))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem genuineSlice {ψ : ℝ} (hψ : 0<ψ) (q : List ℕ) (hq : q.length≤3) (e : ℕ) :
    ∃ L : ℝ, 0≤L ∧ ∀ v : Fin e → ℝ,
      eVariationOn (fun t => ((word q).kern.dilate ψ).f (e+1) (Fin.cons t v)) (Set.Ici 0) ≤ ENNReal.ofReal L := by
  have mono : Monotone (fun t : ℝ => t/ψ) := fun a b hab => div_le_div_of_nonneg_right hab hψ.le
  match q with
  | [] =>
    apply FortyBoxPhysicalWords.zeroVar
    intro u
    simp [word,Word.kern,Kern.dilate,Kern.one_f]
  | [a] =>
    rw [kernel_one]
    cases e with
    | zero =>
      let H := ((taperVariation a).comp_mono mono).scale ψ⁻¹
      refine ⟨|ψ⁻¹| * taperBudget a,mul_nonneg (abs_nonneg _) (budget_pos a),fun v => ?_⟩
      simpa only [Kern.dilate,WPB.WK.single_f_self,Nat.zero_add,pow_one,Fin.cons_zero] using H.toVariation
    | succ e =>
      apply FortyBoxPhysicalWords.zeroVar
      intro u
      simp [Kern.dilate,WPB.WK.single_f_ne _ (by omega : e+1+1≠1)]
  | [a,b] =>
    rw [kernel_two]
    by_cases h : e=1
    · subst e
      let A := taperBudget a
      let B := taperBudget b
      let L := |ψ⁻¹^2| * (taperSup b*A + taperSup a*B)
      have ca := (taperVariation a).comp_mono mono
      have cb := (taperVariation b).comp_mono mono
      have s0 (c : ℕ) : 0≤taperSup c := (abs_nonneg _).trans (sup_bound c 0)
      have a0 : 0≤A := budget_pos a
      have b0 : 0≤B := budget_pos b
      refine ⟨L,mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (s0 b) a0) (mul_nonneg (s0 a) b0)),?_⟩
      intro v
      have Hb := ca.scale (taper b (v 0/ψ))
      have Ha := cb.scale (taper a (v 0/ψ))
      have H := ((Hb.add Ha).scale (ψ⁻¹^2)).mono (B:=L)
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (sup_bound _ _) a0)
          (mul_le_mul_of_nonneg_right (sup_bound _ _) b0)) (abs_nonneg _))
      convert H.toVariation using 2
      funext t
      simp [Kern.dilate,WPB.WK.single_f_self,pairTaper]
      ring_nf <;> simp
    · apply FortyBoxPhysicalWords.zeroVar
      intro u
      simp [Kern.dilate,WPB.WK.single_f_ne _ (by omega : e+1≠2)]


  | [a,b,c] =>
    by_cases h:e=2
    · subst e; exact tripleSlice hψ a b c
    · rw [kernel_three]
      apply FortyBoxPhysicalWords.zeroVar
      intro u; simp [Kern.dilate,WPB.WK.single_f_ne _ (by omega : e+1≠3)]
  | a::b::c::d::tail => simp at hq; omega

theorem nativeCond {ψ : ℝ} (hψ : 0<ψ) (hs : ψ<1) {q : List ℕ}
    (hq : q ∈ words) (d : ℕ) : ∃ R M,
    ∀ᶠ T : ℝ in atTop, WPD.CondN ψ R M T (WPD.kernCoef d (((word q).kern.dilate ψ).f d) T) := by
  obtain ⟨reg,len⟩ := admissible hq
  let K := ((word q).kern.dilate ψ).f d
  cases d with
  | zero => exact ⟨0,|K 0|,(eventually_gt_atTop (1:ℝ)).mono fun T hT =>
      WPD.DeltaAux.condN_const _ hψ hT⟩
  | succ e =>
    have hk := WPB.word_kern_dilate_regular ψ hψ _ reg
    obtain ⟨B,hB⟩ := (hk.reg (e+1)).bdd
    obtain ⟨L,hL,hvar⟩ := genuineSlice hψ q (length_le hq) e
    refine ⟨e+1,B+L,(eventually_gt_atTop (1:ℝ)).mono fun T hT => ?_⟩
    apply WPD.XuAux.condN_of_sliceVariation (hk.reg _) (hk.symm _) hs _ hB hL hvar hT
    intro u hu
    have bound := WPB.word_kern_lenLE ψ hψ _ reg _ u hu
    nlinarith

open FortyBoxMarked FortyBoxMarked.Mixed FortyBoxGram.Physical

theorem actual_mixed (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label) (hl : ValidLabel l)
    (j : ℕ) {q : List ℕ} (hq : q∈words) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(j+1)) (psi/2:ℚ) T z*
      star ((word q).eval (psi:ℝ) T z)).re)
      (∑ d ∈ Finset.range ((word q |> WPB.wordDeg)+1),
        labelIntegral l (X^(j+1)) (psi/2:ℚ) d (((word q).kern.dilate (psi:ℝ)).f d)) := by
  have hp : (0:ℝ)<(psi:ℝ) := by norm_num [psi]
  have h1 : (psi:ℝ)<1 := by norm_num [psi]
  have ht : (0:ℚ)<psi/2 := by norm_num [psi]
  have hh : (psi/2:ℚ)<1/2 := by norm_num [psi]
  have hG := physical_native_gram rh l l hl hl j j wt ht hh
  have a := admissible hq
  exact physicalWord rh wt l (X^(j+1)) (by simp) _ a.1 a.2 (by exact_mod_cast ht)
    (by norm_num [psi]) hp h1 hG (fun d _=>nativeCond hp h1 hq d)

#print axioms actual_mixed
end FrontierWords
end
