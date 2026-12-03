/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   All sharp native word kernels meet the actual CondN trace hypothesis.
   Both edges of each affine bin, dilations, symmetrization, repeated letter
   labels and the accidental equal-prime configurations are covered. -/
import MixedBoxVariation
import MixedNativeKernels

noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace FortyBoxPhysicalWords

def taperSup (c : ℕ) : ℝ := Classical.choose (taperRegular c).bdd
theorem sup_bound (c : ℕ) (x : ℝ) : |taper c x| ≤ taperSup c :=
  Classical.choose_spec (taperRegular c).bdd (fun _ => x)

theorem budget_pos (c : ℕ) : 0 ≤ taperBudget c := by unfold taperBudget; positivity

theorem zeroVar {r : ℕ} (F : (Fin (r+1) → ℝ) → ℝ) (hz : ∀ u, F u=0) :
    ∃ L : ℝ, 0≤L ∧ ∀ v : Fin r → ℝ,
      eVariationOn (fun t => F (Fin.cons t v)) (Set.Ici 0) ≤ ENNReal.ofReal L := by
  refine ⟨0,le_rfl,fun v => ?_⟩
  simp only [hz]
  rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]
  exact zero_le

theorem genuineSlice {ψ : ℝ} (hψ : 0<ψ) (q : M40Ordinary.Word) (e : ℕ) :
    ∃ L : ℝ, 0≤L ∧ ∀ v : Fin e → ℝ,
      eVariationOn (fun t => ((word q).kern.dilate ψ).f (e+1) (Fin.cons t v)) (Set.Ici 0) ≤ ENNReal.ofReal L := by
  have mono : Monotone (fun t : ℝ => t/ψ) := fun a b hab => div_le_div_of_nonneg_right hab hψ.le
  cases q with
  | empty =>
    apply zeroVar
    intro u
    simp [word,Word.kern,Kern.dilate,Kern.one_f]
  | one a =>
    rw [letter_kernel]
    cases e with
    | zero =>
      let H := ((taperVariation a).comp_mono mono).scale ψ⁻¹
      refine ⟨|ψ⁻¹| * taperBudget a,mul_nonneg (abs_nonneg _) (budget_pos a),fun v => ?_⟩
      simpa only [Kern.dilate,WPB.WK.single_f_self,Nat.zero_add,pow_one,Fin.cons_zero] using H.toVariation
    | succ e =>
      apply zeroVar
      intro u
      simp [Kern.dilate,WPB.WK.single_f_ne _ (by omega : e+1+1≠1)]
  | two a b =>
    rw [pair_kernel]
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
    · apply zeroVar
      intro u
      simp [Kern.dilate,WPB.WK.single_f_ne _ (by omega : e+1≠2)]

theorem nativeCond {ψ : ℝ} (hψ : 0<ψ) (hs : ψ<1) {q : M40Ordinary.Word}
    (hq : q ∈ M40Ordinary.words) (d : ℕ) : ∃ R M,
    ∀ᶠ T : ℝ in atTop, WPD.CondN ψ R M T (WPD.kernCoef d (((word q).kern.dilate ψ).f d) T) := by
  obtain ⟨reg,len⟩ := word_admissible (listedValid hq)
  let K := ((word q).kern.dilate ψ).f d
  cases d with
  | zero => exact ⟨0,|K 0|,(eventually_gt_atTop (1:ℝ)).mono fun T hT =>
      WPD.DeltaAux.condN_const _ hψ hT⟩
  | succ e =>
    have hk := WPB.word_kern_dilate_regular ψ hψ _ reg
    obtain ⟨B,hB⟩ := (hk.reg (e+1)).bdd
    obtain ⟨L,hL,hvar⟩ := genuineSlice hψ q e
    refine ⟨e+1,B+L,(eventually_gt_atTop (1:ℝ)).mono fun T hT => ?_⟩
    apply WPD.XuAux.condN_of_sliceVariation (hk.reg _) (hk.symm _) hs _ hB hL hvar hT
    intro u hu
    have bound := WPB.word_kern_lenLE ψ hψ _ reg _ u hu
    nlinarith

open FortyBoxMarked FortyBoxMarked.Mixed in
theorem nativeMarkedMoment (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label)
    (P : Polynomial ℝ) (hp : P.eval 0=0) {q : M40Ordinary.Word} (hq : q∈M40Ordinary.words)
    {θ ψ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (hψ : 0<ψ) (hs : ψ<1) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z =>
      (physicalDetector l P θ T z * star (physicalDetector l P θ T z)).re) G) :
    MomentLimit wt.toHeightWeight (fun T z => (physicalDetector l P θ T z * star ((word q).eval ψ T z)).re)
      (∑ d ∈ Finset.range (WPB.wordDeg (word q)+1), labelIntegral l P θ d (((word q).kern.dilate ψ).f d)) := by
  have a := word_admissible (listedValid hq)
  exact physicalWord rh wt l P hp _ a.1 a.2 hθ ht hψ hs hG (fun d _ => nativeCond hψ hs hq d)

#print axioms nativeMarkedMoment
end FortyBoxPhysicalWords
end
