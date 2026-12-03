/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Knausgård's localized RH mixed moment at degree zero. The cutoff power
   tail and its rational normalization are calculated for every monomial. -/
import MixedPhysicalLimit
import M40Mixed

noncomputable section
open MeasureTheory Filter Topology Polynomial Distinct67
open scoped BigOperators
namespace FortyBoxMarked.Mixed

theorem physicalKernelMoment (rh : RiemannHypothesis) (w : BHB.Weight) (l : Label)
    (P : Polynomial ℝ) (hp : P.eval 0 = 0) {θ h : ℝ}
    (hθ : 0 < θ) (ht : θ < 1/2) (hh : 0 < h) (hh1 : h < 1)
    (R : ℕ) (M : ℝ) (d : ℕ) (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hs : FnSymm K)
    (ha : ∀ᶠ T : ℝ in atTop, WPD.CondN h R M T (WPD.kernCoef d K T)) :
    MomentLimit w.toHeightWeight
      (fun T z => (physicalDetector l P θ T z * star (WPD.Xpoly (WPD.kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ∫ x in Set.Ici (0 : Fin (d+r) → ℝ), weightedGr l P θ K r x) := by
  apply WPD.DeltaAux.momentLimit_congr_ev _ (physicalMoment rh w l P hp hθ ht hh hh1 R M d K hK hs ha)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [detector_at l P (by linarith) hT]

theorem constantKernel_one (T : ℝ) (s : ℂ) :
    WPD.Xpoly (WPD.kernCoef 0 (fun _ => (1:ℝ)) T) s = 1 := by
  unfold WPD.Xpoly
  rw [tsum_eq_single 1]
  · simp [WPD.DeltaAux.kernCoef_zero_eq]
  · intro n hn
    simp [WPD.DeltaAux.kernCoef_zero_eq,hn]

/-- The actual physical marked detector against the constant word. -/
theorem physicalUnit (rh : RiemannHypothesis) (w : BHB.Weight) (l : Label)
    (P : Polynomial ℝ) (hp : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1/2) :
    MomentLimit w.toHeightWeight (fun T z => (physicalDetector l P θ T z).re)
      (∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ∫ x in Set.Ici (0 : Fin (0+r) → ℝ), weightedGr l P θ (d:=0) (fun _ => 1) r x) := by
  let K := fun _ : Fin 0 → ℝ => (1:ℝ)
  have H := physicalKernelMoment rh w l P hp hθ ht (h:=(1/2:ℝ)) (by norm_num) (by norm_num)
    0 |K 0| 0 K (FnRegular.const_zero 1) (fun _ _ => rfl)
    ((eventually_gt_atTop (1:ℝ)).mono fun T hT => WPD.DeltaAux.condN_const K (by norm_num) hT)
  simpa only [K,constantKernel_one,star_one,mul_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul] using H

/-- The tail of the actual reflected mollifier, including the region past the cutoff. -/
theorem monomial_tail (j : ℕ) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    (∫ t in Set.Ioi s, Ptilde (X^j) θ t) =
    if s ≤ θ then θ * (1-s/θ)^(j+1)/(j+1:ℝ) else 0 := by
  split_ifs with h
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s:=Set.Ioc s θ)
        measurableSet_Ioi Set.Ioc_subset_Ioi_self (fun t ht => ?_),
      ← intervalIntegral.integral_of_le h]
    · have heq : (∫ t in s..θ, Ptilde (X^j) θ t) = ∫ t in s..θ, (1-t/θ)^j := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le h] at ht
        simp [Ptilde, hs.trans ht.1, ht.2]
      rw [heq, intervalIntegral.integral_comp_sub_div (fun x : ℝ => x^j) hθ.ne' 1, integral_pow]
      simp [div_self hθ.ne', smul_eq_mul]
      ring
    · have hgt : θ < t := by
        rcases ht with ⟨hm,hn⟩
        by_contra! hle
        exact hn ⟨hm,hle⟩
      simp [Ptilde,not_le.mpr hgt]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hgt : θ < t := lt_trans (lt_of_not_ge h) ht
    simp [Ptilde,not_le.mpr hgt]

theorem monomial_D0 (j : ℕ) {θ : ℝ} (hθ : 0 < θ) (u : Fin 0 → ℝ) :
    Dd (X^j) θ 0 u = 1/2 + θ/(j+1:ℝ) := by
  have hS : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext a
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subsingleton.elim _ _
  simp only [Dd,hS,Finset.sum_singleton,Finset.card_empty,pow_zero,one_mul,Finset.sum_empty,
    Finset.compl_empty,Finset.univ_eq_empty,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
  rw [monomial_tail j hθ le_rfl, if_pos hθ.le]
  simp [Ptilde,hθ.le]

theorem unit_monomial (rh : RiemannHypothesis) (w : BHB.Weight) (n : ℕ) :
    MomentLimit w.toHeightWeight
      (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z).re)
      (M40Mixed.mixed [] (n+1) .empty : ℝ) := by
  let θ : ℝ := (M40Mixed.θ:ℝ)
  have hθ : 0 < θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have ht : θ < 1/2 := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have H := WPD.DeltaAux.const_limit rh w (X^(n+1)) (by simp) hθ ht
    (fun _ => (1:ℝ)) (FnRegular.const_zero 1) (fun _ _ => rfl)
  have hset : Set.Ici (0:Fin 0 → ℝ) = Set.univ := by ext x; simp [Set.mem_Ici,Pi.le_def]
  have value : (M40Mixed.mixed [] (n+1) .empty : ℝ) = 1/2+θ/((n+1:ℕ)+1:ℝ) := by
    simp [θ,M40Mixed.mixed,M40Mixed.part,M40Mixed.unm,M40Mixed.trunc]
  rw [value]
  simpa [constantKernel_one, monomial_D0 _ hθ, hset, Measure.volume_pi_eq_dirac (0:Fin 0 → ℝ)] using H

#print axioms unit_monomial
end FortyBoxMarked.Mixed
end
