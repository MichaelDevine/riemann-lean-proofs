/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Asymptotic evaluation of an internally marked finite Ramanujan main term.
   Adapted from Kristian Muri Knausgård's public localized-simple proof,
   Distinct67.WPD.MMAux and mm_mertens at josusanmartin/riemann 5925c715,
   Apache-2.0. -/
import MixedFiniteTuples
import PublicLayer046

noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPD Distinct67.WPB.MB Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

theorem mark_continuous (l : Label) {d r : ℕ} (S : Finset (Fin d)) :
    Continuous (fun x : Fin (d+r) → ℝ => markAt l S
      (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))) := by
  cases l <;> simp only [markAt, powerSum] <;> fun_prop

theorem main_continuous (l : Label) (P : Polynomial ℝ) (θ : ℝ) (d r : ℕ) :
    Continuous (fun x : Fin (d+r) → ℝ => weightedHr l P θ
      (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))) := by
  unfold weightedHr
  refine continuous_finsetSum _ fun S _ => continuous_const.mul ((Continuous.mul ?_ ?_).mul (mark_continuous l S))
  · apply (Pc_continuous P θ).comp
    fun_prop
  · apply (psi_continuous r S).comp (f := fun x : Fin (d+r) → ℝ =>
      ((fun i => x (Fin.castAdd r i)), ∑ j : Fin r, x (Fin.natAdd d j)))
    fun_prop

theorem main_zero (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ)
    {r d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) {v : Fin r → ℝ} (hv : θ ≤ ∑ j, v j) :
    weightedHr l P θ u v = 0 := by
  unfold weightedHr
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [Pc_eq_zero hP hθ (by linarith), zero_mul, zero_mul, mul_zero]

theorem markedSupp (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀) (r : ℕ)
    (x : Fin (d + r) → ℝ) (hx : weightedGr l P θ K r x ≠ 0) : ∀ i, 0 ≤ x i ∧ x i ≤ max R₀ θ := by
  unfold weightedGr at hx
  have hK : K (fun i => x (Fin.castAdd r i)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hI : ∏ j : Fin r, ind (x (Fin.natAdd d j)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hH : weightedHr l P θ (fun i => x (Fin.castAdd r i)) (fun j : Fin r => x (Fin.natAdd d j)) ≠ 0 :=
    right_ne_zero_of_mul hx
  have hu := hR₀ _ hK
  have hv : ∀ j, 0 ≤ x (Fin.natAdd d j) := by
    intro j
    by_contra h
    exact hI (Finset.prod_eq_zero (Finset.mem_univ j) (ind_of_neg (not_le.mp h)))
  have hs : ∑ j : Fin r, x (Fin.natAdd d j) < θ := by
    by_contra h
    exact hH (main_zero l hP hθ (fun i => (hu i).1) (not_lt.mp h))
  intro i
  induction i using Fin.addCases with
  | left i => exact ⟨(hu i).1, (hu i).2.trans (le_max_left _ _)⟩
  | right j =>
    refine ⟨hv j, ?_⟩
    have := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ j)
    exact (this.trans hs.le).trans (le_max_right _ _)

theorem markedRegular (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) : FnRegular (weightedGr l P θ K r) := by
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hproj : Continuous (fun x : Fin (d + r) → ℝ => fun i => x (Fin.castAdd r i)) :=
    continuous_pi fun i => continuous_apply _
  have hAm : Measurable (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) :=
    (hK.meas.comp hproj.measurable).mul
      (Finset.measurable_prod _ fun j _ => ind_measurable.comp (measurable_pi_apply _))
  have hA : ∀ x : Fin (d + r) → ℝ,
      |K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))| ≤ CK := by
    intro x
    rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ j : Fin r, |ind (x (Fin.natAdd d j))| ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
    calc |K (fun i => x (Fin.castAdd r i))| * ∏ j : Fin r, |ind (x (Fin.natAdd d j))|
        ≤ CK * 1 := mul_le_mul (hCK _) h1 (Finset.prod_nonneg fun j _ => abs_nonneg _)
          ((abs_nonneg _).trans (hCK 0))
      _ = CK := mul_one _
  have hAc : ∀ᵐ x ∂(volume : Measure (Fin (d + r) → ℝ)), ContinuousAt (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) x := by
    filter_upwards [ae_castAdd_of_ae (r := r) hK.ae_cont,
      ae_all_iff.mpr (fun j : Fin r => ae_coord_ne_zero (Fin.natAdd d j))] with x hx1 hx2
    refine (hx1.comp hproj.continuousAt).mul ?_
    exact tendsto_finsetProd (f := fun j (y : Fin (d + r) → ℝ) => ind (y (Fin.natAdd d j)))
      (a := fun j => ind (x (Fin.natAdd d j))) Finset.univ fun j _ =>
      ContinuousAt.comp (f := fun y : Fin (d + r) → ℝ => y (Fin.natAdd d j)) (g := ind)
        (ind_continuousAt (hx2 j)) (continuous_apply _).continuousAt
  have hB : Continuous (fun x : Fin (d + r) → ℝ =>
      weightedHr l P θ (fun i => x (Fin.castAdd r i)) (fun j : Fin r => x (Fin.natAdd d j))) :=
    main_continuous l P θ d r
  have hGr : weightedGr l P θ K r = fun x => (K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) *
      weightedHr l P θ (fun i => x (Fin.castAdd r i)) (fun j : Fin r => x (Fin.natAdd d j)) := rfl
  have hs := markedSupp l hP hθ hR₀ r
  rw [hGr] at hs ⊢
  exact fnRegular_of_mul hAm hA hAc hB hs

theorem markedPart (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀)
    (hθR : θ ≤ R) (hR₀R : R₀ ≤ R) (r : ℕ) :
    Tendsto (fun T => (Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
        (∏ i, (lam (w i) + dl d i (w i))) * weightedGr l P θ K r (fun i => un T (w i))) atTop
      (nhds (∫ x in Set.Ici (0 : Fin (d + r) → ℝ), weightedGr l P θ K r x)) := by
  have hG := markedRegular l hP hθ hK r
  have hM := mertens_all (d + r) (weightedGr l P θ K r) hG R
    (fun x hx i => (markedSupp l hP hθ hR₀ r x hx i).2.trans (max_le hR₀R hθR))
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto (d + r) (fun i q => dl d i q) (fun i N => sum_dl_le d i N) (weightedGr l P θ K r) hC
    (R := R) (by linarith)
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [lam]
  ring

theorem marked_limit (l : Label) (P : Polynomial ℝ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM T (markedCoeff l P θ T) (kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d+r) → ℝ), weightedGr l P θ K r x)) := by
  obtain ⟨R₀', hR₀'⟩ := hK.supp
  set R₀ : ℝ := max R₀' 0 with hR₀def
  have hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀ := fun u hu i =>
    ⟨(hR₀' u hu i).1, (hR₀' u hu i).2.trans (le_max_left _ _)⟩
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  set R : ℝ := ((d : ℝ) + 1) * max R₀ θ with hRdef
  have hm0 : 0 ≤ max R₀ θ := hR₀0.trans (le_max_left _ _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hle : max R₀ θ ≤ R := by
    rw [hRdef]; nlinarith
  have hθR : θ ≤ R := (le_max_right _ _).trans hle
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hle
  have hdR : (d : ℝ) * R₀ ≤ R := by
    rw [hRdef]
    have : (d : ℝ) * R₀ ≤ (d : ℝ) * max R₀ θ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd0
    nlinarith
  have hlim := ((tendsto_finsetSum (Finset.range 3) fun r _ =>
    (markedPart l hP hθ hK hR₀ hθR hR₀R r).const_mul ((r.factorial : ℝ)⁻¹)).const_mul
      ((d.factorial : ℝ)⁻¹))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  exact (markedMM l hP hθ hKs (fun u hu i => (hR₀ u hu i).2) hθR hdR hT).symm

#print axioms marked_limit
end FortyBoxMarked.Mixed
end
