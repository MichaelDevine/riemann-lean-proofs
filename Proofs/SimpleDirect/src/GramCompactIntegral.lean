/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMaskSites
open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def cube (d : ℕ) (θ : ℝ) := Set.Icc (0:Fin d → ℝ) (fun _ => θ)

theorem project_cube {d : ℕ} {θ : ℝ} {s t : Finset (Fin d)} (r : Fin d → ℕ)
    (hcover : ∀ i, i∈s ∨ i∈t) (P Q : ℝ → ℂ) (K : (Fin d → ℝ) → ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (hK : Continuous K) (pr : ℂ →L[ℝ] ℝ) :
    (∫ x in Set.Ici (0:Fin d → ℝ), pr (primeIntegrand θ s t r P Q K x)) =
      pr (∫ x in cube d θ, primeIntegrand θ s t r P Q K x) := by
  let F := primeIntegrand θ s t r P Q K
  have hf : Continuous F := primeIntegrand_cont θ s t r hP hQ hK
  have hint : IntegrableOn F (cube d θ) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : cube d θ ⊆ Set.Ici 0 := fun _ hx => hx.1
  rw [←pr.integral_comp_comm hint]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici hsub
  intro x hx
  have h : F x=0 := by
    by_contra hz
    have H := primeIntegrand_supp θ s t r hcover P Q K x hz
    exact hx.2 ⟨fun i => (H i).1,fun i => (H i).2⟩
  change pr (F x)=0
  rw [h,map_zero]

def cubeMask (l r : Label) (θ : ℝ) (P Q : ℝ → ℂ) (K : PrimeRole → ℝ → ℂ) : ℂ :=
  ∑ t : LabelPattern l r, ∑ E : Finset (Fin (Pattern.Dim t)),
    ∫ x in cube (Pattern.Dim t) θ, primeIntegrand θ (E ∪ Pattern.leftSet t) (E ∪ Pattern.rightSet t)
      (labelDegree l r t) P Q (fun y => ∏ i,K (slotRole E (Pattern.leftSet t) (Pattern.rightSet t) i) (y i)) x

theorem mask_cube (l r : Label) (θ : ℝ) (P Q : ℝ → ℂ) (K : PrimeRole → ℝ → ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (hK : ∀ k, Continuous (K k)) :
    maskC l r θ P Q K=cubeMask l r θ P Q K := by
  have one (proj : ℂ →L[ℝ] ℝ) : maskForm l r θ P Q K proj=proj (cubeMask l r θ P Q K) := by
    simp only [maskForm,cubeMask,shapeForm,map_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun E _ => ?_
    apply project_cube _ _ P Q _ hP hQ (continuous_finsetProd _ fun i _ => (hK _).comp (continuous_apply i))
    intro i
    rcases Finset.mem_union.mp ((Pattern.slots_cover t) ▸ Finset.mem_univ i) with h|h
    · exact Or.inl (Finset.mem_union_right _ h)
    · exact Or.inr (Finset.mem_union_right _ h)
  rw [maskC,one,one]
  exact Complex.re_add_im _

theorem cc_cube {d : ℕ} (θ : ℝ) {r : ℝ} (hr : 0<r) (n : ℕ)
    (G : (Fin d → ℝ) → ℂ → ℂ)
    (hG : ContinuousOn (fun p : (Fin d → ℝ) × ℂ => G p.1 p.2) (cube d θ ×ˢ Metric.sphere 0 r)) :
    cc r n (fun z => ∫ x in cube d θ, G x z) = ∫ x in cube d θ, cc r n (G x) := by
  let p := circleMap 0 r
  let k := fun v : ℝ => p v*I/(p v)^(n+1)
  have hp : Continuous p := continuous_circleMap _ _
  have hk : Continuous k := (hp.mul continuous_const).div (hp.pow _) (fun v => pow_ne_zero _ (circleMap_ne_center hr.ne'))
  have hπ : (0:ℝ)≤2*π := by positivity
  have param (f : ℂ → ℂ) : cc r n f=(2*π*I)⁻¹*(∫ v in Set.Ioc 0 (2*π), k v*f (p v)) := by
    unfold cc circleIntegral
    rw [intervalIntegral.integral_of_le hπ]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    dsimp only [k,p]; rw [deriv_circleMap,smul_eq_mul]; ring
  simp only [param,integral_const_mul]
  apply congrArg (fun z : ℂ => (2*π*I:ℂ)⁻¹*z)
  let H := fun (v : ℝ) (x : Fin d → ℝ) => k v*G x (p v)
  have hc : ContinuousOn (Function.uncurry H) (Set.Icc 0 (2*π) ×ˢ cube d θ) := by
    exact ((hk.comp continuous_fst).continuousOn).mul (hG.comp
      (by fun_prop : Continuous (fun z : ℝ × (Fin d → ℝ) => (z.2,p z.1))).continuousOn
      (fun z hz => ⟨hz.2,circleMap_mem_sphere _ hr.le _⟩))
  have hi : Integrable (Function.uncurry H) ((volume.restrict (Set.Ioc 0 (2*π))).prod (volume.restrict (cube d θ))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self (Set.Subset.refl _))
  have hinner (v : ℝ) : k v*(∫ x in cube d θ, G x (p v))=∫ x in cube d θ,H v x := by
    unfold H; rw [integral_const_mul]
  simp_rw [hinner]
  exact integral_integral_swap hi
end FortyBoxGram.Physical
end
