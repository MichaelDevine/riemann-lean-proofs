-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ReflectedKernelJets
import ReflectedCompactIntegral

noncomputable section

namespace ZeroMultiplicity.Reflected

open Complex Set MeasureTheory

private def Regular {X : Type*} [TopologicalSpace X] (A : X → ℂ → ℂ) : Prop :=
  (∀ x, Differentiable ℂ (A x)) ∧
  (∀ n : ℕ, Continuous (fun z : ℂ × X => iteratedDeriv n (A z.2) z.1))

private theorem regular_add {X : Type*} [TopologicalSpace X] {A B : X → ℂ → ℂ}
    (hA : Regular A) (hB : Regular B) : Regular (fun x a => A x a + B x a) := by
  refine ⟨fun x => (hA.1 x).add (hB.1 x), fun n => ?_⟩
  convert (hA.2 n).add (hB.2 n) using 1
  funext z
  exact iteratedDeriv_fun_add (hA.1 z.2).contDiff.contDiffAt (hB.1 z.2).contDiff.contDiffAt

private theorem regular_scaled {X : Type*} [TopologicalSpace X]
    {b c : X → ℂ} (hb : Continuous b) (hc : Continuous c) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Regular (fun x a => b x * f (c x * a)) := by
  refine ⟨fun x => (differentiable_const (b x)).mul (hf.comp ((differentiable_const (c x)).mul differentiable_id)), fun n => ?_⟩
  have hs : (fun z : ℂ × X => iteratedDeriv n (fun a => b z.2 * f (c z.2 * a)) z.1) =
      (fun z => b z.2 * (c z.2 ^ n * iteratedDeriv n f (c z.2 * z.1))) := by
    funext z
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf.contDiff]
  rw [hs]
  exact (hb.comp continuous_snd).mul (((hc.comp continuous_snd).pow n).mul
    ((hf.contDiff.continuous_iteratedDeriv' n).comp ((hc.comp continuous_snd).mul continuous_fst)))

private theorem exSlope_scaled (c a : ℂ) : exSlope c a = c * exSlope 1 (c*a) := by
  by_cases hc : c = 0
  · subst c
    by_cases ha : a = 0
    · subst a; simpa using jet_exSlope 0 0
    · simp [exSlope_of_ne ha, ex]
  by_cases ha : a = 0
  · subst a
    have h1 := jet_exSlope 1 0
    have h2 := jet_exSlope c 0
    simp at h1 h2
    simp [h1, h2]
  rw [exSlope_of_ne ha, exSlope_of_ne (mul_ne_zero hc ha)]
  simp only [ex, one_mul]
  field_simp

private theorem regular_kernel {X : Type*} [TopologicalSpace X] (P I : ℂ)
    {p J x : X → ℂ} (hp : Continuous p) (hJ : Continuous J) (hx : Continuous x) :
    Regular (fun t => kernel P I (p t) (J t) (x t)) := by
  have e : Differentiable ℂ Complex.exp := Complex.differentiable_exp
  have q : Differentiable ℂ (exSlope 1) := by
    have he : Differentiable ℂ (ex 1) := by unfold ex; fun_prop
    exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ)
      (c := (0 : ℂ)) Filter.univ_mem).mpr he.differentiableOn)
  have a0 := regular_scaled (b := fun t : X => -P*x t-p t-J t) (c := fun _ => (0:ℂ))
    (by fun_prop) continuous_const (f := fun _ : ℂ => 1) (differentiable_const 1)
  have a1 := regular_scaled (b := fun _ : X => P+I) (c := fun t => -x t) continuous_const hx.neg e
  have a2 := regular_scaled (b := fun t : X => J t-I) (c := fun _ => (-1:ℂ))
    (by fun_prop) continuous_const e
  have a3 := regular_scaled (b := fun t : X => (-P)*(-x t)) (c := fun t => -x t)
    (by fun_prop) hx.neg q
  have a4 := regular_scaled (b := fun t : X => (P-p t)*(-1)) (c := fun _ => (-1:ℂ))
    (by fun_prop) continuous_const q
  have h := regular_add a0 (regular_add (regular_add (regular_add a1 a2) a3) a4)
  change Regular (fun t a => kernel P I (p t) (J t) (x t) a)
  unfold kernel
  simpa only [ex, exSlope_scaled (-1), exSlope_scaled (-x _), mul_one, mul_assoc] using h

private theorem regular_hasDerivAt {X : Type*} [TopologicalSpace X] {A : X → ℂ → ℂ}
    (h : Regular A) (i : ℕ) (a : ℂ) (t : X) :
    HasDerivAt (iteratedDeriv i (A t)) (iteratedDeriv (i+1) (A t) a) a := by
  rw [iteratedDeriv_succ]
  exact ((h.1 t).contDiff.differentiable_iteratedDeriv' i).differentiableAt.hasDerivAt

theorem integrated_kernel_differentiable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ} (hg : Integrable g μ)
    (P I : ℂ) {p J x : X → ℂ} (hp : Continuous p) (hJ : Continuous J) (hx : Continuous x) :
    Differentiable ℂ (fun a => ∫ t, g t * kernel P I (p t) (J t) (x t) a ∂μ) := by
  let F (i : ℕ) (a : ℂ) (t : X) := iteratedDeriv i (kernel P I (p t) (J t) (x t)) a
  have h := regular_kernel P I hp hJ hx
  intro v
  simpa only [F, iteratedDeriv_zero] using
    (integral_compact_hasDerivAt hg F h.2 (regular_hasDerivAt h) 0 v).differentiableAt

/-- Derivative at zero of the actual integrated kernel, for an arbitrary integrable
fixed weight. A bin indicator times the triangular profile is admissible. -/
theorem integrated_kernel_jet {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ} (hg : Integrable g μ)
    (P I : ℂ) {p J x : X → ℂ} (hp : Continuous p) (hJ : Continuous J) (hx : Continuous x)
    (n : ℕ) (hn : 0 < n) :
    iteratedDeriv n (fun a => ∫ t, g t * kernel P I (p t) (J t) (x t) a ∂μ) 0 =
      ∫ t, g t * ((P+I)*(-x t)^n + (J t-I)*(-1)^n +
         (-P)*((-x t)^(n+1)/(n+1 : ℕ)) + (P-p t)*((-1)^(n+1)/(n+1 : ℕ))) ∂μ := by
  let K (t : X) := kernel P I (p t) (J t) (x t)
  have h := regular_kernel P I hp hJ hx
  let F (i : ℕ) (a : ℂ) (t : X) := iteratedDeriv i (K t) a
  simpa only [F, K, iteratedDeriv_zero, kernel_jet _ _ _ _ _ n hn] using
    jet_integral_compact hg F h.2 (regular_hasDerivAt h) n 0

end ZeroMultiplicity.Reflected
