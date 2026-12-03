/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Scalar bin integral of the physical reflected kernel at the native scales. -/
import MixedPhysicalUnit
import MixedPhysicalWords

noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial
open scoped BigOperators
namespace FortyBoxPhysicalWords
open FortyBoxMarked.Mixed

/-- The physical D kernel for one prime, with its two different subset contributions. -/
theorem D_one (j : ℕ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    Dd (X^j) θ 1 (fun _ => t) =
      (1/2-t-t^2/2) + (1-t)*θ/(j+1:ℝ) -
        (if t ≤ θ then (1-t/θ)^j/2 + θ*(1-t/θ)^(j+1)/(j+1:ℝ) else 0) := by
  have enum : (Finset.univ : Finset (Finset (Fin 1))) = {∅,Finset.univ} := by decide
  have ne : (∅:Finset (Fin 1)) ≠ Finset.univ := by decide
  simp only [Dd,enum,Finset.sum_insert (Finset.notMem_singleton.mpr ne), Finset.sum_singleton,
    Finset.card_empty,pow_zero,one_mul,Finset.compl_empty,Finset.compl_univ,Finset.sum_empty,
    Finset.card_univ,Fintype.card_fin,Fin.sum_univ_one,pow_one,neg_one_mul]
  rw [monomial_tail j hθ ht,monomial_tail j hθ le_rfl]
  by_cases h : t ≤ θ
  · simp [Ptilde,h,ht,hθ.le]
    ring
  · simp [Ptilde,h,ht,hθ.le]
    ring

/-- Dilating the sharp prime weight by ψ cancels the 1/ψ factor in the letter. -/
theorem bin_dilation (c : ℕ) {ψ : ℝ} (hψ : 0 < ψ) (H : ℝ → ℝ) :
    (∫ x in Set.Ici (0:ℝ), ψ⁻¹ * taper c (x/ψ) * H x) =
    ∫ t in left c..right c, affine c t * H (ψ*t) := by
  let a := left c
  let b := right c
  have ha : 0 ≤ a := by unfold a left; positivity
  have hab : a ≤ b := by unfold a b left right; linarith
  have e : (fun x : ℝ => ψ⁻¹ * taper c (x/ψ) * H x) =
      (Set.Ico (ψ*a) (ψ*b)).indicator (fun x => ψ⁻¹*affine c (x/ψ)*H x) := by
    funext x
    have he : x/ψ ∈ Set.Ico a b ↔ x ∈ Set.Ico (ψ*a) (ψ*b) := by
      simp only [Set.mem_Ico,le_div_iff₀ hψ,div_lt_iff₀ hψ]
      rw [mul_comm a ψ,mul_comm b ψ]
    by_cases h : x/ψ ∈ Set.Ico a b
    · rw [taper,Set.indicator_of_mem h,Set.indicator_of_mem (he.mp h)]
    · rw [taper,Set.indicator_of_notMem h,Set.indicator_of_notMem (fun h' => h (he.mpr h'))]
      ring
  have sub : Set.Ico (ψ*a) (ψ*b) ⊆ Set.Ici 0 := fun x hx => (mul_nonneg hψ.le ha).trans hx.1
  rw [e, setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right sub,
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hψ.le)]
  let G := fun x : ℝ => affine c (x/ψ)*H x
  have eG : (fun x : ℝ => ψ⁻¹*affine c (x/ψ)*H x) = fun x => ψ⁻¹*G x := by
    funext x; dsimp [G]; ring
  rw [eG,intervalIntegral.integral_const_mul]
  have eh := intervalIntegral.integral_comp_mul_left (a:=a) (b:=b) G hψ.ne'
  rw [← smul_eq_mul,← eh]
  apply intervalIntegral.integral_congr
  intro x hx
  simp [G,hψ.ne',mul_comm ψ x]

theorem delta_bin (P : Polynomial ℝ) (θ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) (c : ℕ) :
    Delta P θ ψ (word (.one c)).kern =
      ∫ t in left c..right c, affine c t * Dd P θ 1 (fun _ => ψ*t) := by
  have hk : (word (.one c)).kern = Kern.single 1 (fun x => taper c (x 0)) := by
    simp [word,Word.kern,letter,Letter.kern]
  rw [hk,Delta,tsum_eq_single 1]
  · simp only [Kern.dilate,WPB.WK.single_f_self,pow_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
    rw [← integral_indicator measurableSet_Ici,WPD.MMAux.integral_fin1]
    convert bin_dilation c hψ (fun x => Dd P θ 1 (fun _ => x)) using 1
    rw [← integral_indicator measurableSet_Ici]
    congr 1
    funext t
    by_cases h : 0 ≤ t
    · rw [Set.indicator_of_mem (show (fun _ : Fin 1 => t) ∈ Set.Ici 0 from fun _ => h),
        Set.indicator_of_mem (show t ∈ Set.Ici (0:ℝ) from h)]
    · rw [Set.indicator_of_notMem (fun ht : (fun _ : Fin 1 => t) ∈ Set.Ici 0 => h (ht 0)),
        Set.indicator_of_notMem (show t ∉ Set.Ici (0:ℝ) from h)]
  · intro n hn
    simp [Kern.dilate,WPB.WK.single_f_ne _ hn]

theorem physical_bin (rh : RiemannHypothesis) (wt : BHB.Weight) (n a : ℕ)
    (hw : M40Ordinary.Word.one a ∈ M40Ordinary.words) :
    MomentLimit wt.toHeightWeight (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word (.one a)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (∫ t in left a..right a, affine a t * Dd (X^(n+1)) (M40Mixed.θ:ℝ) 1
        (fun _ => (M40Ordinary.psi:ℝ)*t)) := by
  rw [← delta_bin _ _ (by norm_num [M40Ordinary.psi])]; exact unmarked_native rh wt n _ hw

#print axioms physical_bin
end FortyBoxPhysicalWords
end
