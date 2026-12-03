/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram
open BHB.MTP

/-- Integrate the residual common divisor in SS_diag after prescribed
marks have shifted the two endpoints by different amounts.  Uniformity
includes the collapsing interval min(lA,lQ)=0. The four profile bounds
are precisely the normalized public AAm/QQm bounds for every monoTap. -/
theorem two_shift_outer :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {l ρ : ℝ}, 1 ≤ l → 0 < ρ → ρ*l ≤ 1/100 →
    ∀ (e α ν β : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ∀ (la lq : ℝ), la ∈ Set.Icc 0 l → lq ∈ Set.Icc 0 l →
    ∀ (A Q : ℝ → ℂ), ContDiff ℝ 1 A → ContDiff ℝ 1 Q →
    (∀ x ∈ Set.Icc 0 l, ‖A x‖ ≤ 3/l ∧ ‖deriv A x‖ ≤ 3/l^2) →
    (∀ x ∈ Set.Icc 0 l, ‖Q x‖ ≤ 2/l ∧ ‖deriv Q x‖ ≤ 2/l^2) →
    let V := min la lq
    let G := fun v => A (la-v)*Q (lq-v)
    ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((BHB.MT.SQ.cw n:ℝ):ℂ)*
      (∏ p ∈ n.primeFactors, tfac e α ν β p)*G (Real.log n))
       - ∫ v in (0:ℝ)..V, G v‖ ≤ K/l^2 := by
  obtain ⟨K₀,hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨M,hM0,hM⟩ := sum_sqfree_weight K₀
  refine ⟨18*M, by positivity, ?_⟩
  intro l ρ hl hρ hρl e α ν β he hα hν hβ la lq hla hlq A Q hA hQ ha hq
  dsimp only
  let V := min la lq
  let G := fun v : ℝ => A (la-v) * Q (lq-v)
  have hl0 : 0 < l := by linarith
  have hV : V ∈ Set.Icc 0 l := ⟨le_min hla.1 hlq.1,(min_le_left la lq).trans hla.2⟩
  have hmem {v : ℝ} (hv : v ∈ Set.Icc 0 V) :
      la-v ∈ Set.Icc 0 l ∧ lq-v ∈ Set.Icc 0 l :=
    ⟨⟨sub_nonneg.mpr (hv.2.trans (min_le_left _ _)),(sub_le_self _ hv.1).trans hla.2⟩,
     ⟨sub_nonneg.mpr (hv.2.trans (min_le_right _ _)),(sub_le_self _ hv.1).trans hlq.2⟩⟩
  have hGc : ContDiff ℝ 1 G :=
    (hA.comp (contDiff_const.sub contDiff_id)).mul (hQ.comp (contDiff_const.sub contDiff_id))
  have hG0 (v : ℝ) (hv : v ∈ Set.Icc 0 V) : ‖G v‖ ≤ 6/l^2 := by
    obtain ⟨h1,h2⟩ := hmem hv
    calc ‖G v‖ = ‖A (la-v)‖ * ‖Q (lq-v)‖ := norm_mul _ _
         _ ≤ 3/l*(2/l) := mul_le_mul (ha _ h1).1 (hq _ h2).1 (norm_nonneg _) (by positivity)
         _ = _ := by field_simp; ring
  have hG1 (v : ℝ) (hv : v ∈ Set.Icc 0 V) : ‖deriv G v‖ ≤ 12/l^3 := by
    obtain ⟨h1,h2⟩ := hmem hv
    have dA : HasDerivAt A (deriv A (la-v)) (la-v) :=
      (hA.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have dQ : HasDerivAt Q (deriv Q (lq-v)) (lq-v) :=
      (hQ.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have ha' : HasDerivAt (fun v : ℝ => la-v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub la
    have hq' : HasDerivAt (fun v : ℝ => lq-v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub lq
    have dg : HasDerivAt G (-deriv A (la-v)*Q (lq-v) + A (la-v)* -deriv Q (lq-v)) v := by
      refine ((dA.scomp v ha').mul (dQ.scomp v hq')).congr_deriv ?_
      simp only [neg_smul,one_smul,Function.comp_apply]
    rw [dg.deriv]
    calc _ ≤ ‖deriv A (la-v)‖*‖Q (lq-v)‖ + ‖A (la-v)‖*‖deriv Q (lq-v)‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_mul,norm_mul,norm_neg,norm_neg]
         _ ≤ (3/l^2)*(2/l)+(3/l)*(2/l^2) := add_le_add
              (mul_le_mul (ha _ h1).2 (hq _ h2).1 (norm_nonneg _) (by positivity))
              (mul_le_mul (ha _ h1).1 (hq _ h2).2 (norm_nonneg _) (by positivity))
         _ = _ := by field_simp; ring
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ l →
        ‖tfac e α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p :=
    fun p hp hpl => hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρl)
       e α ν β he hα hν hβ
  have key := hM l ρ hl hρ hρl (tfac e α ν β) ht V hV G hGc (6/l^2) (12/l^3) hG0 hG1
  apply key.trans
  calc _ ≤ M*(6/l^2+l*(12/l^3)) := mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (6/l^2)) (mul_le_mul_of_nonneg_right hV.2
            (by positivity : 0 ≤ 12/l^3))) hM0
       _ = _ := by field_simp; ring
end FortyBoxGram
end
