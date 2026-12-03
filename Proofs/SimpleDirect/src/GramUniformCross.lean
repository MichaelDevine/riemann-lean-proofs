/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramRHCrossLimit

open MeasureTheory Filter Topology Complex BHB.MTP Distinct67
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

private theorem totRatio_norm (n : ℕ) : ‖totRatio n‖ = (n:ℝ)/φ n := by
  simp [totRatio,norm_div]

private theorem weighted_ratio (e α ν β : ℂ) (n : ℕ) :
    ‖(μ n:ℂ)^2*psiN e α ν β n‖*((n:ℝ)/φ n)^2 = ‖commonWeight e α ν β n‖ := by
  have h : (μ n:ℂ)^2*psiN e α ν β n*(totRatio n)^2 = commonWeight e α ν β n := by
    simpa only [totRatio,commonWeight,BHB.MT.SQ.cw,Complex.ofReal_div,Complex.ofReal_natCast]
      using psiN_mul_sq e α ν β n
  rw [←h, norm_mul (_ * _) ((totRatio n)^2), norm_pow, totRatio_norm]

/-- A collar-uniform majorant for the genuine five-shift SS. Unlike
pointwise Mertens convergence, this estimate permits integration over
several contour parameters with dominated convergence. -/
theorem uniform_crossSS (rh : RiemannHypothesis) (i j : ℕ) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ {θ T ρ : ℝ}, 0 < θ → θ ≤ 1 → 1 < T → Y ≤ BHB.ymol θ T →
    1 ≤ Real.log (BHB.ymol θ T) → 0 < ρ → ρ*Real.log (BHB.ymol θ T) ≤ 1/100 →
    ∀ e α ν β w : ℂ, ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ∀ l r : Label, let y := BHB.ymol θ T
    ‖crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y e α ν β w‖ ≤ C/Real.log y := by
  obtain ⟨C,Y,hC,h⟩ := actual_SS_replacement rh i j
  obtain ⟨S₁,hS₁,h1⟩ := physical_profile_sizes i
  obtain ⟨S₂,hS₂,h2⟩ := physical_profile_sizes j
  obtain ⟨K,hK,hk⟩ := uniform_tfac_product
  obtain ⟨M,hM,hm,_⟩ := BHB.MT.SQ.sum_cw_le
  let B := S₁*S₂*K
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hS₁ hS₂) hK
  refine ⟨C+B*(M+1),Y,add_nonneg hC (mul_nonneg hB (by linarith)),?_⟩
  intro θ T ρ hθ ht hT hY hl hρ hρl e α ν β w he hα hν hβ hw l r
  let y := BHB.ymol θ T
  let logy := Real.log y
  let L := Real.log T
  let A := markProfile l y L (phaseCoeff (aWeight (e+w))) (baseA i y (e+w))
  let Q := markProfile r y L (phaseCoeff (qWeight (taup e α ν β w))) (baseQ j y e α ν β w)
  let c := fun n : ℕ => (μ n:ℂ)^2*psiN e α ν β n
  let I := Finset.Icc 1 ⌊y⌋₊
  let G := ∑ n ∈ I, c n*(A n*Q n)
  let F := crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y e α ν β w
  have hu : ‖F-G‖ ≤ C/logy^2 := h hθ ht hT hY hl hρ hρl e α ν β w he hα hν hβ hw l r
  have hpos : 0 < logy := zero_lt_one.trans_le hl
  have hy : 1 ≤ y := Real.one_le_rpow hT.le hθ.le
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hlL : logy ≤ L := (Real.log_rpow (zero_lt_one.trans hT) θ).le.trans
    (mul_le_of_le_one_left (Real.log_pos hT).le ht)
  have main (n : ℕ) (hn : n ∈ I) : ‖c n*(A n*Q n)‖ ≤ B/logy^2*BHB.MT.SQ.cw n := by
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hn
    have hny := (Nat.le_floor_iff hy0).mp hnN
    have hA := (h1 hl hlL hρ hρl e α ν β w he hα hν hβ hw l n hn1 hny).1
    have hQ := (h2 hl hlL hρ hρl e α ν β w he hα hν hβ hw r n hn1 hny).2
    have hmass : 0 ≤ profileMass y n := div_nonneg (by positivity) hpos.le
    have hd := hk hρ hρl e α ν β he hα hν hβ n hn1 (Real.log_le_log (by exact_mod_cast (show 0<n from hn1)) hny)
    have hcw : ‖commonWeight e α ν β n‖ ≤ BHB.MT.SQ.cw n*K := by
      rw [commonWeight,norm_mul,Complex.norm_of_nonneg (BHB.MT.SQ.cw_nonneg n)]
      exact mul_le_mul_of_nonneg_left hd (BHB.MT.SQ.cw_nonneg n)
    rw [norm_mul (c n) _,norm_mul (A n) (Q n)]
    calc _ ≤ ‖c n‖*((S₁*profileMass y n)*(S₂*profileMass y n)) :=
             mul_le_mul_of_nonneg_left (mul_le_mul hA hQ (norm_nonneg _) (mul_nonneg hS₁ hmass)) (norm_nonneg _)
         _ = ‖commonWeight e α ν β n‖*(S₁*S₂/logy^2) := by
             rw [←weighted_ratio]; dsimp only [c,profileMass,logy]; ring
         _ ≤ (BHB.MT.SQ.cw n*K)*(S₁*S₂/logy^2) := mul_le_mul_of_nonneg_right hcw (by positivity)
         _ = B/logy^2*BHB.MT.SQ.cw n := by dsimp only [B]; ring
  have hg : ‖G‖ ≤ B/logy^2*(logy+M) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum main).trans ?_)
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by have hh := (abs_le.mp (hm y hy)).2; dsimp only [I,logy]; linarith) (div_nonneg hB (sq_nonneg _))
  have tri : ‖F‖ ≤ ‖F-G‖+‖G‖ := by simpa only [sub_add_cancel] using norm_add_le (F-G) G
  refine tri.trans ((add_le_add hu hg).trans ?_)
  change C/logy^2+B/logy^2*(logy+M) ≤ (C+B*(M+1))/logy
  apply (le_div_iff₀ hpos).mpr
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc (C/logy^2+B/logy^2*(logy+M))*logy*logy = C+B*(logy+M)  := by field_simp [hpos.ne'] <;> ring
       _ ≤ (C+B*(M+1))*logy := by
         nlinarith [mul_nonneg hC (sub_nonneg.mpr hl),mul_nonneg (mul_nonneg hB hM) (sub_nonneg.mpr hl)]

end FortyBoxGram.Physical
end
