/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramActualShapeError

open MeasureTheory Filter Topology BHB.MTP Distinct67
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical

def shapeLimit {d : ℕ} (r : Fin d → ℕ) (A B : Finset (Fin d)) (i j : ℕ)
    (θ : ℝ) (e α ν β w : ℂ) (proj : ℂ →L[ℝ] ℝ) : ℝ :=
  let a := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+w)
  let q := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e α ν β w
  (monoNorm i*monoNorm j)*∑ E : Finset (Fin d), ∫ x in Set.Ici (0:Fin d → ℝ),
    proj (primeIntegrand θ (E ∪ A) (E ∪ B) r a q (roleProduct e α ν β w (slotRole E A B)) x)

theorem summedProfile_difference {d : ℕ} (i j : ℕ) {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1)
    (hρ : 0 < ρ) (hρl : ρ*θ ≤ 1/100) (r : Fin d → ℕ) (A B : Finset (Fin d)) (hAB : A ∪ B=Finset.univ)
    (e α ν β w : ℂ) (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    Tendsto (fun T : ℝ => (Real.log T:ℂ)*
      (summedProfile maskedTerm r A B i j θ T e α ν β w-summedProfile averagedTerm r A B i j θ T e α ν β w))
      atTop (nhds 0) := by
  obtain ⟨K,hK,h⟩ := genuine_shape_error (d:=d) i j
  have hinn : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hr : Tendsto (fun T : ℝ => (K/θ^2)/(Real.log T)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hinn.const_mul (K*(θ^2)⁻¹)
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (1/θ)] with T hT hL1 hlarge
  let L := Real.log T
  have hl : 0 < L := Real.log_pos hT
  have hy : 1 ≤ T^θ := Real.one_le_rpow hT.le hθ.le
  have hlog : Real.log (T^θ) = θ*L := Real.log_rpow (zero_lt_one.trans hT) θ
  have hly : 1 ≤ Real.log (T^θ) := by rw [hlog,mul_comm]; exact (div_le_iff₀ hθ).mp hlarge
  have hsmall : Real.log (T^θ) ≤ L := hlog.le.trans (mul_le_of_le_one_left hl.le ht)
  have hscaled : (ρ/L)*Real.log (T^θ) ≤ 1/100 := by rwa [hlog,show ρ/L*(θ*L)=ρ*θ by field_simp [hl.ne']]
  have nh (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c) : ‖z/(L:ℂ)‖ ≤ c/L := by
    rw [norm_div,Complex.norm_of_nonneg hl.le]; exact div_le_div_of_nonneg_right hz hl.le
  have hh := h hy hly hL1 hsmall (div_pos hρ hl) hscaled (e/L) (α/L) (ν/L) (β/L) (w/L)
    ((nh _ _ he).trans_eq (by ring)) (nh _ _ hα) (nh _ _ hν) (nh _ _ hβ) (nh _ _ hw) r A B hAB
  rw [norm_mul,Complex.norm_of_nonneg hl.le]
  unfold summedProfile
  dsimp only
  rw [←Finset.sum_sub_distrib]
  let P := fun p : Fin d → ℕ => maskedTerm i j (T^θ) (e/L) (α/L) (ν/L) (β/L) (w/L) (sideProduct A p) (sideProduct B p)
  let Q := fun p : Fin d → ℕ => averagedTerm i j (T^θ) (e/L) (α/L) (ν/L) (β/L) (w/L) (sideProduct A p) (sideProduct B p)
  let S := distinctPrimeTuples d (T^θ)
  have hb : ‖∑ p ∈ S, ((rawMon r T p:ℂ)*P p-(rawMon r T p:ℂ)*Q p)‖ ≤ K/(Real.log (T^θ))^2 := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun p hp => ?_))) |>.trans hh
    rw [←mul_sub,norm_mul,Complex.norm_of_nonneg]
    exact Finset.prod_nonneg fun k _ => pow_nonneg (div_nonneg (Real.log_natCast_nonneg _) hl.le) _
  refine (mul_le_mul_of_nonneg_left hb hl.le).trans_eq ?_
  rw [hlog]; dsimp only [L]; field_simp [hθ.ne',(Real.log_pos hT).ne']

/-- The full fixed matching, summed over all actual marks and all of
their common/free placements, now has the explicitly scaled multiple
integral as limit. RH enters one step earlier at actual_SS_masked. -/
theorem actual_shape_limit {d : ℕ} {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1)
    (hρ : 0 < ρ) (hρl : ρ*θ ≤ 1/100) (r : Fin d → ℕ) (A B : Finset (Fin d)) (hAB : A ∪ B=Finset.univ)
    (i j : ℕ) (e α ν β w : ℂ) (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (proj : ℂ →L[ℝ] ℝ) :
    Tendsto (fun T : ℝ => proj ((Real.log T:ℂ)*summedProfile maskedTerm r A B i j θ T e α ν β w)) atTop
      (nhds (shapeLimit r A B i j θ e α ν β w proj)) := by
  let a := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+w)
  let q := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e α ν β w
  let f := fun E : Finset (Fin d) => fun T => truePrimeSum θ T r e α ν β w (slotRole E A B)
    (residualAmplitude θ (E ∪ A) (E ∪ B) a q)
  let v := fun E : Finset (Fin d) => ∫ x in Set.Ici (0:Fin d → ℝ),
    proj (primeIntegrand θ (E ∪ A) (E ∪ B) r a q (roleProduct e α ν β w (slotRole E A B)) x)
  let N := monoNorm i*monoNorm j
  have hcoord (k : Fin d) : k ∈ A ∨ k ∈ B := Finset.mem_union.mp (hAB ▸ Finset.mem_univ k)
  have hf (E : Finset (Fin d)) : Tendsto (fun T : ℝ => proj (f E T)) atTop (nhds (v E)) := by
    have hc (k : Fin d) : k ∈ E ∪ A ∨ k ∈ E ∪ B := (hcoord k).imp (Finset.mem_union_right E) (Finset.mem_union_right E)
    exact truePrimeSum_mertens hθ ht hρ hρl r e α ν β w _ he hα hν hβ hw _ _ hc
      (Distinct67.WPC.BHB.MTP.contDiff_AAm _ _ _).continuous (Distinct67.WPC.BHB.MTP.contDiff_QQm _ _ _ _ _ _ _).continuous proj
  have hsum : Tendsto (fun T : ℝ => N*∑ E, proj (f E T)) atTop (nhds (N*∑ E, v E)) :=
    (tendsto_finsetSum _ fun E _ => hf E).const_mul N
  let Z := fun T : ℝ => (Real.log T:ℂ)*summedProfile averagedTerm r A B i j θ T e α ν β w
  have hg : Tendsto (fun T : ℝ => proj (Z T)) atTop (nhds (N*∑ E, v E)) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    dsimp only [Z]
    rw [averaged_sum_shapes T θ hT r A B hAB i j e α ν β w]
    rw [←Complex.ofReal_mul]
    change _ = proj ((N:ℂ)*(∑ E, f E T))
    rw [←Complex.real_smul,map_smul,smul_eq_mul,map_sum]
  have hz := summedProfile_difference i j hθ ht hρ hρl r A B hAB e α ν β w he hα hν hβ hw
  have hd := (proj.continuous.tendsto 0).comp hz
  simpa only [Function.comp_def,mul_sub,map_sub,map_zero,sub_add_cancel,zero_add,Z,N,shapeLimit,a,q,v]
    using hd.add hg

end FortyBoxGram.Physical
end
