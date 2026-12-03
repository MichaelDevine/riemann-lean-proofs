/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalPulse
import GramEndpointDilation

open MeasureTheory Filter Topology Complex BHB.MTP Distinct67
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Physical

def roleProduct {d : ℕ} (e α ν β w : ℂ) (k : Fin d → PrimeRole) (x : Fin d → ℝ) : ℂ :=
  ∏ i, pulseFunction e α ν β w (k i) (x i)

theorem roleProduct_cont {d : ℕ} (e α ν β w : ℂ) (k : Fin d → PrimeRole) :
    Continuous (roleProduct e α ν β w k) :=
  continuous_finsetProd _ fun i _ => (pulse_continuous e α ν β w (k i)).comp (continuous_apply i)

def markedMass {d : ℕ} (r : Fin d → ℕ) (T : ℝ) (p : Fin d → ℕ) : ℝ :=
  ∏ i, (un T (p i))^(r i+2)/(p i:ℝ)

def truePrimeSum {d : ℕ} (θ T : ℝ) (r : Fin d → ℕ) (e α ν β w : ℂ) (k : Fin d → PrimeRole)
    (H : (Fin d → ℝ) → ℂ) : ℂ :=
  let L := Real.log T
  ∑ p ∈ distinctPrimeTuples d (T^θ), (markedMass r T p:ℂ)*
    ((∏ i, arithmeticFactor (e/L) (α/L) (ν/L) (β/L) (w/L) (k i) (p i))*
      H (fun i => un T (p i)))

def pulsePrimeSum {d : ℕ} (θ T : ℝ) (r : Fin d → ℕ) (e α ν β w : ℂ) (k : Fin d → PrimeRole)
    (H : (Fin d → ℝ) → ℂ) : ℂ :=
  ∑ p ∈ distinctPrimeTuples d (T^θ), (markedMass r T p:ℂ)*
    (roleProduct e α ν β w k (fun i => un T (p i))*H (fun i => un T (p i)))

/-- The genuine scaled Euler factors of every shape may be replaced by
the fixed physical pulses, before taking the Mertens limit. This bound
allows an arbitrary continuous residual weight on the physical cube. -/
theorem truePrimeSum_error {d : ℕ} {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hρ : 0 < ρ)
    (hρl : ρ*θ ≤ 1/100) (r : Fin d → ℕ) (e α ν β w : ℂ) (k : Fin d → PrimeRole)
    (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ)
    (H : (Fin d → ℝ) → ℂ) (hH : Continuous H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → 1 ≤ Real.log T →
      ‖truePrimeSum θ T r e α ν β w k H-pulsePrimeSum θ T r e α ν β w k H‖ ≤ C/(Real.log T)^2 := by
  obtain ⟨K,hK,hp⟩ := physical_pattern_perturbation (d:=d)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0 : Fin d → ℝ)) (b:=fun _ => θ)).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨|M| *K,mul_nonneg (abs_nonneg _) hK,?_⟩
  intro T hT hl1
  let L := Real.log T
  let S := distinctPrimeTuples d (T^θ)
  have hl : 0 < L := Real.log_pos hT
  have hX : 1 ≤ T^θ := Real.one_le_rpow hT.le hθ.le
  have hlog : Real.log (T^θ)=θ*L := Real.log_rpow (zero_lt_one.trans hT) θ
  have hx : Real.log (T^θ) ≤ L := hlog.le.trans (mul_le_of_le_one_left hl.le ht)
  have hscaled : (ρ/L)*Real.log (T^θ) ≤ 1/100 := by rwa [hlog,show ρ/L*(θ*L)=ρ*θ by field_simp [hl.ne']]
  have nh (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c) : ‖z/(L:ℂ)‖ ≤ c/L := by
    rw [norm_div,Complex.norm_of_nonneg hl.le]; exact div_le_div_of_nonneg_right hz hl.le
  have he' : ‖e/(L:ℂ)‖ ≤ 6*(ρ/L) := (nh _ _ he).trans_eq (by ring)
  have hsum := hp hX hl1 hx (div_pos hρ hl) hscaled (e/L) (α/L) (ν/L) (β/L) (w/L)
    he' (nh _ _ hα) (nh _ _ hν) (nh _ _ hβ) (nh _ _ hw) r k
  let F := fun p : Fin d → ℕ => ∏ i, arithmeticFactor (e/L) (α/L) (ν/L) (β/L) (w/L) (k i) (p i)
  let G := fun p : Fin d → ℕ => ∏ i, limitingFactor (e/L) (α/L) (ν/L) (β/L) (w/L) (k i) (p i)
  rw [truePrimeSum,pulsePrimeSum,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ p ∈ S, |M| *(markedMass r T p*‖F p-G p‖) := by
             refine Finset.sum_le_sum fun p hp => ?_
             let x := fun i => un T (p i)
             obtain ⟨hpp,_⟩ := WPB.MB.mem_dpt.mp hp
             have hcoord (i : Fin d) : 0 ≤ x i ∧ x i ≤ θ := by
               have hb : (p i:ℝ) ≤ T^θ := (Nat.cast_le.mpr (hpp i).1.2).trans (Nat.floor_le (by positivity))
               exact ⟨div_nonneg (Real.log_natCast_nonneg _) hl.le,(div_le_iff₀ hl).mpr
                 ((Real.log_le_log (by exact_mod_cast (hpp i).2.pos) hb).trans_eq hlog)⟩
             have hm : 0 ≤ markedMass r T p := Finset.prod_nonneg fun i _ =>
               div_nonneg (pow_nonneg (hcoord i).1 _) (Nat.cast_nonneg _)
             have hH' : ‖H x‖ ≤ |M| := (hM x ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩).trans (le_abs_self _)
             have hg : G p=roleProduct e α ν β w k x := Finset.prod_congr rfl fun i _ =>
               physical_pulse hT (hpp i).2 e α ν β w (k i)
             change ‖(markedMass r T p:ℂ)*(F p*H x)-(markedMass r T p:ℂ)*(roleProduct e α ν β w k x*H x)‖ ≤ _
             rw [←hg,←mul_sub,←sub_mul,norm_mul,norm_mul,Complex.norm_of_nonneg hm]
             exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH' (norm_nonneg _)) hm).trans_eq (by ring)
       _ ≤ |M| *(K/L^2) := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (abs_nonneg M)
       _ = _ := by ring

end FortyBoxGram.Physical
end
