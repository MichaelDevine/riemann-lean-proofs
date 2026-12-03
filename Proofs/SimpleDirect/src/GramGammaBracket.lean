/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativeResidues
open MeasureTheory Filter Topology BHB BHB.M2
open scoped Real
noncomputable section
namespace FortyBoxGram.Native

structure BrMon where
  c : ℝ
  q : ℕ
  m : ℕ
  n : ℕ

def brList : List BrMon :=
  [⟨1/3,3,0,0⟩, ⟨-1/2,2,1,0⟩, ⟨-1/2,2,0,1⟩, ⟨1,1,1,1⟩,
   ⟨1/6,0,3,0⟩, ⟨1/6,0,0,3⟩, ⟨-1/2,0,2,1⟩, ⟨-1/2,0,1,2⟩,
   ⟨stj 0,2,0,0⟩, ⟨-(stj 0),1,1,0⟩, ⟨-(stj 0),1,0,1⟩, ⟨2*stj 0,0,1,1⟩,
   ⟨-2*stj 1,1,0,0⟩, ⟨2*stj 1,0,1,0⟩, ⟨2*stj 1,0,0,1⟩, ⟨2*stj 2,0,0,0⟩]

def brMonVal (b : BrMon) (u x y : ℝ) : ℝ := b.c*u^b.q*x^b.m*y^b.n

theorem br_list (u x y : ℝ) : Br u y x = (brList.map (fun b => brMonVal b u x y)).sum := by
  simp [brList,brMonVal,Br_expand]; ring

theorem br_degree (b : BrMon) (h : b ∈ brList) : b.q+b.m+b.n ≤ 3 := by
  simp only [brList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst b <;> decide

def htMoment (w : Weight) (T : ℝ) (q : ℕ) := ∫ t : ℝ, H0 w T t * Real.log (|t|/(2*π))^q

theorem Jint_list (w : Weight) {T : ℝ} (hT : 0<T) (a b : ℕ) :
    Jint w T a b = (brList.map (fun d => d.c*(Real.log a)^d.m*(Real.log b)^d.n*htMoment w T d.q)).sum := by
  let X := Real.log a
  let Y := Real.log b
  let F := fun (d:BrMon) (t:ℝ) => (d.c*X^d.m*Y^d.n)*(H0 w T t*Real.log (|t|/(2*π))^d.q)
  have h1 (t : ℝ) : H0 w T t * Br (Real.log (|t|/(2*π))) Y X = (brList.map (fun d => F d t)).sum := by
    rw [br_list]; simp only [brList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,brMonVal,F]; ring
  have hh (s : List BrMon) : Integrable (fun t => (s.map (fun d => F d t)).sum) ∧
      (∫ t, (s.map (fun d => F d t)).sum) = (s.map (fun d => d.c*X^d.m*Y^d.n*htMoment w T d.q)).sum := by
    induction s with
    | nil => simp
    | cons d s ih =>
      simp only [List.map_cons,List.sum_cons]
      have hd : Integrable (F d) := (integrable_H0_log w hT d.q).const_mul _
      refine ⟨hd.add ih.1,?_⟩
      rw [integral_add hd ih.1,ih.2]; unfold F htMoment; rw [integral_const_mul]
  unfold Jint
  change (∫ t, H0 w T t * Br (Real.log (|t|/(2*π))) Y X) = _
  simp_rw [h1]; exact (hh brList).2

theorem htMoment_lead (w : Weight) (q : ℕ) (hq : q≤3) :
    Tendsto (fun T : ℝ => htMoment w T q/(T*Real.log T^(q+1))) atTop (nhds (w.kap1/(2*π))) := by
  obtain ⟨C,N,h⟩ := H0_moment w
  have hi : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (show Tendsto (fun T : ℝ => C/Real.log T) atTop (nhds 0) from by simpa [div_eq_mul_inv] using hi.const_mul C)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (1:ℝ)] with T hN hT
  have h0 := zero_lt_one.trans hT
  have hL := Real.log_pos hT
  have hden : 0 < T*Real.log T^(q+1) := mul_pos h0 (pow_pos hL _)
  rw [Real.norm_eq_abs,div_sub' (ne_of_gt hden),abs_div,abs_of_pos hden]
  apply (le_div_iff₀ hL).mpr
  rw [div_mul_eq_mul_div]; apply (div_le_iff₀ hden).mpr
  have HH := h T hN q hq
  unfold htMoment
  rw [show (T*Real.log T^(q+1))*(w.kap1/(2*π)) = w.kap1/(2*π)*T*Real.log T^(q+1) by ring]
  exact (mul_le_mul_of_nonneg_right HH hL.le).trans_eq (by rw [pow_succ]; ring)
end FortyBoxGram.Native
end
