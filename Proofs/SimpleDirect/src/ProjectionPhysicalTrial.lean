/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Actual simple-supported projection detector and its physical height mean
   for every fixed Bernstein index before the polynomial approximation limit. -/
import ProjectionGramLink
import ProjectionBernsteinRows

noncomputable section
open Distinct67 Polynomial Filter Topology
open scoped BigOperators
namespace FortyBoxProjection
open FortyBoxPhysicalWords FortyBoxMarked.Mixed FortyBoxClipped FortyBoxSpline

def stationary (p : M40FullTable.N→ℝ) (d : M40FullTable.J→ℝ) :=
  2*form d Ctab p-form d Gtab d+form p Clip p

def A (p : M40FullTable.N→ℝ) (d : M40FullTable.J→ℝ) (N : ℕ) : Field :=
  fun T z=>lin d D T z+upper (trialP N p) T z

def reward (Q A : Field) (T : ℝ) (z : ℂ) := 2*(Q T z*star (A T z)).re-‖A T z‖^2

theorem supported (p : M40FullTable.N→ℝ) (d : M40FullTable.J→ℝ) (N : ℕ) (T : ℝ)
    (z : Zeta23.zetaZeroConfig.carrier) (hm : Zeta23.zeroMult z≠1) : A p d N T z=0 := by
  simp [A,simple_low d T z hm,upper,detector,BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one z hm]

theorem reward_split (Q D H : Field) (T : ℝ) (z : ℂ) :
    reward Q (fun t s=>D t s+H t s) T z =
      2*dot D Q T z-dot D D T z + 2*dot H Q T z-2*dot H D T z-dot H H T z := by
  simp [reward,dot,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.add_re,Complex.add_im]
  ring

theorem selfGram (s : Slope) : against s s=integralUnit (s*s) := rfl

theorem continuous_trial (a b scale : ℝ) (f g : Slope→L[ℝ]ℝ) :
    Continuous (fun s:Slope=>2*a-b+2*f s-2*g s-integralUnit (s*s)/scale) := by fun_prop

theorem reward_mean {wt : TMA.HeightWeight} (Q D V : Field) {a b c k h : ℝ}
    (ha : MomentLimit wt (dot D Q) a) (hb : MomentLimit wt (dot D D) b)
    (hc : MomentLimit wt (dot V Q) c) (hk : MomentLimit wt (dot V D) k)
    (hh : MomentLimit wt (dot V V) h) :
    MomentLimit wt (reward Q (fun t z=>D t z+V t z)) (2*a-b+2*c-2*k-h) := by
  have H:=((((ha.const_mul 2).add (hb.const_mul (-1))).add (hc.const_mul 2)).add
    (hk.const_mul (-2))).add (hh.const_mul (-1))
  rw [show 2*a-b+2*c-2*k-h=2*a+(-1)*b+2*c+(-2)*k+(-1)*h by ring]
  apply H.congr
  intro T z
  rw [reward_split]
  ring

theorem projected_row (rh : RiemannHypothesis) (wt : BHB.Weight) (ag : NativeGramAgreement)
    (p : M40FullTable.N→ℝ) (d : M40FullTable.J→ℝ) :
    ∃ value : ℕ→ℝ, (∀ N, MomentLimit wt.toHeightWeight (reward (lin p W) (A p d N)) (value N)) ∧
      Tendsto value atTop (𝓝 (stationary p d)) := by
  choose L hL htrace using entry_row rh wt ag
  let Ld : Slope→L[ℝ]ℝ := ∑ j, d j • L j
  let Ψ := (M40Ordinary.psi:ℝ)
  let score := fun s : Slope =>
     2*form d Ctab p-form d Gtab d+2*response p s-2*Ld s-integralUnit (s*s)/(6*Ψ)
  have hc : Continuous score := continuous_trial _ _ _ (response p) Ld
  have hz : Ld (targetSlope p)=0 := by
    simp only [Ld,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      targetSlope,wordSlopes,sumSlope,map_sum,map_smul,hL,mul_zero,Finset.sum_const_zero]
  have ht : 0 < Ψ := by norm_num [Ψ,M40Ordinary.psi]
  have endval : score (targetSlope p)=stationary p d := by
    unfold score stationary
    rw [form_mixed,hz]
    change _ - against (targetSlope p) (targetSlope p)/(6*Ψ)=_
    rw [slope_gram]
    dsimp only [Ψ] at ht ⊢
    field_simp <;> ring
  let approx := fun N=>taperGradient (trialP N p)
  refine ⟨score ∘ approx,?_,?_⟩
  · intro N
    let P := trialP N p
    let s := taperGradient P
    have cp := right_response rh wt P (trial_zero N p) p
    have hp := native_high_gram rh wt P P (trial_zero N p) (trial_zero N p) (trial_high N p)
    have cross : MomentLimit wt.toHeightWeight (dot (upper P) (lin d D)) (Ld s) := by
      rw [dot_symm]
      change MomentLimit _ _ ((∑ j,d j • L j : Slope→L[ℝ]ℝ) s)
      simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      apply left_lin
      intro j; rw [dot_symm]
      exact htrace j P (trial_zero N p) (trial_high N p)
    have lo:=low_word rh wt d p
    have gg:=lin_moment wt.toHeightWeight d d D D Gtab (selected_gram rh wt ag)
    have hp' : MomentLimit wt.toHeightWeight (dot (upper P) (upper P)) (against s s/(6*Ψ)) := hp
    have cp' : MomentLimit wt.toHeightWeight (dot (upper P) (lin p W)) (response p s) := by
      unfold upper; dsimp only [s]; exact cp
    have F:=reward_mean (lin p W) (lin d D) (upper P) lo gg cp' cross hp'
    rw [selfGram] at F
    dsimp only [s,P,Ψ] at F
    unfold A
    dsimp only [Function.comp_apply,score,approx,Ψ]
    exact F
  · have H : Tendsto (score ∘ approx) atTop (𝓝 (score (targetSlope p))) :=
      (hc.tendsto (targetSlope p)).comp (trial_limit p)
    rw [endval] at H
    exact H

theorem finite_rows {I : Type*} [Fintype I] (rh : RiemannHypothesis) (wt : BHB.Weight) (ag : NativeGramAgreement)
    (p : I→M40FullTable.N→ℝ) (d : I→M40FullTable.J→ℝ) {target : ℝ}
    (h : target<∑ i, stationary (p i) (d i)) :
    ∃ N : ℕ, ∃ c : ℝ, target<c ∧
      MomentLimit wt.toHeightWeight (fun T z=>∑ i,reward (lin (p i) W) (A (p i) (d i) N) T z) c := by
  classical
  choose v hv lim using fun i=>projected_row rh wt ag (p i) (d i)
  have conv := tendsto_finset_sum Finset.univ (fun i _=>lim i)
  obtain ⟨N,hN⟩ := ((tendsto_order.mp conv).1 target h).exists
  exact ⟨N,_,hN,MomentLimit.sum Finset.univ (fun i _=>hv i N)⟩

#print axioms projected_row
#print axioms finite_rows
end FortyBoxProjection
end
