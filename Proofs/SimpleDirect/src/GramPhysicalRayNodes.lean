/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical eight-ray extraction of the exterior cubic of the marked Gram. -/
import GramInnerShiftRays
import GramPrimeMainLimit

noncomputable section
open MeasureTheory Complex Filter Topology BHB BHB.MT BHB.MTP
open scoped BigOperators Real
namespace FortyBoxGram.CubicRays
open FortyBoxGram.Physical FortyBoxGram.Native FortyBoxMarked

def Rule (F : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  Continuous (fun p : ℂ × ℂ × ℂ × ℂ => F p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  -DDc radius F = diff (ray (1/1000) F)

private theorem scalar {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hf : Rule F) (c : ℂ) :
    Rule (fun a n b w => c*F a n b w) := by
  refine ⟨continuous_const.mul hf.1,?_⟩
  rw [DDc_const_mul,←mul_neg,hf.2]
  unfold diff ray
  simp_rw [cc_const_mul]
  ring

private theorem finite {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ → ℂ → ℂ → ℂ)
    (hf : ∀ i ∈ S, Rule (f i)) : Rule (fun a n b w => ∑ i ∈ S, f i a n b w) := by
  refine ⟨continuous_finset_sum _ (fun i hi => (hf i hi).1),?_⟩
  apply nodes_finset (by norm_num [radius]) (by norm_num) _ f (fun i hi => (hf i hi).1.continuousOn) _
    (fun i hi => (hf i hi).2)
  intro i hi A B C
  exact ((hf i hi).1.comp (by fun_prop : Continuous (fun z : ℂ => ((A+B)*z,B*z,C*z,B*z)))).continuousOn

private theorem inner_cont (wt : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1≤k₁) (h2 : 1≤k₂) :
    Continuous (fun p : ℂ × ℂ × ℂ × ℂ => innerSh wt.h T k₁ k₂ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R := 1+‖p.1‖+‖p.2.1‖+‖p.2.2.1‖+‖p.2.2.2‖
  have hR : 0<R := by dsimp [R]; positivity
  have H := polyCont_innerSh wt hT h1 h2 R
  apply H.continuousAt
  have hmem {x : ℂ} (hx : ‖x‖<R) : Metric.closedBall (0:ℂ) R ∈ 𝓝 x :=
    Metric.closedBall_mem_nhds_of_mem (by simpa using hx)
  have hpos (x : ℂ) := norm_nonneg x
  have a : Metric.closedBall (0:ℂ) R ∈ 𝓝 p.1 := hmem (by dsimp [R]; linarith [hpos p.2.1,hpos p.2.2.1,hpos p.2.2.2])
  have n : Metric.closedBall (0:ℂ) R ∈ 𝓝 p.2.1 := hmem (by dsimp [R]; linarith [hpos p.1,hpos p.2.2.1,hpos p.2.2.2])
  have b : Metric.closedBall (0:ℂ) R ∈ 𝓝 p.2.2.1 := hmem (by dsimp [R]; linarith [hpos p.1,hpos p.2.1,hpos p.2.2.2])
  have w : Metric.closedBall (0:ℂ) R ∈ 𝓝 p.2.2.2 := hmem (by dsimp [R]; linarith [hpos p.1,hpos p.2.1,hpos p.2.2.1])
  apply Filter.mem_of_superset (prod_mem_nhds a (prod_mem_nhds n (prod_mem_nhds b w)))
  rintro ⟨a,n,b,w⟩ hp
  simpa [polyD] using hp

theorem normMain_nodes (g : FortyBoxMellin.Family) (wt : Weight) (θ T : ℝ) (hT : 0<T) (hL : 1 ≤ Real.log T) :
    Rule (normMain g wt θ T) := by
  let L := (Real.log T:ℂ)
  have hn : 1 ≤ ‖L‖ := by simpa [L,abs_of_nonneg (by linarith : 0 ≤ Real.log T)] using hL
  unfold normMain FortyBoxMellin.BHB.MTP.MainPsh
  apply scalar
  apply scalar
  apply finite (Krange θ T)
  intro k₁ hk₁
  apply finite (Krange θ T)
  intro k₂ hk₂
  apply scalar
  have h1 := (Finset.mem_Icc.mp hk₁).1
  have h2 := (Finset.mem_Icc.mp hk₂).1
  refine ⟨(inner_cont wt hT h1 h2).comp (by fun_prop :
    Continuous (fun p : ℂ × ℂ × ℂ × ℂ => (p.1/L,p.2.1/L,p.2.2.1/L,p.2.2.2/L))),?_⟩
  exact inner_rule wt hT h1 h2 L hn

private theorem minus {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hf : Rule F) (hg : Rule G) :
    Rule (fun a b c d => F a b c d - G a b c d) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  have hsub (A B C : ℂ) : ray (1/1000) (fun a b c d => F a b c d - G a b c d) A B C =
      ray (1/1000) F A B C - ray (1/1000) G A B C := by
    have hc : Continuous (fun z : ℂ => ((A+B)*z,B*z,C*z,B*z)) := by fun_prop
    exact cc_sub (by norm_num) 3 (hf.1.comp hc).continuousOn (hg.1.comp hc).continuousOn
  rw [DDc_sub (by norm_num [radius]) hf.1.continuousOn hg.1.continuousOn,neg_sub]
  have hf' := hf.2
  have hg' := hg.2
  unfold diff at *
  simp_rw [hsub]
  linear_combination hf' - hg'

theorem mixedMain_nodes (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ)
    (hT : 0<T) (hL : 1≤Real.log T) : Rule (mixedMain l r i j wt θ T) := by
  exact minus (minus (scalar (normMain_nodes _ wt θ T hT hL) 4) (normMain_nodes _ wt θ T hT hL))
    (normMain_nodes _ wt θ T hT hL)

theorem polarLead_nodes (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    -DDc radius (polarLead l r i j θ wt) = diff (ray (1/1000) (polarLead l r i j θ wt)) := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  obtain ⟨E,hE,he⟩ := mixedMain_near rh l r i j wt hθ ht
  obtain ⟨A,hA⟩ := crossJJ_bounded rh i j wt hθ ht.le
  obtain ⟨B,hB⟩ := crossJJ_bounded rh j i wt hθ ht.le
  apply nodes_limit (F := mixedMain l r i j wt θ) (K := 1+A+B)
  · filter_upwards [normMain_poly (midFamily g h) wt θ,normMain_poly g wt θ,normMain_poly h wt θ] with T hm hg hh
    exact ((hm.const_mul 4).sub hg).sub hh
  · filter_upwards [he,hA,hB,hE.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with T he ha hb h1
    intro a b c d hα hβ hγ hd
    let M := mixedMain l r i j wt θ T a b c d
    let X := scaledJJ l r i j wt θ T a b c d
    let Y := scaledJJ r l j i wt θ T a b c d
    have hh : ‖M-(X+Y)‖≤E T := he a b c d hα hβ hγ hd
    have hx : ‖X‖≤A := ha a b c d hα hβ hγ hd l r
    have hy : ‖Y‖≤B := hb a b c d hα hβ hγ hd r l
    have tr : ‖M‖≤‖M-(X+Y)‖+‖X+Y‖ := by simpa only [sub_add_cancel] using norm_add_le (M-(X+Y)) (X+Y)
    change ‖M‖≤1+A+B
    linarith [norm_add_le X Y]
  · intro a b c d ha hb hc hd
    have hx := marked_JJ_tendsto rh l r hl hr i j wt hθ ht.le a b c d ha hb hc hd
    have hy := marked_JJ_tendsto rh r l hr hl j i wt hθ ht.le a b c d ha hb hc hd
    have hh : Tendsto (fun T => mixedMain l r i j wt θ T a b c d-
        (scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d)) atTop (nhds 0) :=
      squeeze_zero_norm' (he.mono fun T h => h a b c d ha hb hc hd) hE
    have Hxy : Tendsto (fun T => scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d) atTop
        (nhds (polarLead l r i j θ wt a b c d)) := hx.add hy
    simpa only [sub_add_cancel,zero_add] using hh.add Hxy
  · filter_upwards [eventually_gt_atTop (0:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with T hT hL
    exact (mixedMain_nodes l r i j wt θ T hT hL).2

#print axioms polarLead_nodes
#print axioms normMain_nodes
end FortyBoxGram.CubicRays
end
