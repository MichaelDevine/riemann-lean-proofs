/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact reduction of the actual detector Gram to the native four and eight nodes. -/
import GramGammaNativeNodes
import GramPrimeRayCharges
open Complex BHB BHB.MTP
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.CubicRays
open FortyBoxMarked FortyBoxGram.Physical FortyBoxGram.Native

def iNode (l r : Label) (i j : ℕ) (θ : ℝ) (a b c : ℂ) :=
  three a b c (cc (1/1000) 4 (iBeam l r i j θ a b c 0))
    (cc (1/1000) 4 (iBeam l r i j θ (-b) (-a) c (-a-b)))
    (cc (1/1000) 4 (iBeam l r i j θ a (-c) (-b) (-b-c)))

theorem combined_node (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (a b c : ℂ)
    (ha : ‖a+b‖*(1/1000)≤radius) (hb : ‖b‖*(1/1000)≤radius) (hc : ‖c‖*(1/1000)≤radius)
    (hab : a+b≠0) (hbc : b+c≠0) (hac : a≠c) :
    ray (1/1000) (unitPolar l r i j θ) a b c =
      iNode l r i j θ a b c+iNode r l j i θ a b c := by
  let τ : ℝ := 1/1000
  have hτ : 0<τ := by norm_num [τ]
  let F := fun (u v : Label) (m n : ℕ) (z : ℂ) => jjUnit u v m n θ ((a+b)*z) (b*z) (c*z) (b*z)
  have ccOn (u v : Label) (hu : ValidLabel u) (hv : ValidLabel v) (m n : ℕ) :
      ContinuousOn (fun z => z*F u v m n z) (Metric.sphere 0 τ) := by
    let f := fun z => three a b c (iBeam u v m n θ a b c 0 z) (iBeam u v m n θ (-b) (-a) c (-a-b) z)
        (iBeam u v m n θ a (-c) (-b) (-b-c) z)
    have H : Continuous f :=
      (((i_ray_cont u v m n θ a b c 0).const_mul _).add ((i_ray_cont u v m n θ (-b) (-a) c (-a-b)).const_mul _)).add
        ((i_ray_cont u v m n θ a (-c) (-b) (-b-c)).const_mul _)
    exact H.continuousOn.congr (fun z hz => pole_on_circle rh u v hu hv m n hθ ht hτ a b c ha hb hc hab hbc hac z (by simpa using hz))
  have e := ordered_pole_ray rh l r hl hr i j hθ ht hτ a b c ha hb hc hab hbc hac
  have f := ordered_pole_ray rh r l hr hl j i hθ ht hτ a b c ha hb hc hab hbc hac
  change cc τ 3 (fun z => F l r i j z+F r l j i z) = _
  change cc τ 3 (F l r i j) = iNode l r i j θ a b c at e
  change cc τ 3 (F r l j i) = iNode r l j i θ a b c at f
  rw [←e,←f,←cc_succ_mul_id τ 3 (fun z => F l r i j z+F r l j i z)]
  simp_rw [mul_add]
  rw [cc_add hτ 4 (ccOn l r hl hr i j) (ccOn r l hr hl j i),cc_succ_mul_id,cc_succ_mul_id]

theorem native_nodes (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    continuumValue l r i j θ (1/200) =
      (four (nodeJ l r i j θ)+diff (iNode l r i j θ)+diff (iNode r l j i θ)).re := by
  have hh := unitPolar_nodes rh l r hl hr i j wt hθ ht
  have gg := gamma_nodes rh l r hl hr i j hθ (by linarith : θ≤1)
  have hn (a b c : ℕ) (ha : a=1 ∨ a=2) (hb : b=4 ∨ b=5) (hc : c=8 ∨ c=9) :
      ray (1/1000) (unitPolar l r i j θ) (a:ℂ) (b:ℂ) (c:ℂ) =
      iNode l r i j θ a b c+iNode r l j i θ a b c := by
    apply combined_node rh l r hl hr i j hθ ht
    all_goals rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num [radius]
  unfold continuumValue
  rw [sub_eq_add_neg,gg,hh]
  apply congrArg Complex.re
  unfold diff
  have n148 := hn 1 4 8 (by decide) (by decide) (by decide)
  have n149 := hn 1 4 9 (by decide) (by decide) (by decide)
  have n158 := hn 1 5 8 (by decide) (by decide) (by decide)
  have n159 := hn 1 5 9 (by decide) (by decide) (by decide)
  have n248 := hn 2 4 8 (by decide) (by decide) (by decide)
  have n249 := hn 2 4 9 (by decide) (by decide) (by decide)
  have n258 := hn 2 5 8 (by decide) (by decide) (by decide)
  have n259 := hn 2 5 9 (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat,Nat.cast_one] at n148 n149 n158 n159 n248 n249 n258 n259
  rw [n148,n149,n158,n159,n248,n249,n258,n259]
  ring

#print axioms native_nodes
end FortyBoxGram.CubicRays
end
