/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Remove the three physical pole denominators before coefficient extraction. -/
import GramPhysicalUnitRays
import GramContinuousRays
noncomputable section
open Filter Topology Complex BHB.MTP
open scoped BigOperators
namespace FortyBoxGram.CubicRays
open FortyBoxMarked FortyBoxGram.Native FortyBoxGram.Physical

def iBeam (l r : Label) (i j : ℕ) (θ : ℝ) (a b c k z : ℂ) :=
  exp (k*z) * Ishape l r i j θ (a*z) (b*z) (c*z)

def three (a b c x y w : ℂ) :=
  b/((a+b)*(b+c))*x + (-a)/((-(a+b))*(c-a))*y + (-c)/((-(b+c))*(a-c))*w

private theorem scale_three (a b c z x y w : ℂ) (hz : z≠0) :
    z*three (a*z) (b*z) (c*z) x y w = three a b c x y w := by
  unfold three
  simp only [←add_mul,←sub_mul,←neg_mul]
  have e (p q s : ℂ) : z*((p*z)/((q*z)*(s*z)))=p/(q*s) := by
    rw [show q*z*(s*z)=(q*s)*(z*z) by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    calc
      _ = (p*(q*s)⁻¹)*((z*z⁻¹)*(z*z⁻¹)) := by ring
      _ = _ := by simp [hz]
  simp only [mul_add]
  linear_combination (norm := ring) x*(e b (a+b) (b+c)) + y*(e (-a) (-(a+b)) (c-a)) + w*(e (-c) (-(b+c)) (a-c))

theorem pole_on_circle (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ τ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (hτ : 0<τ) (a b c : ℂ)
    (ha : ‖a+b‖*τ ≤ radius) (hb : ‖b‖*τ ≤ radius) (hc : ‖c‖*τ ≤ radius)
    (hab : a+b≠0) (hbc : b+c≠0) (hac : a≠c)
    (z : ℂ) (hnorm : ‖z‖=τ) :
    z * jjUnit l r i j θ ((a+b)*z) (b*z) (c*z) (b*z) =
      three a b c (iBeam l r i j θ a b c 0 z) (iBeam l r i j θ (-b) (-a) c (-a-b) z)
        (iBeam l r i j θ a (-c) (-b) (-b-c) z) := by
  let A := iBeam l r i j θ a b c 0
  let B := iBeam l r i j θ (-b) (-a) c (-a-b)
  let C := iBeam l r i j θ a (-c) (-b) (-b-c)
  have hz : z≠0 := by intro e; subst z; simp at hnorm; linarith
  have ha' : ‖a*z+b*z‖≤radius := by simpa only [←add_mul,norm_mul,hnorm] using ha
  have hb' : ‖b*z‖≤radius := by rwa [norm_mul,hnorm]
  have hc' : ‖c*z‖≤radius := by rwa [norm_mul,hnorm]
  have e := jjUnit_three_shapes rh l r hl hr i j hθ ht (a*z) (b*z) (c*z) ha' hb' hc'
    (by rw [←add_mul]; exact mul_ne_zero hab hz) (by rw [←add_mul]; exact mul_ne_zero hbc hz)
    (by intro he; apply hac; apply mul_right_cancel₀ hz; linear_combination he)
  rw [add_mul,e]
  convert scale_three a b c z (A z) (B z) (C z) hz using 1 <;>
    simp only [three,A,B,C,iBeam,zero_mul,exp_zero,one_mul,neg_mul,sub_mul]

theorem ordered_pole_ray (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ τ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (hτ : 0<τ) (a b c : ℂ)
    (ha : ‖a+b‖*τ ≤ radius) (hb : ‖b‖*τ ≤ radius) (hc : ‖c‖*τ ≤ radius)
    (hab : a+b≠0) (hbc : b+c≠0) (hac : a≠c) :
    ray τ (jjUnit l r i j θ) a b c =
      three a b c (cc τ 4 (iBeam l r i j θ a b c 0))
        (cc τ 4 (iBeam l r i j θ (-b) (-a) c (-a-b)))
        (cc τ 4 (iBeam l r i j θ a (-c) (-b) (-b-c))) := by
  let A := iBeam l r i j θ a b c 0
  let B := iBeam l r i j θ (-b) (-a) c (-a-b)
  let C := iBeam l r i j θ a (-c) (-b) (-b-c)
  have hA : Continuous A := i_ray_cont _ _ _ _ _ _ _ _ _
  have hB : Continuous B := i_ray_cont _ _ _ _ _ _ _ _ _
  have hC : Continuous C := i_ray_cont _ _ _ _ _ _ _ _ _
  unfold ray
  rw [←cc_succ_mul_id τ 3]
  calc
    _ = cc τ 4 (fun z => three a b c (A z) (B z) (C z)) := by
      apply cc_congr hτ.le
      intro z hnorm
      exact pole_on_circle rh l r hl hr i j hθ ht hτ a b c ha hb hc hab hbc hac z hnorm
    _ = _ := by
      unfold three
      let X := b/((a+b)*(b+c))
      let Y := (-a)/((-(a+b))*(c-a))
      let Z := (-c)/((-(b+c))*(a-c))
      change cc τ 4 (fun z => X*A z+Y*B z+Z*C z) = X*cc τ 4 A+Y*cc τ 4 B+Z*cc τ 4 C
      rw [cc_add hτ 4 (f:=fun z => X*A z + Y*B z) (g:=fun z => Z*C z)
        ((hA.const_mul X).add (hB.const_mul Y)).continuousOn (hC.const_mul Z).continuousOn,
        cc_add hτ 4 (f:=fun z => X*A z) (g:=fun z => Y*B z)
        (hA.const_mul X).continuousOn (hB.const_mul Y).continuousOn]
      simp only [cc_const_mul,A,B,C]

#print axioms ordered_pole_ray
end FortyBoxGram.CubicRays
end
