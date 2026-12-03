/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical box integrals on the entire sharp reflected half-plane. -/
import MixedRectangleTriangle

noncomputable section
open MeasureTheory
namespace FortyBoxPhysicalWords

def pairIntegrand (c p e q j : ℕ) (x y : ℝ) :=
  (affine c x*x^p)*(affine e y*y^q)*ramp j (x+y)

theorem pairIntegrandContinuous (c p e q n : ℕ) : Continuous (Function.uncurry (pairIntegrand c p e q (n+1))) := by
  change Continuous (fun z : ℝ×ℝ => (affine c z.1*z.1^p)*(affine e z.2*z.2^q)*ramp (n+1) (z.1+z.2))
  have ha := affine_continuous c
  have hb := affine_continuous e
  have hr := ramp_cont n
  fun_prop

theorem translated_affine (c p h : ℕ) (x : ℝ) :
    affine c (endpoint c h+x/40)*(endpoint c h+x/40)^p = translated c p h x := by
  have a : affine c (endpoint c h+x/40) = raw c h x := by
    unfold affine raw endpoint
    split_ifs <;> push_cast <;> ring
  have b : endpoint c h+x/40=(((c/2+h:ℕ):ℝ)+x)/40 := by unfold endpoint; ring
  rw [a,b]; rfl

theorem scaled_pair_tail (c p e q n h l : ℕ) (ha : c/2+h ≤ 40) (hb : e/2+l ≤ 40) :
    (∫ x in endpoint c h..1, ∫ y in endpoint e l..1, pairIntegrand c p e q (n+1) x y) =
      (M40Mixed.twoCorner c p e q (n+1) h l:ℝ) := by
  let a := c/2+h
  let b := e/2+l
  let A := (40:ℝ)-(a:ℝ)
  let B := (40:ℝ)-(b:ℝ)
  let r := 20-(c/2+e/2+h+l)
  let R := (r:ℝ)
  let F := pairIntegrand c p e q (n+1)
  let T := fun x y : ℝ => F (endpoint c h+x/40) (endpoint e l+y/40)
  have hc : Continuous (Function.uncurry T) := (pairIntegrandContinuous c p e q n).comp
    ((continuous_const.add (continuous_fst.div_const _)).prodMk (continuous_const.add (continuous_snd.div_const _)))
  have hra : 0≤R := Nat.cast_nonneg _
  have hrab : (R ≤ A ∧ R ≤ B) ∧ 20-(a:ℝ)-(b:ℝ)≤R := by
    change (((20-(c/2+e/2+h+l):ℕ):ℝ)≤40-(a:ℝ) ∧ ((20-(c/2+e/2+h+l):ℕ):ℝ)≤40-(b:ℝ)) ∧ _
    by_cases hsum : c/2+e/2+h+l≤20
    · dsimp [R,r,A,B,a,b]
      rw [Nat.cast_sub hsum]; push_cast; constructor <;> first | constructor <;> linarith [Nat.cast_nonneg (c/2) (α:=ℝ),Nat.cast_nonneg (e/2) (α:=ℝ),Nat.cast_nonneg h (α:=ℝ),Nat.cast_nonneg l (α:=ℝ)] | linarith
    · have zero : r=0 := Nat.sub_eq_zero_of_le (by omega)
      have ra : (a:ℝ)≤40 := by exact_mod_cast ha
      have rb : (b:ℝ)≤40 := by exact_mod_cast hb
      have hs : 20 ≤ (a:ℝ)+(b:ℝ) := by exact_mod_cast (show 20≤a+b by dsimp [a,b];omega)
      change ((r:ℝ)≤40-(a:ℝ) ∧ (r:ℝ)≤40-(b:ℝ)) ∧ 20-(a:ℝ)-(b:ℝ)≤(r:ℝ)
      rw [zero,Nat.cast_zero]; exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  have va : endpoint c h+A/40=1 := by dsimp [endpoint,A,a]; ring
  have vb : endpoint e l+B/40=1 := by dsimp [endpoint,B,b]; ring
  have scaledIntegral :
      (∫ x in endpoint c h..1, ∫ y in endpoint e l..1, F x y) =
      (∫ x in 0..A, ∫ y in 0..B,T x y)/40^2 := by
    have ex := shift_span (fun x => ∫ y in endpoint e l..1,F x y) (endpoint c h) A
    rw [va] at ex
    rw [ex]
    have ey (x : ℝ) := shift_span (F (endpoint c h+x/40)) (endpoint e l) B
    simp only [vb] at ey
    simp_rw [ey,div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    change (_ * (40:ℝ)⁻¹)*40⁻¹ = _ * (40^2)⁻¹
    ring_nf <;> simp [T,div_eq_mul_inv]
  change (∫ x in endpoint c h..1, ∫ y in endpoint e l..1, F x y) = _
  rw [scaledIntegral,rectangle_triangle hra hrab.1.1 hrab.1.2 T hc]
  · rw [← real_twoCorner]
    change triangle R T/40^2 = triangle R (fun x y => translated c p h x * translated e q l y * ((R-x-y)/20)^(n+1))/40^2
    by_cases hr : r=0
    · simp [triangle,R,hr]
    · have hadd : c/2+e/2+h+l≤20 := by by_contra! hf; exact hr (Nat.sub_eq_zero_of_le hf.le)
      have rk : R=20-(a:ℝ)-(b:ℝ) := by dsimp [R,r,a,b]; rw [Nat.cast_sub hadd]; push_cast; ring
      congr 1
      unfold triangle
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hra] at hx
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (sub_nonneg.mpr hx.2)] at hy
      have inside : endpoint c h+x/40+(endpoint e l+y/40)≤1/2 := by
        change (a:ℝ)/40+x/40+((b:ℝ)/40+y/40)≤1/2; linarith [hy.2,rk]
      have scale : 1-2*(endpoint c h+x/40+(endpoint e l+y/40))=(R-x-y)/20 := by
        change 1-2*((a:ℝ)/40+x/40+((b:ℝ)/40+y/40))=(R-x-y)/20; rw [rk]; ring
      dsimp only [T,F,pairIntegrand]
      rw [ramp,if_pos inside,scale,translated_affine,translated_affine]
  · intro x y hx hy hcut
    have top : 1/2 ≤ endpoint c h+x/40+(endpoint e l+y/40) := by
      change 1/2≤(a:ℝ)/40+x/40+((b:ℝ)/40+y/40)
      linarith [hrab.2]
    by_cases ht : endpoint c h+x/40+(endpoint e l+y/40)≤1/2
    · have he := le_antisymm ht top
      dsimp only [T,F,pairIntegrand]; rw [ramp,if_pos ht,he]; norm_num
    · dsimp only [T,F,pairIntegrand]; rw [ramp,if_neg ht,mul_zero]

theorem physical_trunc_pair (c p e q n : ℕ) (hc : c<80) (he : e<80) :
    (∫ x in left c..right c, ∫ y in left e..right e,pairIntegrand c p e q (n+1) x y) =
      (M40Mixed.trunc [(c,p),(e,q)] (n+1):ℝ) := by
  have ends (a : ℕ) : endpoint a 0=left a ∧ endpoint a 1=right a := by simp [endpoint,left,right]
  rw [← (ends c).1,← (ends c).2,← (ends e).1,← (ends e).2]
  rw [rectangle_difference _ (pairIntegrandContinuous c p e q n) _ _ _ _ 1]
  rw [scaled_pair_tail _ _ _ _ _ _ _ (by omega) (by omega),
    scaled_pair_tail _ _ _ _ _ _ _ (by omega) (by omega),
    scaled_pair_tail _ _ _ _ _ _ _ (by omega) (by omega),
    scaled_pair_tail _ _ _ _ _ _ _ (by omega) (by omega)]
  simp [M40Mixed.trunc]

#print axioms physical_trunc_pair
end FortyBoxPhysicalWords
end
