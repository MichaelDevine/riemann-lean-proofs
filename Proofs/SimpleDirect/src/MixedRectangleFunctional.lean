/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Linear evaluation of the actual tensor moments and the shared cutoff term
   on one physical rectangle. -/
import MixedPhysicalPairTrunc

noncomputable section
open MeasureTheory
open scoped ContinuousMap
namespace FortyBoxPhysicalWords

def cell (a : ℕ) (F : ℝ → ℝ) : ℝ := ∫ x in left a..right a, affine a x * F x
def rectangle (a b : ℕ) (F : ℝ×ℝ → ℝ) := cell a (fun x => cell b (fun y => F (x,y)))

theorem cell_add (a : ℕ) {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    cell a (fun x => F x + G x) = cell a F + cell a G := by
  unfold cell
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((affine_continuous _).mul hF |>.intervalIntegrable _ _)
    ((affine_continuous _).mul hG |>.intervalIntegrable _ _)

theorem cell_const_mul (a : ℕ) (k : ℝ) (G : ℝ → ℝ) :
    cell a (fun x => k*G x) = k * cell a G := by
  unfold cell
  simp_rw [mul_left_comm (affine a _) k,intervalIntegral.integral_const_mul]

theorem continuous_cell (b : ℕ) {F : ℝ×ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun x => cell b (fun y=>F (x,y))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((affine_continuous b).comp continuous_snd).mul hF

def rectFunctional (a b : ℕ) : C(ℝ×ℝ,ℝ) →ₗ[ℝ] ℝ where
  toFun F := rectangle a b F
  map_add' F G := by
    change cell a (fun x => cell b (fun y=>F (x,y)+G (x,y))) = _
    have ex (x : ℝ) : cell b (fun y=>F (x,y)+G (x,y)) = cell b (fun y=>F (x,y)) + cell b (fun y=>G (x,y)) :=
      cell_add b (F.continuous.comp (continuous_const.prodMk continuous_id)) (G.continuous.comp (continuous_const.prodMk continuous_id))
    simp_rw [ex]
    apply cell_add a (continuous_cell b F.continuous) (continuous_cell b G.continuous)
  map_smul' k F := by
    change cell a (fun x => cell b (fun y => k * F (x,y))) = k * _
    simp_rw [cell_const_mul]; rfl

def vp (k : ℕ) : C(ℝ,ℝ) := ⟨fun t=>t^k,continuous_id.pow k⟩
def vh (n : ℕ) : C(ℝ,ℝ) := ⟨ramp (n+1),ramp_cont n⟩
def tensor (f g : C(ℝ,ℝ)) : C(ℝ×ℝ,ℝ) :=
  ⟨fun z=>f z.1*g z.2,(f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩
def radial (n : ℕ) : C(ℝ×ℝ,ℝ) :=
  ⟨fun z=>ramp (n+1) (z.1+z.2),(ramp_cont n).comp (continuous_fst.add continuous_snd)⟩

theorem eval_tensor (a b : ℕ) (f g : C(ℝ,ℝ)) :
    rectFunctional a b (tensor f g) = cell a f * cell b g := by
  change cell a (fun x => cell b (fun y=>f x*g y)) = _
  simp_rw [cell_const_mul]
  unfold cell
  simp_rw [← mul_assoc,intervalIntegral.integral_mul_const]

theorem eval_power (a p : ℕ) : cell a (vp p) = (M40Mixed.cm a p:ℝ) := physical_cm a p

theorem eval_ramp (a n : ℕ) : cell a (vh n) = (M40Mixed.trunc [(a,0)] (n+1):ℝ) := by
  simpa only [cell,vh,ContinuousMap.coe_mk,pow_zero,mul_one] using physical_trunc_one a 0 (n+1)

theorem eval_radial (a b n : ℕ) (ha : a<80) (hb : b<80) :
    rectFunctional a b (radial n) = (M40Mixed.trunc [(a,0),(b,0)] (n+1):ℝ) := by
  rw [← physical_trunc_pair _ _ _ _ _ ha hb]
  change (∫ x in left a..right a, affine a x * ∫ y in left b..right b, affine b y*ramp (n+1) (x+y))=_
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  simp [pairIntegrand,mul_assoc]

theorem box_congr {a b : ℕ} {F G : ℝ×ℝ → ℝ} (h : ∀ x y, 0≤x → 0≤y → F (x,y)=G (x,y)) :
    rectangle a b F = rectangle a b G := by
  have hpos {c : ℕ} {x : ℝ} (ht : x∈Set.uIcc (left c) (right c)) : 0≤x := by
    have hab : left c≤right c := by unfold left right; linarith
    rw [Set.uIcc_of_le hab] at ht
    exact (show 0≤left c by unfold left; positivity).trans ht.1
  unfold rectangle cell
  refine intervalIntegral.integral_congr fun x hx => ?_
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  exact congrArg (fun k=>affine b y*k) (h x y (hpos hx) (hpos hy))

#print axioms eval_radial
end FortyBoxPhysicalWords
end
