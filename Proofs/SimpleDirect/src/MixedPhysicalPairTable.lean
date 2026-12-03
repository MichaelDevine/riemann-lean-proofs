/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Rational identification of every physical unmarked word cross, including
   the complete family of two-letter rectangles. -/
import MixedPhysicalPairBin
import MixedRectangleFunctional

noncomputable section
open MeasureTheory Distinct67 Polynomial Distinct67.WPD.MMAux
open scoped ContinuousMap
namespace FortyBoxPhysicalWords

theorem Pc_native (n : ℕ) {ψ : ℝ} (hψ : 0<ψ) {x : ℝ} (hx : 0≤x) :
    Pc (X^(n+1)) (ψ/2) (ψ*x) = ramp (n+1) x := by
  have hθ : 0<ψ/2 := by positivity
  rw [← Pc_eq (P:=X^(n+1)) (by simp) hθ (mul_nonneg hψ.le hx)]
  have cond : ψ*x≤ψ/2 ↔ x≤1/2 := by constructor <;> intro h <;> nlinarith
  have H : ψ*x/(ψ/2)=2*x := by field_simp
  unfold ramp Ptilde
  simp only [ite_and,if_pos (mul_nonneg hψ.le hx),Polynomial.eval_pow,Polynomial.eval_X,H,cond]

/-- Inclusion and exclusion of the two shared prime indices. The last two
radial terms use the full two-coordinate triangle. All other terms factor. -/
def pairExpansion (n : ℕ) (ψ θ : ℝ) : C(ℝ×ℝ,ℝ) :=
  let v := θ/((n+1:ℕ)+1:ℝ)
  (1/2+v) • tensor (vp 0) (vp 0) -
  (ψ+ψ*v) • (tensor (vp 1) (vp 0) + tensor (vp 0) (vp 1)) +
  ψ^2 • (tensor (vp 1) (vp 1) - (1/2:ℝ) • (tensor (vp 2) (vp 0) + tensor (vp 0) (vp 2))) -
  ((1/2:ℝ) • tensor (vh n) (vp 0) - ψ • tensor (vh n) (vp 1) - (ψ^2/2) • tensor (vh n) (vp 2) +
   v • (tensor (vh (n+1)) (vp 0) - ψ • tensor (vh (n+1)) (vp 1))) -
  ((1/2:ℝ) • tensor (vp 0) (vh n) - ψ • tensor (vp 1) (vh n) - (ψ^2/2) • tensor (vp 2) (vh n) +
   v • (tensor (vp 0) (vh (n+1)) - ψ • tensor (vp 1) (vh (n+1)))) +
  ((1/2:ℝ) • radial n + v • radial (n+1))

theorem pairExpansion_eq (n : ℕ) {ψ : ℝ} (hψ : 0<ψ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Dpair (n+1) (ψ/2) (ψ*x) (ψ*y) = (pairExpansion n ψ (ψ/2)) (x,y) := by
  have hzero (j : ℕ) : Pc (X^(j+1)) (ψ/2) 0=1 := by
    simp [Pc,show 0≤ψ/2 by positivity]
  unfold Dpair Dblock pairExpansion
  rw [← mul_add ψ x y]
  simp only [hzero,Pc_native n hψ hx,Pc_native n hψ hy,Pc_native n hψ (add_nonneg hx hy),
    Pc_native (n+1) hψ hx,Pc_native (n+1) hψ hy,Pc_native (n+1) hψ (add_nonneg hx hy),
    ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    tensor,vp,vh,radial,ContinuousMap.coe_mk,pow_zero,pow_one,Nat.cast_add,Nat.cast_one]
  ring

theorem table_pair (n a b : ℕ) (ha : a<80) (hb : b<80) :
    (∫ x in left a..right a, affine a x * ∫ y in left b..right b, affine b y *
        Dpair (n+1) (M40Mixed.θ:ℝ) ((M40Ordinary.psi:ℝ)*x) ((M40Ordinary.psi:ℝ)*y)) =
      (M40Mixed.mixed [] (n+1) (.two a b):ℝ) := by
  let ψ := (M40Ordinary.psi:ℝ)
  let θ := (M40Mixed.θ:ℝ)
  have half : θ=ψ/2 := by simp [θ,ψ,M40Mixed.θ]
  have hψ : 0<ψ := by norm_num [ψ,M40Ordinary.psi]
  change rectangle a b (fun z=>Dpair (n+1) θ (ψ*z.1) (ψ*z.2)) = _
  have phys : rectangle a b (fun z=>Dpair (n+1) θ (ψ*z.1) (ψ*z.2)) =
      rectFunctional a b (pairExpansion n ψ θ) := by
    apply box_congr
    intro x y hx hy
    rw [half]
    exact pairExpansion_eq n hψ x y hx hy
  rw [phys]
  simp only [pairExpansion,map_add,map_sub,map_smul,smul_eq_mul,eval_tensor,eval_power,eval_ramp,
    eval_radial _ _ _ ha hb]
  simp [M40Mixed.mixed,M40Mixed.part,M40Mixed.unm,M40Mixed.trunc,ψ,θ]
  ring_nf <;> simp

theorem native_pair (rh : RiemannHypothesis) (wt : BHB.Weight) (a b n : ℕ)
    (hw : M40Ordinary.Word.two a b ∈ M40Ordinary.words) :
    MomentLimit wt.toHeightWeight (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word (.two a b)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (M40Mixed.mixed [] (n+1) (.two a b):ℝ) := by
  have h := listedValid hw
  obtain ⟨ha,hb,hsize⟩ : a<80 ∧ b<80 ∧ a/2+b/2+2≤40 := of_decide_eq_true h
  rw [← table_pair _ _ _ ha hb]; exact physical_pair rh wt a b n hw

theorem all_native (rh : RiemannHypothesis) (wt : BHB.Weight) (w : M40Ordinary.Word)
    (hw : w∈M40Ordinary.words) (n : ℕ) :
    MomentLimit wt.toHeightWeight (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word w).eval (M40Ordinary.psi:ℝ) T z)).re)
      (M40Mixed.mixed [] (n+1) w:ℝ) := by
  cases w with
  | empty => simpa [word,Word.eval] using FortyBoxMarked.Mixed.unit_monomial rh wt n
  | one a => exact native_one rh wt n a hw
  | two a b => exact native_pair rh wt a b n hw

#print axioms all_native
end FortyBoxPhysicalWords
end
