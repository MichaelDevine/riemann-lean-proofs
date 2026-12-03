/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Full reflected RH mixed-moment identification on the 80 one-letter rows. -/
import MixedPhysicalBin
import MixedPhysicalOneCorner

noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial
open scoped BigOperators
namespace FortyBoxPhysicalWords

theorem ramp_cont (n : ℕ) : Continuous (ramp (n+1)) := by
  unfold ramp
  apply Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
  intro t ht
  change t=1/2 at ht
  rw [ht]; norm_num

theorem table_one (n a : ℕ) :
    (∫ t in left a..right a, affine a t * Dd (X^(n+1)) (M40Mixed.θ:ℝ) 1
      (fun _ => (M40Ordinary.psi:ℝ)*t)) = (M40Mixed.mixed [] (n+1) (.one a):ℝ) := by
  let ψ := (M40Ordinary.psi:ℝ)
  let θ := (M40Mixed.θ:ℝ)
  let j := n+1
  have hψ : 0<ψ := by norm_num [ψ,M40Ordinary.psi]
  have hθ : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have half : θ=ψ/2 := by simp [θ,ψ,M40Mixed.θ]
  let G (i : ℕ) := fun t => affine a t*t^i
  let C (i : ℕ) := fun t => G 0 t*ramp i t
  have gcont (i : ℕ) : Continuous (G i) := (affine_continuous a).mul (continuous_id.pow i)
  have ccont (i : ℕ) : Continuous (C (i+1)) := (gcont 0).mul (ramp_cont i)
  let L : ℝ := (j:ℝ)+1
  have expr (t : ℝ) (ht : 0≤t) : affine a t * Dd (X^j) θ 1 (fun _ => ψ*t) =
    (1/2+θ/L)*G 0 t - (ψ+ψ*θ/L)*G 1 t - (ψ^2/2)*G 2 t -
       (1/2)*C j t - (θ/L)*C (j+1) t := by
    rw [D_one j hθ (mul_nonneg hψ.le ht)]
    have cond : ψ*t≤θ ↔ t≤1/2 := by rw [half]; constructor <;> intro h <;> nlinarith
    have div : ψ*t/θ = 2*t := by rw [half]; field_simp
    rw [div]
    by_cases h : t≤1/2
    · simp only [C,G,ramp,L,if_pos h,if_pos (cond.mpr h),pow_zero,pow_one,mul_one]; ring
    · simp only [C,G,ramp,L,if_neg h,if_neg (mt cond.mp h),pow_zero,pow_one,mul_one]; ring
  have ha : 0≤left a := by unfold left; positivity
  have hb : left a≤right a := by unfold left right; linarith
  have eql := intervalIntegral.integral_congr (μ:=volume) (a:=left a) (b:=right a) (fun t ht =>
    expr t (ha.trans ((Set.uIcc_of_le hb) ▸ ht).1))
  rw [eql]
  have gi (i : ℕ) (x : ℝ) : IntervalIntegrable (fun t=>x*G i t) volume (left a) (right a) :=
    (continuous_const.mul (gcont i)).intervalIntegrable _ _
  have ci (i : ℕ) (x : ℝ) : IntervalIntegrable (fun t=>x*C (i+1) t) volume (left a) (right a) :=
    (continuous_const.mul (ccont i)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((((gi 0 _).sub (gi 1 _)).sub (gi 2 _)).sub (ci n _)) (ci j _),
      intervalIntegral.integral_sub (((gi 0 _).sub (gi 1 _)).sub (gi 2 _)) (ci n _),
      intervalIntegral.integral_sub ((gi 0 _).sub (gi 1 _)) (gi 2 _), intervalIntegral.integral_sub (gi 0 _) (gi 1 _)]
  simp only [intervalIntegral.integral_const_mul,G,C,physical_cm,physical_trunc_one]
  simp only [M40Mixed.mixed,M40Mixed.part,M40Mixed.unm,List.map_nil,List.map_cons,List.prod_nil,
    List.prod_cons,List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd]
  simp [M40Mixed.trunc,L,j,θ,ψ] <;> ring

theorem native_one (rh : RiemannHypothesis) (wt : BHB.Weight) (n a : ℕ)
    (hw : M40Ordinary.Word.one a ∈ M40Ordinary.words) :
    MomentLimit wt.toHeightWeight (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word (.one a)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (M40Mixed.mixed [] (n+1) (.one a):ℝ) := by
  rw [← table_one]; exact physical_bin rh wt n a hw

#print axioms native_one
end FortyBoxPhysicalWords
end
