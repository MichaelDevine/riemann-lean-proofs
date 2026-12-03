/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Translated, sharply cut one-prime integrals in the finite mixed table. -/
import MixedPhysicalCells

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxPhysicalWords

/-- The rational simplex is the actual local integral even at a zero cutoff. -/
theorem real_simplex_one (i j cut : ℕ) :
    (∫ x in (0:ℝ)..(cut:ℝ), (((cut:ℝ)-x)/20)^j * x^i)/40 =
      (M40Mixed.simplex 1 i 0 j cut:ℝ) := by
  by_cases hc : cut=0
  · subst cut; simp [M40Mixed.simplex]
  have e (x : ℝ) : (((cut:ℝ)-x)/20)^j * x^i =
      (20^j:ℝ)⁻¹ * ((((cut:ℝ)-x)^j)*x^i) := by rw [div_pow]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,FortyBoxMixedMoments.beta_integral]
  simp [M40Mixed.simplex,hc,M40Mixed.fact] <;> ring

theorem real_oneCorner (c p j h : ℕ) :
    (∫ x in (0:ℝ)..((20-(c/2+h):ℕ):ℝ), raw c h x *
      ((((c/2+h:ℕ):ℝ)+x)/40)^p * (((((20-(c/2+h):ℕ):ℝ))-x)/20)^j)/40 =
        (M40Mixed.oneCorner c p j h:ℝ) := by
  let cut := 20-(c/2+h)
  simp_rw [← mono_expansion,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [Finset.sum_div]
  simp only [M40Mixed.oneCorner,cast_list_range,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have e (x : ℝ) : (M40Mixed.mono c p h i:ℝ)*x^i * (((cut:ℝ)-x)/20)^j =
      (M40Mixed.mono c p h i:ℝ) * ((((cut:ℝ)-x)/20)^j * x^i) := by ring
  change (∫ x in 0..(cut:ℝ), (M40Mixed.mono c p h i:ℝ)*x^i * (((cut:ℝ)-x)/20)^j)/40 = _
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, ← real_simplex_one i j cut]
  ring

def endpoint (c h : ℕ) : ℝ := ((c/2+h:ℕ):ℝ)/40

/-- The untruncated powers beyond a translated endpoint have exactly the
tabulated signed-vertex value after clipping at the physical half-band. -/
theorem tail_corner (c p j h : ℕ) :
    (∫ t in endpoint c h..(max (endpoint c h) (1/2:ℝ)),
        affine c t*t^p*(1-2*t)^j) = (M40Mixed.oneCorner c p j h:ℝ) := by
  let b := c/2+h
  let cut := 20-b
  by_cases hb : b ≤ 20
  · have H : endpoint c h ≤ 1/2 := by
      change (b:ℝ)/40 ≤ 1/2
      have g : (b:ℝ)≤20 := by exact_mod_cast hb
      linarith
    rw [max_eq_right H,← real_oneCorner]
    have hc : (cut:ℝ) = 20-(b:ℝ) := by dsimp [cut]; rw [Nat.cast_sub hb]; norm_num
    let f := fun t : ℝ => affine c t*t^p*(1-2*t)^j
    have changeVar := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=(cut:ℝ)) f
        (c:=(1/40:ℝ)) (by norm_num) (endpoint c h)
    have top : (1/40:ℝ)*(cut:ℝ)+endpoint c h = 1/2 := by rw [hc]; dsimp [endpoint,b]; ring
    simp only [mul_zero,zero_add,top,smul_eq_mul] at changeVar
    have ef (x : ℝ) : raw c h x * (((b:ℝ)+x)/40)^p * (((cut:ℝ)-x)/20)^j =
        f ((1/40)*x+endpoint c h) := by
      have ev : ((b:ℝ)+x)/40 = (1/40)*x+endpoint c h := by dsimp [endpoint,b]; ring
      have ea : raw c h x = affine c ((1/40)*x+endpoint c h) := by
        dsimp [raw,affine,endpoint]; split_ifs <;> push_cast <;> ring
      have ed : ((cut:ℝ)-x)/20 = 1-2*((1/40)*x+endpoint c h) := by rw [hc]; dsimp [endpoint,b]; ring
      rw [ev,ea,ed]
    change (∫ t in endpoint c h..(1/2:ℝ), f t) =
      (∫ x in 0..(cut:ℝ), raw c h x*(((b:ℝ)+x)/40)^p*(((cut:ℝ)-x)/20)^j)/40
    simp_rw [ef]; rw [changeVar]; ring
  · have hn : 20 ≤ b := by omega
    have H : 1/2 ≤ endpoint c h := by
      change 1/2 ≤ (b:ℝ)/40
      have g : 20≤(b:ℝ) := by exact_mod_cast hn
      linarith
    rw [max_eq_left H,intervalIntegral.integral_same,← real_oneCorner]
    have e : 20-(c/2+h)=0 := Nat.sub_eq_zero_of_le hn
    simp [e]

def ramp (j : ℕ) (x : ℝ) : ℝ := if x ≤ 1/2 then (1-2*x)^j else 0

theorem physical_trunc_one (c p j : ℕ) :
    (∫ t in left c..right c, affine c t*t^p*ramp j t) =
        (M40Mixed.trunc [(c,p)] j:ℝ) := by
  let F := fun t : ℝ => affine c t*t^p*(1-2*t)^j
  have hF : Continuous F := ((affine_continuous c).mul (continuous_id.pow p)).mul (by fun_prop)
  have h0 : endpoint c 0 = left c := by simp [endpoint,left]
  have h1 : endpoint c 1 = right c := by simp [endpoint,right]
  have b := tail_corner c p j 0
  have e := tail_corner c p j 1
  rw [h0] at b
  rw [h1] at e
  change _ = ((M40Mixed.oneCorner c p j 0-M40Mixed.oneCorner c p j 1 : ℚ):ℝ)
  rw [Rat.cast_sub,← b,← e]
  have hab : left c ≤ right c := by unfold left right; linarith
  by_cases hi : right c ≤ 1/2
  · rw [max_eq_right (hab.trans hi),max_eq_right hi,← intervalIntegral.integral_add_adjacent_intervals
        (b:=right c) (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    rw [add_sub_cancel_right]
    apply intervalIntegral.integral_congr
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    change affine c t*t^p*(if t≤1/2 then (1-2*t)^j else 0) = affine c t*t^p*(1-2*t)^j
    rw [if_pos (ht.2.trans hi)]
  · have g : 20 ≤ c/2 := by
      by_contra! h
      have hn : ((c/2:ℕ):ℝ)+1≤20 := by exact_mod_cast (show c/2+1≤20 by omega)
      exact hi (by unfold right; linarith)
    have hlo : 1/2 ≤ left c := by
      unfold left
      have hn : (20:ℝ)≤(c/2:ℕ) := by exact_mod_cast g
      linarith
    rw [max_eq_left hlo,max_eq_left (hlo.trans hab),intervalIntegral.integral_same,intervalIntegral.integral_same,
      sub_self,intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [ramp,if_neg (not_le.mpr (hlo.trans_lt ht.1)),mul_zero]

#print axioms physical_trunc_one
end FortyBoxPhysicalWords
end
