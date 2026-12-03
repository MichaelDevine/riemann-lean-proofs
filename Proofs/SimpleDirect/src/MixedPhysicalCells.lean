/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Actual scalar bin integrals for the rational translated polynomials. -/
import MixedPhysicalWords
import MixedBetaIntegral

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxPhysicalWords

def baseQ (c p h i : ℕ) : ℚ :=
  if i ≤ p then (p.choose i:ℚ)*(((c/2+h:ℕ):ℚ))^(p-i)/(40:ℚ)^p else 0

def raw (c h : ℕ) (x : ℝ) : ℝ :=
  if c%2=0 then 1 else (h:ℝ)-(M40Ordinary.center (c/2):ℝ)+x

theorem cast_list_range (f : ℕ → ℚ) (N : ℕ) :
    (((List.range N).map f).sum:ℝ) = ∑ i ∈ Finset.range N, (f i:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem base_expansion (c p h : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (p+1), (baseQ c p h i:ℝ)*x^i) =
      (((c/2+h:ℕ):ℝ)+x)^p/40^p := by
  rw [add_comm _ x,add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤p := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi
  simp only [baseQ,if_pos hi',Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat]
  ring

/-- Both the constant and the centered linear letters use this same polynomial,
also after either of the two endpoint translations. -/
theorem mono_expansion (c p h : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (p+2), (M40Mixed.mono c p h i:ℝ)*x^i) =
      raw c h x * ((((c/2+h:ℕ):ℝ)+x)/40)^p := by
  have hb : baseQ c p h (p+1) = 0 := by simp [baseQ]
  have hsum : (∑ i ∈ Finset.range (p+2), (baseQ c p h i:ℝ)*x^i) =
      (((c/2+h:ℕ):ℝ)+x)^p/40^p := by
    rw [Finset.sum_range_succ, hb]; simp [base_expansion]
  by_cases hc : c%2=0
  · simpa [M40Mixed.mono,raw,hc,baseQ,div_pow] using hsum
  · have split : ∀ i, (M40Mixed.mono c p h i:ℝ)*x^i =
        ((h:ℝ)-(M40Ordinary.center (c/2):ℝ))*((baseQ c p h i:ℝ)*x^i) +
        (if i=0 then 0 else (baseQ c p h (i-1):ℝ)*x^i) := by
      intro i
      change ((if c%2=0 then baseQ c p h i else
        ((h:ℚ)-M40Ordinary.center (c/2))*baseQ c p h i+
          (if i=0 then 0 else baseQ c p h (i-1)):ℚ):ℝ)*x^i = _
      rw [if_neg hc]
      by_cases hi : i=0 <;> simp [hi] <;> ring
    simp_rw [split]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hsum,Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero,if_false,Nat.add_succ_sub_one,Nat.add_zero,ite_true,add_zero,pow_succ]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,base_expansion]
    simp [raw,hc,div_pow]
    ring

theorem rescale_cell (c : ℕ) (f : ℝ → ℝ) :
    (∫ t in left c..right c, f t) =
      (∫ x in (0:ℝ)..1, f ((((c/2:ℕ):ℝ)+x)/40))/40 := by
  have h := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=1) f
    (c:=(1/40:ℝ)) (by norm_num) (left c)
  have e : (fun x : ℝ => (((c/2:ℕ):ℝ)+x)/40) = fun x => (1/40:ℝ)*x + left c := by
    funext x; unfold left; ring
  simp_rw [congrFun e]
  rw [h]
  have upper : (1/40:ℝ)+left c = right c := by unfold left right; ring
  simp only [mul_zero,zero_add,mul_one,upper,smul_eq_mul]
  ring

theorem affine_rescale (c : ℕ) (x : ℝ) :
    affine c ((((c/2:ℕ):ℝ)+x)/40) = raw c 0 x := by
  unfold affine raw
  split_ifs <;> ring

/-- The finite table's cm integrates the actual affine taper times the requested
power of the relative spectral position. This holds at every letter and power. -/
theorem physical_cm (c p : ℕ) :
    (∫ t in left c..right c, affine c t * t^p) = (M40Mixed.cm c p:ℝ) := by
  rw [rescale_cell]
  simp only [affine_rescale]
  have hx (x : ℝ) := mono_expansion c p 0 x
  simp only [Nat.add_zero] at hx
  simp_rw [← hx]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  simp only [M40Mixed.cm,Rat.cast_div,Rat.cast_ofNat,cast_list_range,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms physical_cm
end FortyBoxPhysicalWords
end
