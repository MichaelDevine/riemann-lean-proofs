-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ReflectedKernelJets

noncomputable section

namespace ZeroMultiplicity.Reflected

/-- Assembly of the six normalized leading residues in Section 4 of the
supplement. The terms correspond in order to the two rows, each of three terms.
The analytic control of the six residue remainders precedes this identity. -/
theorem left_minus_six_residues (P I p J x a : ℂ) (ha : a ≠ 0) :
    (P * (ex (-x) a - x) - p) -
      (P * ex (-x) a / a - ex (-x) a * I - ex (-1) a / a * (P-a*I)
       - p / a + J + ex (-1) a / a * (p-a*J)) =
      kernel P I p J x a := by
  rw [kernel_off_zero _ _ _ _ _ ha]
  field_simp
  ring

/-- Margins before the T^epsilon loss in the four power terms of the
supplement's large-conductor bound. -/
theorem large_conductor_exponents {theta h : ℝ} (ht : theta < 1/2) (hh : h < 1) :
    theta + 1/2 < 1 ∧ theta/2 + 3/4 < 1 ∧ theta/3 + 5/6 < 1 ∧ (1+h)/2 < 1 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem witness_margin :
    min (1 - ((49999/100000 : ℚ) + 1/2))
      (min (1 - ((49999/100000 : ℚ)/2 + 3/4))
        (min (1 - ((49999/100000 : ℚ)/3 + 5/6))
          (1 - (1 + (9999/10000 : ℚ))/2))) = 1/300000 := by
  norm_num

end ZeroMultiplicity.Reflected
