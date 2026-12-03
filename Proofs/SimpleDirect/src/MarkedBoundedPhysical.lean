/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0. The coefficient bound follows the proof of
   abs_bcoef_le_one in Kristian Muri Knausgård's public Lean source
   knausgard-rh-localised-simple-71338 (Apache-2.0). -/
import MarkedLabel
import MarkedTraceTransport

noncomputable section
namespace FortyBoxMarked

def monomialCoeff (label : Label) (j : ℕ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) *
    (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T))^j *
    label.weight (Real.log T) k

theorem abs_monomialCoeff_le_one (label : Label) (j : ℕ) {θ T : ℝ}
    (hθ : 0 < θ) (ht : θ ≤ 1) (hT : 1 < T) {k : ℕ} (hk : k ∈ BHB.Krange θ T) :
    |monomialCoeff label j θ T k| ≤ 1 := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hT0 : 0 < T := by linarith
  have hky := BHB.Red.le_of_mem_Krange hT0.le hk
  have hy : 0 < Real.log (T ^ θ) := Real.log_pos (Real.one_lt_rpow hT hθ)
  have hL : 0 < Real.log T := Real.log_pos hT
  have hc : Real.log k / Real.log T ≤ θ := by
    rw [div_le_iff₀ hL, ← Real.log_rpow hT0]
    exact Real.log_le_log hk0 hky
  have hx : 0 ≤ Real.log (T^θ / k) / Real.log (T^θ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hk0).mpr hky)) hy.le
  have hx' : Real.log (T^θ / k) / Real.log (T^θ) ≤ 1 := by
    rw [div_le_one hy]
    exact Real.log_le_log (by positivity) (div_le_self (by positivity) hk1')
  obtain ⟨hw,hw'⟩ := label.weight_unit hL hk1 hc ht
  have hm : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  unfold monomialCoeff BHB.ymol
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx _), abs_of_nonneg hw]
  have h1 := mul_le_mul hm (pow_le_one₀ hx hx' (n := j)) (pow_nonneg hx j) zero_le_one
  simpa only [one_mul] using mul_le_mul h1 hw' hw (by norm_num : (0:ℝ) ≤ 1 * 1)

/-- The cleanup outside admissible parameters is immaterial to every fixed
physical height limit, and supplies the transport's global boundedness field. -/
def traceFamily (l : Label) (j : ℕ) : FortyBoxTrace.Family where
  coeff θ T k := if 0 < θ ∧ θ ≤ 1 ∧ 1 < T then monomialCoeff l j θ T k else 0
  bounded := by
    intro θ T k hk
    split_ifs with h
    · exact abs_monomialCoeff_le_one l j h.1 h.2.1 h.2.2 hk
    · norm_num

theorem traceFamily_coeff (l : Label) (j : ℕ) {θ T : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1)
    (hT : 1 < T) (k : ℕ) :
    (traceFamily l j).coeff θ T k = monomialCoeff l j θ T k := by
  simp [traceFamily, hθ, ht, hT]

end FortyBoxMarked
end
