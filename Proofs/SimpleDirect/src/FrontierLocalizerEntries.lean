/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The ten-bin causal matrix on the actual prime polynomials. -/
import FrontierBoxKernel

noncomputable section
open MeasureTheory Distinct67 FrontierCausalTents FrontierBoxKernel
open scoped BigOperators
namespace FrontierLocalizerEntries

theorem positive_overlap (i j : Fin 10) {u : ℝ} (hu : 0 < u) :
    100*overlap i j u = if j ≤ i then 10*hat 10 (i.val-j.val) u else 0 := by
  rw [overlap_tent]
  by_cases hij : j ≤ i
  · rw [if_pos hij]
    have h : ((i.val - j.val : ℕ) : ℝ) = (i:ℝ)-j := Nat.cast_sub hij
    by_cases he : i.val - j.val = 0
    · have he' : (i:ℝ)-(j:ℝ)=0 := by rw [←h,he]; norm_num
      rw [he',he]
      simp only [hat,ite_true,Nat.cast_ofNat,sub_zero,abs_of_pos (by positivity : 0<10*u)]
      by_cases hle : u ≤ 1/10
      · rw [if_pos ⟨hu,hle⟩,max_eq_right (by linarith)]
      · rw [if_neg (fun h => hle h.2),max_eq_left (by linarith)]
    · simp only [hat,he,ite_false,h,Nat.cast_ofNat]
  · have hn : i.val+1 ≤ j.val := by change ¬j.val ≤ i.val at hij; omega
    have hr : (i:ℝ)+1 ≤ j := by exact_mod_cast hn
    rw [if_neg hij, abs_of_nonneg (by linarith),max_eq_left (by linarith),mul_zero]

private theorem at_zero (i j : Fin 10) :
    100*overlap i j 0 = if i=j then 10 else 0 := by
  rw [overlap_tent]
  by_cases he : i=j
  · subst i; norm_num
  · rw [if_neg he]
    have hi : i.val ≠ j.val := fun h => he (Fin.ext h)
    rcases lt_or_gt_of_ne hi with h|h
    · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
      rw [abs_of_nonneg (by linarith),max_eq_left (by linarith),mul_zero]
    · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      rw [abs_of_nonpos (by linarith),max_eq_left (by linarith),mul_zero]

theorem gram (ψ : ℝ) (i j : Fin 10) :
    100*Gmat win ψ i j = if i=j then (10:ℂ)/ψ else 0 := by
  change 100*((ψ⁻¹:ℂ)*∫ z, (win i).g z * star ((win j).g (z-(0:ℝ)/ψ))) = _
  rw [zero_div,overlap_eq]
  have h := congrArg Complex.ofReal (at_zero i j)
  by_cases he : i=j <;> simp only [he,ite_true,ite_false,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero] at h ⊢ <;>
    linear_combination (ψ:ℂ)⁻¹*h

theorem centering (i j : Fin 10) : 100*ccStar win i j = 1 := by
  change 100 * (cvec win i * star (cvec win j)) = _
  rw [area,area]
  norm_num

private theorem phi_one (i j : Fin 10) (u : ℝ) : phiW win 1 i j u = (overlap i j u:ℂ) := by
  simp only [phiW,Complex.ofReal_one,inv_one,one_mul,div_one,overlap_eq]

theorem prime_entry (i j : Fin 10) {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 1 < T) (z : ℂ) :
    100*Jwin win ψ T i j z = if j ≤ i then 10*(down ψ T z (i.val-j.val) +
      (if i.val - j.val = 0 then 0 else up ψ T z (i.val-j.val-1))) else 0 := by
  rw [Jwin_eq_letter_aux win i j (fun u => by rw [phi_one]; rfl) hψ hψ1 hT]
  have ident : (Letter.J (fun u => if 0 < u then (phiW win 1 i j u).re else 0) 1).eval ψ T z =
      full ψ T z (fun u => if 0 < u then overlap i j u else 0) := by
    simp only [phi_one,Complex.ofReal_re,Letter.eval,mul_one,full]
  rw [ident]
  by_cases hij : j ≤ i
  · rw [if_pos hij,←hat_eval hψ hT z _ (by have := i.isLt; omega)]
    have reg := (config_letters_regular 10 (by decide)).2.2.2.2.2.2.2.2 (i.val-j.val) (by have := i.isLt; omega)
    rw [show (hatLetter 10 (i.val-j.val)).eval ψ T z=full ψ T z (hat 10 (i.val-j.val)) from
      eval_full reg.2.1 (fun u hu => by by_contra hn; exact hu.not_ge (reg.2.2.2 u hn).2) hψ hT z]
    unfold full
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hΛ : ArithmeticFunction.vonMangoldt n=0
    · simp [hΛ]
    · have hu := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
      simp only [if_pos hu]
      have he := congrArg Complex.ofReal (positive_overlap i j hu)
      simp only [if_pos hij,Complex.ofReal_mul,Complex.ofReal_ofNat] at he
      push_cast
      linear_combination ((ArithmeticFunction.vonMangoldt n:ℂ)*(ψ:ℂ)⁻¹/(Real.log T:ℂ)*(n:ℂ)^(-z))*he
  · rw [if_neg hij]
    unfold full
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hΛ : ArithmeticFunction.vonMangoldt n=0
    · simp [hΛ]
    · have hu := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
      have he := positive_overlap i j hu
      rw [if_neg hij] at he
      have hz : overlap i j (un T n / ψ)=0 := by linarith
      simp [hu,hz]

#print axioms prime_entry
#print axioms gram
end FrontierLocalizerEntries
end
