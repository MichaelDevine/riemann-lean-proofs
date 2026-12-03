/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical evaluation of the ten nodal hats using native prime letters. -/
import FrontierCausalTents

noncomputable section
open Distinct67 FrontierWords
open scoped BigOperators
namespace FrontierCausalTents

def full (ψ T : ℝ) (z : ℂ) (f : ℝ → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T^ψ⌋₊, ((ArithmeticFunction.vonMangoldt n*(ψ⁻¹*f (un T n/ψ))/Real.log T : ℝ):ℂ)*(n:ℂ)^(-z)

theorem eval_full {f : ℝ → ℝ} {l ψ T : ℝ} (hl : l ≤ 1) (hf : ∀ u, l < u → f u = 0)
    (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) : (Letter.J f l).eval ψ T z = full ψ T z f := by
  have hfrac : ψ*l ≤ ψ := by nlinarith only [mul_le_mul_of_nonneg_left hl hψ.le]
  unfold Letter.eval full
  apply Finset.sum_subset (WPA.Icc_floor_mono hT.le hfrac)
  intro n hn hsmall
  have ht := WPA.lt_un_of_not_mem hT (Finset.mem_Icc.mp hn).1 hsmall
  have hu : l < un T n/ψ := by rw [lt_div_iff₀ hψ]; linarith
  simp [hf _ hu]

theorem full_congr {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) {f g : ℝ → ℝ}
    (hf : ∀ u, 0 < u → f u = g u) : full ψ T z f = full ψ T z g := by
  apply Finset.sum_congr rfl
  intro n _
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · simp [hΛ]
  · rw [hf _ (div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ)]

theorem full_linear (ψ T : ℝ) (z : ℂ) (a b : ℝ) (f g : ℝ → ℝ) :
    full ψ T z (fun u => a*f u+b*g u) = (a:ℂ)*full ψ T z f+(b:ℂ)*full ψ T z g := by
  unfold full
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

private theorem letter_full {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (z : ℂ) (c : ℕ) (hc : c < 20) :
    full ψ T z (taper c) = (letter c).eval ψ T z := by
  refine (eval_full (letterRegular hc).2.1 (fun u hu => ?_) hψ hT z).symm
  by_contra hn
  exact hu.not_ge (supports c u hn).2.le

def down (ψ T : ℝ) (z : ℂ) (d : ℕ) : ℂ :=
  (1-(FrontierWords.center d:ℝ):ℂ)*(letter (2*d)).eval ψ T z - (letter (2*d+1)).eval ψ T z

def up (ψ T : ℝ) (z : ℂ) (d : ℕ) : ℂ :=
  ((FrontierWords.center d:ℝ):ℂ)*(letter (2*d)).eval ψ T z + (letter (2*d+1)).eval ψ T z

theorem hat_eval {ψ T : ℝ} (hψ : 0<ψ) (hT : 1<T) (z : ℂ) (d : ℕ) (hd : d<10) :
    (hatLetter 10 d).eval ψ T z =
      down ψ T z d + (if d=0 then 0 else up ψ T z (d-1)) := by
  have reg := (config_letters_regular 10 (by decide)).2.2.2.2.2.2.2.2 d (by omega)
  rw [show (hatLetter 10 d).eval ψ T z=full ψ T z (hat 10 d) from
    eval_full reg.2.1 (fun u hu => by by_contra hn; exact hu.not_ge (reg.2.2.2 u hn).2) hψ hT z]
  have Hdown (j : ℕ) (hj : j<10) : full ψ T z (descending j) = down ψ T z j := by
    have Hp := full_linear ψ T z (1-(FrontierWords.center j:ℝ)) (-1) (taper (2*j)) (taper (2*j+1))
    simp only [neg_one_mul,← sub_eq_add_neg] at Hp
    unfold descending
    rw [Hp,letter_full hψ hT z _ (by omega),letter_full hψ hT z _ (by omega)]
    simp [down,sub_eq_add_neg]
  have Hup (j : ℕ) (hj : j<10) : full ψ T z (ascending j) = up ψ T z j := by
    have Hp := full_linear ψ T z (FrontierWords.center j:ℝ) 1 (taper (2*j)) (taper (2*j+1))
    simp only [one_mul] at Hp
    unfold ascending
    rw [Hp,letter_full hψ hT z _ (by omega),letter_full hψ hT z _ (by omega)]
    simp [up]
  by_cases hd0 : d=0
  · rw [if_pos hd0,add_zero,← Hdown d hd]
    exact full_congr hψ hT z (fun u hu => by simpa only [if_pos hd0,add_zero] using hat_arms d u hu)
  · rw [if_neg hd0,← Hdown d hd,← Hup _ (by omega)]
    have e := full_linear ψ T z 1 1 (descending d) (ascending (d-1))
    simp only [Complex.ofReal_one,one_mul] at e
    rw [← e]
    exact full_congr hψ hT z (fun u hu => by simpa only [if_neg hd0] using hat_arms d u hu)

#print axioms hat_eval
end FrontierCausalTents
end
