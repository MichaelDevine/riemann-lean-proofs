/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMarkError

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked

def logPulse (L : ℝ) (r : ℕ) (p : ℕ) : ℂ := ((xp L p)^(r+1):ℝ)
def phaseCoeff (C : ℕ → ℂ) (p : ℕ) : ℂ := (μ p:ℂ)*(p:ℂ)*C p
def cutSum (y : ℝ) (C F : ℕ → ℂ) (n : ℕ) := coprimeSum ⌊y/n⌋₊ n C F

theorem logPulse_eq (L : ℝ) (r n : ℕ) :
    divPulse (logPulse L r) n = ((Label.one r).weight L n:ℂ) := by
  simp only [divPulse,Label.weight,logPulse,Complex.ofReal_sum]

theorem logPair_eq (L : ℝ) (r s n : ℕ) :
    divPair (logPulse L r) (logPulse L s) n = ((Label.two r s).weight L n:ℂ) := by
  simp only [divPair,Label.weight,twoMark,logPulse,Complex.ofReal_sum,Complex.ofReal_mul]

theorem cut_one_mark (y L : ℝ) (r : ℕ) (C F : ℕ → ℂ)
    (hC : ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → C (a*b)=C a*C b) :
    cutSum y C (fun k => F k*((Label.one r).weight L k:ℂ)) =
      heightMark y L r (phaseCoeff C) (cutSum y C F) := by
  funext n
  change coprimeSum ⌊y/n⌋₊ n C (fun k => F k*((Label.one r).weight L k:ℂ)) = _
  simp_rw [←logPulse_eq]
  rw [divPulse_transfer _ _ _ _ _ hC]
  unfold markOp heightMark
  rw [logPulse_eq]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hfloor : ⌊y/n⌋₊/p = ⌊y/((n*p:ℕ):ℝ)⌋₊ := by
    rw [Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.div_div_eq_div_mul]
  simp only [cutSum,hfloor,logPulse,phaseCoeff,Complex.ofReal_div,Complex.ofReal_natCast]
  field_simp [Nat.cast_ne_zero.mpr hpr.ne_zero]

theorem physical_cut_two (y L : ℝ) (r s : ℕ) (C F : ℕ → ℂ)
    (hC : ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → C (a*b)=C a*C b) (n : ℕ) :
    cutSum y C (fun k => F k*((Label.two r s).weight L k:ℂ)) n =
      heightMark y L r (phaseCoeff C)
        (heightMark y L s (phaseCoeff C) (cutSum y C F)) n -
      heightMark y L (r+s+1) (phaseCoeff C) (cutSum y C F) n := by
  have hmerge : (fun p => logPulse L r p*logPulse L s p) = logPulse L (r+s+1) := by
    funext p
    simp only [logPulse,← Complex.ofReal_mul,←pow_add]
    congr 2 <;> omega
  have he (k : ℕ) : ((Label.two r s).weight L k:ℂ) =
      ((Label.one r).weight L k:ℂ)*((Label.one s).weight L k:ℂ) -
      ((Label.one (r+s+1)).weight L k:ℂ) := by
    rw [←logPair_eq,divPair_eq,hmerge]
    simp only [logPulse_eq]
  rw [←cut_one_mark y L s C F hC,
      ←cut_one_mark y L r C (fun k => F k * ((Label.one s).weight L k:ℂ)) hC,
      ←cut_one_mark y L (r+s+1) C F hC]
  unfold cutSum coprimeSum
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [he]
  ring

end FortyBoxGram
end
