/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramShiftSeries
open scoped BigOperators Nat
noncomputable section
namespace FortyBoxGram.Series
open Physical

theorem mono_neg (e : Exponents) (c : ℚ) : mono e (-c) = -mono e c := by
  apply eq_neg_of_add_eq_zero_left; rw [←mono_add,neg_add_cancel,mono_zero]
theorem mono_sub (e : Exponents) (c d : ℚ) : mono e (c-d)=mono e c-mono e d := by
  rw [sub_eq_add_neg,mono_add,mono_neg,sub_eq_add_neg]

private theorem pulse_shared (P : PrimeRole → ℕ → ℚ) (r : ℕ)
    (h : ∀ n,P .shared n=if n=0 then 1 else 0) : pulseSeries P .shared r=inCommon r := by
  apply PowerSeries.ext; intro n
  cases n <;> simp [pulseSeries,inCommon,PowerSeries.coeff_C,roleKey,h,mono_zero]

private theorem pulse_zero (P : PrimeRole → ℕ → ℚ) (r : ℕ) (h : ∀ n,P .bothFree n=0) :
    pulseSeries P .bothFree r=0 := by
  apply PowerSeries.ext; intro n; simp [pulseSeries,h,mono_zero]

private theorem pulse_minus (P : PrimeRole → ℕ → ℚ) (r : ℕ) (left : Bool) (b : ℤ)
    (h : ∀ n,P (if left then .freeLeft else .freeRight) n= -qExp (-(b:ℚ)) n) :
    pulseSeries P (if left then .freeLeft else .freeRight) r = -shiftJet left b r := by
  apply PowerSeries.ext; intro n
  rw [pulseSeries,shiftJet,map_neg,PowerSeries.coeff_mk,PowerSeries.coeff_mk,h]
  cases left <;> simp only [Bool.false_eq_true,if_false,if_true,roleKey,axial,neg_mul,mono_neg,shiftMass] <;>
    rw [mul_comm (qExp _ _) _]

private theorem pulse_rightI (a b c : ℤ) (r : ℕ) :
    pulseSeries (qI a b c) .freeRight r=inRight r-shiftJet false a r-shiftJet false c r := by
  apply PowerSeries.ext; intro n
  simp only [pulseSeries,inRight,shiftJet,map_sub,PowerSeries.coeff_C,PowerSeries.coeff_mk,qI,
    shiftMass,roleKey,axial,Bool.false_eq_true,ite_false,sub_mul,mono_sub]
  by_cases hn : n=0
  · subst n; simp [qExp,mono_zero]
  · simp only [hn,ite_false,zero_mul,mono_zero,zero_sub]
    rw [mul_comm (qExp _ _) _,mul_comm (qExp _ _) _]

theorem i_physical_factors (a b c : ℤ) :
    (∀ r,physicalLeft (qI a b c) r=inCommon r-shiftJet true b r) ∧
    (∀ r,physicalRight (qI a b c) r=inCommon r+inRight r-shiftJet false a r-shiftJet false c r) ∧
    (∀ r s,physicalPair (qI a b c) r s=inCommon (r+s+1)) := by
  have sh r := pulse_shared (qI a b c) r (fun _ => rfl)
  refine ⟨fun r => ?_,fun r => ?_,fun r s => ?_⟩
  · rw [physicalLeft,sh,show pulseSeries (qI a b c) .freeLeft r= -shiftJet true b r from pulse_minus (qI a b c) r true b (fun _ => rfl),sub_eq_add_neg]
  · rw [physicalRight,sh,pulse_rightI]; abel
  · rw [physicalPair,sh,pulse_zero _ _ (fun _ => rfl),add_zero]

theorem j_physical_factors (a b : ℤ) :
    (∀ r,physicalLeft (qJ b a) r=inCommon r-shiftJet true b r) ∧
    (∀ r,physicalRight (qJ b a) r=inCommon r-shiftJet false a r) ∧
    (∀ r s,physicalPair (qJ b a) r s=inCommon (r+s+1)) := by
  have sh r := pulse_shared (qJ b a) r (fun _ => rfl)
  refine ⟨fun r => ?_,fun r => ?_,fun r s => ?_⟩
  · rw [physicalLeft,sh,show pulseSeries (qJ b a) .freeLeft r= -shiftJet true b r from pulse_minus (qJ b a) r true b (fun _ => rfl),sub_eq_add_neg]
  · rw [physicalRight,sh,show pulseSeries (qJ b a) .freeRight r= -shiftJet false a r from pulse_minus (qJ b a) r false a (fun _ => rfl),sub_eq_add_neg]
  · rw [physicalPair,sh,pulse_zero _ _ (fun _ => rfl),add_zero]
end FortyBoxGram.Series
end
