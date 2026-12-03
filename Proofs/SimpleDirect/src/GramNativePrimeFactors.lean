/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalPrimeFactors
import GramMatchingTransfer
open scoped BigOperators Nat
noncomputable section
namespace FortyBoxGram.Series
open Physical

theorem eq4_neg {A B : Taylor} (h : eq4 A B) : eq4 (-A) (-B) := by intro n hn; simp [h n hn]
theorem eq4_sub {A B C D : Taylor} (h : eq4 A B) (g : eq4 C D) : eq4 (A-C) (B-D) := by
  intro n hn; simp only [map_sub,h n hn,g n hn]

theorem common_native (r s : ℕ) : series (common r s)=inCommon (r+s+1) := by
  rw [common,series_atom,PowerSeries.monomial_zero_eq_C]; rfl

theorem left_native (b : ℤ) (r : ℕ) : eq4 (series (leftMark b r)) (inCommon r-shiftJet true b r) := by
  let W := PowerSeries.C (mono 0 (r.factorial:ℚ))
  let J := series (invShift true b (r+1))
  have e : series (leftMark b r)=inCommon r-W*J := by
    simp only [leftMark,series_scale,series_append,show ((0,0,0):Exponents)=0 from rfl,scalar_neg,neg_one_mul,mul_add,mul_neg,scalar_atom,sub_eq_add_neg]
    rfl
  rw [e]; exact eq4_sub (eq4_refl _) (scale_inv true b r)

theorem rightJ_native (b : ℤ) (r : ℕ) : eq4 (series (rightJ b r)) (inCommon r-shiftJet false b r) := by
  let W := PowerSeries.C (mono 0 (r.factorial:ℚ))
  let J := series (invShift false b (r+1))
  have e : series (rightJ b r)=inCommon r-W*J := by
    simp only [rightJ,series_scale,series_append,show ((0,0,0):Exponents)=0 from rfl,scalar_neg,neg_one_mul,mul_add,mul_neg,scalar_atom,sub_eq_add_neg]; rfl
  rw [e]; exact eq4_sub (eq4_refl _) (scale_inv false b r)

theorem rightI_native (a c : ℤ) (r : ℕ) :
    eq4 (series (FortyBoxGram.rightI a c r)) (inCommon r+inRight r-shiftJet false a r-shiftJet false c r) := by
  let W := PowerSeries.C (mono 0 (r.factorial:ℚ))
  let J := fun b => series (invShift false b (r+1))
  have e : series (FortyBoxGram.rightI a c r)=inCommon r+inRight r-W*J a-W*J c := by
    simp only [FortyBoxGram.rightI,series_scale,series_append,show ((0,0,0):Exponents)=0 from rfl,scalar_neg,neg_one_mul,mul_add,mul_neg,scalar_atom,sub_eq_add_neg]; rfl
  rw [e]; exact eq4_sub (eq4_sub (eq4_refl _) (scale_inv false a r)) (scale_inv false c r)

theorem i_matching (ls rs : List ℕ) (a b c : ℤ) :
    eq4 (series (matchings ls rs (leftMark b) (FortyBoxGram.rightI a c)))
      (matchingModel ls rs (physicalLeft (qI a b c)) (physicalRight (qI a b c)) (physicalPair (qI a b c))) := by
  obtain ⟨hL,hR,hC⟩:=i_physical_factors a b c
  apply matching_transfer
  · intro r; rw [hL]; exact left_native b r
  · intro r; rw [hR]; exact rightI_native a c r
  · intro r s; rw [hC,common_native]; exact eq4_refl _

theorem j_matching (ls rs : List ℕ) (a b : ℤ) :
    eq4 (series (matchings ls rs (leftMark b) (rightJ a)))
      (matchingModel ls rs (physicalLeft (qJ b a)) (physicalRight (qJ b a)) (physicalPair (qJ b a))) := by
  obtain ⟨hL,hR,hC⟩:=j_physical_factors a b
  apply matching_transfer
  · intro r; rw [hL]; exact left_native b r
  · intro r; rw [hR]; exact rightJ_native a r
  · intro r s; rw [hC,common_native]; exact eq4_refl _
end FortyBoxGram.Series
end
