/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramIncidenceEuler

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram

def carrier (D : Finset ℕ) : ℕ := ∏ p ∈ D, p
def sharedMask (S : Finset ℕ) (n : ℕ) := S.filter (fun p => p ∣ n)
def avoids (S : Finset ℕ) (m : ℕ) := ∀ p ∈ S, ¬p ∣ m

theorem carrier_pos {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) :
    0 < carrier D := Finset.prod_pos fun p hp => (hD p hp).pos

theorem dvd_carrier {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ carrier D ↔ p ∈ D := by
  have he : (carrier D).primeFactors = D := Nat.primeFactors_prod hD
  constructor
  · intro h
    rw [←he]
    exact Nat.mem_primeFactors.mpr ⟨hp,h,(carrier_pos hD).ne'⟩
  · intro h
    exact Nat.dvd_of_mem_primeFactors (by rwa [he])

private theorem carrier_coprime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {m : ℕ} (hm : avoids S m) (D : Finset ℕ) (hD : D ⊆ S) : Nat.Coprime (carrier D) m := by
  induction D using Finset.induction_on with
  | empty => simp [carrier]
  | insert p D hpd ih =>
    have hsub : D ⊆ S := fun q hq => hD (Finset.mem_insert_of_mem hq)
    have hpS := hD (Finset.mem_insert_self p D)
    rw [carrier,Finset.prod_insert hpd,Nat.coprime_mul_iff_left]
    exact ⟨(hS p hpS).coprime_iff_not_dvd.mpr (hm p hpS),ih hsub⟩

theorem mask_iff {S D : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hD : D ⊆ S)
    {n : ℕ} (hn : Squarefree n) :
    sharedMask S n = D ↔ carrier D ∣ n ∧ avoids S (n/carrier D) := by
  have hpr (p : ℕ) (hp : p ∈ D) := hS p (hD hp)
  constructor
  · intro h
    have hs : D ⊆ n.primeFactors := by
      intro p hp
      have hmask : p ∈ sharedMask S n := h ▸ hp
      exact Nat.mem_primeFactors.mpr ⟨hpr p hp,(Finset.mem_filter.mp hmask).2,hn.ne_zero⟩
    have hdiv : carrier D ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd n)
    have hf := Nat.mul_div_cancel' hdiv
    have hc := Nat.coprime_of_squarefree_mul (show Squarefree (carrier D*(n/carrier D)) by rwa [hf])
    refine ⟨hdiv,?_⟩
    intro p hp hpm
    have hpn : p∣n := hpm.trans (Nat.div_dvd_of_dvd hdiv)
    have hpd : p ∈ D := by rw [←h]; exact Finset.mem_filter.mpr ⟨hp,hpn⟩
    have hd' := (dvd_carrier hpr (hS p hp)).mpr hpd
    have h1 := Nat.dvd_gcd hd' hpm
    rw [hc.gcd_eq_one] at h1
    exact (hS p hp).ne_one (Nat.eq_one_of_dvd_one h1)
  · rintro ⟨hd,hm⟩
    have hf := Nat.mul_div_cancel' hd
    ext p
    change (p ∈ S.filter (fun t => t∣n)) ↔ p ∈ D
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hpn⟩
      have hy : p ∣ carrier D*(n/carrier D) := by rw [hf]; exact hpn
      exact (dvd_carrier hpr (hS p hp)).mp (((hS p hp).dvd_mul.mp hy).resolve_right (hm p hp))
    · intro hp
      exact ⟨hD hp,((dvd_carrier hpr (hpr p hp)).mpr hp).trans hd⟩

open Classical in
/-- Reindex the full common divisor sum at a fixed tuple of marked
primes. The free-prime and shared-prime profiles may depend arbitrarily
on the mask. Every remaining modulus avoids the entire set of marks. -/
theorem incidence_partition (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ)
    (e α ν β : ℂ) (F : Finset ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, commonWeight e α ν β n * F (sharedMask S n) n) =
      ∑ D ∈ S.powerset, commonWeight e α ν β (carrier D) *
        ∑ m ∈ Finset.Icc 1 (N/carrier D), if avoids S m
          then commonWeight e α ν β m * F D (carrier D*m) else 0 := by
  classical
  let c := commonWeight e α ν β
  let I := Finset.Icc 1 N
  have hmaps : ∀ n ∈ I, sharedMask S n ∈ S.powerset :=
    fun n _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hsub := Finset.mem_powerset.mp hD
  have hd := carrier_pos (fun p hp => hS p (hsub hp))
  let f := fun n : ℕ => if avoids S (n/carrier D) then c n * F D n else 0
  have hreduce : (∑ n ∈ I.filter (fun n => sharedMask S n=D), c n*F (sharedMask S n) n)
      = ∑ n ∈ I, if carrier D∣n then f n else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Squarefree n
    · by_cases hg : sharedMask S n=D
      · obtain ⟨hv,hm⟩ := (mask_iff hS hsub hn).mp hg
        simp [f,hg,hv,hm]
      · by_cases hv : carrier D ∣ n
        · have hm : ¬avoids S (n/carrier D) := fun hm => hg ((mask_iff hS hsub hn).mpr ⟨hv,hm⟩)
          simp [f,hg,hv,hm]
        · simp [f,hg,hv]
    · have hz : c n=0 := by simp [c,commonWeight,BHB.MT.SQ.cw_eq_zero hn]
      simp [f,hz]
  rw [hreduce,DG.sum_multiples f N hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [f]
  rw [Nat.mul_div_cancel_left m hd]
  by_cases hm : avoids S m
  · rw [if_pos hm,if_pos hm]
    change commonWeight e α ν β (carrier D*m)*_ = _
    rw [commonWeight_mul _ _ _ _ (carrier_coprime hS hm D hsub)]; ring
  · simp [hm]

end FortyBoxGram
end
