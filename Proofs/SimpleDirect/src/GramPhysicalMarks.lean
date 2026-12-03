/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramLCMPeel
import MarkedPrimeSplitting

open scoped BigOperators
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked

def primeBox (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime

theorem filter_primeBox {k N : ℕ} (hk : 0 < k) (hN : k ≤ N) :
    (primeBox N).filter (· ∣ k) = k.primeFactors := by
  ext p
  simp only [primeBox, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨_,hp⟩,hpk⟩
    exact ⟨hp,hpk,hk.ne'⟩
  · rintro ⟨hp,hpk,_⟩
    exact ⟨⟨⟨hp.one_le,(Nat.le_of_dvd hk hpk).trans hN⟩,hp⟩,hpk⟩

theorem single_divisorMark {N k : ℕ} (hk : 0 < k) (hN : k ≤ N) (L : ℝ) (r : ℕ) :
    divisorMark (primeBox N) id (fun p => (xp L p)^(r+1)) k = (Label.one r).weight L k := by
  unfold divisorMark Label.weight
  simp only [id_eq]
  rw [← Finset.sum_filter,filter_primeBox hk hN]

theorem pair_divisorMark {N k : ℕ} (hk : 0 < k) (hN : k ≤ N) (L : ℝ) (r s : ℕ) :
    divisorMark ((primeBox N) ×ˢ (primeBox N)) (fun z => z.1.lcm z.2)
        (fun z => if z.1 = z.2 then 0 else (xp L z.1)^(r+1) * (xp L z.2)^(s+1)) k =
       (Label.two r s).weight L k := by
  classical
  let S := primeBox N
  let f := fun p => (xp L p)^(r+1)
  let g := fun q => (xp L q)^(s+1)
  have hinner (p : ℕ) :
      ∑ q ∈ S, (if q ∣ k then (if p = q then 0 else f p*g q) else 0) =
        f p * ∑ q ∈ (S.filter (· ∣ k)).erase p, g q := by
    have he : (S.filter (· ∣ k)).erase p = (S.filter (· ∣ k)).filter (fun q => q ≠ p) := by
      ext q
      simp [and_comm]
    rw [he]
    simp only [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p=q
    · subst q
      by_cases hd : p ∣ k <;> simp [hd]
    · by_cases hd : q ∣ k <;> simp [hd,h, Ne.symm h]
  change (∑ z ∈ S ×ˢ S, if z.1.lcm z.2 ∣ k then
    (if z.1 = z.2 then 0 else f z.1 * g z.2) else 0) =
      ∑ p ∈ k.primeFactors, f p * ∑ q ∈ k.primeFactors.erase p, g q
  rw [Finset.sum_product, ← filter_primeBox hk hN]
  change _ = ∑ p ∈ S.filter (· ∣ k), f p * ∑ q ∈ (S.filter (· ∣ k)).erase p, g q
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpk : p ∣ k
  · simp only [Nat.lcm_dvd_iff, hpk, true_and, if_true]
    exact hinner p
  · simp [Nat.lcm_dvd_iff, hpk]

end FortyBoxGram
end
