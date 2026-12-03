/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramIncidencePartition
import GramTuplePeel

open scoped BigOperators
noncomputable section
namespace FortyBoxGram

theorem freshPart_dvd (P n : ℕ) : freshPart P n ∣ P :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left P n)

theorem freshPart_squarefree {P : ℕ} (hP : Squarefree P) (n : ℕ) :
    Squarefree (freshPart P n) := hP.squarefree_of_dvd (freshPart_dvd P n)

/-- Each mark occurs on the fresh modulus precisely when it was absent
from the common modulus. This applies to arbitrary powers in the latter. -/
theorem freshPart_primeFactors {P : ℕ} (hP : Squarefree P) (n : ℕ) :
    (freshPart P n).primeFactors = P.primeFactors.filter (fun p => ¬p ∣ n) := by
  let R := freshPart P n
  have hc := (freshPart_facts (n:=n) hP).2.1
  have hR : R ≠ 0 := (freshPart_facts (n:=n) hP).1.ne'
  have fac : (P.gcd n)*R = P := Nat.mul_div_cancel' (Nat.gcd_dvd_left P n)
  ext p
  rw [Finset.mem_filter]
  constructor
  · intro hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨Nat.mem_primeFactors.mpr ⟨hpr,hdiv.trans (freshPart_dvd P n),hP.ne_zero⟩,?_⟩
    intro hpn
    have h1 := Nat.dvd_gcd hdiv hpn
    rw [hc.gcd_eq_one] at h1
    exact hpr.ne_one (Nat.eq_one_of_dvd_one h1)
  · rintro ⟨hp,ha⟩
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hdiv' : p ∣ (P.gcd n)*R := by rwa [fac]
    exact Nat.mem_primeFactors.mpr ⟨hpr,(hpr.dvd_mul.mp hdiv').resolve_left
      (fun h => ha (h.trans (Nat.gcd_dvd_right P n))),hR⟩

def maskedFresh (P : ℕ) (D : Finset ℕ) := carrier (P.primeFactors \ D)

theorem freshPart_mask {P : ℕ} (hP : Squarefree P) (S : Finset ℕ) (hsub : P.primeFactors ⊆ S)
    (n : ℕ) : freshPart P n = maskedFresh P (sharedMask S n) := by
  have hset : P.primeFactors.filter (fun p => ¬p ∣ n) =
      P.primeFactors \ sharedMask S n := by
    ext p
    change (p ∈ P.primeFactors.filter (fun q => ¬q ∣ n)) ↔ p ∈ P.primeFactors \ sharedMask S n
    rw [Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hp,hn⟩
      exact ⟨hp,fun h => hn (Finset.mem_filter.mp h).2⟩
    · rintro ⟨hp,hn⟩
      exact ⟨hp,fun h => hn (Finset.mem_filter.mpr ⟨hsub hp,h⟩)⟩
  change freshPart P n = ∏ p ∈ P.primeFactors \ sharedMask S n, p
  rw [←hset,←freshPart_primeFactors hP n,Nat.prod_primeFactors_of_squarefree (freshPart_squarefree hP n)]

end FortyBoxGram
end
