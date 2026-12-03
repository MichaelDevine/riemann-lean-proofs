/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramFreshMask
import GramPrimeLocalLimit

open scoped BigOperators Nat Real
noncomputable section
open Classical
namespace FortyBoxGram

theorem carrier_squarefree {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) : Squarefree (carrier D) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij => ?_)
    fun i hi => (hD i hi).prime.squarefree
  simp only [Function.onFun,←Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hD i hi) (hD j hj)).mpr hij

private theorem primeWeight_over {S V : Finset ℕ} (hV : V ⊆ S)
    (hpr : ∀ p ∈ V, p.Prime) (a : ℕ → ℂ) :
    primeWeight a (carrier V) = ∏ p ∈ S, if p ∈ V then a p/((p:ℂ)-1) else 1 := by
  have he : S.filter (· ∈ V) = V := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hV h,h⟩⟩
  unfold primeWeight
  rw [show (carrier V).primeFactors=V from Nat.primeFactors_prod hpr,←Finset.prod_filter,he]

def primeRole (D A B : Finset ℕ) (p : ℕ) : PrimeRole :=
  if p ∈ D then .shared else if p ∈ A then
    (if p ∈ B then .bothFree else .freeLeft) else .freeRight

/-- The entire fixed-tuple Euler prefactor equals 1/p times one
physical phase coefficient per distinct prime. Every cross collision
outside the shared modulus carries an additional factor 1/(p-1). -/
theorem pattern_euler_product (P Q : ℕ) (D : Finset ℕ) (hD : D ⊆ P.primeFactors ∪ Q.primeFactors)
    (e α ν β : ℂ) (a q : ℕ → ℂ) :
    let S := P.primeFactors ∪ Q.primeFactors
    commonWeight e α ν β (carrier D) * primeWeight a (maskedFresh P D) * primeWeight q (maskedFresh Q D) =
    ∏ p ∈ S, localExact (1/((p:ℝ)-1)) (BHB.MTP.tfac e α ν β p) (a p) (q p)
      (primeRole D P.primeFactors Q.primeFactors p)/(p:ℂ) := by
  let A := P.primeFactors
  let B := Q.primeFactors
  let S := A ∪ B
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h <;> exact Nat.prime_of_mem_primeFactors h
  have hd (p : ℕ) (hp : p ∈ D) := hs p (hD hp)
  have ha : A \ D ⊆ S := (Finset.sdiff_subset).trans Finset.subset_union_left
  have hb : B \ D ⊆ S := (Finset.sdiff_subset).trans Finset.subset_union_right
  dsimp only
  rw [commonWeight_sq e α ν β (carrier_squarefree hd),primeWeight_over hD hd]
  change _ * primeWeight a (carrier (A \ D)) * primeWeight q (carrier (B \ D)) = _
  rw [primeWeight_over ha (fun p hp => hs p (ha hp)),
    primeWeight_over hb (fun p hp => hs p (hb hp)),←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have he := localFactor_euler (hs p hp) (BHB.MTP.tfac e α ν β p) (a p) (q p)
  dsimp only at he
  change _ = localExact _ _ _ _ (primeRole D A B p)/_
  by_cases hpd : p ∈ D
  · simpa [hpd,primeRole] using he.1.symm
  · by_cases hpa : p ∈ A
    · by_cases hpb : p ∈ B
      · simpa [hpd,hpa,hpb,primeRole] using he.2.2.2.symm
      · simpa [hpd,hpa,hpb,primeRole] using he.2.1.symm
    · have hpb : p ∈ B := (Finset.mem_union.mp hp).resolve_left hpa
      simpa [hpd,hpa,hpb,primeRole] using he.2.2.1.symm

end FortyBoxGram
end
