/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramFreshMask
import GramProfileJoint

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB.MTP
noncomputable section
open Classical
namespace FortyBoxGram

def cutAt (N : ℕ) (A : ℕ → ℂ) (k : ℕ) : ℂ := if k ≤ N then A k else 0

theorem split_totient_peel (N n P : ℕ) (hP : Squarefree P) (a A : ℕ → ℂ) :
    peeledValue N n (qWeight a) (fun k => totRatio k*A k) P =
      totRatio n * primeWeight (fun p => -a p) (freshPart P n) * cutAt N A (n*freshPart P n) := by
  let R := freshPart P n
  have hc : Nat.Coprime n R := (freshPart_facts (n:=n) hP).2.1.symm
  change ((μ R:ℂ)*qWeight a R)*(if n*R ≤ N then totRatio (n*R)*A (n*R) else 0) =
    totRatio n*primeWeight (fun p => -a p) R*(if n*R ≤ N then A (n*R) else 0)
  by_cases h : n*R ≤ N
  · rw [if_pos h,if_pos h,totRatio_mul hc,←freeWeight_sq a (freshPart_squarefree hP n)]
    ring
  · simp [h]

def maskedPayload (N P Q : ℕ) (a q A B : ℕ → ℂ) (D : Finset ℕ) (n : ℕ) : ℂ :=
  let X := maskedFresh P D
  let Y := maskedFresh Q D
  (primeWeight (fun p => -a p) X*primeWeight (fun p => -q p) Y)*
    (cutAt N A (n*X)*cutAt N B (n*Y))

/-- For any two actual marked squarefree products P,Q this is the exact
finite residual arithmetic after all free and shared placements. The
residual modulus avoids every marked prime, including unmatched ones
placed on the same base. Indicators on BOTH arguments are retained. -/
theorem fixed_tuple_outer (N P Q : ℕ) (hP : Squarefree P) (hQ : Squarefree Q)
    (e α ν β : ℂ) (a q A B : ℕ → ℂ) :
    let S := P.primeFactors ∪ Q.primeFactors
    (∑ n ∈ Finset.Icc 1 N, (μ n:ℂ)^2*psiN e α ν β n*
      (peeledValue N n (qWeight a) (fun k => totRatio k*A k) P *
       peeledValue N n (qWeight q) (fun k => totRatio k*B k) Q)) =
      ∑ D ∈ S.powerset, commonWeight e α ν β (carrier D) *
        ∑ m ∈ Finset.Icc 1 (N/carrier D), if avoids S m then commonWeight e α ν β m *
          maskedPayload N P Q a q A B D (carrier D*m) else 0 := by
  let S := P.primeFactors ∪ Q.primeFactors
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h <;> exact Nat.prime_of_mem_primeFactors h
  have hleft : P.primeFactors ⊆ S := Finset.subset_union_left
  have hright : Q.primeFactors ⊆ S := Finset.subset_union_right
  dsimp only
  rw [←incidence_partition S hS N e α ν β (maskedPayload N P Q a q A B)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : (μ n:ℂ)^2*psiN e α ν β n*(totRatio n)^2 = commonWeight e α ν β n := by
    simpa only [totRatio,commonWeight,BHB.MT.SQ.cw,Complex.ofReal_div,Complex.ofReal_natCast]
      using psiN_mul_sq e α ν β n
  rw [split_totient_peel N n P hP,split_totient_peel N n Q hQ,
      freshPart_mask hP S hleft n,freshPart_mask hQ S hright n,←he]
  unfold maskedPayload
  ring

end FortyBoxGram
end
