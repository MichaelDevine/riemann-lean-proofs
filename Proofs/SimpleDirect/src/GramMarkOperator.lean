/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramTuplePeel
import GramPhysicalMarks

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram

def divPulse (u : ℕ → ℂ) (n : ℕ) : ℂ := ∑ p ∈ n.primeFactors, u p

def markOp (C u : ℕ → ℂ) (H : ℕ → ℕ → ℂ) (N n : ℕ) : ℂ :=
  divPulse u n * H N n +
    ∑ p ∈ (primeBox N).filter (fun p => ¬p ∣ n),
      u p * (((μ p:ℂ)*C p)*H (N/p) (n*p))

/-- Exact modulus-shift operator for one mark on any existing physical
taper. The prime bound is N = floor(y/n) before and floor(N/p) after. -/
theorem divPulse_transfer (N n : ℕ) (C F u : ℕ → ℂ)
    (hC : ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → C (a*b)=C a*C b) :
    coprimeSum N n C (fun k => F k*divPulse u k) =
      markOp C u (fun M m => coprimeSum M m C F) N n := by
  let I := (Finset.Icc 1 N).filter (fun a => Nat.Coprime a n)
  let S := (primeBox N).filter (fun p => ¬p ∣ n)
  let H := fun a : ℕ => (μ a:ℂ)*C a*F (n*a)
  have hsplit (a : ℕ) (ha : a ∈ I) :
      divPulse u (n*a) = divPulse u n + ∑ p ∈ S, if p ∣ a then u p else 0 := by
    obtain ⟨hb,hg⟩ := Finset.mem_filter.mp ha
    have he : S.filter (fun p => p ∣ a) = a.primeFactors := by
      rw [← filter_primeBox (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2]
      ext p
      simp only [S,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp,_⟩,hd⟩; exact ⟨hp,hd⟩
      · rintro ⟨hp,hd⟩
        have hprime := (Finset.mem_filter.mp hp).2
        have hpn : ¬ p∣n := by
          intro h
          have h1 := Nat.dvd_gcd hd h
          rw [hg.gcd_eq_one] at h1
          exact hprime.ne_one (Nat.eq_one_of_dvd_one h1)
        exact ⟨⟨hp,hpn⟩,hd⟩
    rw [← Finset.sum_filter,he]
    unfold divPulse
    rw [hg.symm.primeFactors_mul,Finset.sum_union hg.symm.disjoint_primeFactors]
  change _ = divPulse u n * coprimeSum N n C F +
    ∑ p ∈ S, u p * (((μ p:ℂ)*C p)*coprimeSum (N/p) (n*p) C F)
  have hin (p : ℕ) (hp : p ∈ S) :
      (∑ a ∈ I, if p ∣ a then H a else 0) =
        ((μ p:ℂ)*C p)*coprimeSum (N/p) (n*p) C F := by
    obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hb).2
    rw [←force_free N n p (hpr.coprime_iff_not_dvd.mpr hd) hpr.pos C F hC]
    unfold I
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hc : Nat.Coprime a n <;> by_cases hpa : p ∣ a <;> simp [hc,hpa,H]
  have ht (a : ℕ) (ha : a ∈ I) :
      (μ a:ℂ)*C a*(F (n*a)*divPulse u (n*a)) =
        divPulse u n*H a + ∑ p ∈ S, u p*(if p ∣ a then H a else 0) := by
    rw [hsplit a ha]
    calc _ = divPulse u n*H a + H a*(∑ p ∈ S, if p ∣ a then u p else 0) := by
               dsimp [H]; ring
         _ = _ := by
               rw [Finset.mul_sum]
               congr 1
               refine Finset.sum_congr rfl fun p _ => ?_
               by_cases hd : p ∣ a <;> simp [hd,mul_comm]
  change (∑ a ∈ I, _) = _
  rw [Finset.sum_congr rfl ht,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [←Finset.mul_sum,hin p hp]

def divPair (u v : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ p ∈ k.primeFactors, u p * ∑ q ∈ k.primeFactors.erase p, v q

theorem divPair_eq (u v : ℕ → ℂ) (k : ℕ) :
    divPair u v k = divPulse u k*divPulse v k - divPulse (fun p => u p*v p) k := by
  unfold divPair divPulse
  rw [eq_sub_iff_add_eq,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [←mul_add,Finset.sum_erase_add _ _ hp]

/-- Both ordered labels are recovered by composition minus the exact
merged prime. This identity works before applying any asymptotic. -/
theorem divPair_transfer (N n : ℕ) (C F u v : ℕ → ℂ)
    (hC : ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → C (a*b)=C a*C b) :
    coprimeSum N n C (fun k => F k*divPair u v k) =
      markOp C u (markOp C v (fun M m => coprimeSum M m C F)) N n -
      markOp C (fun p => u p*v p) (fun M m => coprimeSum M m C F) N n := by
  have hv : (fun M m => coprimeSum M m C (fun k => F k*divPulse v k)) =
       markOp C v (fun M m => coprimeSum M m C F) :=
    funext fun M => funext fun m => divPulse_transfer M m C F v hC
  rw [←hv,←divPulse_transfer N n C (fun k => F k*divPulse v k) u hC,
    ←divPulse_transfer N n C F (fun p => u p*v p) hC]
  unfold coprimeSum
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [divPair_eq]
  ring

end FortyBoxGram
end
