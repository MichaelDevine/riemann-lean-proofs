/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The public main term `MM T x a` for `x` the coprime part of (mollifier) x (forward prime
   polynomial) and `a` a coefficient array on the primes (a conjugated prime polynomial).
   `MM` is written as finite sums, regrouped by the conjugated prime `p`, the forward prime `q`
   and the mollifier index `m`. The Ramanujan coefficient vanishes unless the reduced index has at
   most two primes, so for `q ≠ p` the mollifier index is `1`, a prime `t`, `p` or `p t`, and for
   `q = p` the inner sum is the main term of the mollifier alone restricted to `m` coprime to `p`.
   Elementary; no analysis. -/
import ShortMixedSquarefree
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- The public main term as a finite double sum. -/
theorem MM_eq_sum {T : ℝ} {x a : ℕ → ℝ} {Sx Sa : Finset ℕ} (hx : ∀ k, x k ≠ 0 → k ∈ Sx)
    (ha : ∀ n, a n ≠ 0 → n ∈ Sa) :
    WPD.MM T x a = (Real.log T)⁻¹ ^ 2 * ∑ n ∈ Sa, a n / n * ∑ k ∈ Sx, x k * WPD.ckn T k n := by
  have hin : ∀ k, ∑' n : ℕ, x k * a n / n * WPD.ckn T k n =
      ∑ n ∈ Sa, x k * a n / n * WPD.ckn T k n := by
    intro k
    refine tsum_eq_sum fun n hn => ?_
    have : a n = 0 := by
      by_contra h
      exact hn (ha n h)
    simp [this]
  have hout : ∑' k : ℕ, ∑ n ∈ Sa, x k * a n / n * WPD.ckn T k n =
      ∑ k ∈ Sx, ∑ n ∈ Sa, x k * a n / n * WPD.ckn T k n := by
    refine tsum_eq_sum fun k hk => ?_
    have : x k = 0 := by
      by_contra h
      exact hk (hx k h)
    simp [this]
  unfold WPD.MM
  simp_rw [hin]
  rw [hout, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A sum of the coprime part against any function, regrouped by the two factors. -/
theorem coefSf_sum_pair {θ R T : ℝ} (hT : 1 ≤ T) (b a : ℕ → ℝ) (c : ℕ → ℝ) :
    ∑ n ∈ Krange (θ + R) T, coefSf θ R T b a n * c n =
      ∑ m ∈ Krange R T, a m *
        ∑ k ∈ Krange θ T, (if Nat.Coprime k m then b k * c (k * m) else 0) := by
  set s := (Krange θ T ×ˢ Krange R T).filter (fun x => Nat.Coprime x.1 x.2) with hs
  have hmaps : ∀ x ∈ s, x.1 * x.2 ∈ Krange (θ + R) T := fun x hx =>
    mul_mem_Krange hT (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  have h1 : ∀ n ∈ Krange (θ + R) T, coefSf θ R T b a n * c n =
      ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), b x.1 * a x.2 * c (x.1 * x.2) := by
    intro n _
    have hfil : (Krange θ T ×ˢ Krange R T).filter
        (fun x => x.1 * x.2 = n ∧ Nat.Coprime x.1 x.2) = s.filter (fun x => x.1 * x.2 = n) := by
      ext x; simp only [hs, Finset.mem_filter]; tauto
    unfold coefSf
    rw [hfil, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to hmaps (fun x => b x.1 * a x.2 * c (x.1 * x.2)),
    hs, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Nat.Coprime k m
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h, mul_zero]

/-- A sum over a set containing `1` of a function that vanishes off `1` and the primes. -/
theorem sum_one_or_prime (S : Finset ℕ) (h1 : 1 ∈ S) (g : ℕ → ℝ)
    (hg : ∀ m ∈ S, m ≠ 1 → ¬ m.Prime → g m = 0) :
    ∑ m ∈ S, g m = g 1 + ∑ t ∈ S.filter Nat.Prime, g t := by
  rw [← Finset.add_sum_erase _ _ h1]
  congr 1
  rw [Finset.sum_filter, ← Finset.sum_erase S (a := 1) (f := fun m => if m.Prime then g m else 0)
    (by simp [Nat.not_prime_one])]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hmS⟩ := Finset.mem_erase.mp hm
  by_cases hp : m.Prime
  · rw [if_pos hp]
  · rw [if_neg hp]
    exact hg m hmS hm1 hp

theorem ckn_coprime (T : ℝ) {k n : ℕ} (h : Nat.Coprime k n) : WPD.ckn T k n = cexp T k n := by
  rw [ckn_eq, Nat.Coprime.gcd_eq_one h, Nat.div_one, Nat.div_one]

theorem cexp_prime_gen (T : ℝ) {q : ℕ} (hq : q.Prime) (n : ℕ) :
    cexp T q n = c2 q * (Real.log n - Real.log T + Real.log q / 2) := by
  unfold cexp c2
  rw [if_neg hq.ne_one, if_pos hq]

theorem cexp_two_primes_gen (T : ℝ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n : ℕ) : cexp T (p * q) n = c2 p * c2 q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hne1 : p * q ≠ 1 := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hnp : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
  have hsq : Squarefree (p * q) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hp.prime.squarefree, hq.prime.squarefree⟩
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    rfl
  unfold cexp
  rw [if_neg hne1, if_neg hnp, if_pos ⟨hsq, by rw [hpf, Finset.card_pair hpq]⟩, hpf,
    Finset.prod_pair hpq]
  rfl

theorem card_mul_prime {m q : ℕ} (hq : q.Prime) (hc : Nat.Coprime m q) :
    (m * q).primeFactors.card = m.primeFactors.card + 1 := by
  rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    hq.primeFactors, Finset.card_singleton]

/-- A squarefree `m ≥ 1` coprime to a prime `q` with `cexp T (m q) n ≠ 0` is `1` or a prime. -/
theorem one_or_prime_of_cexp {T : ℝ} {m q n : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m) (hq : q.Prime)
    (hc : Nat.Coprime m q) (h : cexp T (m * q) n ≠ 0) : m = 1 ∨ m.Prime := by
  have hcard := (cexp_support h).2
  rw [card_mul_prime hq hc] at hcard
  rcases Nat.lt_or_ge m.primeFactors.card 1 with h1 | h1
  · exact Or.inl (eq_one_of_card_zero hm (by omega))
  · exact Or.inr (prime_of_card_one hsq (by omega))

/-! ### The inner sum over the mollifier index -/

/-- Inner sum over the mollifier index for a forward prime `q` and a conjugated prime `p`. -/
def innerG (θ T : ℝ) (b : ℕ → ℝ) (p q : ℕ) : ℝ :=
  ∑ m ∈ Krange θ T, (if Nat.Coprime m q then b m * WPD.ckn T (m * q) p else 0)

theorem innerG_diag (θ T : ℝ) (b : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    innerG θ T b p p =
      ∑ m ∈ Krange θ T, (if Nat.Coprime m p then b m * cexp T m 1 else 0) := by
  unfold innerG
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : Nat.Coprime m p
  · rw [if_pos h, if_pos h]
    congr 1
    have := ckn_mul T (g := p) (k' := m) (m := 1) hp.pos (Nat.coprime_one_right m)
    rwa [mul_one, mul_comm] at this
  · rw [if_neg h, if_neg h]

theorem innerG_off {θ T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b : ℕ → ℝ)
    (hbsq : ∀ k, b k ≠ 0 → Squarefree k) (hbsupp : ∀ k, b k ≠ 0 → k ∈ Krange θ T) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p) :
    innerG θ T b p q = c2 q * (b 1 * (Real.log p - Real.log T + Real.log q / 2) +
      (∑ t ∈ (Krange θ T).filter Nat.Prime, if t = p ∨ t = q then 0 else b t * c2 t) +
      b p * (Real.log q / 2 - Real.log T) +
      ∑ t ∈ (Krange θ T).filter Nat.Prime, if t = q then 0 else b (p * t) * c2 t) := by
  have h1mem := one_mem_Krange hT hθ
  have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hpq)
  have hcqp : Nat.Coprime q p := hcpq.symm
  set g : ℕ → ℝ := fun m => if Nat.Coprime m q then b m * WPD.ckn T (m * q) p else 0 with hg
  have hsplit : innerG θ T b p q = (∑ m ∈ Krange θ T, (if ¬ p ∣ m then g m else 0)) +
      ∑ m ∈ Krange θ T, (if p ∣ m then g m else 0) := by
    unfold innerG
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : p ∣ m
    · rw [if_neg (not_not.mpr h), if_pos h, zero_add]
    · rw [if_pos h, if_neg h, add_zero]
  -- part I: `p` does not divide the mollifier index
  have hI : (∑ m ∈ Krange θ T, (if ¬ p ∣ m then g m else 0)) =
      c2 q * (b 1 * (Real.log p - Real.log T + Real.log q / 2)) +
        c2 q * ∑ t ∈ (Krange θ T).filter Nat.Prime, (if t = p ∨ t = q then 0 else b t * c2 t) := by
    rw [sum_one_or_prime (Krange θ T) h1mem]
    · congr 1
      · have hp1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
        rw [if_pos hp1, hg]
        simp only []
        rw [if_pos (Nat.coprime_one_left q), one_mul, ckn_coprime T hcqp, cexp_prime_gen T hq]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htp := (Finset.mem_filter.mp ht).2
        by_cases h1 : t = p
        · rw [if_neg (not_not.mpr (h1 ▸ dvd_rfl)), if_pos (Or.inl h1), mul_zero]
        · have hpt : ¬ p ∣ t := fun h => h1 ((Nat.prime_dvd_prime_iff_eq hp htp).mp h).symm
          rw [if_pos hpt, hg]
          simp only []
          by_cases h2 : t = q
          · rw [if_neg (by rw [h2, Nat.coprime_self]; exact hq.ne_one), if_pos (Or.inr h2),
              mul_zero]
          · have hctq : Nat.Coprime t q := (Nat.coprime_primes htp hq).mpr h2
            have hctp : Nat.Coprime t p := (Nat.coprime_primes htp hp).mpr h1
            rw [if_pos hctq, if_neg (by tauto), ckn_coprime T (Nat.Coprime.mul_left hctp hcqp),
              cexp_two_primes_gen T htp hq h2]
            ring
    · intro m hm hm1 hmp
      by_cases hd : p ∣ m
      · rw [if_neg (not_not.mpr hd)]
      · rw [if_pos hd, hg]
        simp only []
        by_cases hc : Nat.Coprime m q
        · rw [if_pos hc]
          by_contra hne
          have hb := hbsq m (left_ne_zero_of_mul hne)
          have hck := right_ne_zero_of_mul hne
          have hcmp : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd).symm
          rw [ckn_coprime T (Nat.Coprime.mul_left hcmp hcqp)] at hck
          rcases one_or_prime_of_cexp (BHB.Red.one_le_of_mem_Krange hm) hb hq hc hck with h | h
          · exact hm1 h
          · exact hmp h
        · rw [if_neg hc]
  -- part II: `p` divides the mollifier index
  have hval : ∀ m' : ℕ, (if p ∣ p * m' then g (p * m') else 0) =
      (if Nat.Coprime (p * m') q then b (p * m') * cexp T (m' * q) 1 else 0) := by
    intro m'
    rw [if_pos (Dvd.intro m' rfl), hg]
    simp only []
    by_cases hc : Nat.Coprime (p * m') q
    · rw [if_pos hc, if_pos hc]
      congr 1
      have := ckn_mul T (g := p) (k' := m' * q) (m := 1) hp.pos (Nat.coprime_one_right _)
      rwa [mul_one, ← mul_assoc] at this
    · rw [if_neg hc, if_neg hc]
  have hre : (∑ m ∈ Krange θ T, (if p ∣ m then g m else 0)) =
      ∑ m' ∈ Krange θ T, (if Nat.Coprime (p * m') q then b (p * m') * cexp T (m' * q) 1 else 0) := by
    symm
    refine Finset.sum_bij_ne_zero (fun m' _ _ => p * m') ?_ ?_ ?_ ?_
    · intro m' _ hne
      have hb : b (p * m') ≠ 0 := by
        intro h0
        apply hne
        rw [h0]
        simp
      exact hbsupp _ hb
    · intro m1 _ _ m2 _ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro m hm hne
      have hd : p ∣ m := by
        by_contra h
        exact hne (if_neg h)
      obtain ⟨m', rfl⟩ := hd
      have hm1 := BHB.Red.one_le_of_mem_Krange hm
      have hm'1 : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0, mul_zero] at hm1; omega
        · exact h0
      have hm'mem : m' ∈ Krange θ T := by
        rw [Krange, Finset.mem_Icc] at hm ⊢
        exact ⟨hm'1, (Nat.le_mul_of_pos_left m' hp.pos).trans hm.2⟩
      refine ⟨m', hm'mem, ?_, rfl⟩
      rw [← hval m']
      exact hne
    · intro m' _ _
      exact (hval m').symm
  have hII : (∑ m ∈ Krange θ T, (if p ∣ m then g m else 0)) =
      c2 q * (b p * (Real.log q / 2 - Real.log T)) +
        c2 q * ∑ t ∈ (Krange θ T).filter Nat.Prime, (if t = q then 0 else b (p * t) * c2 t) := by
    rw [hre, sum_one_or_prime (Krange θ T) h1mem]
    · congr 1
      · rw [mul_one, one_mul, if_pos hcpq, cexp_prime T hq]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htp := (Finset.mem_filter.mp ht).2
        by_cases h2 : t = q
        · have hnc : ¬ Nat.Coprime (p * t) q := by
            intro h
            have h' : Nat.Coprime t q := Nat.Coprime.coprime_mul_left h
            rw [h2, Nat.coprime_self] at h'
            exact hq.ne_one h'
          rw [if_neg hnc, if_pos h2, mul_zero]
        · rw [if_neg h2]
          by_cases h1 : t = p
          · have hb0 : b (p * t) = 0 := by
              by_contra h
              have hs := hbsq _ h
              rw [h1] at hs
              exact hp.ne_one (Nat.isUnit_iff.mp (hs p dvd_rfl))
            rw [hb0]
            simp
          · have hctq : Nat.Coprime t q := (Nat.coprime_primes htp hq).mpr h2
            rw [if_pos (Nat.Coprime.mul_left hcpq hctq), cexp_two_primes T htp hq h2]
            ring
    · intro m' hm' hm1 hmp
      by_cases hc : Nat.Coprime (p * m') q
      · rw [if_pos hc]
        by_contra hne
        have hb := hbsq _ (left_ne_zero_of_mul hne)
        have hck := right_ne_zero_of_mul hne
        have hsq' : Squarefree m' := Squarefree.of_mul_right hb
        have hc' : Nat.Coprime m' q := Nat.Coprime.coprime_mul_left hc
        rcases one_or_prime_of_cexp (BHB.Red.one_le_of_mem_Krange hm') hsq' hq hc' hck with h | h
        · exact hm1 h
        · exact hmp h
      · rw [if_neg hc]
  rw [hsplit, hI, hII]
  ring

#print axioms MM_eq_sum
#print axioms innerG_diag
#print axioms innerG_off
end Frontier580
end
