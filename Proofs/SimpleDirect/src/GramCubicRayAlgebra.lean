/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Recover the marked Gram cubic from the eight native frequency rays. -/
import GramNativeResidues

noncomputable section
open Complex BHB.MTP
open scoped BigOperators
namespace FortyBoxGram.CubicRays

/-- Alternating third difference on the A=1,2; B=4,5; C=8,9 nodes. -/
def diff (g : ℂ → ℂ → ℂ → ℂ) : ℂ :=
  g 2 5 9 - g 1 5 9 - g 2 4 9 + g 1 4 9 -
    g 2 5 8 + g 1 5 8 + g 2 4 8 - g 1 4 8

def mon (p q s t : ℕ) (a n b w : ℂ) := a^p*n^q*b^s*w^t

/-- Weight in the defining three nested Cauchy integrals of −DDc. -/
def ddWeight (p q s t : ℕ) : ℕ :=
  (if p=2 ∧ q=0 ∧ s=1 ∧ t=0 then 2 else 0) +
  (if p=1 ∧ q=1 ∧ s=1 ∧ t=0 then 1 else 0) +
  (if p=1 ∧ q=0 ∧ s=1 ∧ t=1 then 1 else 0)

theorem cubic_node_weight (p q s t : ℕ) (h : p+q+s+t=3) :
    diff (fun A B C => mon p q s t (A+B) B C B) = (ddWeight p q s t:ℂ) := by
  have hp : p ≤ 3 := by omega
  have hq : q ≤ 3 := by omega
  have hs : s ≤ 3 := by omega
  have de : t = 3-(p+q+s) := by omega
  have h3 : p+q+s ≤ 3 := by omega
  rw [de]
  interval_cases p <;> interval_cases q <;> interval_cases s <;> first | omega | norm_num [diff,mon,ddWeight]

theorem cc_power (r : ℝ) (hr : 0 < r) (j p : ℕ) :
    cc r j (fun z => z^p) = if j=p then 1 else 0 := by
  induction j generalizing p with
  | zero =>
    rw [cc_zero_eq hr (by fun_prop)]
    cases p <;> simp
  | succ j ih =>
    cases p with
    | zero => simp only [pow_zero,cc_const hr,Nat.succ_ne_zero,ite_false]
    | succ p =>
      simp only [pow_succ']
      rw [cc_succ_mul_id,ih]
      simp

theorem ray_monomial (r : ℝ) (hr : 0 < r) (j p q s t : ℕ) (A B C : ℂ) :
    cc r j (fun z => mon p q s t ((A+B)*z) (B*z) (C*z) (B*z)) =
      (if j=p+q+s+t then mon p q s t (A+B) B C B else 0) := by
  have eq : (fun z => mon p q s t ((A+B)*z) (B*z) (C*z) (B*z)) =
      (fun z => mon p q s t (A+B) B C B * z^(p+q+s+t)) := by
    funext z; simp only [mon,mul_pow,pow_add]; ring
  rw [eq,cc_const_mul,cc_power r hr]
  split_ifs <;> simp

private def pick (n p : ℕ) : ℂ := if n=p then 1 else 0

private theorem cc_right (r : ℝ) (j : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    cc r j (fun z => f z*c) = cc r j f*c := by
  simpa only [mul_comm c] using cc_const_mul r j c f

private theorem cc_monomial {r : ℝ} (hr : 0<r) (j p : ℕ) (a b : ℂ) :
    cc r j (fun z => a*z^p*b) = a*pick j p*b := by
  rw [cc_right,cc_const_mul,cc_power r hr]; rfl

theorem nested_monomial (r : ℝ) (hr : 0 < r) (p q s t : ℕ) :
    -DDc r (mon p q s t) = (ddWeight p q s t:ℂ) := by
  have inner (a n w : ℂ) :
      cc r 1 (fun b => mon p q s t a n b w) = a^p*n^q*pick 1 s*w^t := cc_monomial hr _ _ _ _
  have outer (k : ℕ) (c : ℂ) : cc r k (fun a => a^p*c) = pick k p*c := by
    rw [cc_right,cc_power r hr]; rfl
  unfold DDc
  simp_rw [inner]
  have termN (a : ℂ) :
      cc r 1 (fun n => a^p*n^q*pick 1 s*(0:ℂ)^t) = a^p*(pick 1 q*pick 1 s*(0:ℂ)^t) := by
    rw [cc_right, cc_monomial hr]; ring
  have termW (a : ℂ) :
      cc r 1 (fun w => a^p*(0:ℂ)^q*pick 1 s*w^t) = a^p*((0:ℂ)^q*pick 1 s*pick 1 t) := by
    rw [cc_const_mul, cc_power r hr]; unfold pick; ring
  simp_rw [termN,termW]
  have aform (a : ℂ) : a^p*(0:ℂ)^q*pick 1 s*(0:ℂ)^t = a^p*((0:ℂ)^q*pick 1 s*(0:ℂ)^t) := by ring
  simp_rw [aform,outer]
  simp only [neg_neg,zero_pow_eq,ddWeight,pick,Nat.cast_add]
  clear aform termN termW inner outer
  by_cases hs : s=1
  · subst s
    by_cases hq : q=0
    · subst q
      by_cases ht : t=0 <;> by_cases hp : p=1 <;> by_cases hp2 : p=2 <;>
        simp_all [eq_comm] <;> omega
    · by_cases hq1 : q=1 <;> by_cases ht : t=0 <;> by_cases hp : p=1 <;>
        simp_all [eq_comm] <;> omega
  · simp [hs,Ne.symm hs,eq_comm]

theorem nodes_monomial {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (p q s t : ℕ) :
    -DDc r (mon p q s t) = diff (fun A B C => cc τ 3 (fun z => mon p q s t ((A+B)*z) (B*z) (C*z) (B*z))) := by
  rw [nested_monomial r hr]
  simp_rw [ray_monomial τ hτ]
  by_cases eq : p+q+s+t=3
  · simp only [eq,ite_true]
    exact (cubic_node_weight p q s t eq).symm
  · have ne : 3 ≠ p+q+s+t := Ne.symm eq
    simp only [if_neg ne,diff,sub_zero,add_zero]
    unfold ddWeight
    split_ifs <;> simp_all <;> omega

/-- Linearity on exactly the regularity needed by the input Cauchy circles. -/
theorem nodes_finset {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ → ℂ → ℂ → ℂ)
    (hF : ∀ i ∈ S, PolyCont r (f i))
    (hR : ∀ i ∈ S, ∀ A B C : ℂ, ContinuousOn (fun z => f i ((A+B)*z) (B*z) (C*z) (B*z)) (Metric.sphere 0 τ))
    (hi : ∀ i ∈ S, -DDc r (f i) = diff (fun A B C => cc τ 3 (fun z => f i ((A+B)*z) (B*z) (C*z) (B*z)))) :
    -DDc r (fun a n b w => ∑ i ∈ S, f i a n b w) =
      diff (fun A B C => cc τ 3 (fun z => ∑ i ∈ S, f i ((A+B)*z) (B*z) (C*z) (B*z))) := by
  rw [DDc_finset_sum hr S hF,← Finset.sum_neg_distrib]
  have ray (A B C : ℂ) :
      cc τ 3 (fun z => ∑ i ∈ S, f i ((A+B)*z) (B*z) (C*z) (B*z)) =
      ∑ i ∈ S, cc τ 3 (fun z => f i ((A+B)*z) (B*z) (C*z) (B*z)) :=
    cc_finset_sum hτ _ S (fun i h => hR i h A B C)
  simp_rw [ray]
  rw [Finset.sum_congr rfl hi]
  simp [diff,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem nodes_polynomial {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {ι : Type*} (S : Finset ι)
    (coef : ι → ℂ) (p q s t : ι → ℕ) :
    let f := fun a n b w => ∑ i ∈ S, coef i*mon (p i) (q i) (s i) (t i) a n b w;
    -DDc r f = diff (fun A B C => cc τ 3 (fun z => f ((A+B)*z) (B*z) (C*z) (B*z))) := by
  dsimp only
  apply nodes_finset hr hτ S (fun i a n b w => coef i*mon (p i) (q i) (s i) (t i) a n b w)
  · intro i _
    unfold PolyCont mon
    fun_prop
  · intro i _ A B C
    unfold mon
    fun_prop
  · intro i _
    have e := nodes_monomial hr hτ (p i) (q i) (s i) (t i)
    rw [DDc_const_mul, ←mul_neg, e]
    unfold diff
    simp_rw [cc_const_mul τ 3]
    ring

#print axioms nodes_polynomial
#print axioms nodes_monomial
#print axioms cubic_node_weight
#print axioms ray_monomial
end FortyBoxGram.CubicRays
end
