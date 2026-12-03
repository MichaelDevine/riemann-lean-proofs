/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSummedQQ
import GramMarkOperator

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked BHB.MTP

def heightMark (y L : ℝ) (r : ℕ) (z H : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((Label.one r).weight L n : ℂ)*H n +
    ∑ p ∈ freshPrimes y n,
      (((xp L p)^(r+1)/(p:ℝ):ℝ):ℂ)*z p*H (n*p)

theorem reached_modulus {y : ℝ} {n p : ℕ} (hn : 0 < n) (hn' : (n:ℝ)≤y)
    (hp : p ∈ freshPrimes y n) : 0 < n*p ∧ ((n*p:ℕ):ℝ)≤y := by
  obtain ⟨hp',_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hbox,hpr⟩ := Finset.mem_filter.mp hp'
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpR : (p:ℝ)≤y/n := (Nat.cast_le.mpr (Finset.mem_Icc.mp hbox).2).trans
    (Nat.floor_le (div_nonneg (hnR.le.trans hn') hnR.le))
  exact ⟨Nat.mul_pos hn hpr.pos,by rw [Nat.cast_mul,mul_comm]; exact (le_div_iff₀ hnR).mp hpR⟩

/-- Error contraction of the physical operator with the actual prime cutoff.
Its uniform factor can be iterated for the two-mark rows. -/
theorem heightMark_error {y L D K B : ℝ} (hy : 1 ≤ Real.log y) (hL : Real.log y ≤ L)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B) (E : ℕ → ℝ)
    (H J z : ℕ → ℂ) (r : ℕ)
    (hE : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → 0 ≤ E m)
    (hA : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → freshAvg y L r m E ≤ D*E m)
    (hz : ∀ n p : ℕ, 0 < n → (n:ℝ)≤y → p ∈ freshPrimes y n → ‖z p‖≤B)
    (herr : ∀ m : ℕ, 0 < m → (m:ℝ)≤y → ‖H m-J m‖≤K*E m)
    (n : ℕ) (hn : 0 < n) (hny : (n:ℝ)≤y) :
    ‖heightMark y L r z H n-heightMark y L r z J n‖ ≤ K*(1+B*D)*E n := by
  let a := fun p : ℕ => (xp L p)^(r+1)/(p:ℝ)
  let t := (Label.one r).weight L n
  let S := freshPrimes y n
  have hl0 : 0 < L := by linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hnl : Real.log n/L ≤ 1 := (div_le_one hl0).mpr
    ((Real.log_le_log hnR hny).trans hL)
  have ht := (Label.one r).weight_unit hl0 hn hnl (le_refl _)
  have ha (p : ℕ) : 0 ≤ a p := div_nonneg
    (pow_nonneg (div_nonneg (Real.log_natCast_nonneg p) hl0.le) _) (Nat.cast_nonneg _)
  have hs : ∑ p ∈ S, ‖(a p:ℂ)*z p*(H (n*p)-J (n*p))‖ ≤ B*K*(D*E n) := by
    calc _ ≤ ∑ p ∈ S, (B*K)*(a p*E (n*p)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hnp,hnpy⟩ := reached_modulus hn hny hp
              rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha p)]
              calc _ ≤ (a p*B)*(K*E (n*p)) :=
                         mul_le_mul (mul_le_mul_of_nonneg_left (hz n p hn hny hp) (ha p))
                           (herr (n*p) hnp hnpy) (norm_nonneg _) (mul_nonneg (ha p) hB)
                   _ = _ := by ring
         _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                           (hA n hn hny) (mul_nonneg hB hK)
  have heq : heightMark y L r z H n-heightMark y L r z J n =
      (t:ℂ)*(H n-J n) + ∑ p ∈ S, (a p:ℂ)*z p*(H (n*p)-J (n*p)) := by
    change (t:ℂ)*H n + (∑ p ∈ S, (a p:ℂ)*z p*H (n*p)) -
      ((t:ℂ)*J n + (∑ p ∈ S, (a p:ℂ)*z p*J (n*p))) = _
    simp only [mul_sub,Finset.sum_sub_distrib]; ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  have hfirst : t*‖H n-J n‖ ≤ K*E n :=
    (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using herr n hn hny)
  exact (add_le_add hfirst ((norm_sum_le _ _).trans hs)).trans_eq (by ring)

private theorem base_errA {y : ℝ} {n : ℕ} (hy : 0 < y) (hl : 0 < Real.log y) :
    BHB.mobiusF (1/32) n/Real.log y^2 ≤ errA y n := by
  have hm := (BHB.mobiusF_pos (by norm_num : (1/32:ℝ) < 1) n).le
  have hr : 0 ≤ ((n:ℝ)/y)^(1/32:ℝ)/Real.log y :=
    div_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hy.le) _) hl.le
  unfold errA
  calc _ = BHB.mobiusF (1/32) n*(1/Real.log y^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) hm

/-- Both actual error profiles are invariant envelopes for the single-mark
operation, independent of r, the reached modulus and the height. -/
theorem fresh_error_profiles :
    ∃ D : ℝ, 0≤D ∧ ∀ {y L ρ : ℝ} (r n : ℕ), 0 < n → (n:ℝ)≤y →
      1≤Real.log y → Real.log y≤L → 0≤ρ →
      freshAvg y L r n (errA y) ≤ D*errA y n ∧
      freshAvg y L r n (errQ y ρ) ≤ D*errQ y ρ n := by
  obtain ⟨a,ha,ha'⟩ := summed_errA
  obtain ⟨q,hq,hq'⟩ := summed_errQ
  refine ⟨max a q,ha.trans (le_max_left _ _),?_⟩
  intro y L ρ r n hn hny hl hL hρ
  have hy : 0 < y := (by exact_mod_cast hn : (0:ℝ) < n).trans_le hny
  have hl0 : 0 < Real.log y := by linarith
  have hbase := base_errA (n:=n) hy hl0
  have hE : 0≤errA y n := (div_nonneg (BHB.mobiusF_pos (by norm_num : (1/32:ℝ) < 1) n).le
    (sq_nonneg _)).trans hbase
  have hv := div_nonneg (mul_nonneg (localVar_nonneg n) hρ) hl0.le
  have hbaseQ : BHB.mobiusF (1/32) n/Real.log y^2 + localVar n*ρ/Real.log y ≤ errQ y ρ n :=
    add_le_add hbase (le_refl _)
  have hQ : 0≤errQ y ρ n := add_nonneg hE hv
  constructor
  · calc _ ≤ a*BHB.mobiusF (1/32) n/Real.log y^2 := ha' n r hn hny hl hL
         _ = a*(BHB.mobiusF (1/32) n/Real.log y^2) := by ring
         _ ≤ a*errA y n := mul_le_mul_of_nonneg_left hbase ha
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  · exact (hq' n r hn hny hl hL hρ).trans ((mul_le_mul_of_nonneg_left hbaseQ hq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ))

end FortyBoxGram
end
