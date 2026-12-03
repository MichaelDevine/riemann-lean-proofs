/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMellinTransport

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram.Native

/-- Exact specialization converts the zeta trace's Ramanujan local
factor into the ordinary-height twisted moment's local factor. -/
theorem gamma_local {p : ℕ} (hp : p.Prime) (s : ℂ) :
    thp s 0 0 p 1 = (p:ℂ)^(-1-s) := by
  have h0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (p:ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
  have h2 : 1-(p:ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr (by
    intro h
    apply h1
    simpa using congrArg Inv.inv h.symm)
  simp only [thp,sub_zero,Complex.cpow_neg_one]
  field_simp [h0,sub_ne_zero.mpr h1,h2]
  <;> ring

theorem gamma_tau {p : ℕ} (hp : p.Prime) (a b : ℂ) :
    taup 0 (a+b) 0 0 a p = (p:ℂ)^(-b) := by
  have h0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [taup,zero_add,add_zero,gamma_local hp,← Complex.cpow_add _ _ h0]
  congr 1
  ring

theorem gamma_Thq {q : ℕ} (hq : Squarefree q) (s : ℂ) :
    Thq s 0 0 q 1 = (q:ℂ)^(-1-s) := by
  rw [DG.cpow_eq_prod hq]
  exact Finset.prod_congr rfl fun p hp => gamma_local (Nat.prime_of_mem_primeFactors hp) s

private theorem gamma_cpow_recombine (i j : ℕ) (hj : 0<j) (a b : ℂ) :
    (j:ℂ)^a*((j/i.gcd j:ℕ):ℂ)^(-1-(a+b)) =
      ((i.gcd j:ℕ):ℂ)^(1+a+b)*(j:ℂ)^(-1-b) := by
  let d := i.gcd j
  let q := j/d
  have hd : 0<d := Nat.gcd_pos_of_pos_right _ hj
  have hmul : d*q=j := Nat.mul_div_cancel' (Nat.gcd_dvd_right i j)
  have hq : q≠0 := by intro h; exact hj.ne' (by rw [← hmul,h,mul_zero])
  have hc (s : ℂ) : (j:ℂ)^s = (d:ℂ)^s*(q:ℂ)^s := by
    conv_lhs => rw [← hmul]
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  have h₁ : (q:ℂ)^a*(q:ℂ)^(-1-(a+b)) = (q:ℂ)^(-1-b) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hq)]
    congr 1; ring
  have h₂ : (d:ℂ)^(1+a+b)*(d:ℂ)^(-1-b) = (d:ℂ)^a := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hd.ne')]
    congr 1; ring
  change (j:ℂ)^a*(q:ℂ)^(-1-(a+b)) = (d:ℂ)^(1+a+b)*(j:ℂ)^(-1-b)
  calc
    _ = (d:ℂ)^a*((q:ℂ)^a*(q:ℂ)^(-1-(a+b))) := by rw [hc a]; ring
    _ = (d:ℂ)^a*(q:ℂ)^(-1-b) := by rw [h₁]
    _ = ((d:ℂ)^(1+a+b)*(d:ℂ)^(-1-b))*(q:ℂ)^(-1-b) := by rw [h₂]
    _ = _ := by rw [hc (-1-b)]; ring

/-- The full shifted gamma Dirichlet sum is the value of the *same*
physical marked SS at an interior choice of shifts. The Möbius factor
removes all non-squarefree arguments before Thq is simplified. -/
theorem gamma_is_SS (g : FortyBoxMellin.Family) (y : ℝ) (a b : ℂ) :
    FortyBoxMellin.BHB.MTP.SS g y 0 (a+b) 0 0 a =
      ∑ i ∈ Finset.Icc 1 ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 ⌊y⌋₊,
        (((μ i : ℝ) * g.taper y i *((μ j:ℝ)*g.taper y j):ℝ):ℂ) *
        (((i.gcd j:ℕ):ℂ)^(1+a+b)*(i:ℂ)^(-1-a)*(j:ℂ)^(-1-b)) := by
  unfold FortyBoxMellin.BHB.MTP.SS
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hs : Squarefree j
  · have hq := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right i j))
    simp only [FortyBoxMellin.BHB.MTP.Pm,zero_add,add_zero,gamma_Thq hq]
    rw [mul_assoc ((i:ℂ)^(-1-a)),gamma_cpow_recombine i j (Finset.mem_Icc.mp hj).1]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

end FortyBoxGram.Native
end
