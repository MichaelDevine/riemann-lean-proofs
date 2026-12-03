/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCompactIntegral
open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Native

theorem cc_mul_jet {r : ℝ} (hr : 0<r) (n : ℕ) (f g : ℂ → ℂ)
    (hf : ContDiff ℂ ⊤ f) (hg : ContDiff ℂ ⊤ g) :
    cc r n (fun z => f z*g z)=∑ k ∈ Finset.range (n+1),cc r k f * cc r (n-k) g := by
  have hf' : Differentiable ℂ f := hf.differentiable (by norm_num)
  have hg' : Differentiable ℂ g := hg.differentiable (by norm_num)
  rw [cc_eq_iteratedDeriv hr n (hf'.fun_mul hg').differentiableOn,
    iteratedDeriv_fun_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cc_eq_iteratedDeriv hr k hf'.differentiableOn,cc_eq_iteratedDeriv hr (n-k) hg'.differentiableOn]
  have hnk : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbin : (n.choose k:ℂ)*(k ! :ℂ)*((n-k) ! :ℂ)=(n ! :ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnk
  let A := iteratedDeriv k f 0
  let B := iteratedDeriv (n-k) g 0
  change (n.choose k:ℂ)*A*B/(n ! :ℂ)=A/(k ! :ℂ)*(B/((n-k) ! :ℂ))
  have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hj0 : ((n-k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  field_simp [hn0,hk0,hj0]
  linear_combination A*B*hbin

theorem cc_monomial_exp {r : ℝ} (hr : 0<r) (m n : ℕ) (a : ℂ) :
    cc r n (fun z => z^m*exp (a*z))=if m≤n then a^(n-m)/((n-m) ! :ℂ) else 0 := by
  induction m generalizing n with
  | zero => simp [cc_exp hr]
  | succ m ih =>
    cases n with
    | zero =>
      rw [cc_zero_eq hr (by apply Differentiable.differentiableOn; fun_prop)]
      simp
    | succ n =>
      have h (z : ℂ) : z^(m+1)*exp (a*z)=z*(z^m*exp (a*z)) := by rw [pow_succ]; ring
      simp only [h,cc_succ_mul_id,ih,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

end FortyBoxGram.Native
end
