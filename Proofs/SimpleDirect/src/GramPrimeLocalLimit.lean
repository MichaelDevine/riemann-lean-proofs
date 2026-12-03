/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMarkPhaseBound
import GramTauMain

open scoped BigOperators Nat Real
open BHB.MTP
noncomputable section
namespace FortyBoxGram

/-- These cases refer to a single prime in the joint tuple. A free-free
coincidence has two Euler denominators and disappears in the limit. -/
inductive PrimeRole | shared | freeLeft | freeRight | bothFree
  deriving DecidableEq

def localExact (u : ℝ) (t a q : ℂ) : PrimeRole → ℂ
  | .shared => t*(1+(u:ℂ))
  | .freeLeft => a*(1+(u:ℂ))
  | .freeRight => q*(1+(u:ℂ))
  | .bothFree => (a*q)*(1+(u:ℂ))*(u:ℂ)

def localLimit (a q₀ : ℂ) : PrimeRole → ℂ
  | .shared => 1
  | .freeLeft => a
  | .freeRight => q₀
  | .bothFree => 0

theorem localFactor_error {u B : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hB : 1 ≤ B)
    {t a q q₀ : ℂ} (ht : ‖t-1‖ ≤ B*u) (ha : ‖a‖ ≤ B) (hq : ‖q‖ ≤ B)
    (hδ : ‖q-q₀‖ ≤ B*u) (k : PrimeRole) :
    ‖localExact u t a q k-localLimit a q₀ k‖ ≤ (2*B^2+3*B+1)*u := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have unorm : ‖(u:ℂ)‖=u := Complex.norm_of_nonneg hu
  have plus : ‖1+(u:ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one,unorm]; linarith)
  have large : 0 ≤ B^2 := sq_nonneg _
  cases k with
  | shared =>
    change ‖t*(1+(u:ℂ))-1‖ ≤ _
    rw [show t*(1+(u:ℂ))-1 = (t-1)*(1+(u:ℂ))+(u:ℂ) by ring]
    calc _ ≤ ‖t-1‖*‖1+(u:ℂ)‖+u := by simpa only [norm_mul,unorm] using norm_add_le ((t-1)*(1+(u:ℂ))) (u:ℂ)
         _ ≤ (B*u)*2+u := add_le_add (mul_le_mul ht plus (norm_nonneg _) (mul_nonneg hB0 hu)) (le_refl _)
         _ ≤ _ := by nlinarith [mul_nonneg large hu,mul_nonneg hB0 hu]
  | freeLeft =>
    change ‖a*(1+(u:ℂ))-a‖ ≤ _
    rw [show a*(1+(u:ℂ))-a = a*(u:ℂ) by ring,norm_mul,unorm]
    exact (mul_le_mul_of_nonneg_right ha hu).trans (mul_le_mul_of_nonneg_right (by nlinarith) hu)
  | freeRight =>
    change ‖q*(1+(u:ℂ))-q₀‖ ≤ _
    rw [show q*(1+(u:ℂ))-q₀ = (q-q₀)+q*(u:ℂ) by ring]
    calc _ ≤ ‖q-q₀‖+‖q‖*u := by simpa only [norm_mul,unorm] using norm_add_le (q-q₀) (q*(u:ℂ))
         _ ≤ B*u+B*u := add_le_add hδ (mul_le_mul_of_nonneg_right hq hu)
         _ ≤ _ := by nlinarith [mul_nonneg large hu,mul_nonneg hB0 hu]
  | bothFree =>
    change ‖a*q*(1+(u:ℂ))*(u:ℂ)-0‖ ≤ _
    rw [sub_zero,norm_mul,norm_mul,norm_mul,unorm]
    have hprod : ‖a‖*‖q‖ ≤ B*B := mul_le_mul ha hq (norm_nonneg _) hB0
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hprod plus (norm_nonneg _) (mul_nonneg hB0 hB0)) hu).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hu)

/-- The real argument u=1/(p-1) restores the exact 1/p convention,
on all four roles, including the free-free residue. -/
theorem localFactor_euler {p : ℕ} (hp : p.Prime) (t a q : ℂ) :
    let u := 1/((p:ℝ)-1)
    (localExact u t a q .shared)/(p:ℂ) = t/((p:ℂ)-1) ∧
    (localExact u t a q .freeLeft)/(p:ℂ) = a/((p:ℂ)-1) ∧
    (localExact u t a q .freeRight)/(p:ℂ) = q/((p:ℂ)-1) ∧
    (localExact u t a q .bothFree)/(p:ℂ) = (a/((p:ℂ)-1))*(q/((p:ℂ)-1)) := by
  have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p:ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
  dsimp only [localExact]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hp0,sub_ne_zero.mpr hp1] <;> ring

end FortyBoxGram
end
