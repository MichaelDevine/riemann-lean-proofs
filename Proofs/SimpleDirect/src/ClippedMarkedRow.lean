/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Physical unmarked slope identifying every marked Mellin row.
-/
import ClippedAnnihilator

noncomputable section
open MeasureTheory
namespace FortyBoxSpline
open FortyBoxMarkedRiesz

theorem rieszFun_monomial (l : Coefficients) (n : ℕ) :
    pairing (fun x => x^n) (rieszFun l) = (response ((n+1:ℕ):ℚ) l : ℝ) := by
  induction l with
  | nil => simp [pairing,rieszFun,response]
  | cons z l ih =>
    obtain ⟨s,a⟩ := z
    have eq (x : ℝ) : x^n*((a:ℝ)*x^s+rieszFun l x) =
        (a:ℝ)*x^(n+s) + x^n*rieszFun l x := by rw [pow_add]; ring
    change (∫ x in (0:ℝ)..1, x^n*((a:ℝ)*x^s+rieszFun l x)) =
      ((a/(((n+1:ℕ):ℚ)+s) + response ((n+1:ℕ):ℚ) l : ℚ) : ℝ)
    simp_rw [eq]
    have hl := rieszFun_cont l
    have A : Continuous (fun x : ℝ => (a:ℝ)*x^(n+s)) := by fun_prop
    have B : Continuous (fun x : ℝ => x^n*rieszFun l x) := by fun_prop
    rw [intervalIntegral.integral_add (A.intervalIntegrable 0 1) (B.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,integral_pow]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    change _ + pairing (fun x => x^n) (rieszFun l) = _
    rw [ih]
    push_cast
    ring

/-- The same continuous polynomial pairs to the arithmetic value of every
monomial taper and has zero physical pairing with each residual slope. -/
theorem physical_marked_row (r : Array ℕ × ℕ) (hr : r ∈ M40Witness.allDetectors.toList)
    (hne : r.1.isEmpty=false) (θ : ℚ) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ n : ℕ, (FortyBoxGram.gram [] (n+1) r.1.toList r.2 θ : ℝ) =
        ((n:ℝ)+1)*pairing (fun x => x^n) g) ∧
      ∀ k p : ℕ, k≤20 → pairing (remnant k p) g=0 := by
  obtain ⟨l,hl,rep⟩ := gram_represents_member r hr hne θ
  refine ⟨rieszFun l,rieszFun_cont l, ?_,fun k p hk => marked_orthogonal k p hk l hl⟩
  intro n
  have rr : FortyBoxGram.gram [] (n+1) r.1.toList r.2 θ = ((n+1:ℕ):ℚ)*response ((n+1:ℕ):ℚ) l := rep n
  rw [rr,rieszFun_monomial]
  push_cast <;> rfl

end FortyBoxSpline
end
