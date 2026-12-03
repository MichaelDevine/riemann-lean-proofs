/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
The residual clipped slopes annihilate every degree-22 Riesz polynomial.
-/
import ClippedLowAnnihilator
import MarkedRieszGram

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace FortyBoxSpline

def rieszFun : FortyBoxMarkedRiesz.Coefficients → ℝ → ℝ
  | [], _ => 0
  | (j,c)::l, x => (c:ℝ)*x^j + rieszFun l x

theorem rieszFun_cont (l : FortyBoxMarkedRiesz.Coefficients) : Continuous (rieszFun l) := by
  induction l with
  | nil => exact continuous_const
  | cons z l ih =>
    obtain ⟨s,c⟩ := z
    change Continuous (fun x : ℝ => (c:ℝ)*x^s + rieszFun l x)
    fun_prop

theorem marked_orthogonal (k p : ℕ) (hk : k≤20) (l : FortyBoxMarkedRiesz.Coefficients)
    (hl : ∀ a ∈ l, a.1 ≤ 22) : pairing (remnant k p) (rieszFun l) = 0 := by
  induction l with
  | nil => simp [pairing,rieszFun]
  | cons z l ih =>
    obtain ⟨s,c⟩ := z
    have hs : s ≤ 22 := hl _ (List.mem_cons_self ..)
    have hdeg : s < 23 := by omega
    have htail := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have hm := remnant_monomial_zero k p hk s hdeg
    change (∫ x in (0:ℝ)..1, remnant k p x*((c:ℝ)*x^s+rieszFun l x))=0
    have eq (x:ℝ) : remnant k p x*((c:ℝ)*x^s+rieszFun l x) =
      (c:ℝ)*(remnant k p x*x^s) + remnant k p x*rieszFun l x := by ring
    simp_rw [eq]
    have hr := cont_remnant k p
    have hl' := rieszFun_cont l
    have A : Continuous (fun x : ℝ => (c:ℝ)*(remnant k p x*x^s)) := by fun_prop
    have B : Continuous (fun x : ℝ => remnant k p x*rieszFun l x) := by fun_prop
    rw [intervalIntegral.integral_add (A.intervalIntegrable 0 1) (B.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
    change (c:ℝ)*pairing (remnant k p) (fun x => x^s) + pairing (remnant k p) (rieszFun l)=0
    rw [hm,htail]
    ring

/-- The same finite Riesz polynomial giving every published monomial cross
has zero pairing with every one of the 95 actual clipped directions. -/
theorem marked_rows_vanish (k p : ℕ) (hk : k≤20) (r : Array ℕ × ℕ)
    (hr : r ∈ M40Witness.allDetectors.toList) (hne : r.1.isEmpty=false) (θ : ℚ) :
    ∃ l : FortyBoxMarkedRiesz.Coefficients, pairing (remnant k p) (rieszFun l)=0 ∧
      ∀ n : ℕ, FortyBoxGram.gram [] (n+1) r.1.toList r.2 θ =
        ((n+1:ℕ):ℚ)*FortyBoxMarkedRiesz.response ((n+1:ℕ):ℚ) l := by
  obtain ⟨l,hl,hr⟩ := FortyBoxMarkedRiesz.gram_represents_member r hr hne θ
  exact ⟨l,marked_orthogonal k p hk l hl,hr⟩

end FortyBoxSpline
end
