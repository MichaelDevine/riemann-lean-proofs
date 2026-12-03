/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Symmetric reduction on the actual marked two-letter box. -/
import MixedExternalForms
noncomputable section
open MeasureTheory Distinct67 Distinct67.WPD.MMAux
namespace FortyBoxPhysicalWords

theorem twoLetterIntegral (a b : ℕ) {ψ : ℝ} (hψ : 0<ψ) (A : (Fin 2→ℝ)→ℝ)
    (G : ℝ×ℝ→ℝ) (hG : Continuous G) (gSwap : ∀ x y, G (x,y)=G (y,x))
    (agree : ∀ x y, 0≤x → 0≤y → A (Fin.cons x (Fin.cons (α:=fun _ : Fin 1=>ℝ) y finZeroElim))=G (x,y)) :
    ((2:ℕ).factorial:ℝ)⁻¹ * (∫ u in Set.Ici (0:Fin 2→ℝ), ψ⁻¹^2*pairTaper a b (fun i=>u i/ψ)*A u) =
      rectangle a b (fun z => G (ψ*z.1,ψ*z.2)) := by
  let F (a b : ℕ) := fun z : ℝ×ℝ => scaled ψ a z.1*scaled ψ b z.2*G z
  have intF (a b : ℕ) : Integrable (F a b) := scaledIntegrable hψ a b hG
  have swap : (∫ z : ℝ×ℝ,F b a z) = ∫ z : ℝ×ℝ,F a b z := by
    have H := integral_prod_swap (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ)) (F a b)
    change (∫ z : ℝ×ℝ,F a b z.swap) = ∫ z : ℝ×ℝ,F a b z at H
    rw [← H]
    congr 1; funext z; rcases z with ⟨x,y⟩; dsimp [F]; rw [gSwap x y]; ring
  rw [← integral_indicator measurableSet_Ici,integral_fin2]
  have integrands : ∀ z : ℝ×ℝ,
      (Set.Ici (0:Fin 2 → ℝ)).indicator (fun v => ψ⁻¹^2 * pairTaper a b (fun i => v i/ψ) *
        A v) (Fin.cons z.1 (Fin.cons (α:=fun _ : Fin 1 => ℝ) z.2 finZeroElim)) =
      F a b z+F b a z := by
    rintro ⟨x,y⟩
    let v : Fin 2 → ℝ := Fin.cons x (Fin.cons (α:=fun _ : Fin 1 => ℝ) y finZeroElim)
    have inS : v ∈ Set.Ici 0 ↔ 0≤x ∧ 0≤y := by
      constructor
      · intro h; exact ⟨h 0,h 1⟩
      · intro h i; fin_cases i <;> first | exact h.1 | exact h.2
    by_cases h : 0≤x ∧ 0≤y
    · rw [Set.indicator_of_mem (inS.mpr h)]
      dsimp [v,F,scaled,pairTaper]
      rw [agree x y h.1 h.2]
      simp <;> ring
    · rw [Set.indicator_of_notMem (fun k=>h (inS.mp k))]
      have negative (a : ℕ) (x : ℝ) (hx : ¬0≤x) : scaled ψ a x=0 := by
        by_contra hn; exact hx ((mul_nonneg hψ.le (by unfold left; positivity)).trans ((scaled_support hψ a _ hn).1))
      rcases not_and_or.mp h with h|h <;> simp [F,negative _ _ h]
  simp_rw [integrands]
  rw [integral_add (intF a b) (intF b a),swap]
  have dil := double_dilation hψ a b hG
  change (∫ z : ℝ×ℝ,F a b z) = _ at dil
  rw [dil]; norm_num [Nat.factorial,rectangle,cell] <;> ring

end FortyBoxPhysicalWords
end
