/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCompactIntegral
open MeasureTheory Filter Set
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical

def appendMap (d e : ℕ) : (Fin d → ℝ) × (Fin e → ℝ) ≃ᵐ (Fin (d+e) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+e) => ℝ) finSumFinEquiv)

theorem appendMap_apply (d e : ℕ) (u : (Fin d → ℝ) × (Fin e → ℝ)) : appendMap d e u=Fin.append u.1 u.2 := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [appendMap,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply,MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  | right j => simp [appendMap,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply,MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem appendMap_mp (d e : ℕ) : MeasurePreserving (appendMap d e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (d+e) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin e => ℝ))

theorem preimage_cube (d e : ℕ) (θ : ℝ) :
    (appendMap d e) ⁻¹' cube (d+e) θ = cube d θ ×ˢ cube e θ := by
  ext x
  change appendMap d e x∈cube (d+e) θ ↔ _; rw [appendMap_apply]
  constructor
  · rintro ⟨h0,h1⟩
    exact ⟨⟨fun i => by simpa using h0 (Fin.castAdd e i),fun i => by simpa using h1 (Fin.castAdd e i)⟩,
      ⟨fun j => by simpa using h0 (Fin.natAdd d j),fun j => by simpa using h1 (Fin.natAdd d j)⟩⟩
  · rintro ⟨⟨h0,h1⟩,⟨g0,g1⟩⟩
    constructor <;> intro i <;> induction i using Fin.addCases
    · simpa using h0 _
    · simpa using g0 _
    · simpa using h1 _
    · simpa using g1 _

theorem split_cube {d e : ℕ} (θ : ℝ) (F : (Fin (d+e) → ℝ) → ℝ) (hF : IntegrableOn F (cube (d+e) θ)) :
    ∫ x in cube (d+e) θ,F x = ∫ u in cube d θ,∫ v in cube e θ,F (Fin.append u v) := by
  let f := appendMap d e
  have hp := appendMap_mp d e
  have H := hp.setIntegral_preimage_emb f.measurableEmbedding F (cube (d+e) θ)
  rw [preimage_cube] at H
  have hpre : IntegrableOn (F ∘ f) (f ⁻¹' cube (d+e) θ) := by
    exact (hp.integrableOn_comp_preimage f.measurableEmbedding).mpr hF
  rw [preimage_cube] at hpre
  have hprod : Integrable (fun u : (Fin d → ℝ) × (Fin e → ℝ) => F (f u))
      ((volume.restrict (cube d θ)).prod (volume.restrict (cube e θ))) := by
    rw [Measure.prod_restrict]; exact hpre
  rw [←H]
  change (∫ x in cube d θ ×ˢ cube e θ,F (appendMap d e x) ∂(volume.prod volume))=_
  rw [←Measure.prod_restrict]
  simpa only [appendMap_apply] using integral_prod (fun u : (Fin d → ℝ) × (Fin e → ℝ) => F (appendMap d e u)) hprod

theorem cube_reindex {d D : ℕ} (e : Fin d ≃ Fin D) (θ : ℝ) (F : (Fin D → ℝ) → ℝ) :
    ∫ x in cube D θ, F x = ∫ x in cube d θ,F (fun i => x (e.symm i)) := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin D => ℝ) e
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin D => ℝ) e
  have hv (x : Fin d → ℝ) : g x=(fun i => x (e.symm i)) := by
    funext i; simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin D => ℝ) e x (e.symm i)
  have hb : g ⁻¹' cube D θ=cube d θ := by
    ext x
    change g x∈cube D θ ↔ _; rw [hv]
    exact ⟨fun h => ⟨fun i => by simpa using h.1 (e i),fun i => by simpa using h.2 (e i)⟩,
      fun h => ⟨fun i => h.1 (e.symm i),fun i => h.2 (e.symm i)⟩⟩
  have hh := hp.setIntegral_preimage_emb (f:=g) g.measurableEmbedding F (cube D θ)
  rw [hb] at hh
  simpa only [hv] using hh.symm
end FortyBoxGram.Physical
end
