/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramShapeMass

open scoped BigOperators Nat Real
open Complex BHB.MTP Distinct67
open Classical
noncomputable section
namespace FortyBoxGram.Physical

private theorem integrate_error_mass {I : Type*} (S : Finset I) (mass loss : I → ℝ)
    {A B C K M l L J H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hl : 0 ≤ l) (hL : 1 ≤ L) (hsmall : l ≤ L)
    (H0 : ∑ p ∈ S, mass p ≤ J) (H1 : ∑ p ∈ S, mass p*loss p ≤ H/L^2) (hH : 0 ≤ H) :
    (∑ p ∈ S, A*B*mass p*(C/l^2+(K/l^2)*(M+l)*loss p)) ≤
      (A*B)*(C*J+K*(M+1)*H)/l^2 := by
  let u := C/l^2
  let v := (K/l^2)*(M+l)
  have hu : 0 ≤ u := div_nonneg hC (sq_nonneg _)
  have hv : 0 ≤ v := mul_nonneg (div_nonneg hK (sq_nonneg _)) (add_nonneg hM hl)
  have hL0 : 0 < L := by linarith
  have hratio : (M+l)*(H/L^2) ≤ (M+1)*H := by
    rw [show (M+l)*(H/L^2) = H*((M+l)/L^2) by ring,mul_comm (M+1) H]
    apply mul_le_mul_of_nonneg_left _ hH
    apply (div_le_iff₀ (sq_pos_of_pos hL0)).mpr
    have hL2 : L ≤ L^2 := by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    have hone : 1 ≤ L^2 := hL.trans hL2
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hone)]
  have eq (p : I) : A*B*mass p*(C/l^2+(K/l^2)*(M+l)*loss p) =
      A*B*(u*mass p+v*(mass p*loss p)) := by dsimp only [u,v]; ring
  simp_rw [eq]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  calc _ ≤ A*B*(u*J+v*(H/L^2)) := mul_le_mul_of_nonneg_left
             (add_le_add (mul_le_mul_of_nonneg_left H0 hu) (mul_le_mul_of_nonneg_left H1 hv)) (mul_nonneg hA hB)
       _ ≤ A*B*(u*J+(K/l^2)*((M+1)*H)) := by
             apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB)
             apply add_le_add (le_refl _)
             dsimp only [v]
             rw [mul_assoc]
             exact mul_le_mul_of_nonneg_left hratio (div_nonneg hK (sq_nonneg _))
       _ = _ := by dsimp only [u]; ring

/-- The accumulated masked residual-modulus error is O(1/log(y)^2)
in the genuine Euler phases. Constants depend only on shape dimension
and the two polynomial degrees. Everything is uniform on the closed collar. -/
theorem genuine_shape_error {d : ℕ} (i j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y T ρ : ℝ}, 1 ≤ y → 1 ≤ Real.log y → 1 ≤ Real.log T →
    Real.log y ≤ Real.log T → 0 < ρ → ρ*Real.log y ≤ 1/100 →
    ∀ e α ν β w : ℂ, ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ∀ (r : Fin d → ℕ) (A B : Finset (Fin d)), A ∪ B = Finset.univ →
    (∑ p ∈ distinctPrimeTuples d y, rawMon r T p*
      ‖maskedTerm i j y e α ν β w (sideProduct A p) (sideProduct B p)-
        averagedTerm i j y e α ν β w (sideProduct A p) (sideProduct B p)‖) ≤ K/(Real.log y)^2 := by
  obtain ⟨K,Z,hK,hZ,hphase⟩ := local_uniform_both
  obtain ⟨C,U,M,hC,hU,hM,houter⟩ := physical_pattern_integral
  obtain ⟨J,hJ,hMass⟩ := mark_tuple_mass (d:=d)
  obtain ⟨H,hH,hLoss⟩ := physical_tuple_collision (d:=d)
  let N := monoNorm i*monoNorm j
  let V := (2:ℝ)^d*K^d
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hN : 0 ≤ N := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  refine ⟨N*V*(C*J+U*(M+1)*H),by positivity,?_⟩
  intro y T ρ hy hl hL hly hρ hρl e α ν β w he hα hν hβ hw r A B hAB
  let S := distinctPrimeTuples d y
  let l := Real.log y
  let L := Real.log T
  let loss := fun p : Fin d → ℕ => ∑ k, 1/((p k:ℝ)-1)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have ha := integrate_error_mass S (markedMass r T) loss hN hV hC hU hM hl0 hL hly
    (hMass hy hL hly r) (hLoss hy hL hly r) hH
  refine (Finset.sum_le_sum (s:=S) (fun p hp => ?_)).trans ha
  obtain ⟨pr,inj⟩ := WPB.MB.mem_dpt.mp hp
  let x : Fin d ↪ ℕ := ⟨p,inj⟩
  have hpr (k : Fin d) : (x k).Prime := (pr k).2
  have hon (k : Fin d) (u : PrimeRole) : ‖arithmeticFactor e α ν β w u (x k)‖ ≤ K := by
    have hpy : (p k:ℝ) ≤ y := (Nat.cast_le.mpr (pr k).1.2).trans (Nat.floor_le (zero_le_one.trans hy))
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (pr k).2.pos) hpy) hρ.le
    exact (hphase hρ (hpr k) (hh.trans hρl) e α ν β w he hα hν hβ hw u).1
  let P := sideProduct A p
  let Q := sideProduct B p
  let W := ∑ k ∈ P.primeFactors ∪ Q.primeFactors, 1/((k:ℝ)-1)
  have hcarrier : P.primeFactors ∪ Q.primeFactors = Finset.univ.map x := by
    change (∏ k ∈ A, x k).primeFactors ∪ (∏ k ∈ B, x k).primeFactors = _
    rw [primeFactors_coordinates x hpr A,primeFactors_coordinates x hpr B,←Finset.map_union,hAB]
  have weq : W=loss p := by dsimp only [W,loss]; rw [hcarrier,Finset.sum_map]; rfl
  have hW : 0 ≤ W := by
    rw [weq]
    exact Finset.sum_nonneg fun k _ => one_div_nonneg.mpr
      (sub_nonneg.mpr (by exact_mod_cast (pr k).2.one_le))
  have E := houter (zero_lt_one.trans_le hy) hl hρ hρl e α ν β w he hα hν hβ hw i j P Q
  have bounds := summed_factor_bound x hpr A B hAB e α ν β w hK0 hon
  let t := C/l^2+(U/l^2)*(M+l)*W
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hraw : 0 ≤ rawMon r T p := Finset.prod_nonneg fun k _ =>
    pow_nonneg (div_nonneg (Real.log_natCast_nonneg _) hL0) _
  have z := mul_le_mul_of_nonneg_left (E.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bounds hN) ht)) hraw
  change rawMon r T p*‖_‖ ≤ N*V*markedMass r T p*(C/l^2+U/l^2*(M+l)*loss p)
  refine z.trans_eq ?_
  rw [←weq,←relative_mass d r T p]
  have hx (k : Fin d) : x k = p k := rfl
  simp only [hx]
  ring

end FortyBoxGram.Physical
end
