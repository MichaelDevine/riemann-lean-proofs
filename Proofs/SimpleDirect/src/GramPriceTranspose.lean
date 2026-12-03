/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSeriesAllocations
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series

def price (m j : ℕ) (θ : ℚ) (p : FortyBoxGram.Sum) : ℚ := (p.map (evalTerm m j θ)).sum

theorem price_append (m j : ℕ) (θ : ℚ) (p q : FortyBoxGram.Sum) :
    price m j θ (p++q)=price m j θ p+price m j θ q := by simp [price,List.sum_append]

theorem price_scale (m j : ℕ) (θ c : ℚ) (p : FortyBoxGram.Sum) : price m j θ (scale c p)=c*price m j θ p := by
  have H (t : Term) : evalTerm m j θ {t with coeff:=c*t.coeff}=c*evalTerm m j θ t := by
    simp only [evalTerm]; split_ifs <;> ring
  unfold price scale
  simp only [List.map_map,Function.comp_def,H,List.sum_map_mul_left]

theorem beta_swap (m j : ℕ) (a b : ℤ) (c : ℕ) (θ : ℚ) : betaValue m j a b c θ=betaValue j m b a c θ := by
  unfold betaValue
  simp only
  have E : ((m:ℤ)-a<0 ∨ (j:ℤ)-b<0) ↔ ((j:ℤ)-b<0 ∨ (m:ℤ)-a<0) := or_comm
  by_cases h : (m:ℤ)-a<0 ∨ (j:ℤ)-b<0
  · rw [if_pos h,if_pos (E.mp h)]
  · rw [if_neg h,if_neg (fun h1 => h (E.mpr h1))]
    have hw : (c:ℤ)-a-b=(c:ℤ)-b-a := by ring
    rw [hw,Nat.add_comm ((m:ℤ)-a).toNat ((j:ℤ)-b).toNat]
    ring

private theorem positive_flip (i j n : ℕ) (a b : ℤ) (θ : ℚ) :
    ((List.range (n+1)).map fun k => (n.choose k:ℚ)*betaValue i j (b+(k:ℤ)) (a+((n-k:ℕ):ℤ)) 0 θ).sum=
    ((List.range (n+1)).map fun k => (n.choose k:ℚ)*betaValue j i (a+(k:ℤ)) (b+((n-k:ℕ):ℤ)) 0 θ).sum := by
  rw [←list_range,←list_range]
  let f := fun k : ℕ => (n.choose k:ℚ)*betaValue j i (a+(k:ℤ)) (b+((n-k:ℕ):ℤ)) 0 θ
  rw [←Finset.sum_range_reflect f (n+1)]
  apply Finset.sum_congr rfl; intro k hk
  have h : k≤n := by have := Finset.mem_range.mp hk; omega
  dsimp only [f]
  rw [show n+1-1=n by omega,Nat.choose_symm h,show n-(n-k)=k by omega,beta_swap i j]

theorem eval_swap (m j : ℕ) (θ : ℚ) (t : Term) :
    evalTerm m j θ {t with s:=t.u,u:=t.s}=evalTerm j m θ t := by
  simp only [evalTerm]; split_ifs
  · rw [beta_swap m j]
  · rw [positive_flip]

theorem price_transposed (m j : ℕ) (θ : ℚ) (p : FortyBoxGram.Sum) :
    price m j θ (p.map (fun t => {t with s:=t.u,u:=t.s}))=price j m θ p := by
  simp only [price,List.map_map,Function.comp_def,eval_swap]
end FortyBoxGram.Series
end
