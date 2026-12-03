/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data
namespace FrontierCFast5
open Frontier580Right4 FrontierCLeftMany

private theorem shJoinAux (ctx : TCtx4) (cacheT : BTree (List ℕ)) (aliveT : BTree ℕ)
    (gs : List (List ℕ × List ℕ)) (start a b : ℕ) (rows : List (Array ℤ))
    (h₁ : checkShSlice4 ctx cacheT aliveT gs start rows a = true)
    (h₂ : checkShSlice4 ctx cacheT aliveT gs (start + a) (rows.drop a) b = true) :
    checkShSlice4 ctx cacheT aliveT gs start rows (a + b) = true := by
  induction a generalizing start rows with
  | zero => simpa only [Nat.zero_add,List.drop_zero,Nat.add_zero] using h₂
  | succ a ih =>
    cases rows with
    | nil => simp [checkShSlice4] at h₁
    | cons x xs =>
      rw [Nat.succ_add, checkShSlice4, Bool.and_eq_true] 
      rw [checkShSlice4, Bool.and_eq_true] at h₁
      refine ⟨h₁.1, ih (start+1) xs h₁.2 ?_⟩
      simpa only [List.drop_succ_cons,show start+1+a = start+(a+1) by omega] using h₂

theorem checkShBatch4_join (start a b : ℕ)
    (h₁ : checkShBatch4 start a = true) (h₂ : checkShBatch4 (start+a) b = true) :
    checkShBatch4 start (a+b) = true := by
  unfold checkShBatch4 at h₁ h₂ ⊢
  rw [checkShBatchWith4_eq] at h₁ h₂ ⊢
  apply shJoinAux _ _ _ _ start a b _ h₁
  simpa only [List.drop_drop] using h₂
end FrontierCFast5
