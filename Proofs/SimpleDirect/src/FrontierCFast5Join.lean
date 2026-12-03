/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Data

namespace FrontierCFast5
open Frontier580Right4 FrontierCLeftMany

private theorem cRowSlice_join
    (mkRow : Array ℤ → Array ℤ → BTree (ℤ × ℤ × ℤ))
    (rightT : BTree (ℤ × ℤ × ℤ)) (sp : List (List ℤ)) (a b : ℕ)
    (cs ws ss : List (Array ℤ))
    (h₁ : checkCRowSlice4 mkRow rightT sp cs ws ss a = true)
    (h₂ : checkCRowSlice4 mkRow rightT sp (cs.drop a) (ws.drop a) (ss.drop a) b = true) :
    checkCRowSlice4 mkRow rightT sp cs ws ss (a + b) = true := by
  induction a generalizing cs ws ss with
  | zero => simpa only [Nat.zero_add, List.drop_zero] using h₂
  | succ a ih =>
    rcases cs with _ | ⟨c, cs⟩
    · simp [checkCRowSlice4] at h₁
    rcases ws with _ | ⟨w, ws⟩
    · simp [checkCRowSlice4] at h₁
    rcases ss with _ | ⟨s, ss⟩
    · simp [checkCRowSlice4] at h₁
    simp only [Nat.succ_add, checkCRowSlice4, strictTree4_eq strictZ3 strictZ3_eq,
      Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih cs ws ss h₁.2 (by simpa only [List.drop_succ_cons] using h₂)⟩

theorem checkCBatchWith4_join (shTab spTab cTab : Rows) (start a b : ℕ)
    (h₁ : checkCBatchWith4 shTab spTab cTab start a = true)
    (h₂ : checkCBatchWith4 shTab spTab cTab (start + a) b = true) :
    checkCBatchWith4 shTab spTab cTab start (a + b) = true := by
  rw [checkCBatchWith4_eq] at h₁ h₂ ⊢
  apply cRowSlice_join _ _ _ a b _ _ _ h₁
  simpa only [List.drop_drop] using h₂

theorem checkCBatch5_join (start a b : ℕ)
    (h₁ : checkCBatch5 start a = true)
    (h₂ : checkCBatch5 (start + a) b = true) :
    checkCBatch5 start (a + b) = true :=
  checkCBatchWith4_join shTabLit4 Frontier580Right4.splitTableLit4 cLit146 start a b h₁ h₂

end FrontierCFast5
