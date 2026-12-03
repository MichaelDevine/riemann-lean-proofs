-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import FrontierCFast5SharedTrees
namespace FrontierCFast5SharedTrees
open FrontierCFast5 Frontier580Right4 Frontier580ProductHelper FrontierCLeftMany
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def treeEq {α : Type} (eq : α → α → Bool) : BTree α → BTree α → Bool
  | .leaf a, .leaf b => eq a b
  | .node l r, .node ll rr => treeEq eq l ll && treeEq eq r rr
  | _, _ => false

theorem treeEq_sound {α : Type} (eq : α → α → Bool) (heq : ∀ a b, eq a b = true → a = b) :
    ∀ (t u : BTree α), treeEq eq t u = true → t = u
  | .leaf a, .leaf b, h => congrArg BTree.leaf (heq a b h)
  | .node l r, .node ll rr, h => by
    simp only [treeEq, Bool.and_eq_true] at h
    rw [treeEq_sound eq heq l ll h.1, treeEq_sound eq heq r rr h.2]
  | .leaf _, .node _ _, h => by simp [treeEq] at h
  | .node _ _, .leaf _, h => by simp [treeEq] at h

def eq3 (a b : ℤ × ℤ × ℤ) : Bool :=
  (eqIntH a.1 b.1 && eqIntH a.2.1 b.2.1) && eqIntH a.2.2 b.2.2

theorem eq3_sound (a b : ℤ × ℤ × ℤ) (h : eq3 a b = true) : a = b := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨d,e,f⟩
  simp only [eq3, Bool.and_eq_true] at h
  rw [eqIntH_eq h.1.1, eqIntH_eq h.1.2, eqIntH_eq h.2]
end FrontierCFast5SharedTrees
