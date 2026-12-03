/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` Frobenius contraction `frob tabVMV1Dist gLit5 = dot_m1g5`. Apache-2.0. -/
import DistinctData5
import DistinctVM1Data
import FrontierPriceG5
import Frontier580ProductHelper
namespace DistinctPriceG5
open Frontier580Finite5 DistinctData5 DistinctVM1Data FrontierPriceG5 Frontier580ProductHelper
open BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def frobRow : ℕ → List ℤ → List ℤ → ℤ
  | 0, _, _ => .ofNat 0
  | k + 1, x :: xs, y :: ys => Int.add (Int.mul x y) (frobRow k xs ys)
  | _ + 1, _, _ => .ofNat 0

private theorem frobRow_eq : ∀ (n : ℕ) (xs ys : List ℤ),
    frobRow n xs ys = ∑ j : Fin n, xs.getD j.val 0 * ys.getD j.val 0
  | 0, _, _ => by simp [frobRow]
  | n + 1, [], _ => by simp [frobRow]
  | n + 1, _ :: _, [] => by simp [frobRow]
  | n + 1, x :: xs, y :: ys => by
    change x * y + frobRow n xs ys = _
    rw [Fin.sum_univ_succ, frobRow_eq n xs ys]; simp

private def frobLists (n : ℕ) : ℕ → List (Array ℤ) → List (Array ℤ) → ℤ
  | 0, _, _ => .ofNat 0
  | k + 1, ra :: as, rb :: bs => Int.add (frobRow n ra.toList rb.toList) (frobLists n k as bs)
  | _ + 1, _, _ => .ofNat 0

private theorem frobLists_eq (n : ℕ) : ∀ (m : ℕ) (as bs : List (Array ℤ)),
    frobLists n m as bs =
      ∑ i : Fin m, ∑ j : Fin n, ((as.getD i.val #[]).toList.getD j.val 0) * ((bs.getD i.val #[]).toList.getD j.val 0)
  | 0, _, _ => by simp [frobLists]
  | m + 1, [], _ => by simp [frobLists]
  | m + 1, _ :: _, [] => by simp [frobLists]
  | m + 1, ra :: as, rb :: bs => by
    change frobRow n ra.toList rb.toList + frobLists n m as bs = _
    rw [Fin.sum_univ_succ, frobRow_eq, frobLists_eq n m as bs]; simp

private theorem frob_of_check {m n : ℕ} (a b : FortyBoxArray.Rows) (target : ℤ)
    (hok : eqIntH (frobLists n m a.toList b.toList) target = true) :
    Frontier318Finite.frob (FortyBoxArray.read a : Matrix (Fin m) (Fin n) ℤ) (FortyBoxArray.read b) = target := by
  rw [← eqIntH_eq hok, frobLists_eq]
  unfold Frontier318Finite.frob
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hget (x : FortyBoxArray.Rows) :
      (FortyBoxArray.read x : Matrix (Fin m) (Fin n) ℤ) i j = (x.toList.getD i.val #[]).toList.getD j.val 0 := by
    change FortyBoxRitzInt.get x i.val j.val = _
    simp [FortyBoxRitzInt.get, Array.getElem?_toList, List.getD_eq_getElem?_getD]
  rw [hget a, hget b]

private theorem m1g5_chk : eqIntH (frobLists 146 146 tabVMV1Dist.toList gLit5.toList) dot_m1g5 = true := by decide +kernel
theorem frob_m1g5_ok :
    Frontier318Finite.frob (FortyBoxArray.read tabVMV1Dist : Matrix K146 K146 ℤ) (FortyBoxArray.read gLit5) = dot_m1g5 :=
  frob_of_check tabVMV1Dist gLit5 dot_m1g5 m1g5_chk
end
end DistinctPriceG5
