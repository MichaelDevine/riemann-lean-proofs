/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` single-pass Frobenius contraction `frob tabVMV5 gLit5 = dot_mg5`
   and `gm146` scaling wrapper over `FrontierGFast.gm` (`gden4 = 10^11 * gden`). -/
import FrontierPriceVM5Data
import FrontierGFast
namespace FrontierPriceG5
open Frontier580Finite5 FrontierPriceVM5 Frontier580ProductHelper
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def gLit5 : FortyBoxArray.Rows :=
  FrontierGFast.gLit.map (fun r => r.map (fun v => 100000000000 * v))

private theorem gLit5_read (i j : K146) :
    FortyBoxArray.read gLit5 i j = 100000000000 * FortyBoxArray.read FrontierGFast.gLit i j := by
  change FortyBoxRitzInt.get gLit5 i.val j.val = 100000000000 * FortyBoxRitzInt.get FrontierGFast.gLit i.val j.val
  unfold gLit5 FortyBoxRitzInt.get
  cases h1 : FrontierGFast.gLit[i.val]? with
  | none => simp [h1]
  | some r =>
    simp only [Array.getElem?_map, h1, Option.map_some, Option.getD_some]
    cases r[j.val]? <;> simp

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
    rw [Fin.sum_univ_succ, frobRow_eq n xs ys]
    simp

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
    rw [Fin.sum_univ_succ, frobRow_eq, frobLists_eq n m as bs]
    simp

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

private theorem mg5_chk : eqIntH (frobLists 146 146 tabVMV5.toList gLit5.toList) dot_mg5 = true := by
  decide +kernel

theorem frob_mg5_ok :
    Frontier318Finite.frob (FortyBoxArray.read tabVMV5 : Matrix K146 K146 ℤ) (FortyBoxArray.read gLit5) = dot_mg5 :=
  frob_of_check tabVMV5 gLit5 dot_mg5 mg5_chk

theorem gm146 (i j : K146) :
    ((FortyBoxArray.read gLit5 i j : ℤ) : ℚ) = (gden4 : ℚ) * Frontier318Finite.qG i j := by
  rw [gLit5_read, Int.cast_mul, FrontierGFast.gm i j]
  have hg : (gden4 : ℚ) = ((100000000000 : ℤ) : ℚ) * (Frontier318Finite.gden : ℚ) := by
    norm_num [gden4, Frontier318Finite.gden]
  rw [hg]; ring

#print axioms frob_mg5_ok
#print axioms gm146
end
end FrontierPriceG5
