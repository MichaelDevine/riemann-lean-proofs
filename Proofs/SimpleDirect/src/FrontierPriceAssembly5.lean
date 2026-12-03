/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Parametric rational/real trace assembly and both-window simple-zero theorems for
   Stage 2 Option 5 (`W = 580, K' = 146`, `>= 71.5007664286%`), keeping zero heavy kernel
   reductions in the assembly file so it typechecks in seconds. -/
import MultiGradeBEN
import Frontier580Blocks5
import Frontier318MatrixDefs
noncomputable section
namespace FrontierPriceAssembly5
open Distinct67 Frontier580 Frontier580Finite5
open Frontier318 (RawWord)
open Frontier318Finite (rationalTable toReal toReal_mul frob frob_trace qmul qtrans qfrob qG)
open FortyBoxArray (read)
open Matrix BigOperators

def qE5 : Matrix W4 W4 ℚ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def qO5 : Matrix W4 W4 ℚ := ordinaryAt4
def qC5 : Matrix K146 W4 ℚ := mixedAt4
def qV146 (vTab : FortyBoxArray.Rows) : Matrix K146 W4 ℚ := rationalTable (read vTab) vden5
def qH5 (vTab : FortyBoxArray.Rows) : Matrix W4 W4 ℚ :=
  qC5.transpose * qV146 vTab + (qV146 vTab).transpose * qC5 - (qV146 vTab).transpose * qG * qV146 vTab

private theorem scaled_eq5 {m n} (x : FortyBoxArray.Rows) (q : Matrix (Fin m) (Fin n) ℚ)
    (d : ℤ) (ne : (d : ℚ) ≠ 0) (hit : ∀ i j, ((read x i j : ℤ) : ℚ) = (d : ℚ) * q i j) :
    rationalTable (read x) d = q := by
  apply Matrix.ext; intro i j
  exact (div_eq_iff ne).mpr ((hit i j).trans (mul_comm _ _))

private theorem trace_of_left_sym5 {ι R} [Fintype ι] [CommRing R] (a b : Matrix ι ι R)
    (sym : a.transpose = a) : (a * b).trace = frob a b := by
  rw [frob_trace, ← Matrix.trace_transpose (a * b), Matrix.transpose_mul, sym, Matrix.trace_mul_comm]

private theorem trace_decomp5 {i j R} [Fintype i] [Fintype j] [CommRing R]
    (m n o : Matrix i i R) (g : Matrix j j R) (v c : Matrix j i R)
    (ms : m.transpose = m) (ns : n.transpose = n) :
    1 - (n * o).trace + (m * (c.transpose * v + v.transpose * c - v.transpose * g * v)).trace =
      1 - frob n o + 2 * frob (v * m) c - frob (v * m * v.transpose) g := by
  have h1 : (m * (c.transpose * v)).trace = frob (v * m) c := by
    rw [frob_trace, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h2 : (m * (v.transpose * c)).trace = frob (v * m) c := by
    rw [frob_trace, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.trace_transpose (c * m * v.transpose)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ms, Matrix.mul_assoc]
  have vms : (v * m * v.transpose).transpose = v * m * v.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ms, Matrix.mul_assoc]
  have h3 : (m * (v.transpose * g * v)).trace = frob (v * m * v.transpose) g := by
    rw [← trace_of_left_sym5 _ _ vms, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, h1, h2, h3, trace_of_left_sym5 _ _ ns]
  ring

theorem releasedPrice5_noShort_eq_trace
    (vTab nTab mTab vmTab vmvTab o c g : FortyBoxArray.Rows)
    (hnsym : (read nTab : Matrix W4 W4 ℤ).transpose = read nTab)
    (hmsym : (read mTab : Matrix W4 W4 ℤ).transpose = read mTab)
    (hvm : (read vmTab : Matrix K146 W4 ℤ) = (read vTab : Matrix K146 W4 ℤ) * (read mTab : Matrix W4 W4 ℤ))
    (hvmv : (read vmvTab : Matrix K146 K146 ℤ) =
      (read vTab : Matrix K146 W4 ℤ) * (read mTab : Matrix W4 W4 ℤ) * (read vTab : Matrix K146 W4 ℤ).transpose)
    (om : ∀ i j : W4, ((read o i j : ℤ) : ℚ) = (oden4 : ℚ) * qO5 i j)
    (cm : ∀ (i : K146) (j : W4), ((read c i j : ℤ) : ℚ) = (cden4 : ℚ) * qC5 i j)
    (gm : ∀ i j : K146, ((read g i j : ℤ) : ℚ) = (gden4 : ℚ) * qG i j)
    (no : frob (read nTab : Matrix W4 W4 ℤ) (read o : Matrix W4 W4 ℤ) = dot_no5)
    (mc : frob (read vmTab : Matrix K146 W4 ℤ) (read c : Matrix K146 W4 ℤ) = dot_mc5)
    (mg : frob (read vmvTab : Matrix K146 K146 ℤ) (read g : Matrix K146 K146 ℤ) = dot_mg5) :
    releasedPrice5_noShort =
      1 - (rationalTable (read nTab) denom5 * qO5).trace +
      (rationalTable (read mTab) denom5 * qH5 vTab).trace := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  let qN5 := rationalTable (read nTab : Matrix W4 W4 ℤ) denom5
  let qM5 := rationalTable (read mTab : Matrix W4 W4 ℤ) denom5
  have hqn_sym : qN5.transpose = qN5 := by rw [qtrans, hnsym]
  have hqm_sym : qM5.transpose = qM5 := by rw [qtrans, hmsym]
  have hno : frob (read nTab : Matrix W4 W4 ℤ) (read o : Matrix W4 W4 ℤ) = dot_no5 := no
  have hmc : frob ((read vTab : Matrix K146 W4 ℤ) * (read mTab : Matrix W4 W4 ℤ)) (read c : Matrix K146 W4 ℤ) = dot_mc5 :=
    hvm ▸ mc
  have hmg : frob ((read vTab : Matrix K146 W4 ℤ) * (read mTab : Matrix W4 W4 ℤ) * (read vTab : Matrix K146 W4 ℤ).transpose)
      (read g : Matrix K146 K146 ℤ) = dot_mg5 :=
    hvmv ▸ mg
  rw [qH5, trace_decomp5 qM5 qN5 qO5 qG (qV146 vTab) qC5 hqm_sym hqn_sym]
  rw [← scaled_eq5 o qO5 oden4 (by norm_num [oden4]) om,
      ← scaled_eq5 c qC5 cden4 (by norm_num [cden4]) cm,
      ← scaled_eq5 g qG gden4 (by norm_num [gden4]) gm]
  dsimp only [qN5, qM5, qV146]
  rw [qtrans, qmul, qmul, qfrob, qfrob, qfrob, hno, hmc, hmg]
  norm_num [releasedPrice5_noShort, den_no5, den_mc5, den_mg5, denom5, oden4, vden5, cden4, gden4]
  ring

private theorem real_trace5 {n : ℕ} (a : Matrix (Fin n) (Fin n) ℚ) :
    (a.trace : ℝ) = (toReal a).trace := by simp [Matrix.trace, Matrix.diag, toReal]

private theorem real_add5 {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℚ) :
    toReal (a + b) = toReal a + toReal b := by ext i j; simp [toReal]

private theorem real_sub5 {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℚ) :
    toReal (a - b) = toReal a - toReal b := by ext i j; simp [toReal]

private theorem real_transpose5 {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℚ) :
    toReal a.transpose = (toReal a).transpose := rfl

theorem windows_of_reward5_tables
    (rh : RiemannHypothesis)
    (vTab symYTab symZTab srTab wrTab lrTab ssBaseTab benSTab cutSTab wsTotTab lsTotTab
     zTab yTab pTab nTab mTab vmTab vmvTab o c g : FortyBoxArray.Rows)
    (hy_blk : ∀ i j : N4, ((read symYTab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble5 uDen5 1 yBlocks5) i j)
    (hz_blk : ∀ i j : N4, ((read symZTab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble5 uDen5 2 zBlocks5) i j)
    (hlfwdR : LfwdS (toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lrTab : Matrix N4 N4 ℤ) dFwd5))
    (hlfwdS : LfwdS (toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lsTotTab : Matrix N4 N4 ℤ) dFwd5))
    (hz_lin : ∀ i j : W4, (read zTab : Matrix W4 W4 ℤ) i j =
      100 * (read symZTab : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read srTab : Matrix W4 W4 ℤ) i j + (read lrTab : Matrix W4 W4 ℤ) i j))
    (hy_lin : ∀ i j : W4, (read yTab : Matrix W4 W4 ℤ) i j =
      100 * ((read symYTab : Matrix W4 W4 ℤ) i j + (read cutSTab : Matrix W4 W4 ℤ) i j) +
      scaleFwdToDen5 * ((read ssBaseTab : Matrix W4 W4 ℤ) i j + (read benSTab : Matrix W4 W4 ℤ) i j + (read lsTotTab : Matrix W4 W4 ℤ) i j))
    (hn_lin : ∀ i j : W4, (read nTab : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then denom5 else 0) + (read zTab : Matrix W4 W4 ℤ) i j + (read pTab : Matrix W4 W4 ℤ) i j)
    (hm_lin : ∀ i j : W4, (read mTab : Matrix W4 W4 ℤ) i j =
      (read nTab : Matrix W4 W4 ℤ) i j - (read yTab : Matrix W4 W4 ℤ) i j)
    (hnsym : (read nTab : Matrix W4 W4 ℤ).transpose = read nTab)
    (hmsym : (read mTab : Matrix W4 W4 ℤ).transpose = read mTab)
    (hPR : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j,
      (toReal (rationalTable (read srTab : Matrix N4 N4 ℤ) dFwd5) i j +
       toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5) i j) * (x i * x j))
    (hQR : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j,
      (toReal (rationalTable (read srTab : Matrix N4 N4 ℤ) dFwd5) i j -
       toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5) i j) * (y i * y j))
    (ρ : JointSmoothStrata.Obs) (c_rew : ℚ)
    (hS : ∀ w : BHB.Weight,
      SimpleReward w.toHeightWeight
        (toReal (rationalTable (read ssBaseTab : Matrix N4 N4 ℤ) dFwd5) +
         toReal (rationalTable (read benSTab : Matrix N4 N4 ℤ) dFwd5) +
         toReal (rationalTable (read cutSTab : Matrix N4 N4 ℤ) denomStd5))
        (toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5))
        ρ (c_rew : ℝ))
    (supR : ∀ u : RawWord, 10 < FrontierWords.cost u →
      classSum (toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5)) u = 0)
    (supS : ∀ u : RawWord, 10 < FrontierWords.cost u →
      classSum (toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5)) u = 0)
    (out : ∀ u : RawWord, FrontierWords.cost u ≤ 10 → 5 ≤ u.length →
      classSum (toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5)) u =
      classSum (toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5)) u)
    (hp : (toReal (rationalTable (read pTab : Matrix W4 W4 ℤ) denom5)).PosSemidef)
    (hm_pd : (toReal (rationalTable (read mTab : Matrix W4 W4 ℤ) denom5)).PosDef)
    (hvm : (read vmTab : Matrix K146 W4 ℤ) = (read vTab : Matrix K146 W4 ℤ) * (read mTab : Matrix W4 W4 ℤ))
    (hvmv : (read vmvTab : Matrix K146 K146 ℤ) =
      (read vTab : Matrix K146 W4 ℤ) * (read mTab : Matrix W4 W4 ℤ) * (read vTab : Matrix K146 W4 ℤ).transpose)
    (om : ∀ i j : W4, ((read o i j : ℤ) : ℚ) = (oden4 : ℚ) * qO5 i j)
    (cm : ∀ (i : K146) (j : W4), ((read c i j : ℤ) : ℚ) = (cden4 : ℚ) * qC5 i j)
    (gm : ∀ i j : K146, ((read g i j : ℤ) : ℚ) = (gden4 : ℚ) * qG i j)
    (no : frob (read nTab : Matrix W4 W4 ℤ) (read o : Matrix W4 W4 ℤ) = dot_no5)
    (mc : frob (read vmTab : Matrix K146 W4 ℤ) (read c : Matrix K146 W4 ℤ) = dot_mc5)
    (mg : frob (read vmvTab : Matrix K146 K146 ℤ) (read g : Matrix K146 K146 ℤ) = dot_mg5)
    (q : ℚ) (hq0 : (0 : ℚ) ≤ q) (hq1 : q ≤ 1)
    (hq_le : q ≤ releasedPrice5_noShort + c_rew) :
    MarkedSimpleWindows.WindowFloor (q : ℝ) id (fun T => 2 * T) ∧
    MarkedSimpleWindows.WindowFloor (q : ℝ) (fun _ => 0) id := by
  let SR := toReal (rationalTable (read srTab : Matrix N4 N4 ℤ) dFwd5)
  let WR := toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5)
  let SS := toReal (rationalTable (read ssBaseTab : Matrix N4 N4 ℤ) dFwd5) +
            toReal (rationalTable (read benSTab : Matrix N4 N4 ℤ) dFwd5) +
            toReal (rationalTable (read cutSTab : Matrix N4 N4 ℤ) denomStd5)
  let WS := toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5)
  let P_R := toReal (rationalTable (read pTab : Matrix N4 N4 ℤ) denom5)
  let V_R := toReal (qV146 vTab)
  have hz_cast : toReal (rationalTable (read zTab : Matrix N4 N4 ℤ) denom5) =
      Z5 uDen5 zBlocks5 + (SR + LfwdS WR) := by
    rw [hlfwdR]
    ext i j
    have hlin := hz_lin i j
    have hblk := hz_blk i j
    have hb_div : ((read symZTab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble5 uDen5 2 zBlocks5) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr (hblk.trans (mul_comm _ _))
    simp only [Z5, castM4, SR, toReal, rationalTable, Matrix.add_apply, hlin, ← hb_div]
    push_cast
    norm_num [denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hy_cast : toReal (rationalTable (read yTab : Matrix N4 N4 ℤ) denom5) =
      Y5 uDen5 yBlocks5 + (SS + LfwdS WS) := by
    rw [hlfwdS]
    ext i j
    have hlin := hy_lin i j
    have hblk := hy_blk i j
    have hb_div : ((read symYTab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble5 uDen5 1 yBlocks5) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr (hblk.trans (mul_comm _ _))
    simp only [Y5, castM4, SS, toReal, rationalTable, Matrix.add_apply, hlin, ← hb_div]
    push_cast
    norm_num [denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hn_cast : toReal (rationalTable (read nTab : Matrix N4 N4 ℤ) denom5) =
      selector4 + (Z5 uDen5 zBlocks5 + (SR + LfwdS WR)) + P_R := by
    rw [← hz_cast]
    ext i j
    have hlin := hn_lin i j
    have hsel : selector4 i j = if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases he : i = j <;>
        simp_all [selector4, Matrix.diagonal_apply]
    simp only [P_R, hsel, toReal, rationalTable, Matrix.add_apply, hlin]
    by_cases h0 : i = 0 ∧ j = 0
    · simp only [h0, ite_true]
      push_cast; norm_num [denom5]; ring
    · simp only [h0, ite_false]
      push_cast; ring
  have hm_cast : toReal (rationalTable (read mTab : Matrix N4 N4 ℤ) denom5) =
      selector4 + (Z5 uDen5 zBlocks5 + (SR + LfwdS WR)) + P_R - (Y5 uDen5 yBlocks5 + (SS + LfwdS WS)) := by
    rw [← hn_cast, ← hy_cast]
    ext i j
    have hlin := hm_lin i j
    simp only [toReal, rationalTable, Matrix.sub_apply, hlin]
    push_cast; ring
  have hm_psd : (selector4 + (Z5 uDen5 zBlocks5 + (SR + LfwdS WR)) + P_R - (Y5 uDen5 yBlocks5 + (SS + LfwdS WS))).PosSemidef := by
    rw [← hm_cast]; exact hm_pd.posSemidef
  have htrace_q : q ≤
      1 - (rationalTable (read nTab) denom5 * qO5).trace +
      (rationalTable (read mTab) denom5 * qH5 vTab).trace + c_rew := by
    have heq := releasedPrice5_noShort_eq_trace vTab nTab mTab vmTab vmvTab o c g hnsym hmsym hvm hvmv om cm gm no mc mg
    linarith
  have hH_eq : toReal (qH5 vTab) = H4 physicalC4 V_R := by
    have hgM : toReal qG = FrontierClusters.gramM := rfl
    have hcM : toReal qC5 = physicalC4 := rfl
    simp only [qH5, H4, V_R, real_add5, real_sub5, toReal_mul, real_transpose5, hgM, hcM]
  have hprice_r : (q : ℝ) ≤
      1 - ((selector4 + (Z5 uDen5 zBlocks5 + (SR + LfwdS WR)) + P_R) * ordinaryM4).trace +
      ((selector4 + (Z5 uDen5 zBlocks5 + (SR + LfwdS WR)) + P_R - (Y5 uDen5 yBlocks5 + (SS + LfwdS WS))) * H4 physicalC4 V_R).trace +
      (c_rew : ℝ) := by
    have hr : (q : ℝ) ≤
        1 - ((rationalTable (read nTab) denom5 * qO5).trace : ℝ) +
        ((rationalTable (read mTab) denom5 * qH5 vTab).trace : ℝ) + (c_rew : ℝ) := by
      exact_mod_cast htrace_q
    rwa [real_trace5, real_trace5, toReal_mul, toReal_mul, hn_cast, hm_cast, hH_eq,
         show toReal qO5 = ordinaryM4 from rfl] at hr
  exact windows_of_price_reward5 rh uDen5 yBlocks5 zBlocks5 yBlocks5_admissible zBlocks5_admissible
    SR WR SS WS hPR hQR ρ (c_rew : ℝ) hS supR supS out V_R P_R hp hm_psd
    (q : ℝ) (by exact_mod_cast hq0) (by exact_mod_cast hq1) hprice_r

#print axioms releasedPrice5_noShort_eq_trace
#print axioms windows_of_reward5_tables
end FrontierPriceAssembly5
end
