/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Parametric rational/real 5-stratum (`1, 1/2, 1/3, 1/4, 0`) trace assembly and both-window
   distinct-zero theorem (`FrontierDistinctAssembly5`) for Stage 2 Option 5 (`W = 580, K' = 146`),
   keeping zero heavy kernel reductions in the assembly file so it typechecks in seconds.
   Apache-2.0. -/
import DistinctMultiStrata580
import FrontierPriceAssembly5
noncomputable section
namespace FrontierDistinctAssembly5
open Filter Topology
open Distinct67 Frontier580 Frontier580Finite5 FrontierPriceAssembly5
open Frontier318 (RawWord)
open Frontier318Finite (rationalTable toReal toReal_mul frob frob_trace qmul qtrans qfrob qG)
open FortyBoxArray (read)
open Matrix BigOperators

def denomDist5 : ℤ := 2 * denom5

theorem denomDist5_val : denomDist5 = 1763579982364200000000000000000000 := by
  norm_num [denomDist5, denom5]

private theorem scaled_eq_dist {m n} (x : FortyBoxArray.Rows) (q : Matrix (Fin m) (Fin n) ℚ)
    (d : ℤ) (ne : (d : ℚ) ≠ 0) (hit : ∀ i j, ((read x i j : ℤ) : ℚ) = (d : ℚ) * q i j) :
    rationalTable (read x) d = q := by
  apply Matrix.ext; intro i j
  exact (div_eq_iff ne).mpr ((hit i j).trans (mul_comm _ _))

private theorem trace_of_left_sym_dist {ι R} [Fintype ι] [CommRing R] (a b : Matrix ι ι R)
    (sym : a.transpose = a) : (a * b).trace = frob a b := by
  rw [frob_trace, ← Matrix.trace_transpose (a * b), Matrix.transpose_mul, sym, Matrix.trace_mul_comm]

private theorem trace_decomp_dist {i j R} [Fintype i] [Fintype j] [CommRing R]
    (m k o : Matrix i i R) (g : Matrix j j R) (v c : Matrix j i R)
    (ms : m.transpose = m) (ks : k.transpose = k) :
    -(k * o).trace + (m * (c.transpose * v + v.transpose * c - v.transpose * g * v)).trace =
      -frob k o + 2 * frob (v * m) c - frob (v * m * v.transpose) g := by
  have h1 : (m * (c.transpose * v)).trace = frob (v * m) c := by
    rw [frob_trace, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h2 : (m * (v.transpose * c)).trace = frob (v * m) c := by
    rw [frob_trace, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.trace_transpose (c * m * v.transpose)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ms, Matrix.mul_assoc]
  have vms : (v * m * v.transpose).transpose = v * m * v.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ms, Matrix.mul_assoc]
  have h3 : (m * (v.transpose * g * v)).trace = frob (v * m * v.transpose) g := by
    rw [← trace_of_left_sym_dist _ _ vms, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, h1, h2, h3, trace_of_left_sym_dist _ _ ks]
  ring

theorem distinctPrice_noShort_eq_trace
    (vTab kTab m1Tab vm1Tab vmv1Tab o c g : FortyBoxArray.Rows)
    (dot_ko dot_m1c dot_m1g : ℤ)
    (hksym : (read kTab : Matrix W4 W4 ℤ).transpose = read kTab)
    (hmsym : (read m1Tab : Matrix W4 W4 ℤ).transpose = read m1Tab)
    (hvm : (read vm1Tab : Matrix K146 W4 ℤ) = (read vTab : Matrix K146 W4 ℤ) * (read m1Tab : Matrix W4 W4 ℤ))
    (hvmv : (read vmv1Tab : Matrix K146 K146 ℤ) =
      (read vTab : Matrix K146 W4 ℤ) * (read m1Tab : Matrix W4 W4 ℤ) * (read vTab : Matrix K146 W4 ℤ).transpose)
    (om : ∀ i j : W4, ((read o i j : ℤ) : ℚ) = (oden4 : ℚ) * qO5 i j)
    (cm : ∀ (i : K146) (j : W4), ((read c i j : ℤ) : ℚ) = (cden4 : ℚ) * qC5 i j)
    (gm : ∀ i j : K146, ((read g i j : ℤ) : ℚ) = (gden4 : ℚ) * qG i j)
    (ko : frob (read kTab : Matrix W4 W4 ℤ) (read o : Matrix W4 W4 ℤ) = dot_ko)
    (mc : frob (read vm1Tab : Matrix K146 W4 ℤ) (read c : Matrix K146 W4 ℤ) = dot_m1c)
    (mg : frob (read vmv1Tab : Matrix K146 K146 ℤ) (read g : Matrix K146 K146 ℤ) = dot_m1g) :
    -(dot_ko : ℚ) / (denomDist5 * oden4 : ℚ) +
      2 * (dot_m1c : ℚ) / (denomDist5 * vden5 * cden4 : ℚ) -
      (dot_m1g : ℚ) / (denomDist5 * vden5 * vden5 * gden4 : ℚ) =
      -(rationalTable (read kTab) denomDist5 * qO5).trace +
      (rationalTable (read m1Tab) denomDist5 * qH5 vTab).trace := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  let qK := rationalTable (read kTab : Matrix W4 W4 ℤ) denomDist5
  let qM1 := rationalTable (read m1Tab : Matrix W4 W4 ℤ) denomDist5
  have hqk_sym : qK.transpose = qK := by rw [qtrans, hksym]
  have hqm_sym : qM1.transpose = qM1 := by rw [qtrans, hmsym]
  have hmc : frob ((read vTab : Matrix K146 W4 ℤ) * (read m1Tab : Matrix W4 W4 ℤ)) (read c : Matrix K146 W4 ℤ) = dot_m1c :=
    hvm ▸ mc
  have hmg : frob ((read vTab : Matrix K146 W4 ℤ) * (read m1Tab : Matrix W4 W4 ℤ) * (read vTab : Matrix K146 W4 ℤ).transpose)
      (read g : Matrix K146 K146 ℤ) = dot_m1g :=
    hvmv ▸ mg
  rw [qH5, trace_decomp_dist qM1 qK qO5 qG (qV146 vTab) qC5 hqm_sym hqk_sym]
  rw [← scaled_eq_dist o qO5 oden4 (by norm_num [oden4]) om,
      ← scaled_eq_dist c qC5 cden4 (by norm_num [cden4]) cm,
      ← scaled_eq_dist g qG gden4 (by norm_num [gden4]) gm]
  dsimp only [qK, qM1, qV146]
  rw [qtrans, qmul, qmul, qfrob, qfrob, qfrob, ko, hmc, hmg]
  norm_num [denomDist5, denom5, oden4, vden5, cden4, gden4]
  ring

private theorem real_trace_d {n : ℕ} (a : Matrix (Fin n) (Fin n) ℚ) :
    (a.trace : ℝ) = (toReal a).trace := by simp [Matrix.trace, Matrix.diag, toReal]

private theorem real_add_d {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℚ) :
    toReal (a + b) = toReal a + toReal b := by ext i j; simp [toReal]

private theorem real_sub_d {m n : ℕ} (a b : Matrix (Fin m) (Fin n) ℚ) :
    toReal (a - b) = toReal a - toReal b := by ext i j; simp [toReal]

private theorem real_transpose_d {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℚ) :
    toReal a.transpose = (toReal a).transpose := rfl

private theorem assemble5_eq_assemble6 (D m : ℕ) (bs : List Block5) :
    assemble5 D m bs = assemble6 D m (bs.map Block6.b5) := by
  unfold assemble5 assemble6
  rw [List.foldl_map]
  rfl

private theorem zBlocks5_b6_admissible :
    ∀ b ∈ zBlocks5.map Block6.b5, admissibleBlock6 b = true := by
  intro b hb
  obtain ⟨b5, hb5, rfl⟩ := List.mem_map.mp hb
  exact zBlocks5_admissible b5 hb5

private theorem S4_eq_S4g_gate1 (w : TMA.HeightWeight) (T : ℝ) (i j : N4) :
    S4 w T i j = S4g gate1 w T i j := rfl

private theorem selector4_apply (i j : N4) :
    selector4 i j = if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases he : i = j <;>
    simp_all [selector4]

theorem windows_of_distinct5_tables
    (rh : RiemannHypothesis)
    (extraY1 extraZ2 z3Blocks z4Blocks z5Blocks : List Block6)
    (hextraY1 : ∀ b ∈ extraY1, admissibleBlock6 b = true)
    (hextraZ2 : ∀ b ∈ extraZ2, admissibleBlock6 b = true)
    (hz3_adm : ∀ b ∈ z3Blocks, admissibleBlock6 b = true)
    (hz4_adm : ∀ b ∈ z4Blocks, admissibleBlock6 b = true)
    (hz5_adm : ∀ b ∈ z5Blocks, admissibleBlock6 b = true)
    (vTab symYTab symZTab symExY1Tab symExZ2Tab symZ3Tab symZ4Tab symZ5Tab
     srTab wrTab lrTab ssBaseTab benSTab cutSTab wsTotTab lsTotTab
     yOptTab zOptTab y1Tab z2Tab z3Tab z4Tab z5geTab
     p2Tab kTab m1Tab p3Tab p4Tab p5Tab vm1Tab vmv1Tab o c g : FortyBoxArray.Rows)
    (dot_ko dot_m1c dot_m1g : ℤ)
    (hy_blk : ∀ i j : N4, ((read symYTab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble5 uDen5 1 yBlocks5) i j)
    (hz_blk : ∀ i j : N4, ((read symZTab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble5 uDen5 2 zBlocks5) i j)
    (hexY1_blk : ∀ i j : N4, ((read symExY1Tab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 1 extraY1) i j)
    (hexZ2_blk : ∀ i j : N4, ((read symExZ2Tab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 2 extraZ2) i j)
    (hz3_blk : ∀ i j : N4, ((read symZ3Tab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 3 z3Blocks) i j)
    (hz4_blk : ∀ i j : N4, ((read symZ4Tab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 4 z4Blocks) i j)
    (hz5_blk : ∀ i j : N4, ((read symZ5Tab i j : ℤ) : ℚ) = (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 5 z5Blocks) i j)
    (hlfwdR : LfwdS (toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lrTab : Matrix N4 N4 ℤ) dFwd5))
    (hlfwdS : LfwdS (toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5)) =
      toReal (rationalTable (read lsTotTab : Matrix N4 N4 ℤ) dFwd5))
    (hzOpt_lin : ∀ i j : W4, (read zOptTab : Matrix W4 W4 ℤ) i j =
      100 * (read symZTab : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read srTab : Matrix W4 W4 ℤ) i j + (read lrTab : Matrix W4 W4 ℤ) i j))
    (hyOpt_lin : ∀ i j : W4, (read yOptTab : Matrix W4 W4 ℤ) i j =
      100 * ((read symYTab : Matrix W4 W4 ℤ) i j + (read cutSTab : Matrix W4 W4 ℤ) i j) +
      scaleFwdToDen5 * ((read ssBaseTab : Matrix W4 W4 ℤ) i j + (read benSTab : Matrix W4 W4 ℤ) i j + (read lsTotTab : Matrix W4 W4 ℤ) i j))
    (hy1_lin : ∀ i j : W4, (read y1Tab : Matrix W4 W4 ℤ) i j =
      (read yOptTab : Matrix W4 W4 ℤ) i j + 100 * (read symExY1Tab : Matrix W4 W4 ℤ) i j)
    (hz2_lin : ∀ i j : W4, (read z2Tab : Matrix W4 W4 ℤ) i j =
      (read zOptTab : Matrix W4 W4 ℤ) i j + 100 * (read symExZ2Tab : Matrix W4 W4 ℤ) i j)
    (hz3_lin : ∀ i j : W4, (read z3Tab : Matrix W4 W4 ℤ) i j =
      100 * (read symZ3Tab : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read srTab : Matrix W4 W4 ℤ) i j + (read lrTab : Matrix W4 W4 ℤ) i j))
    (hz4_lin : ∀ i j : W4, (read z4Tab : Matrix W4 W4 ℤ) i j =
      100 * (read symZ4Tab : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read srTab : Matrix W4 W4 ℤ) i j + (read lrTab : Matrix W4 W4 ℤ) i j))
    (hz5ge_lin : ∀ i j : W4, (read z5geTab : Matrix W4 W4 ℤ) i j =
      100 * (read symZ5Tab : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read srTab : Matrix W4 W4 ℤ) i j + (read lrTab : Matrix W4 W4 ℤ) i j))
    (hk_lin : ∀ i j : W4, (read kTab : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then -denom5 else 0) + (read z2Tab : Matrix W4 W4 ℤ) i j + (read p2Tab : Matrix W4 W4 ℤ) i j)
    (hm1_lin : ∀ i j : W4, (read m1Tab : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then denomDist5 else 0) + (read kTab : Matrix W4 W4 ℤ) i j - (read y1Tab : Matrix W4 W4 ℤ) i j)
    (hp3_lin : ∀ i j : W4, (read p3Tab : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then 587859994121400000000000000000000 else 0) + (read kTab : Matrix W4 W4 ℤ) i j - (read z3Tab : Matrix W4 W4 ℤ) i j)
    (hp4_lin : ∀ i j : W4, (read p4Tab : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then 440894995591050000000000000000000 else 0) + (read kTab : Matrix W4 W4 ℤ) i j - (read z4Tab : Matrix W4 W4 ℤ) i j)
    (hp5_lin : ∀ i j : W4, (read p5Tab : Matrix W4 W4 ℤ) i j =
      (read kTab : Matrix W4 W4 ℤ) i j - (read z5geTab : Matrix W4 W4 ℤ) i j)
    (hksym : (read kTab : Matrix W4 W4 ℤ).transpose = read kTab)
    (hmsym : (read m1Tab : Matrix W4 W4 ℤ).transpose = read m1Tab)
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
    (hp2_pd : (toReal (rationalTable (read p2Tab : Matrix W4 W4 ℤ) denomDist5)).PosDef)
    (hm1_pd : (toReal (rationalTable (read m1Tab : Matrix W4 W4 ℤ) denomDist5)).PosDef)
    (hp3_pd : (toReal (rationalTable (read p3Tab : Matrix W4 W4 ℤ) denomDist5)).PosDef)
    (hp4_pd : (toReal (rationalTable (read p4Tab : Matrix W4 W4 ℤ) denomDist5)).PosDef)
    (hp5_pd : (toReal (rationalTable (read p5Tab : Matrix W4 W4 ℤ) denomDist5)).PosDef)
    (hvm : (read vm1Tab : Matrix K146 W4 ℤ) = (read vTab : Matrix K146 W4 ℤ) * (read m1Tab : Matrix W4 W4 ℤ))
    (hvmv : (read vmv1Tab : Matrix K146 K146 ℤ) =
      (read vTab : Matrix K146 W4 ℤ) * (read m1Tab : Matrix W4 W4 ℤ) * (read vTab : Matrix K146 W4 ℤ).transpose)
    (om : ∀ i j : W4, ((read o i j : ℤ) : ℚ) = (oden4 : ℚ) * qO5 i j)
    (cm : ∀ (i : K146) (j : W4), ((read c i j : ℤ) : ℚ) = (cden4 : ℚ) * qC5 i j)
    (gm : ∀ i j : K146, ((read g i j : ℤ) : ℚ) = (gden4 : ℚ) * qG i j)
    (ko : frob (read kTab : Matrix W4 W4 ℤ) (read o : Matrix W4 W4 ℤ) = dot_ko)
    (mc : frob (read vm1Tab : Matrix K146 W4 ℤ) (read c : Matrix K146 W4 ℤ) = dot_m1c)
    (mg : frob (read vmv1Tab : Matrix K146 K146 ℤ) (read g : Matrix K146 K146 ℤ) = dot_m1g)
    (q : ℚ) (hq0 : (0 : ℚ) ≤ q) (hq1 : q ≤ 1)
    (hq_le : q ≤ -(dot_ko : ℚ) / (denomDist5 * oden4 : ℚ) +
      2 * (dot_m1c : ℚ) / (denomDist5 * vden5 * cden4 : ℚ) -
      (dot_m1g : ℚ) / (denomDist5 * vden5 * vden5 * gden4 : ℚ) + c_rew / 2) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((q : ℝ) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ (Zeta23.N0star T (2 * T) : ℝ)) ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((q : ℝ) - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ (Zeta23.N0star 0 T : ℝ)) := by
  let SR := toReal (rationalTable (read srTab : Matrix N4 N4 ℤ) dFwd5)
  let WR := toReal (rationalTable (read wrTab : Matrix N4 N4 ℤ) dFwd5)
  let SS := toReal (rationalTable (read ssBaseTab : Matrix N4 N4 ℤ) dFwd5) +
            toReal (rationalTable (read benSTab : Matrix N4 N4 ℤ) dFwd5) +
            toReal (rationalTable (read cutSTab : Matrix N4 N4 ℤ) denomStd5)
  let WS := toReal (rationalTable (read wsTotTab : Matrix N4 N4 ℤ) dFwd5)
  let V_R := toReal (qV146 vTab)
  let K_R := toReal (rationalTable (read kTab : Matrix N4 N4 ℤ) denomDist5)
  let Y1_R := (1 / 2 : ℝ) • (Y5 uDen5 yBlocks5 + Z6 uDen5 1 extraY1 + (SS + LfwdS WS))
  let Z2_R := (1 / 2 : ℝ) • (Z5 uDen5 zBlocks5 + Z6 uDen5 2 extraZ2 + (SR + LfwdS WR))
  let Z3_R := (1 / 2 : ℝ) • (Z6 uDen5 3 z3Blocks + (SR + LfwdS WR))
  let Z4_R := (1 / 2 : ℝ) • (Z6 uDen5 4 z4Blocks + (SR + LfwdS WR))
  let Z5_R := (1 / 2 : ℝ) • (Z6 uDen5 5 z5Blocks + (SR + LfwdS WR))
  have hy1_cast : toReal (rationalTable (read y1Tab : Matrix N4 N4 ℤ) denomDist5) = Y1_R := by
    dsimp only [Y1_R]
    rw [hlfwdS]
    ext i j
    have hl1 := hy1_lin i j
    have hl0 := hyOpt_lin i j
    have hb0 : ((read symYTab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble5 uDen5 1 yBlocks5) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hy_blk i j).trans (mul_comm _ _))
    have hb1 : ((read symExY1Tab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble6 uDen5 1 extraY1) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hexY1_blk i j).trans (mul_comm _ _))
    simp only [Y5, Z6, castM4, SS, toReal, rationalTable, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      hl1, hl0, ← hb0, ← hb1]
    push_cast
    norm_num [denomDist5, denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hz2_cast : toReal (rationalTable (read z2Tab : Matrix N4 N4 ℤ) denomDist5) = Z2_R := by
    dsimp only [Z2_R]
    rw [hlfwdR]
    ext i j
    have hl1 := hz2_lin i j
    have hl0 := hzOpt_lin i j
    have hb0 : ((read symZTab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble5 uDen5 2 zBlocks5) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hz_blk i j).trans (mul_comm _ _))
    have hb1 : ((read symExZ2Tab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble6 uDen5 2 extraZ2) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hexZ2_blk i j).trans (mul_comm _ _))
    simp only [Z5, Z6, castM4, SR, toReal, rationalTable, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      hl1, hl0, ← hb0, ← hb1]
    push_cast
    norm_num [denomDist5, denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hz3_cast : toReal (rationalTable (read z3Tab : Matrix N4 N4 ℤ) denomDist5) = Z3_R := by
    dsimp only [Z3_R]
    rw [hlfwdR]
    ext i j
    have hl := hz3_lin i j
    have hb : ((read symZ3Tab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble6 uDen5 3 z3Blocks) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hz3_blk i j).trans (mul_comm _ _))
    simp only [Z6, castM4, SR, toReal, rationalTable, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hl, ← hb]
    push_cast
    norm_num [denomDist5, denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hz4_cast : toReal (rationalTable (read z4Tab : Matrix N4 N4 ℤ) denomDist5) = Z4_R := by
    dsimp only [Z4_R]
    rw [hlfwdR]
    ext i j
    have hl := hz4_lin i j
    have hb : ((read symZ4Tab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble6 uDen5 4 z4Blocks) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hz4_blk i j).trans (mul_comm _ _))
    simp only [Z6, castM4, SR, toReal, rationalTable, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hl, ← hb]
    push_cast
    norm_num [denomDist5, denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hz5_cast : toReal (rationalTable (read z5geTab : Matrix N4 N4 ℤ) denomDist5) = Z5_R := by
    dsimp only [Z5_R]
    rw [hlfwdR]
    ext i j
    have hl := hz5ge_lin i j
    have hb : ((read symZ5Tab i j : ℤ) : ℚ) / (denomStd5 : ℚ) = symmBank4 (assemble6 uDen5 5 z5Blocks) i j :=
      (div_eq_iff (by norm_num [denomStd5] : (denomStd5 : ℚ) ≠ 0)).mpr ((hz5_blk i j).trans (mul_comm _ _))
    simp only [Z6, castM4, SR, toReal, rationalTable, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hl, ← hb]
    push_cast
    norm_num [denomDist5, denom5, denomStd5, dFwd5, scaleFwdToDen5]
    ring
  have hm1_cast : toReal (rationalTable (read m1Tab : Matrix N4 N4 ℤ) denomDist5) = selector4 + K_R - Y1_R := by
    rw [← hy1_cast]
    ext i j
    have hl := hm1_lin i j
    simp only [K_R, selector4_apply, toReal, rationalTable, Matrix.add_apply, Matrix.sub_apply, hl]
    by_cases h0 : i = 0 ∧ j = 0
    · simp only [h0]; push_cast; norm_num [denomDist5, denom5]; ring
    · simp only [h0, ite_false]; push_cast; ring
  have hp2_cast : toReal (rationalTable (read p2Tab : Matrix N4 N4 ℤ) denomDist5) = (1 / 2 : ℝ) • selector4 + K_R - Z2_R := by
    rw [← hz2_cast]
    ext i j
    have hl := hk_lin i j
    simp only [K_R, selector4_apply, toReal, rationalTable, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hl]
    by_cases h0 : i = 0 ∧ j = 0
    · simp only [h0]; push_cast; norm_num [denomDist5, denom5]; ring
    · simp only [h0, ite_false]; push_cast; ring
  have hp3_cast : toReal (rationalTable (read p3Tab : Matrix N4 N4 ℤ) denomDist5) = (1 / 3 : ℝ) • selector4 + K_R - Z3_R := by
    rw [← hz3_cast]
    ext i j
    have hl := hp3_lin i j
    simp only [K_R, selector4_apply, toReal, rationalTable, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hl]
    by_cases h0 : i = 0 ∧ j = 0
    · simp only [h0]; push_cast; norm_num [denomDist5, denom5]; ring
    · simp only [h0, ite_false]; push_cast; ring
  have hp4_cast : toReal (rationalTable (read p4Tab : Matrix N4 N4 ℤ) denomDist5) = (1 / 4 : ℝ) • selector4 + K_R - Z4_R := by
    rw [← hz4_cast]
    ext i j
    have hl := hp4_lin i j
    simp only [K_R, selector4_apply, toReal, rationalTable, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hl]
    by_cases h0 : i = 0 ∧ j = 0
    · simp only [h0]; push_cast; norm_num [denomDist5, denom5]; ring
    · simp only [h0, ite_false]; push_cast; ring
  have hp5_cast : toReal (rationalTable (read p5Tab : Matrix N4 N4 ℤ) denomDist5) = K_R - Z5_R := by
    rw [← hz5_cast]
    ext i j
    have hl := hp5_lin i j
    simp only [K_R, toReal, rationalTable, Matrix.sub_apply, hl]
    push_cast; ring
  have hm1_psd : (selector4 + K_R - Y1_R).PosSemidef := by rw [← hm1_cast]; exact hm1_pd.posSemidef
  have hp2_psd : ((1 / 2 : ℝ) • selector4 + K_R - Z2_R).PosSemidef := by rw [← hp2_cast]; exact hp2_pd.posSemidef
  have hp3_psd : ((1 / 3 : ℝ) • selector4 + K_R - Z3_R).PosSemidef := by rw [← hp3_cast]; exact hp3_pd.posSemidef
  have hp4_psd : ((1 / 4 : ℝ) • selector4 + K_R - Z4_R).PosSemidef := by rw [← hp4_cast]; exact hp4_pd.posSemidef
  have hp5_psd : (K_R - Z5_R).PosSemidef := by rw [← hp5_cast]; exact hp5_pd.posSemidef
  have htrace_q : q ≤
      -(rationalTable (read kTab) denomDist5 * qO5).trace +
      (rationalTable (read m1Tab) denomDist5 * qH5 vTab).trace + c_rew / 2 := by
    have heq := distinctPrice_noShort_eq_trace vTab kTab m1Tab vm1Tab vmv1Tab o c g dot_ko dot_m1c dot_m1g
      hksym hmsym hvm hvmv om cm gm ko mc mg
    linarith
  have hH_eq : toReal (qH5 vTab) = H4 physicalC4 V_R := by
    have hgM : toReal qG = FrontierClusters.gramM := rfl
    have hcM : toReal qC5 = physicalC4 := rfl
    simp only [qH5, H4, V_R, real_add_d, real_sub_d, toReal_mul, real_transpose_d, hgM, hcM]
  have hprice_r : (q : ℝ) ≤
      -(K_R * ordinaryM4).trace + ((selector4 + K_R - Y1_R) * H4 physicalC4 V_R).trace + ((c_rew : ℝ) / 2) := by
    have hr : (q : ℝ) ≤
        -((rationalTable (read kTab) denomDist5 * qO5).trace : ℝ) +
        ((rationalTable (read m1Tab) denomDist5 * qH5 vTab).trace : ℝ) + ((c_rew : ℝ) / 2) := by
      exact_mod_cast htrace_q
    rwa [real_trace_d, real_trace_d, toReal_mul, toReal_mul, hm1_cast, hH_eq,
         show toReal qO5 = ordinaryM4 from rfl] at hr
  refine windows_of_5strata rh V_R K_R Y1_R Z2_R Z3_R Z4_R Z5_R (1 / 3 : ℝ) (1 / 4 : ℝ) ((c_rew : ℝ) / 2) (q : ℝ)
    le_rfl le_rfl (by exact_mod_cast hq0) (by exact_mod_cast hq1)
    hm1_psd hp2_psd hp3_psd hp4_psd hp5_psd ?_ hprice_r
  intro w t s1 s2 s3 s4 ht hs1 hs2 hs3 hs4
  have hs1g : ∀ i j, Tendsto (fun n => S4g gate1 w.toHeightWeight (t n) i j) atTop (𝓝 (s1 i j)) := hs1
  let s5 : NN4 := fun i j => (ordinaryAt4 i j : ℝ) - s1 i j - s2 i j - s3 i j - s4 i j
  have hs5 : ∀ i j, Tendsto (fun n => S4g gate5ge w.toHeightWeight (t n) i j) atTop (𝓝 (s5 i j)) :=
    s5_tendsto rh w.toHeightWeight ht hs1 hs2 hs3 hs4
  have hs5_mat : ordinaryM4 - asMat4 s1 - asMat4 s2 - asMat4 s3 - asMat4 s4 = asMat4 s5 := by
    ext i j; rfl
  rw [hs5_mat]
  rw [trace_symmetric4 Y1_R (asMat4 s1) (cluster_symmetric4 w.toHeightWeight hs1),
      trace_symmetric4 Z2_R (asMat4 s2) (cluster_symmetric4g w.toHeightWeight hs2),
      trace_symmetric4 Z3_R (asMat4 s3) (cluster_symmetric4g w.toHeightWeight hs3),
      trace_symmetric4 Z4_R (asMat4 s4) (cluster_symmetric4g w.toHeightWeight hs4),
      trace_symmetric4 Z5_R (asMat4 s5) (cluster_symmetric4g w.toHeightWeight hs5)]
  obtain ⟨hy5_nn, _⟩ := structural_cluster5 rh w.toHeightWeight uDen5 yBlocks5 zBlocks5 yBlocks5_admissible zBlocks5_admissible ht hs1
  have hy1_ex := cluster_bank6_gen rh w.toHeightWeight 1 gate1_mask
    (fun k hk => by unfold gate1; split_ifs with h <;> [omega; rfl]) uDen5 extraY1 hextraY1 ht hs1g
  have hz2_b5 := cluster_bank6_gen rh w.toHeightWeight 2 gate2_mask
    (fun k hk => by unfold gate2; split_ifs with h <;> [omega; rfl]) uDen5 (zBlocks5.map Block6.b5) zBlocks5_b6_admissible ht hs2
  have hz2_ex := cluster_bank6_gen rh w.toHeightWeight 2 gate2_mask
    (fun k hk => by unfold gate2; split_ifs with h <;> [omega; rfl]) uDen5 extraZ2 hextraZ2 ht hs2
  have hz3_nn := cluster_bank6_gen rh w.toHeightWeight 3 gate3_mask
    (fun k hk => by unfold gate3; split_ifs with h <;> [omega; rfl]) uDen5 z3Blocks hz3_adm ht hs3
  have hz4_nn := cluster_bank6_gen rh w.toHeightWeight 4 gate4_mask
    (fun k hk => by unfold gate4; split_ifs with h <;> [omega; rfl]) uDen5 z4Blocks hz4_adm ht hs4
  have hz5_nn := cluster_bank6_gen rh w.toHeightWeight 5 gate5ge_mask
    (fun k hk => by unfold gate5ge; split_ifs with h <;> [omega; rfl]) uDen5 z5Blocks hz5_adm ht hs5
  have fc := forward_cluster_sym4 rh w.toHeightWeight SR WR SS WS hPR hQR ρ (c_rew : ℝ) (hS w) supR supS out ht hs1
  have hz5_eq : Z5 uDen5 zBlocks5 = Z6 uDen5 2 (zBlocks5.map Block6.b5) := by
    simp only [Z5, Z6, assemble5_eq_assemble6]
  have e1 : (∑ i, ∑ j, Y1_R i j * asMat4 s1 i j) =
      (1 / 2 : ℝ) * ((∑ i, ∑ j, (symmBank4 (assemble5 uDen5 1 yBlocks5) i j : ℝ) * s1 i j) +
        pairR (Z6 uDen5 1 extraY1) s1 + pairR (SS + LfwdS WS) s1) := by
    simp only [Y1_R, pairR, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Y5, castM4, asMat4,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : (∑ i, ∑ j, Z2_R i j * asMat4 s2 i j) =
      (1 / 2 : ℝ) * (pairR (Z6 uDen5 2 (zBlocks5.map Block6.b5)) s2 +
        pairR (Z6 uDen5 2 extraZ2) s2 + pairR (SR + LfwdS WR) s2) := by
    rw [← hz5_eq]
    simp only [Z2_R, pairR, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, asMat4,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : (∑ i, ∑ j, Z3_R i j * asMat4 s3 i j) =
      (1 / 2 : ℝ) * (pairR (Z6 uDen5 3 z3Blocks) s3 + pairR (SR + LfwdS WR) s3) := by
    simp only [Z3_R, pairR, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, asMat4,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : (∑ i, ∑ j, Z4_R i j * asMat4 s4 i j) =
      (1 / 2 : ℝ) * (pairR (Z6 uDen5 4 z4Blocks) s4 + pairR (SR + LfwdS WR) s4) := by
    simp only [Z4_R, pairR, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, asMat4,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e5 : (∑ i, ∑ j, Z5_R i j * asMat4 s5 i j) =
      (1 / 2 : ℝ) * (pairR (Z6 uDen5 5 z5Blocks) s5 + pairR (SR + LfwdS WR) s5) := by
    simp only [Z5_R, pairR, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, asMat4,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have efwd : pairR (SR + LfwdS WR) s2 + pairR (SR + LfwdS WR) s3 +
      pairR (SR + LfwdS WR) s4 + pairR (SR + LfwdS WR) s5 =
      pairR (SR + LfwdS WR) ordinaryR4 - pairR (SR + LfwdS WR) s1 := by
    simp only [pairR, s5, ordinaryR4, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3, e4, e5]
  linarith

#print axioms distinctPrice_noShort_eq_trace
#print axioms windows_of_distinct5_tables
end FrontierDistinctAssembly5
end
