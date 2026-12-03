/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Glue assembly of `supR_ok`, `supS_ok`, and `out_ok` from decoupled zero-trie
   delta-plan shards (`Code0..3`, `CodeOut`, `Part0..5`, `R0..3`, `OutR`, `S0..3`, `OutS`). -/
import FrontierCheckFwd5_Code0
import FrontierCheckFwd5_Code1
import FrontierCheckFwd5_Code2
import FrontierCheckFwd5_Code3
import FrontierCheckFwd5_CodeOut
import FrontierCheckFwd5_Part0
import FrontierCheckFwd5_Part1
import FrontierCheckFwd5_Part2
import FrontierCheckFwd5_Part3
import FrontierCheckFwd5_Part4
import FrontierCheckFwd5_Part5
import FrontierCheckFwd5_R0
import FrontierCheckFwd5_R1
import FrontierCheckFwd5_R2
import FrontierCheckFwd5_R3
import FrontierCheckFwd5_OutR
import FrontierCheckFwd5_S0
import FrontierCheckFwd5_S1
import FrontierCheckFwd5_S2
import FrontierCheckFwd5_S3
import FrontierCheckFwd5_OutS

namespace FrontierFwd5Classes
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierFwd5Plans FrontierPriceFwd5
open Frontier318 (RawWord)
open Frontier318Finite (rationalTable toReal)
open FortyBoxArray (read)

noncomputable section

private theorem allRows_part :
    ∀ i < 580, RowPartOK nSup0 nSup1 nSup2 nSup3 nOutCls
      supPlan0 supPlan1 supPlan2 supPlan3 outPlan i := by
  intro i hi
  by_cases h1 : i < 60
  · exact FrontierCheckFwd5_Part0.part0_ok i (Nat.zero_le i) h1
  · by_cases h2 : i < 125
    · exact FrontierCheckFwd5_Part1.part1_ok i (by omega) h2
    · by_cases h3 : i < 200
      · exact FrontierCheckFwd5_Part2.part2_ok i (by omega) h3
      · by_cases h4 : i < 285
        · exact FrontierCheckFwd5_Part3.part3_ok i (by omega) h4
        · by_cases h5 : i < 395
          · exact FrontierCheckFwd5_Part4.part4_ok i (by omega) h5
          · exact FrontierCheckFwd5_Part5.part5_ok i (by omega) hi

theorem supR_ok : ∀ u : RawWord, 10 < FrontierWords.cost u →
    classSum (toReal (rationalTable (read wRFwd : Matrix N4 N4 ℤ) dFwd5)) u = 0 :=
  sup_of_delta_checks
    FrontierCheckFwd5_OutR.symR_ok
    FrontierCheckFwd5_Code0.code0_ok
    FrontierCheckFwd5_Code1.code1_ok
    FrontierCheckFwd5_Code2.code2_ok
    FrontierCheckFwd5_Code3.code3_ok
    FrontierCheckFwd5_Code0.supChain_ok
    allRows_part
    FrontierCheckFwd5_R0.r0_ok
    FrontierCheckFwd5_R1.r1_ok
    FrontierCheckFwd5_R2.r2_ok
    FrontierCheckFwd5_R3.r3_ok

theorem supS_ok : ∀ u : RawWord, 10 < FrontierWords.cost u →
    classSum (toReal (rationalTable (read wStotFwd : Matrix N4 N4 ℤ) dFwd5)) u = 0 :=
  sup_of_delta_checks
    FrontierCheckFwd5_OutS.symS_ok
    FrontierCheckFwd5_Code0.code0_ok
    FrontierCheckFwd5_Code1.code1_ok
    FrontierCheckFwd5_Code2.code2_ok
    FrontierCheckFwd5_Code3.code3_ok
    FrontierCheckFwd5_Code0.supChain_ok
    allRows_part
    FrontierCheckFwd5_S0.s0_ok
    FrontierCheckFwd5_S1.s1_ok
    FrontierCheckFwd5_S2.s2_ok
    FrontierCheckFwd5_S3.s3_ok

theorem out_ok : ∀ u : RawWord, FrontierWords.cost u ≤ 10 → 5 ≤ u.length →
    classSum (toReal (rationalTable (read wRFwd : Matrix N4 N4 ℤ) dFwd5)) u =
    classSum (toReal (rationalTable (read wStotFwd : Matrix N4 N4 ℤ) dFwd5)) u :=
  out_of_delta_checks
    FrontierCheckFwd5_OutR.symR_ok
    FrontierCheckFwd5_OutS.symS_ok
    FrontierCheckFwd5_CodeOut.codeOut_ok
    FrontierCheckFwd5_CodeOut.outVec_len
    allRows_part
    FrontierCheckFwd5_OutR.outR_ok
    FrontierCheckFwd5_OutS.outS_ok

#print axioms supR_ok
#print axioms supS_ok
#print axioms out_ok
end
end FrontierFwd5Classes
