/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQR1_S5` for `FrontierFwd5CholQR1`. -/
import FrontierFwd5CholQR1Data
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholQR1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQR1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem dotS5_row0 : runDotBatchH 148 579 579 68 138 5 528 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row5 : runDotBatchH 148 579 579 68 138 5 533 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row10 : runDotBatchH 148 579 579 68 138 5 538 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row15 : runDotBatchH 148 579 579 68 138 5 543 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row20 : runDotBatchH 148 579 579 68 138 5 548 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row25 : runDotBatchH 148 579 579 68 138 5 553 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row30 : runDotBatchH 148 579 579 68 138 5 558 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row35 : runDotBatchH 148 579 579 68 138 5 563 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row40 : runDotBatchH 148 579 579 68 138 5 568 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row45 : runDotBatchH 148 579 579 68 138 5 573 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row50 : runDotBatchH 148 579 579 68 138 1 578 pbList tabL tabG = true := by decide +kernel
theorem dotS5 : runDotBatchH 148 579 579 68 138 51 528 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 46 528 pbList tabL tabG dotS5_row0 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 41 533 pbList tabL tabG dotS5_row5 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 36 538 pbList tabL tabG dotS5_row10 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 31 543 pbList tabL tabG dotS5_row15 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 26 548 pbList tabL tabG dotS5_row20 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 21 553 pbList tabL tabG dotS5_row25 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 16 558 pbList tabL tabG dotS5_row30 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 11 563 pbList tabL tabG dotS5_row35 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 6 568 pbList tabL tabG dotS5_row40 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 1 573 pbList tabL tabG dotS5_row45 ?_
  exact dotS5_row50
end
end FrontierFwd5CholQR1_S5
