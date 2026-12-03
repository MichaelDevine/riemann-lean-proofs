/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholPS_S5` for `FrontierFwd5CholPS`. -/
import FrontierFwd5CholPSData
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholPS_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholPS
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem dotS5_row0 : runDotBatchH 148 580 580 68 138 5 528 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row5 : runDotBatchH 148 580 580 68 138 5 533 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row10 : runDotBatchH 148 580 580 68 138 5 538 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row15 : runDotBatchH 148 580 580 68 138 5 543 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row20 : runDotBatchH 148 580 580 68 138 5 548 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row25 : runDotBatchH 148 580 580 68 138 5 553 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row30 : runDotBatchH 148 580 580 68 138 5 558 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row35 : runDotBatchH 148 580 580 68 138 5 563 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row40 : runDotBatchH 148 580 580 68 138 5 568 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row45 : runDotBatchH 148 580 580 68 138 5 573 pbList tabL tabG = true := by decide +kernel
private theorem dotS5_row50 : runDotBatchH 148 580 580 68 138 2 578 pbList tabL tabG = true := by decide +kernel
theorem dotS5 : runDotBatchH 148 580 580 68 138 52 528 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 47 528 pbList tabL tabG dotS5_row0 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 42 533 pbList tabL tabG dotS5_row5 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 37 538 pbList tabL tabG dotS5_row10 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 32 543 pbList tabL tabG dotS5_row15 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 27 548 pbList tabL tabG dotS5_row20 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 22 553 pbList tabL tabG dotS5_row25 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 17 558 pbList tabL tabG dotS5_row30 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 12 563 pbList tabL tabG dotS5_row35 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 7 568 pbList tabL tabG dotS5_row40 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 2 573 pbList tabL tabG dotS5_row45 ?_
  exact dotS5_row50
end
end FrontierFwd5CholPS_S5
