/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholPS_S4` for `FrontierFwd5CholPS`. -/
import FrontierFwd5CholPSData
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholPS_S4
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholPS
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem packS4_row0 : runPackBatchH 148 580 68 5 464 tabLT pbList = true := by decide +kernel
private theorem packS4_row5 : runPackBatchH 148 580 68 5 469 tabLT pbList = true := by decide +kernel
private theorem packS4_row10 : runPackBatchH 148 580 68 5 474 tabLT pbList = true := by decide +kernel
private theorem packS4_row15 : runPackBatchH 148 580 68 5 479 tabLT pbList = true := by decide +kernel
private theorem packS4_row20 : runPackBatchH 148 580 68 5 484 tabLT pbList = true := by decide +kernel
private theorem packS4_row25 : runPackBatchH 148 580 68 5 489 tabLT pbList = true := by decide +kernel
private theorem packS4_row30 : runPackBatchH 148 580 68 5 494 tabLT pbList = true := by decide +kernel
private theorem packS4_row35 : runPackBatchH 148 580 68 5 499 tabLT pbList = true := by decide +kernel
private theorem packS4_row40 : runPackBatchH 148 580 68 5 504 tabLT pbList = true := by decide +kernel
private theorem packS4_row45 : runPackBatchH 148 580 68 5 509 tabLT pbList = true := by decide +kernel
private theorem packS4_row50 : runPackBatchH 148 580 68 5 514 tabLT pbList = true := by decide +kernel
private theorem packS4_row55 : runPackBatchH 148 580 68 5 519 tabLT pbList = true := by decide +kernel
private theorem packS4_row60 : runPackBatchH 148 580 68 5 524 tabLT pbList = true := by decide +kernel
private theorem packS4_row65 : runPackBatchH 148 580 68 5 529 tabLT pbList = true := by decide +kernel
private theorem packS4_row70 : runPackBatchH 148 580 68 5 534 tabLT pbList = true := by decide +kernel
private theorem packS4_row75 : runPackBatchH 148 580 68 5 539 tabLT pbList = true := by decide +kernel
private theorem packS4_row80 : runPackBatchH 148 580 68 5 544 tabLT pbList = true := by decide +kernel
private theorem packS4_row85 : runPackBatchH 148 580 68 5 549 tabLT pbList = true := by decide +kernel
private theorem packS4_row90 : runPackBatchH 148 580 68 5 554 tabLT pbList = true := by decide +kernel
private theorem packS4_row95 : runPackBatchH 148 580 68 5 559 tabLT pbList = true := by decide +kernel
private theorem packS4_row100 : runPackBatchH 148 580 68 5 564 tabLT pbList = true := by decide +kernel
private theorem packS4_row105 : runPackBatchH 148 580 68 5 569 tabLT pbList = true := by decide +kernel
private theorem packS4_row110 : runPackBatchH 148 580 68 5 574 tabLT pbList = true := by decide +kernel
private theorem packS4_row115 : runPackBatchH 148 580 68 1 579 tabLT pbList = true := by decide +kernel
theorem packS4 : runPackBatchH 148 580 68 116 464 tabLT pbList = true := by
  refine Frontier580RowSplit.pack 148 580 68 5 111 464 tabLT pbList packS4_row0 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 106 469 tabLT pbList packS4_row5 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 101 474 tabLT pbList packS4_row10 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 96 479 tabLT pbList packS4_row15 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 91 484 tabLT pbList packS4_row20 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 86 489 tabLT pbList packS4_row25 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 81 494 tabLT pbList packS4_row30 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 76 499 tabLT pbList packS4_row35 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 71 504 tabLT pbList packS4_row40 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 66 509 tabLT pbList packS4_row45 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 61 514 tabLT pbList packS4_row50 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 56 519 tabLT pbList packS4_row55 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 51 524 tabLT pbList packS4_row60 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 46 529 tabLT pbList packS4_row65 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 41 534 tabLT pbList packS4_row70 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 36 539 tabLT pbList packS4_row75 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 31 544 tabLT pbList packS4_row80 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 26 549 tabLT pbList packS4_row85 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 21 554 tabLT pbList packS4_row90 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 16 559 tabLT pbList packS4_row95 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 11 564 tabLT pbList packS4_row100 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 6 569 tabLT pbList packS4_row105 ?_
  refine Frontier580RowSplit.pack 148 580 68 5 1 574 tabLT pbList packS4_row110 ?_
  exact packS4_row115
private theorem dotS4_row0 : runDotBatchH 148 580 580 68 138 5 470 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row5 : runDotBatchH 148 580 580 68 138 5 475 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row10 : runDotBatchH 148 580 580 68 138 5 480 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row15 : runDotBatchH 148 580 580 68 138 5 485 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row20 : runDotBatchH 148 580 580 68 138 5 490 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row25 : runDotBatchH 148 580 580 68 138 5 495 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row30 : runDotBatchH 148 580 580 68 138 5 500 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row35 : runDotBatchH 148 580 580 68 138 5 505 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row40 : runDotBatchH 148 580 580 68 138 5 510 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row45 : runDotBatchH 148 580 580 68 138 5 515 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row50 : runDotBatchH 148 580 580 68 138 5 520 pbList tabL tabG = true := by decide +kernel
private theorem dotS4_row55 : runDotBatchH 148 580 580 68 138 3 525 pbList tabL tabG = true := by decide +kernel
theorem dotS4 : runDotBatchH 148 580 580 68 138 58 470 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 53 470 pbList tabL tabG dotS4_row0 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 48 475 pbList tabL tabG dotS4_row5 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 43 480 pbList tabL tabG dotS4_row10 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 38 485 pbList tabL tabG dotS4_row15 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 33 490 pbList tabL tabG dotS4_row20 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 28 495 pbList tabL tabG dotS4_row25 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 23 500 pbList tabL tabG dotS4_row30 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 18 505 pbList tabL tabG dotS4_row35 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 13 510 pbList tabL tabG dotS4_row40 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 8 515 pbList tabL tabG dotS4_row45 ?_
  refine Frontier580RowSplit.dot 148 580 580 68 138 5 3 520 pbList tabL tabG dotS4_row50 ?_
  exact dotS4_row55

end
end FrontierFwd5CholPS_S4
