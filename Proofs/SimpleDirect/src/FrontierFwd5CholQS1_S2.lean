/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQS1_S2` for `FrontierFwd5CholQS1`. -/
import FrontierFwd5CholQS1Data
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholQS1_S2
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQS1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem packS2_row0 : runPackBatchH 148 579 68 5 232 tabLT pbList = true := by decide +kernel
private theorem packS2_row5 : runPackBatchH 148 579 68 5 237 tabLT pbList = true := by decide +kernel
private theorem packS2_row10 : runPackBatchH 148 579 68 5 242 tabLT pbList = true := by decide +kernel
private theorem packS2_row15 : runPackBatchH 148 579 68 5 247 tabLT pbList = true := by decide +kernel
private theorem packS2_row20 : runPackBatchH 148 579 68 5 252 tabLT pbList = true := by decide +kernel
private theorem packS2_row25 : runPackBatchH 148 579 68 5 257 tabLT pbList = true := by decide +kernel
private theorem packS2_row30 : runPackBatchH 148 579 68 5 262 tabLT pbList = true := by decide +kernel
private theorem packS2_row35 : runPackBatchH 148 579 68 5 267 tabLT pbList = true := by decide +kernel
private theorem packS2_row40 : runPackBatchH 148 579 68 5 272 tabLT pbList = true := by decide +kernel
private theorem packS2_row45 : runPackBatchH 148 579 68 5 277 tabLT pbList = true := by decide +kernel
private theorem packS2_row50 : runPackBatchH 148 579 68 5 282 tabLT pbList = true := by decide +kernel
private theorem packS2_row55 : runPackBatchH 148 579 68 5 287 tabLT pbList = true := by decide +kernel
private theorem packS2_row60 : runPackBatchH 148 579 68 5 292 tabLT pbList = true := by decide +kernel
private theorem packS2_row65 : runPackBatchH 148 579 68 5 297 tabLT pbList = true := by decide +kernel
private theorem packS2_row70 : runPackBatchH 148 579 68 5 302 tabLT pbList = true := by decide +kernel
private theorem packS2_row75 : runPackBatchH 148 579 68 5 307 tabLT pbList = true := by decide +kernel
private theorem packS2_row80 : runPackBatchH 148 579 68 5 312 tabLT pbList = true := by decide +kernel
private theorem packS2_row85 : runPackBatchH 148 579 68 5 317 tabLT pbList = true := by decide +kernel
private theorem packS2_row90 : runPackBatchH 148 579 68 5 322 tabLT pbList = true := by decide +kernel
private theorem packS2_row95 : runPackBatchH 148 579 68 5 327 tabLT pbList = true := by decide +kernel
private theorem packS2_row100 : runPackBatchH 148 579 68 5 332 tabLT pbList = true := by decide +kernel
private theorem packS2_row105 : runPackBatchH 148 579 68 5 337 tabLT pbList = true := by decide +kernel
private theorem packS2_row110 : runPackBatchH 148 579 68 5 342 tabLT pbList = true := by decide +kernel
private theorem packS2_row115 : runPackBatchH 148 579 68 1 347 tabLT pbList = true := by decide +kernel
theorem packS2 : runPackBatchH 148 579 68 116 232 tabLT pbList = true := by
  refine Frontier580RowSplit.pack 148 579 68 5 111 232 tabLT pbList packS2_row0 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 106 237 tabLT pbList packS2_row5 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 101 242 tabLT pbList packS2_row10 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 96 247 tabLT pbList packS2_row15 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 91 252 tabLT pbList packS2_row20 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 86 257 tabLT pbList packS2_row25 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 81 262 tabLT pbList packS2_row30 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 76 267 tabLT pbList packS2_row35 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 71 272 tabLT pbList packS2_row40 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 66 277 tabLT pbList packS2_row45 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 61 282 tabLT pbList packS2_row50 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 56 287 tabLT pbList packS2_row55 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 51 292 tabLT pbList packS2_row60 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 46 297 tabLT pbList packS2_row65 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 41 302 tabLT pbList packS2_row70 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 36 307 tabLT pbList packS2_row75 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 31 312 tabLT pbList packS2_row80 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 26 317 tabLT pbList packS2_row85 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 21 322 tabLT pbList packS2_row90 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 16 327 tabLT pbList packS2_row95 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 11 332 tabLT pbList packS2_row100 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 6 337 tabLT pbList packS2_row105 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 1 342 tabLT pbList packS2_row110 ?_
  exact packS2_row115
private theorem dotS2_row0 : runDotBatchH 148 579 579 68 138 5 330 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row5 : runDotBatchH 148 579 579 68 138 5 335 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row10 : runDotBatchH 148 579 579 68 138 5 340 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row15 : runDotBatchH 148 579 579 68 138 5 345 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row20 : runDotBatchH 148 579 579 68 138 5 350 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row25 : runDotBatchH 148 579 579 68 138 5 355 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row30 : runDotBatchH 148 579 579 68 138 5 360 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row35 : runDotBatchH 148 579 579 68 138 5 365 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row40 : runDotBatchH 148 579 579 68 138 5 370 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row45 : runDotBatchH 148 579 579 68 138 5 375 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row50 : runDotBatchH 148 579 579 68 138 5 380 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row55 : runDotBatchH 148 579 579 68 138 5 385 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row60 : runDotBatchH 148 579 579 68 138 5 390 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row65 : runDotBatchH 148 579 579 68 138 5 395 pbList tabL tabG = true := by decide +kernel
private theorem dotS2_row70 : runDotBatchH 148 579 579 68 138 5 400 pbList tabL tabG = true := by decide +kernel
theorem dotS2 : runDotBatchH 148 579 579 68 138 75 330 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 70 330 pbList tabL tabG dotS2_row0 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 65 335 pbList tabL tabG dotS2_row5 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 60 340 pbList tabL tabG dotS2_row10 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 55 345 pbList tabL tabG dotS2_row15 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 50 350 pbList tabL tabG dotS2_row20 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 45 355 pbList tabL tabG dotS2_row25 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 40 360 pbList tabL tabG dotS2_row30 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 35 365 pbList tabL tabG dotS2_row35 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 30 370 pbList tabL tabG dotS2_row40 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 25 375 pbList tabL tabG dotS2_row45 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 20 380 pbList tabL tabG dotS2_row50 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 15 385 pbList tabL tabG dotS2_row55 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 10 390 pbList tabL tabG dotS2_row60 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 5 395 pbList tabL tabG dotS2_row65 ?_
  exact dotS2_row70

end
end FrontierFwd5CholQS1_S2
