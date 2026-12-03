/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQR1_S1` for `FrontierFwd5CholQR1`. -/
import FrontierFwd5CholQR1Data
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholQR1_S1
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQR1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem packS1_row0 : runPackBatchH 148 579 68 5 116 tabLT pbList = true := by decide +kernel
private theorem packS1_row5 : runPackBatchH 148 579 68 5 121 tabLT pbList = true := by decide +kernel
private theorem packS1_row10 : runPackBatchH 148 579 68 5 126 tabLT pbList = true := by decide +kernel
private theorem packS1_row15 : runPackBatchH 148 579 68 5 131 tabLT pbList = true := by decide +kernel
private theorem packS1_row20 : runPackBatchH 148 579 68 5 136 tabLT pbList = true := by decide +kernel
private theorem packS1_row25 : runPackBatchH 148 579 68 5 141 tabLT pbList = true := by decide +kernel
private theorem packS1_row30 : runPackBatchH 148 579 68 5 146 tabLT pbList = true := by decide +kernel
private theorem packS1_row35 : runPackBatchH 148 579 68 5 151 tabLT pbList = true := by decide +kernel
private theorem packS1_row40 : runPackBatchH 148 579 68 5 156 tabLT pbList = true := by decide +kernel
private theorem packS1_row45 : runPackBatchH 148 579 68 5 161 tabLT pbList = true := by decide +kernel
private theorem packS1_row50 : runPackBatchH 148 579 68 5 166 tabLT pbList = true := by decide +kernel
private theorem packS1_row55 : runPackBatchH 148 579 68 5 171 tabLT pbList = true := by decide +kernel
private theorem packS1_row60 : runPackBatchH 148 579 68 5 176 tabLT pbList = true := by decide +kernel
private theorem packS1_row65 : runPackBatchH 148 579 68 5 181 tabLT pbList = true := by decide +kernel
private theorem packS1_row70 : runPackBatchH 148 579 68 5 186 tabLT pbList = true := by decide +kernel
private theorem packS1_row75 : runPackBatchH 148 579 68 5 191 tabLT pbList = true := by decide +kernel
private theorem packS1_row80 : runPackBatchH 148 579 68 5 196 tabLT pbList = true := by decide +kernel
private theorem packS1_row85 : runPackBatchH 148 579 68 5 201 tabLT pbList = true := by decide +kernel
private theorem packS1_row90 : runPackBatchH 148 579 68 5 206 tabLT pbList = true := by decide +kernel
private theorem packS1_row95 : runPackBatchH 148 579 68 5 211 tabLT pbList = true := by decide +kernel
private theorem packS1_row100 : runPackBatchH 148 579 68 5 216 tabLT pbList = true := by decide +kernel
private theorem packS1_row105 : runPackBatchH 148 579 68 5 221 tabLT pbList = true := by decide +kernel
private theorem packS1_row110 : runPackBatchH 148 579 68 5 226 tabLT pbList = true := by decide +kernel
private theorem packS1_row115 : runPackBatchH 148 579 68 1 231 tabLT pbList = true := by decide +kernel
theorem packS1 : runPackBatchH 148 579 68 116 116 tabLT pbList = true := by
  refine Frontier580RowSplit.pack 148 579 68 5 111 116 tabLT pbList packS1_row0 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 106 121 tabLT pbList packS1_row5 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 101 126 tabLT pbList packS1_row10 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 96 131 tabLT pbList packS1_row15 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 91 136 tabLT pbList packS1_row20 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 86 141 tabLT pbList packS1_row25 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 81 146 tabLT pbList packS1_row30 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 76 151 tabLT pbList packS1_row35 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 71 156 tabLT pbList packS1_row40 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 66 161 tabLT pbList packS1_row45 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 61 166 tabLT pbList packS1_row50 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 56 171 tabLT pbList packS1_row55 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 51 176 tabLT pbList packS1_row60 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 46 181 tabLT pbList packS1_row65 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 41 186 tabLT pbList packS1_row70 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 36 191 tabLT pbList packS1_row75 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 31 196 tabLT pbList packS1_row80 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 26 201 tabLT pbList packS1_row85 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 21 206 tabLT pbList packS1_row90 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 16 211 tabLT pbList packS1_row95 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 11 216 tabLT pbList packS1_row100 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 6 221 tabLT pbList packS1_row105 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 1 226 tabLT pbList packS1_row110 ?_
  exact packS1_row115
private theorem dotS1_row0 : runDotBatchH 148 579 579 68 138 5 232 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row5 : runDotBatchH 148 579 579 68 138 5 237 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row10 : runDotBatchH 148 579 579 68 138 5 242 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row15 : runDotBatchH 148 579 579 68 138 5 247 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row20 : runDotBatchH 148 579 579 68 138 5 252 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row25 : runDotBatchH 148 579 579 68 138 5 257 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row30 : runDotBatchH 148 579 579 68 138 5 262 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row35 : runDotBatchH 148 579 579 68 138 5 267 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row40 : runDotBatchH 148 579 579 68 138 5 272 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row45 : runDotBatchH 148 579 579 68 138 5 277 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row50 : runDotBatchH 148 579 579 68 138 5 282 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row55 : runDotBatchH 148 579 579 68 138 5 287 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row60 : runDotBatchH 148 579 579 68 138 5 292 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row65 : runDotBatchH 148 579 579 68 138 5 297 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row70 : runDotBatchH 148 579 579 68 138 5 302 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row75 : runDotBatchH 148 579 579 68 138 5 307 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row80 : runDotBatchH 148 579 579 68 138 5 312 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row85 : runDotBatchH 148 579 579 68 138 5 317 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row90 : runDotBatchH 148 579 579 68 138 5 322 pbList tabL tabG = true := by decide +kernel
private theorem dotS1_row95 : runDotBatchH 148 579 579 68 138 3 327 pbList tabL tabG = true := by decide +kernel
theorem dotS1 : runDotBatchH 148 579 579 68 138 98 232 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 93 232 pbList tabL tabG dotS1_row0 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 88 237 pbList tabL tabG dotS1_row5 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 83 242 pbList tabL tabG dotS1_row10 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 78 247 pbList tabL tabG dotS1_row15 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 73 252 pbList tabL tabG dotS1_row20 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 68 257 pbList tabL tabG dotS1_row25 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 63 262 pbList tabL tabG dotS1_row30 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 58 267 pbList tabL tabG dotS1_row35 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 53 272 pbList tabL tabG dotS1_row40 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 48 277 pbList tabL tabG dotS1_row45 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 43 282 pbList tabL tabG dotS1_row50 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 38 287 pbList tabL tabG dotS1_row55 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 33 292 pbList tabL tabG dotS1_row60 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 28 297 pbList tabL tabG dotS1_row65 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 23 302 pbList tabL tabG dotS1_row70 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 18 307 pbList tabL tabG dotS1_row75 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 13 312 pbList tabL tabG dotS1_row80 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 8 317 pbList tabL tabG dotS1_row85 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 3 322 pbList tabL tabG dotS1_row90 ?_
  exact dotS1_row95

end
end FrontierFwd5CholQR1_S1
