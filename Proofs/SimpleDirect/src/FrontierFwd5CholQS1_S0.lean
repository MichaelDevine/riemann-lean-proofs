/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQS1_S0` for `FrontierFwd5CholQS1`. -/
import FrontierFwd5CholQS1Data
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholQS1_S0
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQS1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem pbLen : Nat.beq pbList.length 579 = true := by decide +kernel
private theorem packS0_row0 : runPackBatchH 148 579 68 5 0 tabLT pbList = true := by decide +kernel
private theorem packS0_row5 : runPackBatchH 148 579 68 5 5 tabLT pbList = true := by decide +kernel
private theorem packS0_row10 : runPackBatchH 148 579 68 5 10 tabLT pbList = true := by decide +kernel
private theorem packS0_row15 : runPackBatchH 148 579 68 5 15 tabLT pbList = true := by decide +kernel
private theorem packS0_row20 : runPackBatchH 148 579 68 5 20 tabLT pbList = true := by decide +kernel
private theorem packS0_row25 : runPackBatchH 148 579 68 5 25 tabLT pbList = true := by decide +kernel
private theorem packS0_row30 : runPackBatchH 148 579 68 5 30 tabLT pbList = true := by decide +kernel
private theorem packS0_row35 : runPackBatchH 148 579 68 5 35 tabLT pbList = true := by decide +kernel
private theorem packS0_row40 : runPackBatchH 148 579 68 5 40 tabLT pbList = true := by decide +kernel
private theorem packS0_row45 : runPackBatchH 148 579 68 5 45 tabLT pbList = true := by decide +kernel
private theorem packS0_row50 : runPackBatchH 148 579 68 5 50 tabLT pbList = true := by decide +kernel
private theorem packS0_row55 : runPackBatchH 148 579 68 5 55 tabLT pbList = true := by decide +kernel
private theorem packS0_row60 : runPackBatchH 148 579 68 5 60 tabLT pbList = true := by decide +kernel
private theorem packS0_row65 : runPackBatchH 148 579 68 5 65 tabLT pbList = true := by decide +kernel
private theorem packS0_row70 : runPackBatchH 148 579 68 5 70 tabLT pbList = true := by decide +kernel
private theorem packS0_row75 : runPackBatchH 148 579 68 5 75 tabLT pbList = true := by decide +kernel
private theorem packS0_row80 : runPackBatchH 148 579 68 5 80 tabLT pbList = true := by decide +kernel
private theorem packS0_row85 : runPackBatchH 148 579 68 5 85 tabLT pbList = true := by decide +kernel
private theorem packS0_row90 : runPackBatchH 148 579 68 5 90 tabLT pbList = true := by decide +kernel
private theorem packS0_row95 : runPackBatchH 148 579 68 5 95 tabLT pbList = true := by decide +kernel
private theorem packS0_row100 : runPackBatchH 148 579 68 5 100 tabLT pbList = true := by decide +kernel
private theorem packS0_row105 : runPackBatchH 148 579 68 5 105 tabLT pbList = true := by decide +kernel
private theorem packS0_row110 : runPackBatchH 148 579 68 5 110 tabLT pbList = true := by decide +kernel
private theorem packS0_row115 : runPackBatchH 148 579 68 1 115 tabLT pbList = true := by decide +kernel
theorem packS0 : runPackBatchH 148 579 68 116 0 tabLT pbList = true := by
  refine Frontier580RowSplit.pack 148 579 68 5 111 0 tabLT pbList packS0_row0 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 106 5 tabLT pbList packS0_row5 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 101 10 tabLT pbList packS0_row10 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 96 15 tabLT pbList packS0_row15 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 91 20 tabLT pbList packS0_row20 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 86 25 tabLT pbList packS0_row25 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 81 30 tabLT pbList packS0_row30 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 76 35 tabLT pbList packS0_row35 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 71 40 tabLT pbList packS0_row40 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 66 45 tabLT pbList packS0_row45 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 61 50 tabLT pbList packS0_row50 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 56 55 tabLT pbList packS0_row55 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 51 60 tabLT pbList packS0_row60 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 46 65 tabLT pbList packS0_row65 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 41 70 tabLT pbList packS0_row70 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 36 75 tabLT pbList packS0_row75 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 31 80 tabLT pbList packS0_row80 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 26 85 tabLT pbList packS0_row85 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 21 90 tabLT pbList packS0_row90 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 16 95 tabLT pbList packS0_row95 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 11 100 tabLT pbList packS0_row100 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 6 105 tabLT pbList packS0_row105 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 1 110 tabLT pbList packS0_row110 ?_
  exact packS0_row115
private theorem dotS0_row0 : runDotBatchH 148 579 579 68 138 5 0 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row5 : runDotBatchH 148 579 579 68 138 5 5 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row10 : runDotBatchH 148 579 579 68 138 5 10 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row15 : runDotBatchH 148 579 579 68 138 5 15 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row20 : runDotBatchH 148 579 579 68 138 5 20 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row25 : runDotBatchH 148 579 579 68 138 5 25 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row30 : runDotBatchH 148 579 579 68 138 5 30 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row35 : runDotBatchH 148 579 579 68 138 5 35 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row40 : runDotBatchH 148 579 579 68 138 5 40 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row45 : runDotBatchH 148 579 579 68 138 5 45 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row50 : runDotBatchH 148 579 579 68 138 5 50 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row55 : runDotBatchH 148 579 579 68 138 5 55 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row60 : runDotBatchH 148 579 579 68 138 5 60 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row65 : runDotBatchH 148 579 579 68 138 5 65 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row70 : runDotBatchH 148 579 579 68 138 5 70 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row75 : runDotBatchH 148 579 579 68 138 5 75 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row80 : runDotBatchH 148 579 579 68 138 5 80 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row85 : runDotBatchH 148 579 579 68 138 5 85 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row90 : runDotBatchH 148 579 579 68 138 5 90 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row95 : runDotBatchH 148 579 579 68 138 5 95 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row100 : runDotBatchH 148 579 579 68 138 5 100 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row105 : runDotBatchH 148 579 579 68 138 5 105 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row110 : runDotBatchH 148 579 579 68 138 5 110 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row115 : runDotBatchH 148 579 579 68 138 5 115 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row120 : runDotBatchH 148 579 579 68 138 5 120 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row125 : runDotBatchH 148 579 579 68 138 5 125 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row130 : runDotBatchH 148 579 579 68 138 5 130 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row135 : runDotBatchH 148 579 579 68 138 5 135 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row140 : runDotBatchH 148 579 579 68 138 5 140 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row145 : runDotBatchH 148 579 579 68 138 5 145 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row150 : runDotBatchH 148 579 579 68 138 5 150 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row155 : runDotBatchH 148 579 579 68 138 5 155 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row160 : runDotBatchH 148 579 579 68 138 5 160 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row165 : runDotBatchH 148 579 579 68 138 5 165 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row170 : runDotBatchH 148 579 579 68 138 5 170 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row175 : runDotBatchH 148 579 579 68 138 5 175 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row180 : runDotBatchH 148 579 579 68 138 5 180 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row185 : runDotBatchH 148 579 579 68 138 5 185 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row190 : runDotBatchH 148 579 579 68 138 5 190 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row195 : runDotBatchH 148 579 579 68 138 5 195 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row200 : runDotBatchH 148 579 579 68 138 5 200 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row205 : runDotBatchH 148 579 579 68 138 5 205 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row210 : runDotBatchH 148 579 579 68 138 5 210 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row215 : runDotBatchH 148 579 579 68 138 5 215 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row220 : runDotBatchH 148 579 579 68 138 5 220 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row225 : runDotBatchH 148 579 579 68 138 5 225 pbList tabL tabG = true := by decide +kernel
private theorem dotS0_row230 : runDotBatchH 148 579 579 68 138 2 230 pbList tabL tabG = true := by decide +kernel
theorem dotS0 : runDotBatchH 148 579 579 68 138 232 0 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 227 0 pbList tabL tabG dotS0_row0 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 222 5 pbList tabL tabG dotS0_row5 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 217 10 pbList tabL tabG dotS0_row10 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 212 15 pbList tabL tabG dotS0_row15 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 207 20 pbList tabL tabG dotS0_row20 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 202 25 pbList tabL tabG dotS0_row25 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 197 30 pbList tabL tabG dotS0_row30 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 192 35 pbList tabL tabG dotS0_row35 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 187 40 pbList tabL tabG dotS0_row40 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 182 45 pbList tabL tabG dotS0_row45 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 177 50 pbList tabL tabG dotS0_row50 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 172 55 pbList tabL tabG dotS0_row55 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 167 60 pbList tabL tabG dotS0_row60 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 162 65 pbList tabL tabG dotS0_row65 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 157 70 pbList tabL tabG dotS0_row70 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 152 75 pbList tabL tabG dotS0_row75 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 147 80 pbList tabL tabG dotS0_row80 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 142 85 pbList tabL tabG dotS0_row85 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 137 90 pbList tabL tabG dotS0_row90 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 132 95 pbList tabL tabG dotS0_row95 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 127 100 pbList tabL tabG dotS0_row100 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 122 105 pbList tabL tabG dotS0_row105 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 117 110 pbList tabL tabG dotS0_row110 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 112 115 pbList tabL tabG dotS0_row115 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 107 120 pbList tabL tabG dotS0_row120 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 102 125 pbList tabL tabG dotS0_row125 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 97 130 pbList tabL tabG dotS0_row130 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 92 135 pbList tabL tabG dotS0_row135 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 87 140 pbList tabL tabG dotS0_row140 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 82 145 pbList tabL tabG dotS0_row145 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 77 150 pbList tabL tabG dotS0_row150 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 72 155 pbList tabL tabG dotS0_row155 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 67 160 pbList tabL tabG dotS0_row160 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 62 165 pbList tabL tabG dotS0_row165 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 57 170 pbList tabL tabG dotS0_row170 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 52 175 pbList tabL tabG dotS0_row175 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 47 180 pbList tabL tabG dotS0_row180 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 42 185 pbList tabL tabG dotS0_row185 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 37 190 pbList tabL tabG dotS0_row190 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 32 195 pbList tabL tabG dotS0_row195 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 27 200 pbList tabL tabG dotS0_row200 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 22 205 pbList tabL tabG dotS0_row205 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 17 210 pbList tabL tabG dotS0_row210 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 12 215 pbList tabL tabG dotS0_row215 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 7 220 pbList tabL tabG dotS0_row220 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 2 225 pbList tabL tabG dotS0_row225 ?_
  exact dotS0_row230

end
end FrontierFwd5CholQS1_S0
