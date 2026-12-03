/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker dot-product shard `D2` (`rows 100..146`) for `FrontierPriceVM5`. -/
import Frontier580RowSplit
import FrontierPriceVM5Data
namespace FrontierPriceVM5_D2
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmDotB2_r0 : runDotBatchH 224 580 580 85 192 5 100 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r5 : runDotBatchH 224 580 580 85 192 5 105 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r10 : runDotBatchH 224 580 580 85 192 5 110 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r15 : runDotBatchH 224 580 580 85 192 5 115 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r20 : runDotBatchH 224 580 580 85 192 5 120 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r25 : runDotBatchH 224 580 580 85 192 5 125 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r30 : runDotBatchH 224 580 580 85 192 5 130 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r35 : runDotBatchH 224 580 580 85 192 5 135 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r40 : runDotBatchH 224 580 580 85 192 5 140 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB2_r45 : runDotBatchH 224 580 580 85 192 1 145 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
theorem vmDotB2 : runDotBatchH 224 580 580 85 192 46 100 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 41 100 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r0 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 36 105 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r5 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 31 110 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r10 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 26 115 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r15 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 21 120 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r20 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 16 125 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r25 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 11 130 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r30 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 6 135 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r35 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 1 140 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB2_r40 ?_
  exact vmDotB2_r45
private theorem vmvDotB2_r0 : runDotBatchH 292 580 146 192 272 5 100 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r5 : runDotBatchH 292 580 146 192 272 5 105 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r10 : runDotBatchH 292 580 146 192 272 5 110 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r15 : runDotBatchH 292 580 146 192 272 5 115 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r20 : runDotBatchH 292 580 146 192 272 5 120 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r25 : runDotBatchH 292 580 146 192 272 5 125 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r30 : runDotBatchH 292 580 146 192 272 5 130 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r35 : runDotBatchH 292 580 146 192 272 5 135 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r40 : runDotBatchH 292 580 146 192 272 5 140 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB2_r45 : runDotBatchH 292 580 146 192 272 1 145 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
theorem vmvDotB2 : runDotBatchH 292 580 146 192 272 46 100 pbVT5 tabVM5 tabVMV5 = true := by
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 41 100 pbVT5 tabVM5 tabVMV5 vmvDotB2_r0 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 36 105 pbVT5 tabVM5 tabVMV5 vmvDotB2_r5 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 31 110 pbVT5 tabVM5 tabVMV5 vmvDotB2_r10 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 26 115 pbVT5 tabVM5 tabVMV5 vmvDotB2_r15 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 21 120 pbVT5 tabVM5 tabVMV5 vmvDotB2_r20 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 16 125 pbVT5 tabVM5 tabVMV5 vmvDotB2_r25 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 11 130 pbVT5 tabVM5 tabVMV5 vmvDotB2_r30 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 6 135 pbVT5 tabVM5 tabVMV5 vmvDotB2_r35 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 1 140 pbVT5 tabVM5 tabVMV5 vmvDotB2_r40 ?_
  exact vmvDotB2_r45
end FrontierPriceVM5_D2
