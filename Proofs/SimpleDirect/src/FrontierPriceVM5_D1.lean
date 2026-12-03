/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker dot-product shard `D1` (`rows 50..100`) for `FrontierPriceVM5`. -/
import Frontier580RowSplit
import FrontierPriceVM5Data
namespace FrontierPriceVM5_D1
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmDotB1_r0 : runDotBatchH 224 580 580 85 192 5 50 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r5 : runDotBatchH 224 580 580 85 192 5 55 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r10 : runDotBatchH 224 580 580 85 192 5 60 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r15 : runDotBatchH 224 580 580 85 192 5 65 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r20 : runDotBatchH 224 580 580 85 192 5 70 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r25 : runDotBatchH 224 580 580 85 192 5 75 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r30 : runDotBatchH 224 580 580 85 192 5 80 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r35 : runDotBatchH 224 580 580 85 192 5 85 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r40 : runDotBatchH 224 580 580 85 192 5 90 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB1_r45 : runDotBatchH 224 580 580 85 192 5 95 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
theorem vmDotB1 : runDotBatchH 224 580 580 85 192 50 50 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 45 50 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r0 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 40 55 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r5 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 35 60 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r10 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 30 65 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r15 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 25 70 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r20 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 20 75 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r25 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 15 80 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r30 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 10 85 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r35 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 5 90 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB1_r40 ?_
  exact vmDotB1_r45
private theorem vmvDotB1_r0 : runDotBatchH 292 580 146 192 272 5 50 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r5 : runDotBatchH 292 580 146 192 272 5 55 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r10 : runDotBatchH 292 580 146 192 272 5 60 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r15 : runDotBatchH 292 580 146 192 272 5 65 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r20 : runDotBatchH 292 580 146 192 272 5 70 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r25 : runDotBatchH 292 580 146 192 272 5 75 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r30 : runDotBatchH 292 580 146 192 272 5 80 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r35 : runDotBatchH 292 580 146 192 272 5 85 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r40 : runDotBatchH 292 580 146 192 272 5 90 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB1_r45 : runDotBatchH 292 580 146 192 272 5 95 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
theorem vmvDotB1 : runDotBatchH 292 580 146 192 272 50 50 pbVT5 tabVM5 tabVMV5 = true := by
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 45 50 pbVT5 tabVM5 tabVMV5 vmvDotB1_r0 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 40 55 pbVT5 tabVM5 tabVMV5 vmvDotB1_r5 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 35 60 pbVT5 tabVM5 tabVMV5 vmvDotB1_r10 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 30 65 pbVT5 tabVM5 tabVMV5 vmvDotB1_r15 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 25 70 pbVT5 tabVM5 tabVMV5 vmvDotB1_r20 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 20 75 pbVT5 tabVM5 tabVMV5 vmvDotB1_r25 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 15 80 pbVT5 tabVM5 tabVMV5 vmvDotB1_r30 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 10 85 pbVT5 tabVM5 tabVMV5 vmvDotB1_r35 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 5 90 pbVT5 tabVM5 tabVMV5 vmvDotB1_r40 ?_
  exact vmvDotB1_r45
end FrontierPriceVM5_D1
