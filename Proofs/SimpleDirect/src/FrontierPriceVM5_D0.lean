/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kronecker dot-product shard `D0` (`rows 0..50`) for `FrontierPriceVM5`. -/
import Frontier580RowSplit
import FrontierPriceVM5Data
namespace FrontierPriceVM5_D0
open Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceVM5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem vmDotB0_r0 : runDotBatchH 224 580 580 85 192 5 0 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r5 : runDotBatchH 224 580 580 85 192 5 5 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r10 : runDotBatchH 224 580 580 85 192 5 10 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r15 : runDotBatchH 224 580 580 85 192 5 15 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r20 : runDotBatchH 224 580 580 85 192 5 20 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r25 : runDotBatchH 224 580 580 85 192 5 25 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r30 : runDotBatchH 224 580 580 85 192 5 30 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r35 : runDotBatchH 224 580 580 85 192 5 35 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r40 : runDotBatchH 224 580 580 85 192 5 40 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
private theorem vmDotB0_r45 : runDotBatchH 224 580 580 85 192 5 45 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by decide +kernel
theorem vmDotB0 : runDotBatchH 224 580 580 85 192 50 0 pbM5 Frontier580Data5.vInt146 tabVM5 = true := by
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 45 0 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r0 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 40 5 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r5 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 35 10 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r10 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 30 15 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r15 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 25 20 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r20 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 20 25 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r25 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 15 30 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r30 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 10 35 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r35 ?_
  refine Frontier580RowSplit.dot 224 580 580 85 192 5 5 40 pbM5 Frontier580Data5.vInt146 tabVM5 vmDotB0_r40 ?_
  exact vmDotB0_r45
private theorem vmvDotB0_r0 : runDotBatchH 292 580 146 192 272 5 0 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r5 : runDotBatchH 292 580 146 192 272 5 5 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r10 : runDotBatchH 292 580 146 192 272 5 10 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r15 : runDotBatchH 292 580 146 192 272 5 15 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r20 : runDotBatchH 292 580 146 192 272 5 20 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r25 : runDotBatchH 292 580 146 192 272 5 25 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r30 : runDotBatchH 292 580 146 192 272 5 30 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r35 : runDotBatchH 292 580 146 192 272 5 35 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r40 : runDotBatchH 292 580 146 192 272 5 40 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
private theorem vmvDotB0_r45 : runDotBatchH 292 580 146 192 272 5 45 pbVT5 tabVM5 tabVMV5 = true := by decide +kernel
theorem vmvDotB0 : runDotBatchH 292 580 146 192 272 50 0 pbVT5 tabVM5 tabVMV5 = true := by
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 45 0 pbVT5 tabVM5 tabVMV5 vmvDotB0_r0 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 40 5 pbVT5 tabVM5 tabVMV5 vmvDotB0_r5 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 35 10 pbVT5 tabVM5 tabVMV5 vmvDotB0_r10 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 30 15 pbVT5 tabVM5 tabVMV5 vmvDotB0_r15 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 25 20 pbVT5 tabVM5 tabVMV5 vmvDotB0_r20 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 20 25 pbVT5 tabVM5 tabVMV5 vmvDotB0_r25 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 15 30 pbVT5 tabVM5 tabVMV5 vmvDotB0_r30 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 10 35 pbVT5 tabVM5 tabVMV5 vmvDotB0_r35 ?_
  refine Frontier580RowSplit.dot 292 580 146 192 272 5 5 40 pbVT5 tabVM5 tabVMV5 vmvDotB0_r40 ?_
  exact vmvDotB0_r45
end FrontierPriceVM5_D0
