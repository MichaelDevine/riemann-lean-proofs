/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQR1_S3` for `FrontierFwd5CholQR1`. -/
import FrontierFwd5CholQR1Data
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholQR1_S3
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQR1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem packS3_row0 : runPackBatchH 148 579 68 5 348 tabLT pbList = true := by decide +kernel
private theorem packS3_row5 : runPackBatchH 148 579 68 5 353 tabLT pbList = true := by decide +kernel
private theorem packS3_row10 : runPackBatchH 148 579 68 5 358 tabLT pbList = true := by decide +kernel
private theorem packS3_row15 : runPackBatchH 148 579 68 5 363 tabLT pbList = true := by decide +kernel
private theorem packS3_row20 : runPackBatchH 148 579 68 5 368 tabLT pbList = true := by decide +kernel
private theorem packS3_row25 : runPackBatchH 148 579 68 5 373 tabLT pbList = true := by decide +kernel
private theorem packS3_row30 : runPackBatchH 148 579 68 5 378 tabLT pbList = true := by decide +kernel
private theorem packS3_row35 : runPackBatchH 148 579 68 5 383 tabLT pbList = true := by decide +kernel
private theorem packS3_row40 : runPackBatchH 148 579 68 5 388 tabLT pbList = true := by decide +kernel
private theorem packS3_row45 : runPackBatchH 148 579 68 5 393 tabLT pbList = true := by decide +kernel
private theorem packS3_row50 : runPackBatchH 148 579 68 5 398 tabLT pbList = true := by decide +kernel
private theorem packS3_row55 : runPackBatchH 148 579 68 5 403 tabLT pbList = true := by decide +kernel
private theorem packS3_row60 : runPackBatchH 148 579 68 5 408 tabLT pbList = true := by decide +kernel
private theorem packS3_row65 : runPackBatchH 148 579 68 5 413 tabLT pbList = true := by decide +kernel
private theorem packS3_row70 : runPackBatchH 148 579 68 5 418 tabLT pbList = true := by decide +kernel
private theorem packS3_row75 : runPackBatchH 148 579 68 5 423 tabLT pbList = true := by decide +kernel
private theorem packS3_row80 : runPackBatchH 148 579 68 5 428 tabLT pbList = true := by decide +kernel
private theorem packS3_row85 : runPackBatchH 148 579 68 5 433 tabLT pbList = true := by decide +kernel
private theorem packS3_row90 : runPackBatchH 148 579 68 5 438 tabLT pbList = true := by decide +kernel
private theorem packS3_row95 : runPackBatchH 148 579 68 5 443 tabLT pbList = true := by decide +kernel
private theorem packS3_row100 : runPackBatchH 148 579 68 5 448 tabLT pbList = true := by decide +kernel
private theorem packS3_row105 : runPackBatchH 148 579 68 5 453 tabLT pbList = true := by decide +kernel
private theorem packS3_row110 : runPackBatchH 148 579 68 5 458 tabLT pbList = true := by decide +kernel
private theorem packS3_row115 : runPackBatchH 148 579 68 1 463 tabLT pbList = true := by decide +kernel
theorem packS3 : runPackBatchH 148 579 68 116 348 tabLT pbList = true := by
  refine Frontier580RowSplit.pack 148 579 68 5 111 348 tabLT pbList packS3_row0 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 106 353 tabLT pbList packS3_row5 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 101 358 tabLT pbList packS3_row10 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 96 363 tabLT pbList packS3_row15 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 91 368 tabLT pbList packS3_row20 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 86 373 tabLT pbList packS3_row25 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 81 378 tabLT pbList packS3_row30 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 76 383 tabLT pbList packS3_row35 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 71 388 tabLT pbList packS3_row40 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 66 393 tabLT pbList packS3_row45 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 61 398 tabLT pbList packS3_row50 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 56 403 tabLT pbList packS3_row55 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 51 408 tabLT pbList packS3_row60 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 46 413 tabLT pbList packS3_row65 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 41 418 tabLT pbList packS3_row70 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 36 423 tabLT pbList packS3_row75 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 31 428 tabLT pbList packS3_row80 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 26 433 tabLT pbList packS3_row85 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 21 438 tabLT pbList packS3_row90 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 16 443 tabLT pbList packS3_row95 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 11 448 tabLT pbList packS3_row100 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 6 453 tabLT pbList packS3_row105 ?_
  refine Frontier580RowSplit.pack 148 579 68 5 1 458 tabLT pbList packS3_row110 ?_
  exact packS3_row115
private theorem dotS3_row0 : runDotBatchH 148 579 579 68 138 5 405 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row5 : runDotBatchH 148 579 579 68 138 5 410 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row10 : runDotBatchH 148 579 579 68 138 5 415 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row15 : runDotBatchH 148 579 579 68 138 5 420 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row20 : runDotBatchH 148 579 579 68 138 5 425 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row25 : runDotBatchH 148 579 579 68 138 5 430 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row30 : runDotBatchH 148 579 579 68 138 5 435 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row35 : runDotBatchH 148 579 579 68 138 5 440 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row40 : runDotBatchH 148 579 579 68 138 5 445 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row45 : runDotBatchH 148 579 579 68 138 5 450 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row50 : runDotBatchH 148 579 579 68 138 5 455 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row55 : runDotBatchH 148 579 579 68 138 5 460 pbList tabL tabG = true := by decide +kernel
private theorem dotS3_row60 : runDotBatchH 148 579 579 68 138 5 465 pbList tabL tabG = true := by decide +kernel
theorem dotS3 : runDotBatchH 148 579 579 68 138 65 405 pbList tabL tabG = true := by
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 60 405 pbList tabL tabG dotS3_row0 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 55 410 pbList tabL tabG dotS3_row5 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 50 415 pbList tabL tabG dotS3_row10 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 45 420 pbList tabL tabG dotS3_row15 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 40 425 pbList tabL tabG dotS3_row20 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 35 430 pbList tabL tabG dotS3_row25 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 30 435 pbList tabL tabG dotS3_row30 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 25 440 pbList tabL tabG dotS3_row35 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 20 445 pbList tabL tabG dotS3_row40 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 15 450 pbList tabL tabG dotS3_row45 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 10 455 pbList tabL tabG dotS3_row50 ?_
  refine Frontier580RowSplit.dot 148 579 579 68 138 5 5 460 pbList tabL tabG dotS3_row55 ?_
  exact dotS3_row60

end
end FrontierFwd5CholQR1_S3
