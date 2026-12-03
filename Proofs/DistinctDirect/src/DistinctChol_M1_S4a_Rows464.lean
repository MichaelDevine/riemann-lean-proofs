/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_M1_S4a` (`batch 8`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_M1
namespace DistinctChol_M1_S4a
open Frontier580ProductHelper DistinctCholData_M1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB8_row464 : runPackBatchH 202 580 95 5 464 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row469 : runPackBatchH 202 580 95 5 469 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row474 : runPackBatchH 202 580 95 5 474 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row479 : runPackBatchH 202 580 95 5 479 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row484 : runPackBatchH 202 580 95 5 484 tabLT_M1 pb_M1 = true := by decide +kernel
private theorem grPackB8_row489 : runPackBatchH 202 580 95 5 489 tabLT_M1 pb_M1 = true := by decide +kernel
theorem grPackB8_group464 : runPackBatchH 202 580 95 30 464 tabLT_M1 pb_M1 = true :=
  (Frontier580RowSplit.pack 202 580 95 15 15 464 tabLT_M1 pb_M1 (Frontier580RowSplit.pack 202 580 95 5 10 464 tabLT_M1 pb_M1 grPackB8_row464 (Frontier580RowSplit.pack 202 580 95 5 5 469 tabLT_M1 pb_M1 grPackB8_row469 grPackB8_row474)) (Frontier580RowSplit.pack 202 580 95 5 10 479 tabLT_M1 pb_M1 grPackB8_row479 (Frontier580RowSplit.pack 202 580 95 5 5 484 tabLT_M1 pb_M1 grPackB8_row484 grPackB8_row489)))
private theorem grDotB8_row464 : runDotBatchH 202 580 580 95 190 5 464 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row469 : runDotBatchH 202 580 580 95 190 5 469 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row474 : runDotBatchH 202 580 580 95 190 5 474 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row479 : runDotBatchH 202 580 580 95 190 5 479 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row484 : runDotBatchH 202 580 580 95 190 5 484 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
private theorem grDotB8_row489 : runDotBatchH 202 580 580 95 190 5 489 pb_M1 tabL_M1 tabGram_M1 = true := by decide +kernel
theorem grDotB8_group464 : runDotBatchH 202 580 580 95 190 30 464 pb_M1 tabL_M1 tabGram_M1 = true :=
  (Frontier580RowSplit.dot 202 580 580 95 190 15 15 464 pb_M1 tabL_M1 tabGram_M1 (Frontier580RowSplit.dot 202 580 580 95 190 5 10 464 pb_M1 tabL_M1 tabGram_M1 grDotB8_row464 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 469 pb_M1 tabL_M1 tabGram_M1 grDotB8_row469 grDotB8_row474)) (Frontier580RowSplit.dot 202 580 580 95 190 5 10 479 pb_M1 tabL_M1 tabGram_M1 grDotB8_row479 (Frontier580RowSplit.dot 202 580 580 95 190 5 5 484 pb_M1 tabL_M1 tabGram_M1 grDotB8_row484 grDotB8_row489)))
end DistinctChol_M1_S4a
