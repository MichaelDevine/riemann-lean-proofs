/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P5_S4a` (`batch 8`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P5
namespace DistinctChol_P5_S4a
open Frontier580ProductHelper DistinctCholData_P5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB8_row464 : runPackBatchH 206 580 97 5 464 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row469 : runPackBatchH 206 580 97 5 469 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row474 : runPackBatchH 206 580 97 5 474 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row479 : runPackBatchH 206 580 97 5 479 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row484 : runPackBatchH 206 580 97 5 484 tabLT_P5 pb_P5 = true := by decide +kernel
private theorem grPackB8_row489 : runPackBatchH 206 580 97 5 489 tabLT_P5 pb_P5 = true := by decide +kernel
theorem grPackB8_group464 : runPackBatchH 206 580 97 30 464 tabLT_P5 pb_P5 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 464 tabLT_P5 pb_P5 (Frontier580RowSplit.pack 206 580 97 5 10 464 tabLT_P5 pb_P5 grPackB8_row464 (Frontier580RowSplit.pack 206 580 97 5 5 469 tabLT_P5 pb_P5 grPackB8_row469 grPackB8_row474)) (Frontier580RowSplit.pack 206 580 97 5 10 479 tabLT_P5 pb_P5 grPackB8_row479 (Frontier580RowSplit.pack 206 580 97 5 5 484 tabLT_P5 pb_P5 grPackB8_row484 grPackB8_row489)))
private theorem grDotB8_row464 : runDotBatchH 206 580 580 97 193 5 464 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row469 : runDotBatchH 206 580 580 97 193 5 469 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row474 : runDotBatchH 206 580 580 97 193 5 474 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row479 : runDotBatchH 206 580 580 97 193 5 479 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row484 : runDotBatchH 206 580 580 97 193 5 484 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
private theorem grDotB8_row489 : runDotBatchH 206 580 580 97 193 5 489 pb_P5 tabL_P5 tabGram_P5 = true := by decide +kernel
theorem grDotB8_group464 : runDotBatchH 206 580 580 97 193 30 464 pb_P5 tabL_P5 tabGram_P5 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 464 pb_P5 tabL_P5 tabGram_P5 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 464 pb_P5 tabL_P5 tabGram_P5 grDotB8_row464 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 469 pb_P5 tabL_P5 tabGram_P5 grDotB8_row469 grDotB8_row474)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 479 pb_P5 tabL_P5 tabGram_P5 grDotB8_row479 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 484 pb_P5 tabL_P5 tabGram_P5 grDotB8_row484 grDotB8_row489)))
end DistinctChol_P5_S4a
