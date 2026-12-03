/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Sharded Kronecker multiplication batch `DistinctChol_P2_S4b` (`batch 9`). Apache-2.0. -/
import Frontier580RowSplit
import DistinctCholData_P2
namespace DistinctChol_P2_S4b
open Frontier580ProductHelper DistinctCholData_P2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem grPackB9_row522 : runPackBatchH 206 580 97 5 522 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB9_row527 : runPackBatchH 206 580 97 5 527 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB9_row532 : runPackBatchH 206 580 97 5 532 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB9_row537 : runPackBatchH 206 580 97 5 537 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB9_row542 : runPackBatchH 206 580 97 5 542 tabLT_P2 pb_P2 = true := by decide +kernel
private theorem grPackB9_row547 : runPackBatchH 206 580 97 5 547 tabLT_P2 pb_P2 = true := by decide +kernel
theorem grPackB9_group522 : runPackBatchH 206 580 97 30 522 tabLT_P2 pb_P2 = true :=
  (Frontier580RowSplit.pack 206 580 97 15 15 522 tabLT_P2 pb_P2 (Frontier580RowSplit.pack 206 580 97 5 10 522 tabLT_P2 pb_P2 grPackB9_row522 (Frontier580RowSplit.pack 206 580 97 5 5 527 tabLT_P2 pb_P2 grPackB9_row527 grPackB9_row532)) (Frontier580RowSplit.pack 206 580 97 5 10 537 tabLT_P2 pb_P2 grPackB9_row537 (Frontier580RowSplit.pack 206 580 97 5 5 542 tabLT_P2 pb_P2 grPackB9_row542 grPackB9_row547)))
private theorem grDotB9_row522 : runDotBatchH 206 580 580 97 193 5 522 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB9_row527 : runDotBatchH 206 580 580 97 193 5 527 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB9_row532 : runDotBatchH 206 580 580 97 193 5 532 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB9_row537 : runDotBatchH 206 580 580 97 193 5 537 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB9_row542 : runDotBatchH 206 580 580 97 193 5 542 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
private theorem grDotB9_row547 : runDotBatchH 206 580 580 97 193 5 547 pb_P2 tabL_P2 tabGram_P2 = true := by decide +kernel
theorem grDotB9_group522 : runDotBatchH 206 580 580 97 193 30 522 pb_P2 tabL_P2 tabGram_P2 = true :=
  (Frontier580RowSplit.dot 206 580 580 97 193 15 15 522 pb_P2 tabL_P2 tabGram_P2 (Frontier580RowSplit.dot 206 580 580 97 193 5 10 522 pb_P2 tabL_P2 tabGram_P2 grDotB9_row522 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 527 pb_P2 tabL_P2 tabGram_P2 grDotB9_row527 grDotB9_row532)) (Frontier580RowSplit.dot 206 580 580 97 193 5 10 537 pb_P2 tabL_P2 tabGram_P2 grDotB9_row537 (Frontier580RowSplit.dot 206 580 580 97 193 5 5 542 pb_P2 tabL_P2 tabGram_P2 grDotB9_row542 grDotB9_row547)))
end DistinctChol_P2_S4b
