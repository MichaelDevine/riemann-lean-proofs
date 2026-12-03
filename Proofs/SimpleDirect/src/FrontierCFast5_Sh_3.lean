/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem sh3part0 : checkShBatch4 108 2 = true := by decide +kernel
private theorem sh3part2 : checkShBatch4 110 2 = true := by decide +kernel
private theorem sh3part4 : checkShBatch4 112 2 = true := by decide +kernel
private theorem sh3part6 : checkShBatch4 114 2 = true := by decide +kernel
private theorem sh3part8 : checkShBatch4 116 2 = true := by decide +kernel
private theorem sh3part10 : checkShBatch4 118 2 = true := by decide +kernel
private theorem sh3part12 : checkShBatch4 120 2 = true := by decide +kernel
private theorem sh3part14 : checkShBatch4 122 2 = true := by decide +kernel
private theorem sh3part16 : checkShBatch4 124 2 = true := by decide +kernel
private theorem sh3part18 : checkShBatch4 126 2 = true := by decide +kernel
private theorem sh3part20 : checkShBatch4 128 2 = true := by decide +kernel
private theorem sh3part22 : checkShBatch4 130 2 = true := by decide +kernel
private theorem sh3part24 : checkShBatch4 132 2 = true := by decide +kernel
private theorem sh3part26 : checkShBatch4 134 2 = true := by decide +kernel
private theorem sh3part28 : checkShBatch4 136 2 = true := by decide +kernel
private theorem sh3part30 : checkShBatch4 138 2 = true := by decide +kernel
private theorem sh3part32 : checkShBatch4 140 2 = true := by decide +kernel
private theorem sh3part34 : checkShBatch4 142 2 = true := by decide +kernel
theorem sh4B3 : checkShBatch4 108 36 = true := by
  refine checkShBatch4_join 108 2 34 sh3part0 ?_
  refine checkShBatch4_join 110 2 32 sh3part2 ?_
  refine checkShBatch4_join 112 2 30 sh3part4 ?_
  refine checkShBatch4_join 114 2 28 sh3part6 ?_
  refine checkShBatch4_join 116 2 26 sh3part8 ?_
  refine checkShBatch4_join 118 2 24 sh3part10 ?_
  refine checkShBatch4_join 120 2 22 sh3part12 ?_
  refine checkShBatch4_join 122 2 20 sh3part14 ?_
  refine checkShBatch4_join 124 2 18 sh3part16 ?_
  refine checkShBatch4_join 126 2 16 sh3part18 ?_
  refine checkShBatch4_join 128 2 14 sh3part20 ?_
  refine checkShBatch4_join 130 2 12 sh3part22 ?_
  refine checkShBatch4_join 132 2 10 sh3part24 ?_
  refine checkShBatch4_join 134 2 8 sh3part26 ?_
  refine checkShBatch4_join 136 2 6 sh3part28 ?_
  refine checkShBatch4_join 138 2 4 sh3part30 ?_
  refine checkShBatch4_join 140 2 2 sh3part32 ?_
  exact sh3part34
end
end FrontierCFast5_ShParts
