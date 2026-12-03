/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem sh2part0 : checkShBatch4 72 2 = true := by decide +kernel
private theorem sh2part2 : checkShBatch4 74 2 = true := by decide +kernel
private theorem sh2part4 : checkShBatch4 76 2 = true := by decide +kernel
private theorem sh2part6 : checkShBatch4 78 2 = true := by decide +kernel
private theorem sh2part8 : checkShBatch4 80 2 = true := by decide +kernel
private theorem sh2part10 : checkShBatch4 82 2 = true := by decide +kernel
private theorem sh2part12 : checkShBatch4 84 2 = true := by decide +kernel
private theorem sh2part14 : checkShBatch4 86 2 = true := by decide +kernel
private theorem sh2part16 : checkShBatch4 88 2 = true := by decide +kernel
private theorem sh2part18 : checkShBatch4 90 2 = true := by decide +kernel
private theorem sh2part20 : checkShBatch4 92 2 = true := by decide +kernel
private theorem sh2part22 : checkShBatch4 94 2 = true := by decide +kernel
private theorem sh2part24 : checkShBatch4 96 2 = true := by decide +kernel
private theorem sh2part26 : checkShBatch4 98 2 = true := by decide +kernel
private theorem sh2part28 : checkShBatch4 100 2 = true := by decide +kernel
private theorem sh2part30 : checkShBatch4 102 2 = true := by decide +kernel
private theorem sh2part32 : checkShBatch4 104 2 = true := by decide +kernel
private theorem sh2part34 : checkShBatch4 106 2 = true := by decide +kernel
theorem sh4B2 : checkShBatch4 72 36 = true := by
  refine checkShBatch4_join 72 2 34 sh2part0 ?_
  refine checkShBatch4_join 74 2 32 sh2part2 ?_
  refine checkShBatch4_join 76 2 30 sh2part4 ?_
  refine checkShBatch4_join 78 2 28 sh2part6 ?_
  refine checkShBatch4_join 80 2 26 sh2part8 ?_
  refine checkShBatch4_join 82 2 24 sh2part10 ?_
  refine checkShBatch4_join 84 2 22 sh2part12 ?_
  refine checkShBatch4_join 86 2 20 sh2part14 ?_
  refine checkShBatch4_join 88 2 18 sh2part16 ?_
  refine checkShBatch4_join 90 2 16 sh2part18 ?_
  refine checkShBatch4_join 92 2 14 sh2part20 ?_
  refine checkShBatch4_join 94 2 12 sh2part22 ?_
  refine checkShBatch4_join 96 2 10 sh2part24 ?_
  refine checkShBatch4_join 98 2 8 sh2part26 ?_
  refine checkShBatch4_join 100 2 6 sh2part28 ?_
  refine checkShBatch4_join 102 2 4 sh2part30 ?_
  refine checkShBatch4_join 104 2 2 sh2part32 ?_
  exact sh2part34
end
end FrontierCFast5_ShParts
