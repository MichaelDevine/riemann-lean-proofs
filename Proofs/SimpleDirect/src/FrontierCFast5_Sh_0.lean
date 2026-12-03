/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem sh0part0 : checkShBatch4 0 2 = true := by decide +kernel
private theorem sh0part2 : checkShBatch4 2 2 = true := by decide +kernel
private theorem sh0part4 : checkShBatch4 4 2 = true := by decide +kernel
private theorem sh0part6 : checkShBatch4 6 2 = true := by decide +kernel
private theorem sh0part8 : checkShBatch4 8 2 = true := by decide +kernel
private theorem sh0part10 : checkShBatch4 10 2 = true := by decide +kernel
private theorem sh0part12 : checkShBatch4 12 2 = true := by decide +kernel
private theorem sh0part14 : checkShBatch4 14 2 = true := by decide +kernel
private theorem sh0part16 : checkShBatch4 16 2 = true := by decide +kernel
private theorem sh0part18 : checkShBatch4 18 2 = true := by decide +kernel
private theorem sh0part20 : checkShBatch4 20 2 = true := by decide +kernel
private theorem sh0part22 : checkShBatch4 22 2 = true := by decide +kernel
private theorem sh0part24 : checkShBatch4 24 2 = true := by decide +kernel
private theorem sh0part26 : checkShBatch4 26 2 = true := by decide +kernel
private theorem sh0part28 : checkShBatch4 28 2 = true := by decide +kernel
private theorem sh0part30 : checkShBatch4 30 2 = true := by decide +kernel
private theorem sh0part32 : checkShBatch4 32 2 = true := by decide +kernel
private theorem sh0part34 : checkShBatch4 34 2 = true := by decide +kernel
theorem sh4B0 : checkShBatch4 0 36 = true := by
  refine checkShBatch4_join 0 2 34 sh0part0 ?_
  refine checkShBatch4_join 2 2 32 sh0part2 ?_
  refine checkShBatch4_join 4 2 30 sh0part4 ?_
  refine checkShBatch4_join 6 2 28 sh0part6 ?_
  refine checkShBatch4_join 8 2 26 sh0part8 ?_
  refine checkShBatch4_join 10 2 24 sh0part10 ?_
  refine checkShBatch4_join 12 2 22 sh0part12 ?_
  refine checkShBatch4_join 14 2 20 sh0part14 ?_
  refine checkShBatch4_join 16 2 18 sh0part16 ?_
  refine checkShBatch4_join 18 2 16 sh0part18 ?_
  refine checkShBatch4_join 20 2 14 sh0part20 ?_
  refine checkShBatch4_join 22 2 12 sh0part22 ?_
  refine checkShBatch4_join 24 2 10 sh0part24 ?_
  refine checkShBatch4_join 26 2 8 sh0part26 ?_
  refine checkShBatch4_join 28 2 6 sh0part28 ?_
  refine checkShBatch4_join 30 2 4 sh0part30 ?_
  refine checkShBatch4_join 32 2 2 sh0part32 ?_
  exact sh0part34
end
end FrontierCFast5_ShParts
