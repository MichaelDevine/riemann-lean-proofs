/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5ShJoin
namespace FrontierCFast5_ShParts
open FrontierCFast5
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem sh1part0 : checkShBatch4 36 2 = true := by decide +kernel
private theorem sh1part2 : checkShBatch4 38 2 = true := by decide +kernel
private theorem sh1part4 : checkShBatch4 40 2 = true := by decide +kernel
private theorem sh1part6 : checkShBatch4 42 2 = true := by decide +kernel
private theorem sh1part8 : checkShBatch4 44 2 = true := by decide +kernel
private theorem sh1part10 : checkShBatch4 46 2 = true := by decide +kernel
private theorem sh1part12 : checkShBatch4 48 2 = true := by decide +kernel
private theorem sh1part14 : checkShBatch4 50 2 = true := by decide +kernel
private theorem sh1part16 : checkShBatch4 52 2 = true := by decide +kernel
private theorem sh1part18 : checkShBatch4 54 2 = true := by decide +kernel
private theorem sh1part20 : checkShBatch4 56 2 = true := by decide +kernel
private theorem sh1part22 : checkShBatch4 58 2 = true := by decide +kernel
private theorem sh1part24 : checkShBatch4 60 2 = true := by decide +kernel
private theorem sh1part26 : checkShBatch4 62 2 = true := by decide +kernel
private theorem sh1part28 : checkShBatch4 64 2 = true := by decide +kernel
private theorem sh1part30 : checkShBatch4 66 2 = true := by decide +kernel
private theorem sh1part32 : checkShBatch4 68 2 = true := by decide +kernel
private theorem sh1part34 : checkShBatch4 70 2 = true := by decide +kernel
theorem sh4B1 : checkShBatch4 36 36 = true := by
  refine checkShBatch4_join 36 2 34 sh1part0 ?_
  refine checkShBatch4_join 38 2 32 sh1part2 ?_
  refine checkShBatch4_join 40 2 30 sh1part4 ?_
  refine checkShBatch4_join 42 2 28 sh1part6 ?_
  refine checkShBatch4_join 44 2 26 sh1part8 ?_
  refine checkShBatch4_join 46 2 24 sh1part10 ?_
  refine checkShBatch4_join 48 2 22 sh1part12 ?_
  refine checkShBatch4_join 50 2 20 sh1part14 ?_
  refine checkShBatch4_join 52 2 18 sh1part16 ?_
  refine checkShBatch4_join 54 2 16 sh1part18 ?_
  refine checkShBatch4_join 56 2 14 sh1part20 ?_
  refine checkShBatch4_join 58 2 12 sh1part22 ?_
  refine checkShBatch4_join 60 2 10 sh1part24 ?_
  refine checkShBatch4_join 62 2 8 sh1part26 ?_
  refine checkShBatch4_join 64 2 6 sh1part28 ?_
  refine checkShBatch4_join 66 2 4 sh1part30 ?_
  refine checkShBatch4_join 68 2 2 sh1part32 ?_
  exact sh1part34
end
end FrontierCFast5_ShParts
