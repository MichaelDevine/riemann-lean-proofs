/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B0_Single0
import FrontierCFast5_B0_Single1
import FrontierCFast5_B0_Single2
import FrontierCFast5_B0_Single3
import FrontierCFast5_B0_Single4
import FrontierCFast5_B0_Single5
import FrontierCFast5_B0_Single6
import FrontierCFast5_B0_Single7
namespace FrontierCFast5_B0
open FrontierCFast5
theorem c5B0row0 : checkCBatch5 0 2 = true := checkCBatch5_join 0 1 1 sRow0 sRow1
theorem c5B0row2 : checkCBatch5 2 2 = true := checkCBatch5_join 2 1 1 sRow2 sRow3
theorem c5B0row4 : checkCBatch5 4 2 = true := checkCBatch5_join 4 1 1 sRow4 sRow5
theorem c5B0row6 : checkCBatch5 6 2 = true := checkCBatch5_join 6 1 1 sRow6 sRow7
end FrontierCFast5_B0
