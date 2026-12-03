/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B0_Single8
import FrontierCFast5_B0_Single9
import FrontierCFast5_B0_Single10
import FrontierCFast5_B0_Single11
import FrontierCFast5_B0_Single12
import FrontierCFast5_B0_Single13
import FrontierCFast5_B0_Single14
import FrontierCFast5_B0_Single15
import FrontierCFast5_B0_Single16
namespace FrontierCFast5_B0
open FrontierCFast5
theorem c5B0row8 : checkCBatch5 8 2 = true := checkCBatch5_join 8 1 1 sRow8 sRow9
theorem c5B0row10 : checkCBatch5 10 2 = true := checkCBatch5_join 10 1 1 sRow10 sRow11
theorem c5B0row12 : checkCBatch5 12 2 = true := checkCBatch5_join 12 1 1 sRow12 sRow13
theorem c5B0row14 : checkCBatch5 14 2 = true := checkCBatch5_join 14 1 1 sRow14 sRow15
theorem c5B0row16 : checkCBatch5 16 1 = true := sRow16
end FrontierCFast5_B0
