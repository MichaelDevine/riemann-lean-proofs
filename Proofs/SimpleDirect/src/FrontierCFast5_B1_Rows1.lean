/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCFast5Join
import FrontierCFast5_B1_Single25
import FrontierCFast5_B1_Single26
import FrontierCFast5_B1_Single27
import FrontierCFast5_B1_Single28
import FrontierCFast5_B1_Single29
import FrontierCFast5_B1_Single30
import FrontierCFast5_B1_Single31
import FrontierCFast5_B1_Single32
import FrontierCFast5_B1_Single33
namespace FrontierCFast5_B1
open FrontierCFast5
theorem c5B1row8 : checkCBatch5 25 2 = true := checkCBatch5_join 25 1 1 sRow25 sRow26
theorem c5B1row10 : checkCBatch5 27 2 = true := checkCBatch5_join 27 1 1 sRow27 sRow28
theorem c5B1row12 : checkCBatch5 29 2 = true := checkCBatch5_join 29 1 1 sRow29 sRow30
theorem c5B1row14 : checkCBatch5 31 2 = true := checkCBatch5_join 31 1 1 sRow31 sRow32
theorem c5B1row16 : checkCBatch5 33 1 = true := sRow33
end FrontierCFast5_B1
