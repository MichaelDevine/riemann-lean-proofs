/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierPriceVM5Tiles
namespace FrontierPriceVM5Tiles
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem tile125 : okPart Frontier580Data5.vInt146 FrontierPriceVM5.vT146 580 125 5 = true := by decide +kernel
end FrontierPriceVM5Tiles
