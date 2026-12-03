/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierPriceVM5Tile0
import FrontierPriceVM5Tile5
import FrontierPriceVM5Tile10
import FrontierPriceVM5Tile15
import FrontierPriceVM5Tile20
import FrontierPriceVM5Tile25
import FrontierPriceVM5Tile30
import FrontierPriceVM5Tile35
import FrontierPriceVM5Tile40
import FrontierPriceVM5Tile45
import FrontierPriceVM5Tile50
import FrontierPriceVM5Tile55
import FrontierPriceVM5Tile60
import FrontierPriceVM5Tile65
import FrontierPriceVM5Tile70
import FrontierPriceVM5Tile75
import FrontierPriceVM5Tile80
import FrontierPriceVM5Tile85
import FrontierPriceVM5Tile90
import FrontierPriceVM5Tile95
import FrontierPriceVM5Tile100
import FrontierPriceVM5Tile105
import FrontierPriceVM5Tile110
import FrontierPriceVM5Tile115
import FrontierPriceVM5Tile120
import FrontierPriceVM5Tile125
import FrontierPriceVM5Tile130
import FrontierPriceVM5Tile135
import FrontierPriceVM5Tile140
import FrontierPriceVM5Tile145
namespace FrontierPriceVM5Tiles
open Frontier580Finite5 FrontierPriceVM5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem vm_trans : (FortyBoxArray.read vT146 : Matrix W4 K146 ℤ) = (FortyBoxArray.read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ).transpose := by
  apply Matrix.ext
  intro i j
  change FortyBoxRitzInt.get vT146 i.val j.val = FortyBoxRitzInt.get Frontier580Data5.vInt146 j.val i.val
  have hj : j.val < 146 := j.isLt
  by_cases h0 : j.val < 5
  · have hx : j.val - 0 < 5 := by omega
    have he := part_sound tile0 i.val (j.val-0) hx
    simpa only [show 0 + (j.val-0) = j.val by omega] using he
  by_cases h5 : j.val < 10
  · have hx : j.val - 5 < 5 := by omega
    have he := part_sound tile5 i.val (j.val-5) hx
    simpa only [show 5 + (j.val-5) = j.val by omega] using he
  by_cases h10 : j.val < 15
  · have hx : j.val - 10 < 5 := by omega
    have he := part_sound tile10 i.val (j.val-10) hx
    simpa only [show 10 + (j.val-10) = j.val by omega] using he
  by_cases h15 : j.val < 20
  · have hx : j.val - 15 < 5 := by omega
    have he := part_sound tile15 i.val (j.val-15) hx
    simpa only [show 15 + (j.val-15) = j.val by omega] using he
  by_cases h20 : j.val < 25
  · have hx : j.val - 20 < 5 := by omega
    have he := part_sound tile20 i.val (j.val-20) hx
    simpa only [show 20 + (j.val-20) = j.val by omega] using he
  by_cases h25 : j.val < 30
  · have hx : j.val - 25 < 5 := by omega
    have he := part_sound tile25 i.val (j.val-25) hx
    simpa only [show 25 + (j.val-25) = j.val by omega] using he
  by_cases h30 : j.val < 35
  · have hx : j.val - 30 < 5 := by omega
    have he := part_sound tile30 i.val (j.val-30) hx
    simpa only [show 30 + (j.val-30) = j.val by omega] using he
  by_cases h35 : j.val < 40
  · have hx : j.val - 35 < 5 := by omega
    have he := part_sound tile35 i.val (j.val-35) hx
    simpa only [show 35 + (j.val-35) = j.val by omega] using he
  by_cases h40 : j.val < 45
  · have hx : j.val - 40 < 5 := by omega
    have he := part_sound tile40 i.val (j.val-40) hx
    simpa only [show 40 + (j.val-40) = j.val by omega] using he
  by_cases h45 : j.val < 50
  · have hx : j.val - 45 < 5 := by omega
    have he := part_sound tile45 i.val (j.val-45) hx
    simpa only [show 45 + (j.val-45) = j.val by omega] using he
  by_cases h50 : j.val < 55
  · have hx : j.val - 50 < 5 := by omega
    have he := part_sound tile50 i.val (j.val-50) hx
    simpa only [show 50 + (j.val-50) = j.val by omega] using he
  by_cases h55 : j.val < 60
  · have hx : j.val - 55 < 5 := by omega
    have he := part_sound tile55 i.val (j.val-55) hx
    simpa only [show 55 + (j.val-55) = j.val by omega] using he
  by_cases h60 : j.val < 65
  · have hx : j.val - 60 < 5 := by omega
    have he := part_sound tile60 i.val (j.val-60) hx
    simpa only [show 60 + (j.val-60) = j.val by omega] using he
  by_cases h65 : j.val < 70
  · have hx : j.val - 65 < 5 := by omega
    have he := part_sound tile65 i.val (j.val-65) hx
    simpa only [show 65 + (j.val-65) = j.val by omega] using he
  by_cases h70 : j.val < 75
  · have hx : j.val - 70 < 5 := by omega
    have he := part_sound tile70 i.val (j.val-70) hx
    simpa only [show 70 + (j.val-70) = j.val by omega] using he
  by_cases h75 : j.val < 80
  · have hx : j.val - 75 < 5 := by omega
    have he := part_sound tile75 i.val (j.val-75) hx
    simpa only [show 75 + (j.val-75) = j.val by omega] using he
  by_cases h80 : j.val < 85
  · have hx : j.val - 80 < 5 := by omega
    have he := part_sound tile80 i.val (j.val-80) hx
    simpa only [show 80 + (j.val-80) = j.val by omega] using he
  by_cases h85 : j.val < 90
  · have hx : j.val - 85 < 5 := by omega
    have he := part_sound tile85 i.val (j.val-85) hx
    simpa only [show 85 + (j.val-85) = j.val by omega] using he
  by_cases h90 : j.val < 95
  · have hx : j.val - 90 < 5 := by omega
    have he := part_sound tile90 i.val (j.val-90) hx
    simpa only [show 90 + (j.val-90) = j.val by omega] using he
  by_cases h95 : j.val < 100
  · have hx : j.val - 95 < 5 := by omega
    have he := part_sound tile95 i.val (j.val-95) hx
    simpa only [show 95 + (j.val-95) = j.val by omega] using he
  by_cases h100 : j.val < 105
  · have hx : j.val - 100 < 5 := by omega
    have he := part_sound tile100 i.val (j.val-100) hx
    simpa only [show 100 + (j.val-100) = j.val by omega] using he
  by_cases h105 : j.val < 110
  · have hx : j.val - 105 < 5 := by omega
    have he := part_sound tile105 i.val (j.val-105) hx
    simpa only [show 105 + (j.val-105) = j.val by omega] using he
  by_cases h110 : j.val < 115
  · have hx : j.val - 110 < 5 := by omega
    have he := part_sound tile110 i.val (j.val-110) hx
    simpa only [show 110 + (j.val-110) = j.val by omega] using he
  by_cases h115 : j.val < 120
  · have hx : j.val - 115 < 5 := by omega
    have he := part_sound tile115 i.val (j.val-115) hx
    simpa only [show 115 + (j.val-115) = j.val by omega] using he
  by_cases h120 : j.val < 125
  · have hx : j.val - 120 < 5 := by omega
    have he := part_sound tile120 i.val (j.val-120) hx
    simpa only [show 120 + (j.val-120) = j.val by omega] using he
  by_cases h125 : j.val < 130
  · have hx : j.val - 125 < 5 := by omega
    have he := part_sound tile125 i.val (j.val-125) hx
    simpa only [show 125 + (j.val-125) = j.val by omega] using he
  by_cases h130 : j.val < 135
  · have hx : j.val - 130 < 5 := by omega
    have he := part_sound tile130 i.val (j.val-130) hx
    simpa only [show 130 + (j.val-130) = j.val by omega] using he
  by_cases h135 : j.val < 140
  · have hx : j.val - 135 < 5 := by omega
    have he := part_sound tile135 i.val (j.val-135) hx
    simpa only [show 135 + (j.val-135) = j.val by omega] using he
  by_cases h140 : j.val < 145
  · have hx : j.val - 140 < 5 := by omega
    have he := part_sound tile140 i.val (j.val-140) hx
    simpa only [show 140 + (j.val-140) = j.val by omega] using he
  by_cases h145 : j.val < 146
  · have hx : j.val - 145 < 1 := by omega
    have he := part_sound tile145 i.val (j.val-145) hx
    simpa only [show 145 + (j.val-145) = j.val by omega] using he
  omega
end FrontierPriceVM5Tiles
