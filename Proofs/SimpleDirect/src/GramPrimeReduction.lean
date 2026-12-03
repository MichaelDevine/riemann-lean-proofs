/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The coefficient transport is after K. M. Knausgård, Apache-2.0. -/
import MarkedBoundedPhysical

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

boxcoef_theorem BHB.Arith.Asm.abs_bcoef_le_one := fun g {_} {_} {k} hk => g.bounded _ _ k hk
#boxcoef_transport BHB.PrimeLin_sub_MainP
#check FortyBoxTrace.BHB.PrimeLin_sub_MainP
#print axioms FortyBoxTrace.BHB.PrimeLin_sub_MainP
