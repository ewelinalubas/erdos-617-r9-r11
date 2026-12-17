import R9M57QuickCheckBase
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000

theorem quickScalar57f11 : (boundedProfiles 9 23 16).filter (scalarM56 11)= [[6,6,2,2,2,2,2,0,0],[6,6,2,2,2,2,2,1,0],[6,6,3,2,2,2,2,0,0],[7,6,2,2,2,2,1,1,0],[7,6,2,2,2,2,2,0,0]] := by decide_cbv
private theorem local57_11_0 : localQuick57 11 [6,6,2,2,2,2,2,0,0]=[] := by decide_cbv
private theorem local57_11_1 : localQuick57 11 [6,6,2,2,2,2,2,1,0]=[] := by decide_cbv
private theorem local57_11_2 : localQuick57 11 [6,6,3,2,2,2,2,0,0]=[] := by decide_cbv
private theorem local57_11_3 : localQuick57 11 [7,6,2,2,2,2,1,1,0]=[] := by decide_cbv
private theorem local57_11_4 : localQuick57 11 [7,6,2,2,2,2,2,0,0]=[] := by decide_cbv
theorem quickShell57f11 : fastFinalShell57 11=[] := by
  rw [quick57_flat]
  change ((boundedProfiles 9 23 16).filter (scalarM56 11)).flatMap (localQuick57 11)=_
  rw [quickScalar57f11]
  simp only [List.flatMap_cons,List.flatMap_nil,local57_11_0,local57_11_1,local57_11_2,local57_11_3,local57_11_4] <;> simp
  
end EG617R9Work
#print axioms EG617R9Work.quickShell57f11
