import R9M57QuickCheckBase
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000

theorem quickScalar57f9 : (boundedProfiles 9 21 16).filter (scalarM56 9)= [[4,4,4,4,4,0,0,0,0],[4,4,4,4,4,1,0,0,0],[5,4,4,4,4,0,0,0,0],[5,5,5,3,3,0,0,0,0],[6,6,2,2,2,2,0,0,0],[6,6,2,2,2,2,1,0,0],[6,6,3,2,2,2,0,0,0],[7,6,2,2,1,1,1,1,0],[7,6,2,2,2,1,1,0,0],[7,6,2,2,2,2,0,0,0]] := by decide_cbv
private theorem local57_9_0 : localQuick57 9 [4,4,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_9_1 : localQuick57 9 [4,4,4,4,4,1,0,0,0]=[] := by decide_cbv
private theorem local57_9_2 : localQuick57 9 [5,4,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_9_3 : localQuick57 9 [5,5,5,3,3,0,0,0,0]=[] := by decide_cbv
private theorem local57_9_4 : localQuick57 9 [6,6,2,2,2,2,0,0,0]=[] := by decide_cbv
private theorem local57_9_5 : localQuick57 9 [6,6,2,2,2,2,1,0,0]=[] := by decide_cbv
private theorem local57_9_6 : localQuick57 9 [6,6,3,2,2,2,0,0,0]=[] := by decide_cbv
private theorem local57_9_7 : localQuick57 9 [7,6,2,2,1,1,1,1,0]=[] := by decide_cbv
private theorem local57_9_8 : localQuick57 9 [7,6,2,2,2,1,1,0,0]=[] := by decide_cbv
private theorem local57_9_9 : localQuick57 9 [7,6,2,2,2,2,0,0,0]=[] := by decide_cbv
theorem quickShell57f9 : fastFinalShell57 9=[] := by
  rw [quick57_flat]
  change ((boundedProfiles 9 21 16).filter (scalarM56 9)).flatMap (localQuick57 9)=_
  rw [quickScalar57f9]
  simp only [List.flatMap_cons,List.flatMap_nil,local57_9_0,local57_9_1,local57_9_2,local57_9_3,local57_9_4,local57_9_5,local57_9_6,local57_9_7,local57_9_8,local57_9_9] <;> simp
  
end EG617R9Work
#print axioms EG617R9Work.quickShell57f9
