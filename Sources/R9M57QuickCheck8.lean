import R9M57QuickCheckBase
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000

theorem quickScalar57f8 : (boundedProfiles 9 20 16).filter (scalarM56 8)= [[4,4,4,4,4,0,0,0,0],[6,6,2,2,2,2,0,0,0],[7,4,4,1,1,1,1,1,0],[7,5,3,1,1,1,1,1,0],[7,6,2,1,1,1,1,1,0],[7,6,2,2,1,1,1,0,0],[7,6,2,2,2,1,0,0,0]] := by decide_cbv
private theorem local57_8_0 : localQuick57 8 [4,4,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_8_1 : localQuick57 8 [6,6,2,2,2,2,0,0,0]=[(hub57Q 4,hub57Edges 4)] := by decide_cbv
private theorem local57_8_2 : localQuick57 8 [7,4,4,1,1,1,1,1,0]=[] := by decide_cbv
private theorem local57_8_3 : localQuick57 8 [7,5,3,1,1,1,1,1,0]=[] := by decide_cbv
private theorem local57_8_4 : localQuick57 8 [7,6,2,1,1,1,1,1,0]=[] := by decide_cbv
private theorem local57_8_5 : localQuick57 8 [7,6,2,2,1,1,1,0,0]=[] := by decide_cbv
private theorem local57_8_6 : localQuick57 8 [7,6,2,2,2,1,0,0,0]=[] := by decide_cbv
theorem quickShell57f8 : fastFinalShell57 8=[(hub57Q 4,hub57Edges 4)] := by
  rw [quick57_flat]
  change ((boundedProfiles 9 20 16).filter (scalarM56 8)).flatMap (localQuick57 8)=_
  rw [quickScalar57f8]
  simp only [List.flatMap_cons,List.flatMap_nil,local57_8_0,local57_8_1,local57_8_2,local57_8_3,local57_8_4,local57_8_5,local57_8_6] <;> simp
  
end EG617R9Work
#print axioms EG617R9Work.quickShell57f8
