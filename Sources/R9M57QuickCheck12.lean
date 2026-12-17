import R9M57QuickCheckBase
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000

theorem quickScalar57f12 : (boundedProfiles 9 24 16).filter (scalarM56 12)= [[4,4,4,4,4,4,0,0,0],[5,5,5,3,3,3,0,0,0],[6,6,2,2,2,2,2,2,0],[7,6,2,2,2,2,2,1,0]] := by decide_cbv
private theorem local57_12_0 : localQuick57 12 [4,4,4,4,4,4,0,0,0]=[] := by decide_cbv
private theorem local57_12_1 : localQuick57 12 [5,5,5,3,3,3,0,0,0]=[] := by decide_cbv
private theorem local57_12_2 : localQuick57 12 [6,6,2,2,2,2,2,2,0]=[(hub57Q 6,hub57Edges 6)] := by decide_cbv
private theorem local57_12_3 : localQuick57 12 [7,6,2,2,2,2,2,1,0]=[] := by decide_cbv
theorem quickShell57f12 : fastFinalShell57 12=[(hub57Q 6,hub57Edges 6)] := by
  rw [quick57_flat]
  change ((boundedProfiles 9 24 16).filter (scalarM56 12)).flatMap (localQuick57 12)=_
  rw [quickScalar57f12]
  simp only [List.flatMap_cons,List.flatMap_nil,local57_12_0,local57_12_1,local57_12_2,local57_12_3] <;> simp
  
end EG617R9Work
#print axioms EG617R9Work.quickShell57f12
