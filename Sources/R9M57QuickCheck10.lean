import R9M57QuickCheckBase
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000

theorem quickScalar57f10 : (boundedProfiles 9 22 16).filter (scalarM56 10)= [[4,4,4,4,4,0,0,0,0],[4,4,4,4,4,1,0,0,0],[4,4,4,4,4,1,1,0,0],[4,4,4,4,4,2,0,0,0],[5,4,4,4,4,0,0,0,0],[5,4,4,4,4,1,0,0,0],[5,5,4,4,4,0,0,0,0],[6,4,4,4,4,0,0,0,0],[6,6,2,2,2,2,2,0,0],[7,6,2,2,2,1,1,1,0],[7,6,2,2,2,2,1,0,0]] := by decide_cbv
private theorem local57_10_0 : localQuick57 10 [4,4,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_10_1 : localQuick57 10 [4,4,4,4,4,1,0,0,0]=[] := by decide_cbv
private theorem local57_10_2 : localQuick57 10 [4,4,4,4,4,1,1,0,0]=[] := by decide_cbv
private theorem local57_10_3 : localQuick57 10 [4,4,4,4,4,2,0,0,0]=[] := by decide_cbv
private theorem local57_10_4 : localQuick57 10 [5,4,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_10_5 : localQuick57 10 [5,4,4,4,4,1,0,0,0]=[] := by decide_cbv
private theorem local57_10_6 : localQuick57 10 [5,5,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_10_7 : localQuick57 10 [6,4,4,4,4,0,0,0,0]=[] := by decide_cbv
private theorem local57_10_8 : localQuick57 10 [6,6,2,2,2,2,2,0,0]=[(hub57Q 5,hub57Edges 5)] := by decide_cbv
private theorem local57_10_9 : localQuick57 10 [7,6,2,2,2,1,1,1,0]=[] := by decide_cbv
private theorem local57_10_10 : localQuick57 10 [7,6,2,2,2,2,1,0,0]=[] := by decide_cbv
theorem quickShell57f10 : fastFinalShell57 10=[(hub57Q 5,hub57Edges 5)] := by
  rw [quick57_flat]
  change ((boundedProfiles 9 22 16).filter (scalarM56 10)).flatMap (localQuick57 10)=_
  rw [quickScalar57f10]
  simp only [List.flatMap_cons,List.flatMap_nil,local57_10_0,local57_10_1,local57_10_2,local57_10_3,local57_10_4,local57_10_5,local57_10_6,local57_10_7,local57_10_8,local57_10_9,local57_10_10] <;> simp
  
end EG617R9Work
#print axioms EG617R9Work.quickShell57f10
