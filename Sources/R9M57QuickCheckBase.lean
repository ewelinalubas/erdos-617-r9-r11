import R9M57FastPredicate
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def localQuick57 (f : Nat) (q : List Nat) : List (List Nat × List E9) :=
  (((pickEdges f (possible9 q)).filter (passesShell9 q)).map (fun e=>(q,e))).filter
    (fun (q,e)=>!rejectsFast57 f q e)

theorem quick57_flat (f : Nat) :
    fastFinalShell57 f = ((boundedProfiles 9 (f+12) 16).filter (scalarM56 f)).flatMap (localQuick57 f) := by
  unfold fastFinalShell57 shellCandidates57 localQuick57
  induction (filter (scalarM56 f) (boundedProfiles 9 (f+12) 16)) with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,List.filter_append,ih,List.flatMap_cons]

end EG617R9Work
