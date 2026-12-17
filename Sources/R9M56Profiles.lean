import Std
/- Independent replacement of the nine-vertex shell catalogue by
   nonincreasing row-size profiles; graph transport is a separate step. -/
namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def boundedProfiles : Nat → Nat → Nat → List (List Nat)
  | 0,_,_ => [[]]
  | n+1,budget,cap =>
      (List.range (min budget cap+1)).flatMap
        (fun q=>(boundedProfiles n (budget-q) q).map (List.cons q))

theorem boundedProfile_complete (q : List Nat) (budget cap : Nat)
    (ord : q.Pairwise (fun a b=>b≤a)) (occ : ∀ a∈q,a≤cap)
    (total : q.sum≤budget) : q∈boundedProfiles q.length budget cap := by
  induction q generalizing budget cap with
  | nil => simp [boundedProfiles]
  | cons a q ih =>
    refine List.mem_flatMap.mpr ⟨a,?_,?_⟩
    · have h1 := occ a (by simp)
      have h2 : a≤budget := by simp only [List.sum_cons] at total; omega
      exact List.mem_range.mpr (by omega)
    · refine List.mem_map.mpr ⟨q,?_,rfl⟩
      obtain ⟨rel,ord'⟩ := List.pairwise_cons.mp ord
      apply ih _ _ ord' rel
      simp only [List.sum_cons] at total
      omega

def partnerCompatible (a b : Nat) : Bool := decide (0<a ∧ 0<b ∧ 8≤a+b)

def shellDegCap (q : List Nat) (a : Nat) : Nat :=
  min a ((q.filter (partnerCompatible a)).length-
    if partnerCompatible a a then 1 else 0)

def hasCompatiblePair : List Nat → Bool
  | [] => false
  | a::r => r.any (partnerCompatible a) || hasCompatiblePair r

def scalarM56 (f : Nat) (q : List Nat) : Bool :=
  let large := (q.filter (fun a=>decide (4≤a))).length
  let small := (q.filter (fun a=>decide (a<4))).sum
  hasCompatiblePair q.tail &&
    decide (2*f≤(q.map (shellDegCap q)).sum) &&
    decide (f≤large*(large-1)/2+small)

theorem scalar56f8 : (boundedProfiles 9 19 16).filter (scalarM56 8)=[] := by decide +kernel
theorem scalar56f9 : (boundedProfiles 9 20 16).filter (scalarM56 9)=
    [[4,4,4,4,4,0,0,0,0],[6,6,2,2,2,2,0,0,0]] := by decide +kernel
theorem scalar56f10 : (boundedProfiles 9 21 16).filter (scalarM56 10)=
    [[4,4,4,4,4,0,0,0,0],[4,4,4,4,4,1,0,0,0],[5,4,4,4,4,0,0,0,0]] := by decide +kernel
theorem scalar56f11 : (boundedProfiles 9 22 16).filter (scalarM56 11)=
    [[6,6,2,2,2,2,2,0,0]] := by decide +kernel

end EG617R9Work

#print axioms EG617R9Work.boundedProfile_complete
#print axioms EG617R9Work.scalar56f8
#print axioms EG617R9Work.scalar56f9
#print axioms EG617R9Work.scalar56f10
#print axioms EG617R9Work.scalar56f11
