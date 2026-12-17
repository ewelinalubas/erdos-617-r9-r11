import Erdos617_R13_R16_Etap46
namespace EG617R12MaskCheck
open List
set_option maxHeartbeats 0

/-- The selected list preserves its order, including repeated contact counts.
Only the order of the unselected list may vary. -/
theorem select_complete {U Z ds : List Nat} (h : ds~U++Z) :
    ∃ Z', Z'~Z ∧ (U,Z')∈select U.length ds := by
  induction U generalizing ds with
  | nil => exact ⟨ds,h,by simp [select]⟩
  | cons x U ih =>
    have hx : x∈ds := h.mem_iff.mpr (by simp)
    have he := h.erase x
    change (ds.erase x)~(x::(U++Z)).erase x at he
    rw [List.erase_cons_head] at he
    obtain ⟨T,hTZ,ht⟩ := ih he
    refine ⟨T,hTZ,?_⟩
    change (x::U,T)∈ds.eraseDups.flatMap
      (fun a => (select U.length (ds.erase a)).map (fun (b,c) => (a::b,c)))
    exact List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr hx,List.mem_map.mpr ⟨(U,T),ht,rfl⟩⟩

/-- For every six given Boolean values, there is a mask in the enumerated
range with those exact bits. The kernel checks all 64 choices. -/
theorem six_bits_complete (a b c d e f : Bool) :
    let m := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat
    m∈masks ∧ m.testBit 0=a ∧ m.testBit 1=b ∧ m.testBit 2=c ∧
      m.testBit 3=d ∧ m.testBit 4=e ∧ m.testBit 5=f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

#print axioms select_complete
#print axioms six_bits_complete
end EG617R12MaskCheck

namespace EG617SmallCases
/-- The conjecture starts at r=3; one color on a single edge is not missing. -/
theorem not_r1 : ¬EG617.P 1 := by
  intro h
  obtain ⟨s,i,_,hm⟩ := h (fun _ _ => 0) (by intro x y; rfl)
  have he : (0 : Fin 1)=i := Fin.ext (by have hi := i.isLt; omega)
  exact hm 0 1 (by decide) he
#print axioms not_r1
end EG617SmallCases
