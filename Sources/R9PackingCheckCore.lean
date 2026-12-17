import R9PackingData

namespace EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000

def fastCut9 (a n : Nat) : Nat := min (colourCap2 n+1) (recFloor9 (a+1) n)
def fastD9 (a n : Nat) : Nat := (fastCut9 a n - 1)/n+1

def recCell9 (a n d : Nat) : Bool :=
  if d≥n ∨ (a=0 ∧ n=37) then true else
    let b := candidate9 (recFloor9 a (n-1-d)) d n
    decide (colourCap2 n<b ∨ recFloor9 (a+1) n≤b)

theorem recFloor9_step_from_rows (checked : ∀ a : Fin 5, (List.range 83).all (fun n=>(List.range (fastD9 a.val n)).all (recCell9 a.val n))=true) (a : Fin 5) (n : Fin 83) (d : Fin 82) (dn : d.val<n.val)
    (exc : a.val≠0 ∨ n.val≠37) :
      let b := candidate9 (recFloor9 a.val (n.val-1-d.val)) d.val n.val
      colourCap2 n.val<b ∨ recFloor9 (a.val+1) n.val≤b := by
  by_cases small : d.val<fastD9 a.val n.val
  · have row : (List.range 83).all (fun nn=>(List.range (fastD9 a.val nn)).all (recCell9 a.val nn))=true := checked a
    have q := List.all_eq_true.mp (List.all_eq_true.mp row n.val (List.mem_range.mpr n.isLt))
      d.val (List.mem_range.mpr small)
    unfold recCell9 at q
    have no : ¬ (d.val≥n.val ∨ a.val=0 ∧ n.val=37) := by omega
    rw [ite_eq_right no] at q
    exact of_decide_eq_true q
  · let k := fastCut9 a.val n.val
    let b := candidate9 (recFloor9 a.val (n.val-1-d.val)) d.val n.val
    have near : k≤n.val*d.val := by
      by_cases ze : k=0
      · omega
      have pos : 0<n.val := by omega
      have Q : (k-1)/n.val<d.val := by
        change ¬d.val<(k-1)/n.val+1 at small
        omega
      have H := (Nat.div_lt_iff_lt_mul pos).mp Q
      rw [Nat.mul_comm] at H
      omega
    have R : n.val*d.val≤2*((n.val*d.val+1)/2) := by omega
    have B : 2*((n.val*d.val+1)/2)≤b := Nat.le_max_right .. 
    have H := Nat.le_trans near (Nat.le_trans R B)
    change min (colourCap2 n.val+1) (recFloor9 (a.val+1) n.val)≤b at H
    by_cases h : colourCap2 n.val+1≤recFloor9 (a.val+1) n.val
    · rw [Nat.min_eq_left h] at H
      exact Or.inl (by omega)
    · rw [Nat.min_eq_right (by omega : recFloor9 (a.val+1) n.val≤colourCap2 n.val+1)] at H
      exact Or.inr H

end EG617R9Work
#print axioms EG617R9Work.recFloor9_step_from_rows
