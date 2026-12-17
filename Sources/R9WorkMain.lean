import R9M57QuickComplete
import R9PackingTableRows
import R9GlobalAssembly

/-
  Complete formal result targets EG617.P 9. Robert Sneiderman established
  the mathematical r=9 result; see PROVENANCE.md and README.md for attribution.
  The terminal proof here uses classified nine-vertex shell certificates
  and a distinct cross-pivot incompatibility argument.
-/
namespace EG617R9Work
open EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Fin 82→Fin 82→Fin 9}
  (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)

include hb in
theorem lower26_atLeast121 : Lower26 c hs i 242 := by
  exact terminal121_from57 (fun C dis h=>excludeM57 C dis h) hs hb i

theorem erdos617_r9 : EG617.P 9 :=
  erdos617_r9_from_checks recFloor9_step_split (fun C dis h=>excludeM57 C dis h)

end EG617R9Work

#check EG617R9Work.erdos617_r9
#print axioms EG617R9Work.lower26_atLeast121
#print axioms EG617R9Work.erdos617_r9
