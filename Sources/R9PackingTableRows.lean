import R9PackingRow0
import R9PackingRow1
import R9PackingRow2
import R9PackingRow3
import R9PackingRow4

namespace EG617R9Work
set_option autoImplicit false

theorem recFloor9_step_split : RecStep9 := by
  refine fun a n d dn exc => recFloor9_step_from_rows ?_ a n d dn exc
  intro a
  have A : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 := by omega
  rcases A with A|A|A|A|A <;> rw [A]
  · exact certifiedPackingRow0
  · exact certifiedPackingRow1
  · exact certifiedPackingRow2
  · exact certifiedPackingRow3
  · exact certifiedPackingRow4

end EG617R9Work
#print axioms EG617R9Work.recFloor9_step_split
