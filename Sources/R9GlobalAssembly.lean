import R9Packing
import R9Regular
import R9TerminalAssembly

namespace EG617R9Work
open EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 600000

/- No assumptions beyond the independent shell and arithmetic propositions. -/
theorem erdos617_r9_from_checks (recStep : RecStep9)
    (ex57 : ∀ {G : Graph (Fin 82)} {N W : List (Fin 82)}, TerminalIncidence G N W →
      (∀ a∈N,a∉W) → (complement G).edges2 W=114 → False) : EG617.P 9 := by
  apply (EG617.iff_no_balanced 9).mpr
  intro c hs hb
  obtain ⟨i,rare⟩ := rare_color (r:=9) (by decide) c hs
  exact rare_colour_with_low9 hs hb i recStep (terminal121_from57 ex57 hs hb i) rare
    (EG617R9Regular.low_degree_of_rare9 hs hb i rare)

end EG617R9Work
#print axioms EG617R9Work.erdos617_r9_from_checks
