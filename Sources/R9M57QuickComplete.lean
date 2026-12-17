import R9M57IndexedHub
import R9M57QuickCheck8
import R9M57QuickCheck9
import R9M57QuickCheck10
import R9M57QuickCheck11
import R9M57QuickCheck12

import R9M57Assembly

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W : List V}

theorem excludeM57 (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    (core57 : (complement G).edges2 W=114) : False :=
  excludeM57_from_quick quickShell57f8 quickShell57f9 quickShell57f10
    quickShell57f11 quickShell57f12 C dis core57

end EG617R9Work
#print axioms EG617R9Work.excludeM57
