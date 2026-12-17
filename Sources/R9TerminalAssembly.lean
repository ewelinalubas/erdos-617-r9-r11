import R9M56Complete
import R9Bridge37
import R9UpperMain

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem allDegree9CoreAtLeast58_from57
    (ex57 : ∀ {G : Graph (Fin 82)} {N W : List (Fin 82)}, TerminalIncidence G N W →
      (∀ a∈N,a∉W) → (complement G).edges2 W=114 → False)
    {c : Fin 82→Fin 82→Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
    (S : List (Fin 82)) (nd : S.Nodup) (len : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3)
    (no9 : ∀ T : List (Fin 82), T⊆S → Clique (colorGraph c hs i) T → T.length=9 → False)
    (cap : (colorGraph c hs i).edges2 S≤240) :
    ∀ x∈S, (colorGraph c hs i).deg S x=9 →
        116≤(complement (colorGraph c hs i)).edges2 ((colorGraph c hs i).outside S [x]) := by
  intro x hx xd
  let G := colorGraph c hs i
  let N := S.filter (G.adj x)
  let W := G.outside S [x]
  have C : TerminalIncidence G N W := mapTerminal26At hs hb i S nd len h3 no9 cap x hx xd
  have dis (a : Fin 82) (ha : a∈N) : a∉W := by
    intro w
    have H := (G.outside_mem.mp w).2.2 x (by simp)
    rw [(List.mem_filter.mp ha).2] at H
    contradiction
  have low := C.coreDensity.1
  have parity := (complement G).edges2_even W
  have n56 : (complement G).edges2 W≠112 := fun eq=>excludeM56 C dis eq
  have n57 : (complement G).edges2 W≠114 := fun eq=>ex57 C dis eq
  change 116≤(complement G).edges2 W
  omega
end EG617R9Work
#print axioms EG617R9Work.allDegree9CoreAtLeast58_from57
namespace EG617R9Work
open EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 600000
theorem terminal121_from57
    (ex57 : ∀ {G : Graph (Fin 82)} {N W : List (Fin 82)}, TerminalIncidence G N W →
      (∀ a∈N,a∉W) → (complement G).edges2 W=114 → False)
    {c : Fin 82→Fin 82→Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9) :
    Lower26 c hs i 242 := by
  intro S nd len h3 no9
  apply Classical.byContradiction
  intro no
  have E := (colorGraph c hs i).edges2_even S
  have cap : (colorGraph c hs i).edges2 S≤240 := by omega
  exact EG617R9Upper.upper_all_pivots hs hb i S nd len h3 no9 cap
    (allDegree9CoreAtLeast58_from57 ex57 hs hb i S nd len h3 no9 cap)
end EG617R9Work
#print axioms EG617R9Work.terminal121_from57

