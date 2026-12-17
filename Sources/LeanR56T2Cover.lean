import LeanR56T2Stability
import LeanR56DegreeReduction

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues
open EG617Pivot EG617R12Local EG617R15Sharp EG617Higher EG617R12Parent
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The input assembled for the genuinely global GU §4.3 step. -/
theorem r56_degree12_low_cliques {S : List V} (mn : G.MinCore 11 S 5)
    (sl : S.length=56) (no : NoK11 G S) (tur : Tur G 11 S)
    (bud : G.edges2 S≤682) (lo : ∀ x∈S,12≤G.deg S x) :
    ∀ v∈S,G.deg S v=12 → ∃ B, B⊆S ∧ Clique G B ∧ B.length=10 ∧ v∈B ∧
        ∀ x∈B,G.deg S x≤13 := by
  intro v vs dv
  exact r56_t2_clique_at_centre G (r56_t2_setup G mn sl no tur bud lo vs dv)

end EG617R11

#print axioms EG617R11.r56_degree12_low_cliques

