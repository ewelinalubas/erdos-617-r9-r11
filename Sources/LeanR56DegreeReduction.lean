import LeanR56Degree11

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Only the minimum-degree-twelve branch remains in the exact R56 input. -/
theorem r56_minDegree12 {S : List V} (hn : S.Nodup) (sL : S.length=56) (hA : G.Alpha S 5)
    (no : NoK11 G S) (tur : Tur G 11 S) (bud : G.edges2 S≤682) :
    G.MinCore 11 S 5 ∧ (∀ x∈S,12≤G.deg S x) ∧ ∃ x∈S,G.deg S x=12 := by
  have min := r56_min_core G hn sL hA no tur bud
  have lo := r56_minimum11 G hn sL hA.1 no tur bud
  obtain ⟨v,vs,mn⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at sL)
  have D := G.cross_ge_of_deg S S (G.deg S v) mn
  change (S.length:Int)*G.deg S v≤G.edges2 S at D
  rw [sL] at D
  have dv : G.deg S v=12 := by
    have H := lo v vs
    by_cases eleven : G.deg S v=11
    · exact False.elim (r56_excludes_degree11 G min sL no tur bud lo vs eleven)
    · omega
  exact ⟨min,fun x hx=>by have H:=mn x hx; omega,⟨v,vs,dv⟩⟩

end EG617R11
#print axioms EG617R11.r56_minDegree12

