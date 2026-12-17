import LeanR11ExcludeG32
import LeanR56T2Cover
import GU56Apply

/-! Erdős–Gyárfás #617 for r=11, using the original EG617.P.
The R45 and R56 cases close independently; there are no added hypotheses. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Pivot
set_option autoImplicit false

theorem excludesR56 : ExcludesR56 := by
  intro G S hn sl ha no tur bud
  obtain ⟨mn,lo,_⟩ := r56_minDegree12 G hn sl ha no tur bud
  have cap (x : Fin 122) (hx : x∈S) (y : Fin 122) (hy : y∈S)
      (xy : x≠y) (notAdj : G.adj x y=false) : (G.outside S [x,y]).length≤32 :=
    r56_pair_outside_caps G hn sl ha.1 no tur bud hx hy xy notAdj lo (Or.inr rfl)
  have cover := r56_degree12_low_cliques G mn sl no tur bud lo
  exact GUTransversal.r56_excludes_from_low_cliques G hn ha.1 sl no bud lo cap cover

/-- The complete original fixed-parameter case. -/
theorem eg617_r11 : EG617.P 11 := eg617_r11_of_R56 excludesR56

end EG617R11

#check EG617R11.eg617_r11
#print axioms EG617R11.excludesR56
#print axioms EG617R11.eg617_r11

