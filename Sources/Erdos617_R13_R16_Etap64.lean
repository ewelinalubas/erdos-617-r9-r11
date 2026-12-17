import Erdos617_R13_R16_Etap63
namespace EG617R12Parent
open List EG617Core EG617Local EG617Regular EG617R15Sharp

section R34Budget
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem r34_overlap_degree {R A B : List V} (hA : Clique L A) (hB : Clique L B)
    (hAR : A⊆R) (hBR : B⊆R) (hAL : A.length=11) (hBL : B.length=11)
    (hI : (A.filter B.contains).length≤1) {x : V} (hxA : x∈A) (hxB : x∈B) :
    20≤L.deg R x := by
  let T := A.filter B.contains
  let W := diff A T ++ B
  obtain ⟨hWN,hWm,hWL,_⟩ := union_clique_edges L hA hB
  change W.Nodup at hWN
  change ∀ x, x∈W ↔ x∈A ∨ x∈B at hWm
  change W.length+T.length=A.length+B.length at hWL
  have hxW := (hWm x).mpr (Or.inl hxA)
  have hS : W.erase x⊆R.filter (L.adj x) := by
    intro w hw
    have hne : x≠w := fun he => hWN.not_mem_erase (he ▸ hw)
    rcases (hWm w).mp (List.erase_sublist.subset hw) with hwa|hwb
    · exact List.mem_filter.mpr ⟨hAR hwa,hA.2 x hxA w hwa hne⟩
    · exact List.mem_filter.mpr ⟨hBR hwb,hB.2 x hxB w hwb hne⟩
  have hh := (List.erase_sublist.nodup hWN).length_le_of_subset hS
  rw [List.length_erase_of_mem hxW] at hh
  change W.length-1≤L.deg R x at hh
  change T.length≤1 at hI
  omega

theorem r34_excess_at_overlap {R : List V} (hn : R.Nodup) (hR : R.length=34)
    (hE : L.edges2 R≤384) (hmin : ∀ x∈R, 11≤L.deg R x)
    {x : V} (hx : x∈R) (hxD : 20≤L.deg R x) :
    ∀ y∈R, y≠x → L.deg R y≤12 := by
  intro y hy hyx
  let W := diff R [x,y]
  have hN : [x,y].Nodup := by simp [Ne.symm hyx]
  have hsub : [x,y]⊆R := by simp [hx,hy]
  have hWL := diff_len hn hN hsub
  change W.length+2=R.length at hWL
  have hlo := L.cross_ge_of_deg W R 11 (fun z hz => hmin z (mem_diff.mp hz).1)
  have hsum := L.cross_perm_left (diff_perm hn hN hsub) R
  rw [L.cross_append_left] at hsum
  change L.cross W R+L.cross [x,y] R=L.edges2 R at hsum
  have hXY : L.cross [x,y] R=(L.deg R x : Int)+(L.deg R y : Int) := by simp [Graph.cross]
  omega

end R34Budget
#print axioms r34_overlap_degree
#print axioms r34_excess_at_overlap
end EG617R12Parent
