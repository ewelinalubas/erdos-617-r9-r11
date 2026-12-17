import LeanR11Center12
import LeanR11G33

/-! Verified assembly with two named outstanding r=11 endpoints.
It is not the final Erdős #617 theorem at r=11. -/
namespace EG617R11
open List EG617Core EG617Local EG617Regular EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def ExcludesG32 : Prop :=
  ∀ (G : Graph (Fin 122)) (T : List (Fin 122)),
    T.Nodup → T.length=32 → G.Bound T 3 → K2_11 G T → Tur G 11 T → G.edges2 T≤362 → False

def ExcludesR56 : Prop :=
  ∀ (G : Graph (Fin 122)) (R : List (Fin 122)),
    R.Nodup → R.length=56 → G.Alpha R 5 → NoK11 G R → Tur G 11 R → G.edges2 R≤682 → False

theorem r45_of_g32 (h32 : ExcludesG32) (G : Graph (Fin 122)) {R : List (Fin 122)}
    (hn : R.Nodup) (sL : R.length=45) (hB : G.Bound R 4)
    (no : NoK11 G R) (tur : Tur G 11 R) (hE : G.edges2 R≤572) : False := by
  have k := r45_k2 G hn sL hB no tur
  obtain ⟨v,hv,mn,deg | deg⟩ := r45_minimum_degree G hn sL hB no tur hE
  · exact r45_center11_impossible G hn sL hB k tur hv deg
  · obtain ⟨n,l,b,k',t,e⟩ := r45_center12_child G hn sL hB k tur hE hv deg mn
    exact h32 G (G.outside R [v]) n l b k' t e

/-- Only conditional: graph reduction and both R45 degree branches are
connected to the original symmetric edge-colouring. The G32 and R56
exclusion theorems are still separate proof data. -/
theorem eg617_r11_of_G32_and_R56 (h32 : ExcludesG32) (h56 : ExcludesR56) : EG617.P 11 := by
  apply (EG617.iff_no_balanced 11).2
  intro c hs hb
  obtain ⟨i,R,s,_,rn,turShared,notClique,rlen,alpha,lo,hi,edge⟩ :=
    EG617SmallShared.balanced_fd_remainder_10_11 hs hb (Or.inr rfl)
  let G := colorGraph c hs i
  have tur : Tur G 11 R := fun A n sub k => turShared A sub n k
  have no : NoK11 G R := notClique
  have range : s=4 ∨ s=5 := by omega
  rcases range with h | h
  · subst s
    exact r45_of_g32 h32 G rn rlen alpha.1 no tur edge
  · subst s
    exact h56 G R rn rlen alpha no tur edge

end EG617R11

#check EG617R11.eg617_r11_of_G32_and_R56
#print axioms EG617R11.eg617_r11_of_G32_and_R56
