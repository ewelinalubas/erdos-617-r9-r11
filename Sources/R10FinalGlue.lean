import R10HHTerminal
import R1011Shared

namespace EG617R10
open List EG617Core EG617Local EG617Small EG617SmallShared
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Only the single full-order S4 estimate for legal maximal packings
is needed here. Once the common FD layer establishes it, this module
closes the literal standard statement EG617.P 10. -/
def R10_FD_entry : Prop :=
  ∀ (G : Graph (Fin 101)) (R : List (Fin 101)) (Q : List (List (Fin 101))),
    let S := List.finRange 101
    Tur G 10 S → G.Bound S 10 →
    Packing G 10 S R Q →
    (∀ U T, Packing G 10 S U T → T.length≤Q.length) →
    0≤S4 G 10 S 10 Q.length

theorem erdos617_r10_of_FD (fd : R10_FD_entry) : EG617.P 10 := by
  apply (EG617.iff_no_balanced 10).mpr
  intro c hs hb
  obtain ⟨i,R,Q,bud,hb10,hTur,hPack,hMax,_rs,rn,turRaw,ncRaw,len⟩ :=
    balanced_rare_packing hs hb (by decide : 0<10)
  let G := colorGraph c hs i
  let S := List.finRange 101
  have B : G.edges2 S≤1010 := bud
  have ran : R.length+10*Q.length=101 := len
  have pHigh : Q.length≤10 := by omega
  have pLow : 6≤Q.length := by
    have H := fd G R Q hTur hb10 hPack hMax
    change 0≤G.edges2 S-34*(S.length:Int)+234*10+16*(Q.length:Int) at H
    rw [show S.length=101 by simp [S]] at H
    omega
  have remB := dv_bound_of_six hs hb i (Or.inl rfl) (List.nodup_finRange _) (by simp) hPack pLow bud
  change G.Bound R (10-Q.length) at remB
  have tur : Tur10 G R := turRaw
  have nc : NoClique10 G R := ncRaw
  have pCases : Q.length=6 ∨ Q.length=7 ∨ Q.length=8 ∨ Q.length=9 ∨ Q.length=10 := by omega
  rcases pCases with p|p|p|p|p
  · have E := packing_edge_budget G hPack
    change G.edges2 R+90*(Q.length:Int)≤G.edges2 S at E
    rw [p] at E remB
    exact hh_exclude41 G rn (by omega) remB tur nc (by omega)
  · rw [p] at remB
    have E := bound_three_max30 rn remB tur nc
    omega
  · rw [p] at remB
    have E := bound_two_max19 rn remB tur nc
    omega
  · rw [p] at remB
    let T := R.take 10
    have ts : T<+R := List.take_sublist ..
    have TL : T.length=10 := by simp [T,List.length_take,Nat.min_eq_left (show 10≤R.length by omega)]
    exact nc T ts.subset (bound_one_clique G (ts.nodup rn) (G.bound_mono remB ts.subset)) TL
  · rw [p] at remB
    obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<R.length)
    have E := remB [v] (by simpa using hv) (G.ind_single v)
    simp at E

end EG617R10
#print axioms EG617R10.erdos617_r10_of_FD
