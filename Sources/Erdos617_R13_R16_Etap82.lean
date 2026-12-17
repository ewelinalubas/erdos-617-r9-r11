import Erdos617_R13_R16_Etap81
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

/-- After the three-clique bound and DV, the two remaining inputs for r=12
are the no-clique FD potential and the sharp G35 edge bound. -/
theorem erdos617_r12_of_fd_and_sharp35
    (fd : ∀ (c : Fin 145 → Fin 145 → Fin 12) (hs : ∀ x y,c x y=c y x),
      EG617.Balanced 12 c → ∀ i : Fin 12, ∀ R : List (Fin 145), ∀ b : Nat,
      R.Nodup → NoRed12 (colorGraph c hs i) R → (colorGraph c hs i).Bound R b →
        0≤(colorGraph c hs i).edges2 R-42*(R.length : Int)+352*(b : Int))
    (g35 : ∀ (c : Fin 145 → Fin 145 → Fin 12) (hs : ∀ x y,c x y=c y x),
      EG617.Balanced 12 c → ∀ i : Fin 12, ∀ S : List (Fin 145),
      S.Nodup → S.length=35 → K2 (colorGraph c hs i) S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) : EG617.P 12 := by
  apply erdos617_r12_of_packing_and_sharp35 _ g35
  intro c hs hb i hE R Q hQ hMax
  let L := colorGraph c hs i
  let S := List.finRange 145
  have hn := List.nodup_finRange 145
  have hSL : S.length=145 := by simp [S]
  obtain ⟨P,hP,hPL⟩:=rare_color_three_cliques hs hb i S hn hSL hE
  have hp : Packing12 L S (diff S P.flatten) P := ⟨diff_perm hn hP.1 hP.2.1,hP.2.2⟩
  have hThree : 3≤Q.length := Nat.le_trans hPL (hMax _ _ hp)
  have hDV := r12_dv_of_three hs hb i hn hSL hQ hThree hE
  have hRn := (List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)).1
  have hNo := packing12_max_remainder_no_clique L hn hQ hMax
  exact ⟨hDV,fd c hs hb i R (12-Q.length) hRn hNo hDV⟩

#print axioms erdos617_r12_of_fd_and_sharp35
end EG617R12Parent
