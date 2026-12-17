import Erdos617_R13_R16_Etap62
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R15Sharp EG617R14F41
set_option maxHeartbeats 0

section R34Cliques
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r34_distinct_clique_overlap {R A B : List (Fin 145)} (hK : K2 G R)
    (hA : Clique G A) (hB : Clique G B) (hAR : A⊆R) (hBR : B⊆R)
    (hAL : A.length=11) (hBL : B.length=11) (hne : ¬A~B) :
    (A.filter B.contains).length≤1 := by
  let T := A.filter B.contains
  let W := diff A T ++ B
  obtain ⟨hn,hm,hL,hE⟩ := union_clique_edges G hA hB
  change W.Nodup at hn
  change ∀ x, x∈W ↔ x∈A ∨ x∈B at hm
  change W.length+T.length=A.length+B.length at hL
  change (A.length : Int)*((A.length : Int)-1)+(B.length : Int)*((B.length : Int)-1)-
    (T.length : Int)*((T.length : Int)-1)≤(colorGraph c hs i).edges2 W at hE
  rw [hAL,hBL] at hL hE
  have hWR : W⊆R := fun x hx => ((hm x).mp hx).elim (hAR ·) (hBR ·)
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hA.1
  have hTA : T⊆A := (List.filter_sublist ..).subset
  have hTB : T⊆B := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have ht : T.length≤10 := by
    by_cases h : T.length≤10
    · exact h
    · have hA' := hTN.length_le_of_subset hTA
      have hAS := subset_of_equal_size hTN hA.1 hTA (by omega)
      have hBS := subset_of_equal_size hTN hB.1 hTB (by omega)
      have hh := (List.perm_ext_iff_of_nodup hA.1 hB.1).mpr
        (fun _ => ⟨fun hx => hTB (hAS hx),fun hx => hTA (hBS hx)⟩)
      exact False.elim (hne hh)
  change T.length≤1
  by_cases h : T.length≤1
  · exact h
  · by_cases h10 : T.length=10
    · have hu := hK W hn hWR (by omega)
      rw [h10] at hE
      omega
    · have hu := color_tur_cap_general hs hb i hn 1
      have hd : T.length=2 ∨ T.length=3 ∨ T.length=4 ∨ T.length=5 ∨
          T.length=6 ∨ T.length=7 ∨ T.length=8 ∨ T.length=9 := by omega
      rcases hd with hd|hd|hd|hd|hd|hd|hd|hd
      all_goals
        have hw : W.length=22-T.length := by omega
        rw [hw,hd] at hu
        rw [hd] at hE
        omega

include hb in
theorem r34_three_cliques {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=34)
    (hBnd : (colorGraph c hs i).Bound R 3) (hK : K2 G R)
    (hE : (colorGraph c hs i).edges2 R≤384) :
    ∃ A B C : List (Fin 145), A⊆R ∧ B⊆R ∧ C⊆R ∧
      A.length=11 ∧ B.length=11 ∧ C.length=11 ∧
      Clique G A ∧ Clique G B ∧ Clique G C ∧ ¬A~B ∧ ¬A~C ∧ ¬B~C := by
  let L := G
  let M := R.filter (fun x => decide (L.deg R x=11))
  have hML : 24≤M.length := (r34_many_min_centres hs hb i hn hR hBnd hK hE).2
  have hMn : M.Nodup := (List.filter_sublist ..).nodup hn
  have fresh (P : List (Fin 145)) (hP : P.length≤22) :
      ∃ Q : List (Fin 145), Q⊆R ∧ Q.length=11 ∧ Clique G Q ∧ ∃ x∈Q, x∉P := by
    have hex : ∃ v∈M, v∉P := by
      apply Classical.byContradiction
      intro h
      have hSub : M⊆P := fun x hx => Classical.byContradiction (fun hnx => h ⟨x,hx,hnx⟩)
      have hh := hMn.length_le_of_subset hSub
      omega
    obtain ⟨v,hv,hvP⟩ := hex
    obtain ⟨hvR,hvD⟩ := List.mem_filter.mp hv
    obtain ⟨Q,hQR,hQL,hQ,hvQ⟩ := r34_min_centre_clique hs hb i hn hR hBnd hK hE hvR (of_decide_eq_true hvD)
    exact ⟨Q,hQR,hQL,hQ,v,hvQ,hvP⟩
  obtain ⟨A,hAR,hAL,hA,_⟩ := fresh [] (by decide)
  obtain ⟨B,hBR,hBL,hB,b,hbB,hbA⟩ := fresh A (by omega)
  obtain ⟨C,hCR,hCL,hC,v,hvC,hvAB⟩ := fresh (A++B) (by simp [hAL,hBL])
  refine ⟨A,B,C,hAR,hBR,hCR,hAL,hBL,hCL,hA,hB,hC,?_,?_,?_⟩
  · exact fun hp => hbA (hp.mem_iff.mpr hbB)
  · exact fun hp => hvAB (List.mem_append_left _ (hp.mem_iff.mpr hvC))
  · exact fun hp => hvAB (List.mem_append_right _ (hp.mem_iff.mpr hvC))
end R34Cliques
#print axioms r34_distinct_clique_overlap
#print axioms r34_three_cliques
end EG617R12Parent
