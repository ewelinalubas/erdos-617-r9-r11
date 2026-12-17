import Erdos617_R13_R16_Etap19

namespace EG617Higher
open List EG617Core EG617Local EG617Small

theorem core71_budget {c : Fin 197 → Fin 197 → Fin 14} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 14 c) (i : Fin 14) {H : List (Fin 197)}
    (hc : (colorGraph c hs i).MinCore 14 H 5) : (colorGraph c hs i).edges2 H ≤ 1096 := by
  let G := colorGraph c hs i
  have hL : H.length = 71 := G.min_length hc
  have he : ∀ j : Fin 14, j ≠ i → 298 ≤ (colorGraph c hs j).edges2 H := by
    intro j hj
    have hn : NoSix (colorGraph c hs j) H := by
      intro C hCH hC hCL
      have hh := hc.2.1.1 C hCH (color_clique_independent hs hj hC)
      omega
    have h := score5_no_six (colorGraph c hs j) H 14 hc.1 (by omega)
      (balanced_bounds hs hb j H) hn
    unfold score at h
    rw [hL] at h
    omega
  have hu := red_edge_cap hs i hc.1 298 he
  rw [hL] at hu
  omega

/-- Excludes the four-independent core once the 42-vertex threshold
of manuscript 44, §4, has been established. Does not use Kang–Pikhurko. -/
theorem r14_no_core_a4 {c : Fin 197 → Fin 197 → Fin 14} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 14 c) (i : Fin 14) {H : List (Fin 197)}
    (hc : (colorGraph c hs i).MinCore 14 H 4)
    (no42 : ∀ S : List (Fin 197), S.Nodup → S ⊆ H →
      (colorGraph c hs i).Bound S 3 → S.length = 42 → False) : False := by
  let G := colorGraph c hs i
  have hL : H.length = 57 := G.min_length hc
  have hne : H ≠ [] := by intro hf; simp [hf] at hL
  have hu : G.edges2 H ≤ 852 := by
    have hc' : ∀ j : Fin 14, j ≠ i → 180 ≤ (colorGraph c hs j).edges2 H := by
      intro j hj
      have hN : NoFive (colorGraph c hs j) H := by
        intro C hCH hK hCL
        have h := hc.2.1.1 C hCH (color_clique_independent hs hj hK)
        omega
      have h := score4_no_five (colorGraph c hs j) H 14 hc.1 (by omega)
        (balanced_bounds hs hb j H) hN
      unfold score at h
      rw [hL] at h
      omega
    have h := red_edge_cap hs i hc.1 180 hc'
    rw [hL] at h
    change G.edges2 H ≤ _ at h
    omega
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hmin := G.min_degree hc hv
  have hD : G.deg H v = 14 := by
    apply Classical.byContradiction
    intro h
    have hl := G.cross_ge_of_deg H H 15 (fun x hx =>
      Nat.le_trans (show 15 ≤ G.deg H v by omega) (hm x hx))
    change (H.length : Int)*15 ≤ G.edges2 H at hl
    rw [hL] at hl
    omega
  let F := G.outside H [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFH : F ⊆ H := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 3 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have he := (G.closed_perm H v).length_eq
  simp only [List.length_append, G.closed_length hc.1 hv, hD, hL] at he
  have hFL : F.length = 42 := by
    change 14+1+F.length=57 at he
    omega
  exact no42 F hFN hFH hBF hFL

/-- At independence five, the base cases of manuscript 44 exclude minimum
14; the unconditional colour budget also excludes minimum 16 or more. -/
theorem core71_min15 {c : Fin 197 → Fin 197 → Fin 14} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 14 c) (i : Fin 14) {H : List (Fin 197)}
    (hc : (colorGraph c hs i).MinCore 14 H 5)
    (bound56 : ∀ S : List (Fin 197), S.Nodup → S ⊆ H →
      (colorGraph c hs i).Bound S 4 → S.length = 56 →
      112 ≤ (colorGraph c hs i).pot 14 S 4) :
    ∃ v ∈ H, (colorGraph c hs i).deg H v = 15 ∧
      ∀ x ∈ H, 15 ≤ (colorGraph c hs i).deg H x := by
  let G := colorGraph c hs i
  have hL : H.length = 71 := G.min_length hc
  have hne : H ≠ [] := by intro he; simp [he] at hL
  have he : G.edges2 H ≤ 1096 := core71_budget hs hb i hc
  have hP : G.pot 14 H 5 ≤ 159 := by unfold Graph.pot; rw [hL]; omega
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hvmin := G.min_degree hc hv
  have hD : G.deg H v ≠ 14 := by
    intro hv14
    let F := G.outside H [v]
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
    have hFH : F ⊆ H := fun _ h => (G.outside_mem.mp h).1
    have hBF : G.Bound F 4 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
    have hsplit := (G.closed_perm H v).length_eq
    simp only [List.length_append, G.closed_length hc.1 hv, hv14, hL] at hsplit
    have hFL : F.length = 56 := by
      change 14+1+F.length=71 at hsplit
      omega
    have hchild := bound56 F hFN hFH hBF hFL
    change 112 ≤ G.pot 14 F 4 at hchild
    have no14 : ∀ C : List (Fin 197), C ⊆ H → Clique G C → C.length = 14 → False :=
      fun C hsub hK hCL => no_core_clique hs hb hc (by decide) (by decide) hK hsub hCL
    have hcut := cost_one_from_no14 G hc no14 hc.1 (fun _ hx => hx)
      (b := 5) (d := -1) (by omega) hc.2.1.1 hv hm hv14 (by decide)
    change 49 + G.pot 14 F 4 ≤ _ at hcut
    omega
  have hU : G.deg H v ≤ 15 := by
    apply Classical.byContradiction
    intro hh
    have h := G.cross_ge_of_deg H H 16 (fun x hx =>
      Nat.le_trans (show 16 ≤ G.deg H v by omega) (hm x hx))
    change (H.length : Int)*16 ≤ G.edges2 H at h
    rw [hL] at h
    omega
  have hz : G.deg H v = 15 := by omega
  exact ⟨v,hv,hz,fun x hx => Nat.le_trans (Nat.le_of_eq hz.symm) (hm x hx)⟩

#print axioms core71_budget
#print axioms r14_no_core_a4
#print axioms core71_min15


/-- For the 85-vertex core, the order-70 base bound is sufficient to
rule out every minimum degree other than fifteen. -/
theorem core85_min15 {c : Fin 197 → Fin 197 → Fin 14} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 14 c) (i : Fin 14) {H : List (Fin 197)}
    (hc : (colorGraph c hs i).MinCore 14 H 6)
    (hP : (colorGraph c hs i).pot 14 H 6 ≤ 183)
    (base0 : ∀ S : List (Fin 197), S.Nodup → S ⊆ H →
      (colorGraph c hs i).Bound S 5 → S.length = 70 →
      136 ≤ (colorGraph c hs i).pot 14 S 5) :
    ∃ v ∈ H, (colorGraph c hs i).deg H v = 15 ∧
      ∀ x ∈ H, 15 ≤ (colorGraph c hs i).deg H x := by
  let G := colorGraph c hs i
  change G.pot 14 H 6 ≤ 183 at hP
  have hL : H.length = 85 := G.min_length hc
  have hne : H ≠ [] := by intro hf; simp [hf] at hL
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hvmin := G.min_degree hc hv
  have hD : G.deg H v ≠ 14 := by
    intro hv14
    let F := G.outside H [v]
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
    have hFH : F ⊆ H := fun _ h => (G.outside_mem.mp h).1
    have hBF : G.Bound F 5 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
    have hsplit := (G.closed_perm H v).length_eq
    simp only [List.length_append, G.closed_length hc.1 hv, hv14, hL] at hsplit
    have hFL : F.length = 70 := by
      change 14+1+F.length=85 at hsplit
      omega
    have hchild := base0 F hFN hFH hBF hFL
    change 136 ≤ G.pot 14 F 5 at hchild
    have no14 : ∀ C : List (Fin 197), C ⊆ H → Clique G C → C.length = 14 → False :=
      fun C hsub hK hCL => no_core_clique hs hb hc (by decide) (by decide) hK hsub hCL
    have hcut := cost_one_from_no14 G hc no14 hc.1 (fun _ hx => hx)
      (b := 6) (d := -1) (by omega) hc.2.1.1 hv hm hv14 (by decide)
    change 49 + G.pot 14 F 5 ≤ _ at hcut
    omega
  have hU : G.deg H v ≤ 15 := by
    apply Classical.byContradiction
    intro hh
    have h := G.cross_ge_of_deg H H 16 (fun x hx =>
      Nat.le_trans (show 16 ≤ G.deg H v by omega) (hm x hx))
    change (H.length : Int)*16 ≤ G.edges2 H at h
    rw [hL] at h
    unfold Graph.pot at hP
    rw [hL] at hP
    omega
  have hz : G.deg H v = 15 := by omega
  exact ⟨v,hv,hz,fun x hx => Nat.le_trans (Nat.le_of_eq hz.symm) (hm x hx)⟩

#print axioms core85_min15

section
open EG617Regular EG617Residues
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)
include hb in
theorem core85_min15_pair {H : List (Fin 197)} (hc : (colorGraph c hs i).MinCore 14 H 6)
    (hp : (colorGraph c hs i).pot 14 H 6≤183)
    (hm : ∀ x∈H, 15≤(colorGraph c hs i).deg H x)
    (bound56 : ∀ S : List (Fin 197), S.Nodup → S ⊆ H →
      (colorGraph c hs i).Bound S 4 → S.length = 56 → 840 ≤ (colorGraph c hs i).edges2 S)
    {x y : Fin 197} (hx : x∈H) (hy : y∈H) (hxy : x≠y)
    (h0 : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    let T := G.outside H [x,y]
    T.length≤55 ∧
    ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-28 := by
  let G := colorGraph c hs i
  let T := G.outside H [x,y]
  let U := diff H T
  have hi := ind_pair G hxy h0
  have hI : [x,y]⊆H := by simpa using And.intro hx hy
  have hT := G.min_outside hc hc.1 (fun _ hz => hz) hc.2.1.1 hi hI (show x∈[x,y] by simp)
  change T.length≤56 at hT
  have hHL : H.length=85 := G.min_length hc
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hc.1
  have hTS : T⊆H := fun _ h => (G.outside_mem.mp h).1
  have hUS : U⊆H := (List.filter_sublist ..).subset
  have hUN : U.Nodup := (List.filter_sublist ..).nodup hc.1
  have hUT : U++T~H := diff_perm hc.1 hTN hTS
  have hUL := diff_len hc.1 hTN hTS
  change U.length+T.length=H.length at hUL
  have hBT : G.Bound T 4 := G.outside_bound hc.2.1.1 hi hI
  have hcap := color_tur_cap_general hs hb i hUN 2
  change G.edges2 U ≤ (U.length : Int)*((U.length : Int)-1) -
      13*(4*(U.length : Int)-84) at hcap
  have hE : G.edges2 H≤1302 := by
    change G.pot 14 H 6≤183 at hp
    unfold Graph.pot at hp
    omega
  have hcut := G.removed_exact H U T hUT
  have hM := G.cross_ge_of_deg U H 15 (fun z hz => hm z (hUS hz))
  have hDom : T.length≤55 := by
    by_cases h : T.length=56
    · exfalso
      have hh := bound56 T hTN hTS hBT h
      change 840 ≤ G.edges2 T at hh
      have hU29 : U.length=29 := by omega
      rw [hU29] at hcap hM
      omega
    · omega
  have hPair := EG617R13Finish.outside_pair_common G hc.1 hx hy hxy h0
  change T.length+2+G.deg H x+G.deg H y =
    H.length+(H.filter (fun z => G.adj x z && G.adj y z)).length at hPair
  have hC : ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-28 := by omega
  exact ⟨hDom,hC⟩



#print axioms core85_min15_pair
end
end EG617Higher
