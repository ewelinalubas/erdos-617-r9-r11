import Erdos617_R13_R16_Etap27
namespace EG617SmallCases
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher EG617R14F41 EG617R14F55 EG617R14F27
theorem no24_of_balanced {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 12 c)
    (i : Fin 12) {S : List (Fin 145)} (hn : S.Nodup) (hL : S.length = 24)
    (hB : (colorGraph c hs i).Bound S 2)
    (no12 : ∀ I : List (Fin 145), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 12 → False) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  have hTF : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have split (p q : Fin 145) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxyn,hxy0⟩ := split x y hxy
    obtain ⟨hxzn,hxz0⟩ := split x z hxz
    obtain ⟨hyzn,hyz0⟩ := split y z hyz
    have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
    have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
    simp at hh
  have oppToClique {I : List (Fin 145)} (hi : L.Ind I) : Clique G I := by
    refine ⟨hi.1, ?_⟩
    intro x hx y hy hxy
    have h := hi.2 x hx y hy
    simpa [L,opposite,hxy] using h
  have upper : ∀ v ∈ S, L.deg S v ≤ 11 := by
    intro v hv
    by_cases h : L.deg S v ≤ 11
    · exact h
    · let N := S.filter (L.adj v)
      let I := N.take 12
      have hN : L.Ind N := trianglefree_neighbor_ind L hn hTF hv
      have hsub : I ⊆ N := (List.take_sublist ..).subset
      have hIN : I.Nodup := (List.take_sublist ..).nodup hN.1
      have hI : L.Ind I := ⟨hIN, fun x hx y hy => hN.2 x (hsub hx) y (hsub hy)⟩
      have hIL : I.length = 12 := by
        change (N.take 12).length = 12
        rw [List.length_take, Nat.min_eq_left]
        change 12 ≤ L.deg S v
        omega
      exact False.elim (no12 I (fun _ hx => (List.mem_filter.mp (hsub hx)).1)
        (oppToClique hI) hIL)
  have hedge := color_tur_cap_general hs hb i hn 2
  rw [hL] at hedge
  change G.edges2 S ≤ 288 at hedge
  have hecomp := complement_edges G hn
  rw [hL] at hecomp
  have heL : 264 ≤ L.edges2 S := by change 264 ≤ (opposite G).edges2 S; omega
  have regular : ∀ x ∈ S, L.deg S x = 11 := by
    intro x hx
    let T := S.erase x
    have hsT : T ⊆ S := List.erase_sublist.subset
    have htL : T.length = 23 := by rw [show T = S.erase x by rfl, List.length_erase_of_mem hx,hL]
    have hcalc := L.cross_perm_left (List.perm_cons_erase hx) S
    rw [L.cross_cons] at hcalc
    change L.edges2 S = (L.deg S x : Int)+L.cross T S at hcalc
    have hu := L.cross_le_of_deg T S 11 (fun z hz => upper z (hsT hz))
    rw [htL] at hu
    have hh := upper x hx
    omega
  obtain ⟨I,hIS,hI,hIL⟩ := trianglefree_regular_plus_two 11 (by decide) L hn hL hTF regular
  exact no12 I hIS (oppToClique hI) hIL

theorem deg_lower_r12 {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
    {S : List (Fin 145)} (hn : S.Nodup) (hB : (colorGraph c hs i).Bound S 3)
    (no12 : ∀ I : List (Fin 145), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 12 → False) {v : Fin 145} (hv : v ∈ S) :
    S.length ≤ (colorGraph c hs i).deg S v+24 := by
  let G := colorGraph c hs i
  let F := G.outside S [v]
  let C := G.closed S v
  have hz : C.length = G.deg S v+1 := G.closed_length hn hv
  have hlen := (G.closed_perm S v).length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=S.length at hlen
  have hsub : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 2 :=
    G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  by_cases h : F.length ≤ 23
  · change S.length ≤ G.deg S v+24
    omega
  · let T := F.take 24
    have hTS : T ⊆ F := (List.take_sublist ..).subset
    have hTn : T.Nodup := (List.take_sublist ..).nodup hFn
    have hTL : T.length = 24 := by
      change (F.take 24).length = 24
      rw [List.length_take,Nat.min_eq_left (show 24 ≤ F.length by omega)]
    exact False.elim (no24_of_balanced hs hb i hTn hTL (G.bound_mono hBF hTS)
      (fun I hi hK hL => no12 I (fun _ hx => hsub (hTS (hi hx))) hK hL))

theorem no_core_a2_r12 {c : Fin 145 → Fin 145 → Fin 12} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 12 c) (i : Fin 12) {H : List (Fin 145)}
    (hc : (colorGraph c hs i).MinCore 12 H 2) : False := by
  let G := colorGraph c hs i
  have he : H.length = 25 := G.min_length hc
  let S := H.take 24
  have hSH : S ⊆ H := (List.take_sublist ..).subset
  have hSN : S.Nodup := (List.take_sublist ..).nodup hc.1
  have hSL : S.length = 24 := by simp [S,he]
  exact no24_of_balanced hs hb i hSN hSL (G.bound_mono hc.2.1.1 hSH)
    (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hx => hSH (hi hx)) hL)

theorem no_core_a3_r12 {c : Fin 145 → Fin 145 → Fin 12} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 12 c) (i : Fin 12) {H : List (Fin 145)}
    (hc : (colorGraph c hs i).MinCore 12 H 3) : False := by
  let G := colorGraph c hs i
  have hH : H.length = 37 := G.min_length hc
  have hdeg : ∀ x ∈ H, 13 ≤ G.deg H x := by
    intro x hx
    have hh := deg_lower_r12 hs hb i hc.1 hc.2.1.1
      (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK hi hL) hx
    change H.length ≤ G.deg H x+24 at hh
    omega
  have hlow := G.cross_ge_of_deg H H 13 hdeg
  change (H.length : Int)*13 ≤ G.edges2 H at hlow
  have hhi := color_tur_cap_general hs hb i hc.1 3
  change G.edges2 H ≤ _ at hhi
  rw [hH] at hlow hhi
  omega

#print axioms no_core_a2_r12
#print axioms no_core_a3_r12

def pentagonColour (x y : Fin 5) : Fin 2 :=
  if (x.val+1)%5=y.val ∨ (y.val+1)%5=x.val then 0 else 1

theorem not_r2 : ¬EG617.P 2 := by
  intro h
  have hs : ∀ x y, pentagonColour x y=pentagonColour y x := by decide
  obtain ⟨s,k,hi,hm⟩ := h pentagonColour hs
  have hab : s 0≠s 1 := fun e => (by decide : (0 : Fin 3)≠1) (hi _ _ e)
  have hac : s 0≠s 2 := fun e => (by decide : (0 : Fin 3)≠2) (hi _ _ e)
  have hbc : s 1≠s 2 := fun e => (by decide : (1 : Fin 3)≠2) (hi _ _ e)
  have hk : ∀ (a b c : Fin 5) (k : Fin 2), a≠b → a≠c → b≠c →
      pentagonColour a b=k ∨ pentagonColour a c=k ∨ pentagonColour b c=k := by decide
  rcases hk _ _ _ k hab hac hbc with h|h|h
  · exact hm 0 1 (by decide) h
  · exact hm 0 2 (by decide) h
  · exact hm 1 2 (by decide) h
#print axioms not_r2

section Dense
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
include hb in
theorem dense12_external_one {U : List (Fin 145)} (hn : U.Nodup) (hUL : U.length=12)
    (he : 128 ≤ (colorGraph c hs i).edges2 U) {x : Fin 145} (hx : x∉U) :
    (colorGraph c hs i).deg U x ≤ 3 := by
  let G := colorGraph c hs i
  have hh := color_tur_cap_general hs hb i (List.nodup_cons.mpr ⟨hx,hn⟩) 1
  change G.edges2 (x::U) ≤ _ at hh
  simp only [List.length_cons,hUL] at hh
  have hh2 := G.removed_vertex (x::U) U x (List.Perm.refl _)
  have hd : G.deg (x::U) x = G.deg U x := by simp [Graph.deg,G.loopless]
  rw [hd] at hh2
  change 128 ≤ G.edges2 U at he
  change G.deg U x≤3
  omega

include hb in
theorem dense12_external_pair {U : List (Fin 145)} (hn : U.Nodup) (hUL : U.length=12)
    (he : 128 ≤ (colorGraph c hs i).edges2 U) {x y : Fin 145} (hx : x∉U) (hy : y∉U) (hne : x≠y) :
    (colorGraph c hs i).deg U x+(colorGraph c hs i).deg U y≤5 := by
  let G := colorGraph c hs i
  have hN : ([x,y]++U).Nodup := by simp [hne,hx,hy,hn]
  have hh := color_tur_cap_general hs hb i hN 1
  change G.edges2 ([x,y]++U) ≤ _ at hh
  rw [show ([x,y]++U).length=14 from by simp [hUL]] at hh
  have hD := edges2_partition G (List.Perm.refl ([x,y]++U))
  have hp := G.cross_nonneg [x,y] [x,y]
  change 0 ≤ G.edges2 [x,y] at hp
  change 128 ≤ G.edges2 U at he
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hD
  change G.deg U x+G.deg U y≤5
  omega


include hb in
theorem dense12_remainder {R U : List (Fin 145)} (hu : U.Nodup)
    (hUR : U⊆R) (hUL : U.length=12) (he : 128≤(colorGraph c hs i).edges2 U)
    {b : Nat} (hb' : b≤5) (hB : (colorGraph c hs i).Bound R b) :
    (colorGraph c hs i).Bound (diff R U) (b-1) := by
  let G := colorGraph c hs i
  let T := diff R U
  change G.Bound T (b-1)
  apply Classical.byContradiction
  intro h
  by_cases hb0 : b=0
  · subst b
    exact h (G.bound_mono hB (diff_sub : T⊆R))
  obtain ⟨I,hIT,hi,hIL⟩ := exact_ind G h (by omega)
  have hdis : ∀ x∈I,x∉U := fun x hx => (mem_diff.mp (hIT hx)).2
  have hCR : G.cross I U ≤ 11 := by
    by_cases h3 : ∃ x∈I, 3≤G.deg U x
    · obtain ⟨x,hx,hx'⟩ := h3
      have hh := G.cross_le_of_deg (I.erase x) U 2 (fun y hy => by
        have hI := List.erase_sublist.subset hy
        have hne : x≠y := fun e => hi.1.not_mem_erase (e ▸ hy)
        have h := dense12_external_pair hs hb i hu hUL he (hdis x hx) (hdis y hI) hne
        change G.deg U x+G.deg U y≤5 at h
        omega)
      have hcap := dense12_external_one hs hb i hu hUL he (hdis x hx)
      change G.deg U x≤3 at hcap
      have hp := G.cross_perm_left (List.perm_cons_erase hx) U
      rw [G.cross_cons] at hp
      rw [List.length_erase_of_mem hx,hIL] at hh
      omega
    · have hh := G.cross_le_of_deg I U 2 (fun x hx => by
        have h' : ¬3≤G.deg U x := fun h => h3 ⟨x,hx,h⟩
        omega)
      rw [hIL] at hh
      omega
  have hdis' : ∀ x∈U,x∉I := fun x hx a => hdis x a hx
  have hnOut := outside_shore_lower G hdis'
  rw [hUL] at hnOut
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (G.outside U I).length)
  obtain ⟨hxU,hxI,hxAdj⟩ := G.outside_mem.mp hx
  have hi' := G.ind_cons hi hxI (fun y hy => (G.symm _ _).trans (hxAdj y hy))
  have hsub : x::I⊆R := fun _ hz => (List.mem_cons.mp hz).elim
    (fun h => h ▸ hUR hxU) (fun h => (mem_diff.mp (hIT h)).1)
  have hh := hB _ hsub hi'
  simp [hIL] at hh
  omega
include hb in
theorem no_dense12_small_core {H U : List (Fin 145)} {a : Nat}
    (hc : (colorGraph c hs i).MinCore 12 H a) (ha : a≤5)
    (hu : U.Nodup) (hUH : U⊆H) (hUL : U.length=12) :
    (colorGraph c hs i).edges2 U≤126 := by
  let G := colorGraph c hs i
  change G.edges2 U≤126
  have hEven := G.edges2_even U
  by_cases h : 128≤G.edges2 U
  · have hB := dense12_remainder hs hb i hu hUH hUL h ha hc.2.1.1
    have hl := diff_len hc.1 hu hUH
    have hh := G.min_length hc
    have ht := G.min_bound hc (diff_nodup hc.1 : (diff H U).Nodup) diff_sub (by omega) hB
    omega
  · omega

end Dense

/-- All remaining minimal cores in the twelve-colour case have a≥4.
At a=4 or 5, every twelve-set in the core has at least three nonedges. -/
theorem r12_core_reduction {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) :
    ∃ (i : Fin 12) (H : List (Fin 145)) (a : Nat),
      4≤a ∧ a≤12 ∧ (colorGraph c hs i).MinCore 12 H a ∧
      (colorGraph c hs i).pot 12 H a≤133 ∧
      (a≤5 → ∀ U : List (Fin 145), U.Nodup → U⊆H → U.length=12 → (colorGraph c hs i).edges2 U≤126) := by
  obtain ⟨i,H,a,ha,hC,_,_,hP⟩ := core_of_balanced (show 0<12 by decide) hs hb
  have hlo := core_alpha_ge_two (show 2≤12 by decide) hs hb i hC
  rcases (show a=2 ∨ a=3 ∨ 4≤a by omega) with h|h|h
  · subst a; exact False.elim (no_core_a2_r12 hs hb i hC)
  · subst a; exact False.elim (no_core_a3_r12 hs hb i hC)
  · exact ⟨i,H,a,h,ha,hC,hP,fun ha U hu hUH hUL => no_dense12_small_core hs hb i hC ha hu hUH hUL⟩

#print axioms no_dense12_small_core
#print axioms r12_core_reduction

open EG617Regular6 EG617R14Terminal EG617R14End EG617R13Finish EG617R14Boundary

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem leaf_count12 {H I : List V} (hc : G.MinCore 12 H 12)
    (hi : G.Ind I) (hIS : I ⊆ H) (hL : I.length = 12)
    (hd : ∀ x ∈ H, G.deg H x = 12) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧
      G.deg (shared G H I) x = 1 ∧ G.deg (shared G H I) y = 1 := by
  let U := diff H I
  let D := shared G H I
  let V' := diff U D
  have hU : U.length = 133 := by
    have h := diff_len hc.1 hi.1 hIS
    have hL' := G.min_length hc
    change U.length+I.length=H.length at h
    omega
  have hun : U.Nodup := diff_nodup hc.1
  have hdn : D.Nodup := (List.filter_sublist ..).nodup hun
  have hdU : D ⊆ U := (List.filter_sublist ..).subset
  have hhp : V'++D ~ U := diff_perm hun hdn hdU
  have hlen := hhp.length_eq
  simp only [List.length_append] at hlen
  have hpos : ∀ z ∈ U, 1 ≤ G.deg I z := by
    intro z hz
    by_cases hz' : G.deg I z = 0
    · have hInfo := mem_diff.mp hz
      have hi' := G.ind_cons hi hInfo.2 (fun _ hx => deg_zero G hz' hx)
      have hs : z::I ⊆ H := by
        intro w hw
        exact (List.mem_cons.mp hw).elim (fun h => h ▸ hInfo.1) (fun h => hIS h)
      have h := hc.2.1.1 _ hs hi'
      simp only [List.length_cons] at h
      omega
    · omega
  have heI : G.edges2 I = 0 := edges2_ind G hi
  have eIH : G.cross I H = 144 := by
    have hlo := G.cross_ge_of_deg I H 12 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    have hup := G.cross_le_of_deg I H 12 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    rw [hL] at hlo hup
    omega
  have eUI : G.cross U I = 144 := by
    have hp : U++I ~ H := diff_perm hc.1 hi.1 hIS
    rw [G.cross_sym I H, ← G.cross_perm_left hp I, G.cross_append_left] at eIH
    change G.cross U I + G.edges2 I = 144 at eIH
    omega
  have eU : G.cross V' I + G.cross D I = 144 := by
    rw [← G.cross_append_left, G.cross_perm_left hhp I, eUI]
  have hA := G.cross_ge_of_deg V' I 1 (fun z hz => hpos z (mem_diff.mp hz).1)
  have hB := G.cross_ge_of_deg D I 2 (fun z hz => ((mem_shared G).mp hz).2.2)
  have hD : G.cross I D ≤ 22 := by
    rw [G.cross_sym I D]
    omega
  have hp : ∀ x ∈ I, 1 ≤ G.deg D x := fun x hx =>
    shared_positive G hc hi hIS hL (by decide) hx (hd x (hIS hx))
  have leaf_exists : ∃ x ∈ I, G.deg D x = 1 := by
    apply Classical.byContradiction
    intro hno
    have hlow := G.cross_ge_of_deg I D 2 (fun x hx => by
      have hh := hp x hx
      have hn : G.deg D x ≠ 1 := fun k => hno ⟨x,hx,k⟩
      omega)
    rw [hL] at hlow
    omega
  obtain ⟨x,hx,he⟩ := leaf_exists
  by_cases hx' : ∃ y ∈ I.erase x, G.deg D y = 1
  · obtain ⟨y,hy,hyD⟩ := hx'
    have hxy : x ≠ y := fun he => hi.1.not_mem_erase (he ▸ hy)
    exact ⟨x,hx,y,List.erase_sublist.subset hy,hxy,he,hyD⟩
  · exfalso
    have hlow := G.cross_ge_of_deg (I.erase x) D 2 (fun y hy => by
      have hh := hp y (List.erase_sublist.subset hy)
      have hh' : G.deg D y ≠ 1 := fun k => hx' ⟨y,hy,k⟩
      omega)
    rw [List.length_erase_of_mem hx,hL] at hlow
    have hh := G.cross_perm_left (List.perm_cons_erase hx) D
    rw [G.cross_cons,he] at hh
    omega


theorem leafBlock_len12 {H I : List V} (hn : H.Nodup) {x : V}
    (hd : G.deg H x = 12) (he : G.deg (shared G H I) x = 1) :
    (leafBlock G H I x).length = 12 := by
  let N := H.filter (G.adj x)
  let D := shared G H I
  let A := N.filter (fun z => D.contains z)
  let B := diff N D
  have hnN : N.Nodup := (List.filter_sublist ..).nodup hn
  have hnD : D.Nodup := (List.filter_sublist ..).nodup (diff_nodup hn)
  have heq : A ~ D.filter (G.adj x) := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hnN)
      ((List.filter_sublist ..).nodup hnD)).mpr ?_
    intro z
    constructor
    · intro hz
      have ⟨hzN,hzD⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hzD,(List.mem_filter.mp hzN).2⟩
    · intro hz
      have ⟨hzD,hzA⟩ := List.mem_filter.mp hz
      have hzH := ((mem_shared G).mp hzD).1
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hzH,hzA⟩,
        List.contains_iff_mem.mpr hzD⟩
  have hA := heq.length_eq
  change A.length = G.deg D x at hA
  have hAB := (List.filter_append_perm (fun z => D.contains z) N).length_eq
  simp only [List.length_append] at hAB
  change A.length+B.length=G.deg H x at hAB
  have hAA : A.length = 1 := hA.trans (show G.deg D x = 1 from he)
  change B.length+1 = 12
  omega

theorem leafBlock_properties12 {H I : List V} (hn : H.Nodup)
    (hi : G.Ind I) (hIS : I ⊆ H) (hB : G.Bound H 12) (hL : I.length = 12)
    {x : V} (hx : x ∈ I) :
    Clique G (leafBlock G H I x) ∧ leafBlock G H I x ⊆ H ∧
      ∀ z ∈ leafBlock G H I x, ∀ y ∈ I, y ≠ x → G.adj y z = false := by
  let N := diff (H.filter (G.adj x)) (shared G H I)
  have hNH : N ⊆ H := fun _ hz => (List.mem_filter.mp (mem_diff.mp hz).1).1
  have hxN : x ∉ N := fun hxN => by
    have hh := (List.mem_filter.mp (mem_diff.mp hxN).1).2
    simp [G.loopless] at hh
  have hNN : N.Nodup := diff_nodup ((List.filter_sublist ..).nodup hn)
  have hnoj : ∀ z ∈ N, z ∉ I := by
    intro z hz hzi
    have ht := (List.mem_filter.mp (mem_diff.mp hz).1).2
    have hf := hi.2 x hx z hzi
    simp_all
  have hfalse : ∀ z ∈ N, ∀ y ∈ I, y ≠ x → G.adj y z = false := by
    intro z hz y hy hne
    exact unique_degree G H I hi hx (hNH hz) (List.mem_filter.mp (mem_diff.mp hz).1).2
      (mem_diff.mp hz).2 hy hne
  have hKN : ∀ u ∈ N, ∀ w ∈ N, u ≠ w → G.adj u w = true := by
    intro u hu w hw hne
    cases hed : G.adj u w
    · exfalso
      let J := I.erase x
      have hIJ : G.Ind J := ind_erase G hi x
      have hpair := ind_pair G hne hed
      have hin : G.Ind ([u,w]++J) := G.ind_append hpair hIJ
        (fun z hz hza => by
          have hs : z ∉ I := by
            simp at hz
            rcases hz with h|h
            · exact h ▸ hnoj u hu
            · exact h ▸ hnoj w hw
          exact hs (List.erase_sublist.subset hza))
        (fun z hz y hy => by
          have hyI : y ∈ I := List.erase_sublist.subset hy
          have hyx : y ≠ x := fun he => hi.1.not_mem_erase (he ▸ hy)
          simp at hz
          rcases hz with h|h
          · rw [h]; exact (G.symm _ _).trans (hfalse u hu y hyI hyx)
          · rw [h]; exact (G.symm _ _).trans (hfalse w hw y hyI hyx))
      have hsub : [u,w]++J ⊆ H := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · simp at hz
          rcases hz with h|h
          · exact h ▸ hNH hu
          · exact h ▸ hNH hw
        · exact hIS (List.erase_sublist.subset hz)
      have hh := hB _ hsub hin
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      change 2 + (I.erase x).length ≤ 12 at hh
      rw [List.length_erase_of_mem hx,hL] at hh
      omega
    · rfl
  change Clique G (x::N) ∧ (x::N) ⊆ H ∧ _
  refine ⟨⟨List.nodup_cons.mpr ⟨hxN,hNN⟩,?_⟩,?_,?_⟩
  · intro u hu w hw hne
    rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hw with hw | hw
    · exact False.elim (hne (hu.trans hw.symm))
    · rw [hu]; exact (List.mem_filter.mp (mem_diff.mp hw).1).2
    · rw [hw]; exact (G.symm _ _).trans (List.mem_filter.mp (mem_diff.mp hu).1).2
    · exact hKN u hu w hw hne
  · intro u hu
    exact (List.mem_cons.mp hu).elim (fun h => h ▸ hIS hx) (fun h => hNH h)
  · intro z hz y hy hne
    change z ∈ x::N at hz
    rcases List.mem_cons.mp hz with h|h
    · rw [h]; exact hi.2 y hy x hx
    · exact hfalse z h y hy hne

theorem clique_ext_degree_internal12 {H A : List V} (hn : H.Nodup)
    (hA : Clique G A) (hAH : A ⊆ H) (hAL : A.length = 12)
    (hd : ∀ x ∈ H, G.deg H x ≤ 12) {x : V} (hx : x ∈ A) :
    G.deg (diff H A) x ≤ 1 := by
  let T := A.erase x
  have hTL : T.length = 11 := by rw [show T=A.erase x by rfl,List.length_erase_of_mem hx,hAL]
  have hsub : T ⊆ A.filter (G.adj x) := by
    intro z hz
    have hzA : z ∈ A := List.erase_sublist.subset hz
    have hne : x ≠ z := fun h => hA.1.not_mem_erase (h ▸ hz)
    exact List.mem_filter.mpr ⟨hzA,hA.2 x hx z hzA hne⟩
  have hh := ((List.erase_sublist (a := x)).nodup hA.1).length_le_of_subset hsub
  change T.length ≤ G.deg A x at hh
  have h := deg_split G (diff_perm hn hA.1 hAH) x
  have hD := hd x (hAH hx)
  omega

theorem unblocked_nonempty12 {A J : List V} (hAL : A.length = 12) (hJL : J.length = 11)
    (hExt : ∀ z ∈ J, G.deg A z ≤ 1) (hdis : ∀ x ∈ A, x ∉ J) :
    ∃ p, p ∈ G.outside A J := by
  let N := A.filter (fun x => J.any fun y => G.adj y x)
  have he := count_dominated_le_cross G A J
  have h := G.cross_le_of_deg J A 1 hExt
  rw [hJL] at h
  have hp := (List.filter_append_perm (fun x => J.any fun y => G.adj y x) A).length_eq
  simp only [List.length_append] at hp
  change N.length + (A.filter (fun x => !(J.any fun y => G.adj y x))).length=A.length at hp
  change (N.length : Int) ≤ G.cross J A at he
  have hEq : G.outside A J = A.filter (fun x => !(J.any fun y => G.adj y x)) := by
    unfold Graph.outside
    apply List.filter_congr
    intro x hx
    simp [hdis x hx]
  have hh : 0 < (G.outside A J).length := by
    rw [hEq]
    omega
  exact List.length_pos_iff_exists_mem.mp hh

theorem no_extension_forces_footprint12 {H A B J : List V}
    (hn : H.Nodup) (hA : Clique G A)
    (hAH : A ⊆ H) (hBH : B ⊆ H) (hAL : A.length = 12) (hBL : B.length = 12)
    (hdis : ∀ x ∈ A, x ∉ B) (hD : ∀ x ∈ H, G.deg H x ≤ 12)
    (hExtA : ∀ x ∈ H, x ∉ A → G.deg A x ≤ 1)
    (hExtB : ∀ x ∈ H, x ∉ B → G.deg B x ≤ 1)
    (hbound : G.Bound H 12)
    (hJU : J ⊆ diff H (A++B)) (hJ : G.Ind J) (hJL : J.length = 11) :
    J ⊆ footprints G H A B ∧ footprints G H A B ⊆ J := by
  let U := diff H (A++B)
  have hInfo : ∀ z ∈ J, z ∈ H ∧ z ∉ A ∧ z ∉ B := by
    intro z hz
    have hh := mem_diff.mp (hJU hz)
    exact ⟨hh.1,fun h => hh.2 (List.mem_append.mpr (Or.inl h)),
      fun h => hh.2 (List.mem_append.mpr (Or.inr h))⟩
  have hAub : ∀ x ∈ A, x ∉ J := fun x hx hx' => (hInfo x hx').2.1 hx
  have hBub : ∀ y ∈ B, y ∉ J := fun y hy hy' => (hInfo y hy').2.2 hy
  have hcolA : ∀ z ∈ J, G.deg A z ≤ 1 :=
    fun z hz => hExtA z (hInfo z hz).1 (hInfo z hz).2.1
  have hcolB : ∀ z ∈ J, G.deg B z ≤ 1 :=
    fun z hz => hExtB z (hInfo z hz).1 (hInfo z hz).2.2
  obtain ⟨p,hp⟩ := unblocked_nonempty12 G hAL hJL hcolA hAub
  obtain ⟨q,hq⟩ := unblocked_nonempty12 G hBL hJL hcolB hBub
  have prod : ∀ x ∈ G.outside A J, ∀ y ∈ G.outside B J, G.adj x y = true := by
    intro x hx y hy
    obtain ⟨hxA,hxJ,hx0⟩ := G.outside_mem.mp hx
    obtain ⟨hyB,hyJ,hy0⟩ := G.outside_mem.mp hy
    have hxy : x ≠ y := fun h => hdis x hxA (h ▸ hyB)
    cases h : G.adj x y
    · exfalso
      have hI := G.ind_append (ind_pair G hxy h) hJ
        (fun z hz => by
          simp at hz
          rcases hz with h|h
          · exact h ▸ hxJ
          · exact h ▸ hyJ)
        (fun z hz w hw => by
          simp at hz
          rcases hz with rfl | rfl
          · exact (G.symm _ _).trans (hx0 w hw)
          · exact (G.symm _ _).trans (hy0 w hw))
      have hh : [x,y]++J ⊆ H := by
        intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · simp at hz
          rcases hz with h|h
          · exact h ▸ hAH hxA
          · exact h ▸ hBH hyB
        · exact (hInfo z hz).1
      have hb := hbound _ hh hI
      simp only [List.length_append,List.length_cons,List.length_nil,hJL] at hb
      omega
    · rfl
  have hpA := (G.outside_mem.mp hp).1
  have hqB := (G.outside_mem.mp hq).1
  have hqH := hBH hqB
  have hpq := prod p hp q hq
  have hqnotA : q ∉ A := fun h => hdis q h hqB
  have hqExt := hExtA q hqH hqnotA
  have sing : ∀ x ∈ G.outside A J, x=p := by
    intro x hx
    by_cases h : x=p
    · exact h
    · have ht := prod x hx q hq
      have hh := deg_two G (G.outside_mem.mp hx).1 hpA h
        ((G.symm _ _).trans ht) ((G.symm _ _).trans hpq)
      omega
  have hsing : G.outside A J ~ [p] := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hA.1) (by simp)).mpr ?_
    intro x
    constructor
    · intro hx; simp [sing x hx]
    · intro hx
      have h : x=p := by simpa using hx
      exact h ▸ hp
  have hdom : 11 ≤ G.cross J A := by
    have hc := count_dominated_le_cross G A J
    have hpL := hsing.length_eq
    let N := A.filter (fun x => J.any fun y => G.adj y x)
    change (N.length : Int) ≤ G.cross J A at hc
    have hEq : G.outside A J = A.filter (fun x => !(J.any fun y => G.adj y x)) := by
      unfold Graph.outside
      apply List.filter_congr
      intro x hx
      simp [hAub x hx]
    have hL := (List.filter_append_perm (fun x => J.any fun y => G.adj y x) A).length_eq
    simp only [List.length_append] at hL
    rw [← hEq] at hL
    change N.length + (G.outside A J).length = A.length at hL
    simp only [List.length_cons,List.length_nil] at hpL
    omega
  have hJsee : ∀ z ∈ J, 1 ≤ G.deg A z := by
    intro z hz
    by_cases h : G.deg A z = 0
    · have hc := G.cross_le_of_deg (J.erase z) A 1
        (fun w hw => hcolA w (List.erase_sublist.subset hw))
      rw [List.length_erase_of_mem hz,hJL] at hc
      have he := G.cross_perm_left (List.perm_cons_erase hz) A
      rw [G.cross_cons,h] at he
      omega
    · omega
  constructor
  · intro z hz
    have hpos := hJsee z hz
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (A.filter (G.adj z)).length from hpos)
    exact List.mem_filter.mpr ⟨hJU hz,List.any_eq_true.mpr
      ⟨y,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩⟩
  · intro z hz
    obtain ⟨hzU,hzSee⟩ := List.mem_filter.mp hz
    have hzInfo := mem_diff.mp hzU
    have hzH := hzInfo.1
    have hzA : z ∉ A := fun h => hzInfo.2 (List.mem_append.mpr (Or.inl h))
    have hzB : z ∉ B := fun h => hzInfo.2 (List.mem_append.mpr (Or.inr h))
    obtain ⟨y,hyA,hzy⟩ := List.any_eq_true.mp hzSee
    have hyD := clique_ext_degree_internal12 G hn hA hAH hAL hD hyA
    have hyz := (G.symm _ _).trans hzy
    have hynp : y ≠ p := by
      intro h
      subst y
      have h2 := deg_two G (mem_diff.mpr ⟨hzH,hzA⟩)
        (mem_diff.mpr ⟨hqH,hqnotA⟩) (fun h => hzB (h ▸ hqB)) hyz hpq
      omega
    by_cases hno : ∀ w ∈ J, G.adj w y = false
    · have hyU := G.outside_mem.mpr ⟨hyA,hAub y hyA,hno⟩
      exact False.elim (hynp (sing y hyU))
    · have hex : ∃ w ∈ J, G.adj w y = true := by
        apply Classical.byContradiction
        intro hno'
        apply hno
        intro w hw
        cases hh : G.adj w y
        · rfl
        · exact False.elim (hno' ⟨w,hw,hh⟩)
      obtain ⟨w,hw,hwy⟩ := hex
      by_cases h : z=w
      · exact h ▸ hw
      · have hwI := hInfo w hw
        have h2 := deg_two G (mem_diff.mpr ⟨hzH,hzA⟩)
          (mem_diff.mpr ⟨hwI.1,hwI.2.1⟩) h hyz ((G.symm _ _).trans hwy)
        omega

theorem swap_independent11 {H U J : List V} (hn : U.Nodup) (hUH : U ⊆ H)
    (hUL : U.length = 121) (hJU : J ⊆ U) (hJ : G.Ind J) (hJL : J.length = 11)
    (hD : ∀ x ∈ H, G.deg H x ≤ 12) :
    ∃ J' : List V, J' ⊆ U ∧ G.Ind J' ∧ J'.length = 11 ∧ ¬J' ⊆ J := by
  let T := diff U J
  have hTL : T.length = 110 := by
    have hh := diff_len hn hJ.1 hJU
    change T.length+J.length=U.length at hh
    omega
  have hTH : T ⊆ H := fun _ h => hUH (mem_diff.mp h).1
  have hTN : T.Nodup := diff_nodup hn
  have hcap : G.cross T J ≤ 132 := by
    rw [G.cross_sym T J]
    have h := G.cross_le_of_deg J T 12 (fun x hx =>
      Nat.le_trans (deg_mono G hTN hTH) (hD x (hUH (hJU hx))))
    rw [hJL] at h
    omega
  have hx : ∃ z ∈ T, G.deg J z ≤ 1 := by
    apply Classical.byContradiction
    intro ht
    have hh := G.cross_ge_of_deg T J 2 (fun z hz => by
      have hh : ¬ G.deg J z ≤ 1 := fun k => ht ⟨z,hz,k⟩
      omega)
    rw [hTL] at hh
    omega
  obtain ⟨z,hz,hzD⟩ := hx
  have ⟨hzU,hzJ⟩ := mem_diff.mp hz
  have hp : ∃ y ∈ J, ∀ w ∈ J.erase y, G.adj z w = false := by
    by_cases h : G.deg J z = 0
    · obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < J.length)
      exact ⟨y,hy,fun w hw => deg_zero G h (List.erase_sublist.subset hw)⟩
    · obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
        (show 0 < (J.filter (G.adj z)).length from Nat.pos_of_ne_zero h)
      have ⟨hyJ,hzy⟩ := List.mem_filter.mp hy
      refine ⟨y,hyJ,?_⟩
      intro w hw
      cases hzw : G.adj z w
      · rfl
      · have hyw : y ≠ w := fun he => hJ.1.not_mem_erase (he ▸ hw)
        have h := deg_two G hyJ (List.erase_sublist.subset hw) hyw hzy hzw
        omega
  obtain ⟨y,hy,hfree⟩ := hp
  refine ⟨z::J.erase y,?_,G.ind_cons (ind_erase G hJ y)
    (fun h => hzJ (List.erase_sublist.subset h)) hfree,?_,?_⟩
  · intro w hw
    exact (List.mem_cons.mp hw).elim (fun h => h ▸ hzU)
      (fun h => hJU (List.erase_sublist.subset h))
  · simp [List.length_erase_of_mem hy,hJL]
  · intro hh
    exact hzJ (hh (by simp))


end Generic

theorem exclude_boundary_regular12 {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
    {H : List (Fin 145)} (hc : (colorGraph c hs i).MinCore 12 H 12)
    (hP : (colorGraph c hs i).pot 12 H 12 ≤ 133) : False := by
  let G := colorGraph c hs i
  have hreg : ∀ x ∈ H, G.deg H x = 12 := fun x hx => core_boundary_regular G hc
    (show G.pot 12 H 12 ≤ (12:Int)*12-12+1 from hP) hx
  have hD : ∀ x ∈ H, G.deg H x ≤ 12 := fun x hx => Nat.le_of_eq (hreg x hx)
  obtain ⟨I,hIH,hI,hIL⟩ := hc.2.1.2
  obtain ⟨x,hx,y,hy,hxy,he,he'⟩ := leaf_count12 G hc hI hIH hIL hreg
  let A := leafBlock G H I x
  let B := leafBlock G H I y
  have hAL : A.length = 12 := leafBlock_len12 G hc.1 (hreg x (hIH hx)) he
  have hBL : B.length = 12 := leafBlock_len12 G hc.1 (hreg y (hIH hy)) he'
  obtain ⟨hA,hAH,_⟩ := leafBlock_properties12 G hc.1 hI hIH hc.2.1.1 hIL hx
  obtain ⟨hB,hBH,_⟩ := leafBlock_properties12 G hc.1 hI hIH hc.2.1.1 hIL hy
  have hdis : ∀ z ∈ A, z ∉ B := leafBlock_disjoint G hI hx hy hxy
  have hnAB : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun z hz w hw h => hdis z hz (h ▸ hw)⟩
  have hAB : A++B ⊆ H := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => hAH h) (fun h => hBH h)
  let U := diff H (A++B)
  have hU : U.Nodup := diff_nodup hc.1
  have hUH : U ⊆ H := diff_sub
  have hHL : H.length = 145 := G.min_length hc
  have hUL : U.length = 121 := by
    have h := diff_len hc.1 hnAB hAB
    simp only [List.length_append,hAL,hBL] at h
    change U.length+24=H.length at h
    omega
  have hnB : ¬ G.Bound U (11-1) := by
    intro hh
    have h := G.min_bound hc hU hUH (by omega) hh
    omega
  obtain ⟨J,hJU,hJ,hJL⟩ := exact_ind G hnB (by decide)
  have hExtA : ∀ z ∈ H, z ∉ A → G.deg A z ≤ 1 :=
    fun z _ hz => clique_external_degree hs hb i hA hAL hz
  have hExtB : ∀ z ∈ H, z ∉ B → G.deg B z ≤ 1 :=
    fun z _ hz => clique_external_degree hs hb i hB hBL hz
  have hyp (L : List (Fin 145)) (hLU : L ⊆ U) (hI : G.Ind L) (hL : L.length = 11) :
      L ⊆ footprints G H A B ∧ footprints G H A B ⊆ L :=
    no_extension_forces_footprint12 G hc.1 hA hAH hBH hAL hBL hdis hD
      hExtA hExtB hc.2.1.1 hLU hI hL
  have hJ' := hyp J hJU hJ hJL
  obtain ⟨K,hKU,hK,hKL,hneq⟩ := swap_independent11 G hU hUH hUL hJU hJ hJL hD
  have hK' := hyp K hKU hK hKL
  exact hneq (fun _ hz => hJ'.2 (hK'.1 hz))


#print axioms exclude_boundary_regular12

/-- With the regular boundary removed, a remaining twelve-colour core
has independence parameter between four and eleven. -/
theorem r12_core_reduction_strict {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) :
    ∃ (i : Fin 12) (H : List (Fin 145)) (a : Nat),
      4≤a ∧ a≤11 ∧ (colorGraph c hs i).MinCore 12 H a ∧
      (colorGraph c hs i).pot 12 H a≤133 ∧
      (a≤5 → ∀ U : List (Fin 145), U.Nodup → U⊆H → U.length=12 → (colorGraph c hs i).edges2 U≤126) := by
  obtain ⟨i,H,a,hlo,hhi,hC,hP,hK⟩ := r12_core_reduction hs hb
  have hh : a≠12 := fun he => by
    subst a
    exact exclude_boundary_regular12 hs hb i hC hP
  exact ⟨i,H,a,hlo,by omega,hC,hP,hK⟩

#print axioms r12_core_reduction_strict
end EG617SmallCases
