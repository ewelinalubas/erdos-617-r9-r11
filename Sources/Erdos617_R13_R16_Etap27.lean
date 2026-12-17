import Erdos617_R13_R16_Etap26
namespace EG617R15
open List EG617Core EG617Local EG617Small EG617Regular EG617Higher
open EG617R14F27 EG617Residues EG617R14F41 EG617Regular6 EG617R14F55 EG617R14Terminal EG617R14End EG617R13Finish EG617R14Boundary

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem leaf_count15 {H I : List V} (hc : G.MinCore 15 H 15)
    (hi : G.Ind I) (hIS : I ⊆ H) (hL : I.length = 15)
    (hd : ∀ x ∈ H, G.deg H x = 15) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧
      G.deg (shared G H I) x = 1 ∧ G.deg (shared G H I) y = 1 := by
  let U := diff H I
  let D := shared G H I
  let V' := diff U D
  have hU : U.length = 211 := by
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
  have eIH : G.cross I H = 225 := by
    have hlo := G.cross_ge_of_deg I H 15 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    have hup := G.cross_le_of_deg I H 15 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    rw [hL] at hlo hup
    omega
  have eUI : G.cross U I = 225 := by
    have hp : U++I ~ H := diff_perm hc.1 hi.1 hIS
    rw [G.cross_sym I H, ← G.cross_perm_left hp I, G.cross_append_left] at eIH
    change G.cross U I + G.edges2 I = 225 at eIH
    omega
  have eU : G.cross V' I + G.cross D I = 225 := by
    rw [← G.cross_append_left, G.cross_perm_left hhp I, eUI]
  have hA := G.cross_ge_of_deg V' I 1 (fun z hz => hpos z (mem_diff.mp hz).1)
  have hB := G.cross_ge_of_deg D I 2 (fun z hz => ((mem_shared G).mp hz).2.2)
  have hD : G.cross I D ≤ 28 := by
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


theorem leafBlock_len15 {H I : List V} (hn : H.Nodup) {x : V}
    (hd : G.deg H x = 15) (he : G.deg (shared G H I) x = 1) :
    (leafBlock G H I x).length = 15 := by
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
  change B.length+1 = 15
  omega

theorem leafBlock_properties15 {H I : List V} (hn : H.Nodup)
    (hi : G.Ind I) (hIS : I ⊆ H) (hB : G.Bound H 15) (hL : I.length = 15)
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
      change 2 + (I.erase x).length ≤ 15 at hh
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

theorem clique_ext_degree_internal15 {H A : List V} (hn : H.Nodup)
    (hA : Clique G A) (hAH : A ⊆ H) (hAL : A.length = 15)
    (hd : ∀ x ∈ H, G.deg H x ≤ 15) {x : V} (hx : x ∈ A) :
    G.deg (diff H A) x ≤ 1 := by
  let T := A.erase x
  have hTL : T.length = 14 := by rw [show T=A.erase x by rfl,List.length_erase_of_mem hx,hAL]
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

theorem unblocked_nonempty15 {A J : List V} (hAL : A.length = 15) (hJL : J.length = 14)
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

theorem no_extension_forces_footprint15 {H A B J : List V}
    (hn : H.Nodup) (hA : Clique G A)
    (hAH : A ⊆ H) (hBH : B ⊆ H) (hAL : A.length = 15) (hBL : B.length = 15)
    (hdis : ∀ x ∈ A, x ∉ B) (hD : ∀ x ∈ H, G.deg H x ≤ 15)
    (hExtA : ∀ x ∈ H, x ∉ A → G.deg A x ≤ 1)
    (hExtB : ∀ x ∈ H, x ∉ B → G.deg B x ≤ 1)
    (hbound : G.Bound H 15)
    (hJU : J ⊆ diff H (A++B)) (hJ : G.Ind J) (hJL : J.length = 14) :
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
  obtain ⟨p,hp⟩ := unblocked_nonempty15 G hAL hJL hcolA hAub
  obtain ⟨q,hq⟩ := unblocked_nonempty15 G hBL hJL hcolB hBub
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
  have hdom : 14 ≤ G.cross J A := by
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
    have hyD := clique_ext_degree_internal15 G hn hA hAH hAL hD hyA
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

theorem swap_independent14 {H U J : List V} (hn : U.Nodup) (hUH : U ⊆ H)
    (hUL : U.length = 196) (hJU : J ⊆ U) (hJ : G.Ind J) (hJL : J.length = 14)
    (hD : ∀ x ∈ H, G.deg H x ≤ 15) :
    ∃ J' : List V, J' ⊆ U ∧ G.Ind J' ∧ J'.length = 14 ∧ ¬J' ⊆ J := by
  let T := diff U J
  have hTL : T.length = 182 := by
    have hh := diff_len hn hJ.1 hJU
    change T.length+J.length=U.length at hh
    omega
  have hTH : T ⊆ H := fun _ h => hUH (mem_diff.mp h).1
  have hTN : T.Nodup := diff_nodup hn
  have hcap : G.cross T J ≤ 210 := by
    rw [G.cross_sym T J]
    have h := G.cross_le_of_deg J T 15 (fun x hx =>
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

theorem exclude_boundary_regular15 {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
    {H : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 15)
    (hP : (colorGraph c hs i).pot 15 H 15 ≤ 211) : False := by
  let G := colorGraph c hs i
  have hreg : ∀ x ∈ H, G.deg H x = 15 := fun x hx => core_boundary_regular G hc
    (show G.pot 15 H 15 ≤ (15:Int)*15-15+1 from hP) hx
  have hD : ∀ x ∈ H, G.deg H x ≤ 15 := fun x hx => Nat.le_of_eq (hreg x hx)
  obtain ⟨I,hIH,hI,hIL⟩ := hc.2.1.2
  obtain ⟨x,hx,y,hy,hxy,he,he'⟩ := leaf_count15 G hc hI hIH hIL hreg
  let A := leafBlock G H I x
  let B := leafBlock G H I y
  have hAL : A.length = 15 := leafBlock_len15 G hc.1 (hreg x (hIH hx)) he
  have hBL : B.length = 15 := leafBlock_len15 G hc.1 (hreg y (hIH hy)) he'
  obtain ⟨hA,hAH,_⟩ := leafBlock_properties15 G hc.1 hI hIH hc.2.1.1 hIL hx
  obtain ⟨hB,hBH,_⟩ := leafBlock_properties15 G hc.1 hI hIH hc.2.1.1 hIL hy
  have hdis : ∀ z ∈ A, z ∉ B := leafBlock_disjoint G hI hx hy hxy
  have hnAB : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun z hz w hw h => hdis z hz (h ▸ hw)⟩
  have hAB : A++B ⊆ H := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => hAH h) (fun h => hBH h)
  let U := diff H (A++B)
  have hU : U.Nodup := diff_nodup hc.1
  have hUH : U ⊆ H := diff_sub
  have hHL : H.length = 226 := G.min_length hc
  have hUL : U.length = 196 := by
    have h := diff_len hc.1 hnAB hAB
    simp only [List.length_append,hAL,hBL] at h
    change U.length+30=H.length at h
    omega
  have hnB : ¬ G.Bound U (14-1) := by
    intro hh
    have h := G.min_bound hc hU hUH (by omega) hh
    omega
  obtain ⟨J,hJU,hJ,hJL⟩ := exact_ind G hnB (by decide)
  have hExtA : ∀ z ∈ H, z ∉ A → G.deg A z ≤ 1 :=
    fun z _ hz => clique_external_degree hs hb i hA hAL hz
  have hExtB : ∀ z ∈ H, z ∉ B → G.deg B z ≤ 1 :=
    fun z _ hz => clique_external_degree hs hb i hB hBL hz
  have hyp (L : List (Fin 226)) (hLU : L ⊆ U) (hI : G.Ind L) (hL : L.length = 14) :
      L ⊆ footprints G H A B ∧ footprints G H A B ⊆ L :=
    no_extension_forces_footprint15 G hc.1 hA hAH hBH hAL hBL hdis hD
      hExtA hExtB hc.2.1.1 hLU hI hL
  have hJ' := hyp J hJU hJ hJL
  obtain ⟨K,hKU,hK,hKL,hneq⟩ := swap_independent14 G hU hUH hUL hJU hJ hJL hD
  have hK' := hyp K hKU hK hKL
  exact hneq (fun _ hz => hJ'.2 (hK'.1 hz))



section Mixed
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The regular-neighbourhood clique argument for a centre of degree 16.
The missing-edge budget counts each unordered missing edge twice. -/
theorem clique5_mixed16 {J X W : List V} (hn : W.Nodup) (hp : J++X~W)
    (hW : W.length=16) (hm : 7≤J.length) (hCommon : FewCross G J W)
    (hDense : (opposite G).edges2 J+2*(opposite G).cross X J ≤
      76-2*(X.length : Int)) :
    ∃ K : List V,K⊆J ∧ Clique G K ∧ K.length=5 := by
  apply Classical.byContradiction
  intro hNo
  let L := opposite G
  let N := fun z => J.filter (G.adj z)
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hJ : J⊆W := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hX : X⊆W := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hDegree {z : V} (hz : z∈W) :
      ∀ w∈N z,G.deg (N z) w≤(if z∈J then 2 else 3) :=
    neighborhood_mixed_degree G hN.1 hJ hCommon (fun K hK hCl hL => hNo ⟨K,hK,hCl,hL⟩) hz
  have boundJ (z : V) (hz : z∈J) : 2*(G.deg J z : Int)-6≤L.edges2 (N z) := by
    have hg := G.cross_le_of_deg (N z) (N z) 2 (fun w hw => by
      have hh := hDegree (hJ hz) w hw
      simpa only [hz,ite_true] using hh)
    change G.edges2 (N z)≤_ at hg
    have he := complement_edges G ((List.filter_sublist ..).nodup hN.1 : (N z).Nodup)
    change G.edges2 (N z)+L.edges2 (N z)=_ at he
    let d := ((N z).length : Int)
    have hnn : 0≤(d-2)*(d-3) := by
      by_cases h : d≤2
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    have hAlg : (d-2)*(d-3)=d*(d-1)-2*d-2*d+6 := by grind
    rw [hAlg] at hnn
    change 2*d-6≤_
    change G.edges2 (N z)≤d*2 at hg
    change G.edges2 (N z)+L.edges2 (N z)=d*(d-1) at he
    rw [Int.mul_comm d 2] at hg
    omega
  have boundX (z : V) (hz : z∈X) : 6*(G.deg J z : Int)-25≤L.edges2 (N z) := by
    have hz' : z∉J := fun hz' => hN.2.2 z hz' z hz rfl
    have hg := G.cross_le_of_deg (N z) (N z) 3 (fun w hw => by
      have hh := hDegree (hX hz) w hw
      simpa only [hz',ite_false] using hh)
    change G.edges2 (N z)≤_ at hg
    have he := complement_edges G ((List.filter_sublist ..).nodup hN.1 : (N z).Nodup)
    change G.edges2 (N z)+L.edges2 (N z)=_ at he
    let d := ((N z).length : Int)
    have hnn : 0≤(d-5)*(d-5) := by
      by_cases h : d≤5
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    have hAlg : (d-5)*(d-5)=d*(d-1)-3*d-6*d+25 := by grind
    rw [hAlg] at hnn
    change 6*d-25≤_
    change G.edges2 (N z)≤d*3 at hg
    change G.edges2 (N z)+L.edges2 (N z)=d*(d-1) at he
    rw [Int.mul_comm d 3] at hg
    omega
  have hj := ls_le boundJ
  change ls J (fun z => 2*(G.deg J z : Int)+(-6)) ≤ _ at hj
  rw [ls_lin] at hj
  change 2*G.edges2 J-6*(J.length : Int) ≤ ls J (fun z => L.edges2 (N z)) at hj
  have hx := ls_le boundX
  change ls X (fun z => 6*(G.deg J z : Int)+(-25)) ≤ _ at hx
  rw [ls_lin] at hx
  change 6*G.cross X J-25*(X.length : Int) ≤ ls X (fun z => L.edges2 (N z)) at hx
  have hu := common_missing_mixed G hCommon
  change ls W (fun z => L.edges2 (N z))≤L.edges2 J at hu
  have hperm := hp.map (fun z => L.edges2 (N z))
  have hsum := sum_perm_int _ _ hperm
  simp only [List.map_append,List.sum_append] at hsum
  change ls J (fun z => L.edges2 (N z))+ls X (fun z => L.edges2 (N z)) =
    ls W (fun z => L.edges2 (N z)) at hsum
  have hEq := complement_edges G hN.1
  change G.edges2 J+L.edges2 J=_ at hEq
  have hEq2 : G.cross X J + L.cross X J = (X.length : Int)*J.length := by
    have h := ls_congr (A:=X) (f := fun z => (G.deg J z : Int)+L.deg J z)
      (g := fun _ => (J.length : Int)) (fun z hz => by
        have hh := deg_external_complement G (A := J)
          (fun h => hN.2.2 z h z hz rfl)
        change G.deg J z+L.deg J z=J.length at hh
        omega)
    rw [ls_add,show ls X (fun _ => (J.length : Int)) =
      (J.length : Int)*X.length from by simpa using ls_lin X (fun _ => (0:Int)) 0 J.length] at h
    change G.cross X J+L.cross X J=(J.length : Int)*X.length at h
    rw [Int.mul_comm] at h
    exact h
  have hL := hp.length_eq
  simp only [List.length_append,hW] at hL
  change L.edges2 J+2*L.cross X J≤76-2*(X.length : Int) at hDense
  have hcases : J.length=7 ∨ J.length=8 ∨ J.length=9 ∨ J.length=10 ∨
      J.length=11 ∨ J.length=12 ∨ J.length=13 ∨ J.length=14 ∨ J.length=15 ∨ J.length=16 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h|h <;> rw [h] at hL hEq hEq2 hj <;> omega

end Mixed
section Dense
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
include hb in
theorem dense15_external_one {U : List (Fin 226)} (hn : U.Nodup) (hUL : U.length=15)
    (he : 206 ≤ (colorGraph c hs i).edges2 U) {x : Fin 226} (hx : x∉U) :
    (colorGraph c hs i).deg U x ≤ 3 := by
  let G := colorGraph c hs i
  have hh := color_tur_cap_general hs hb i (List.nodup_cons.mpr ⟨hx,hn⟩) 1
  change G.edges2 (x::U) ≤ _ at hh
  simp only [List.length_cons,hUL] at hh
  have hh2 := G.removed_vertex (x::U) U x (List.Perm.refl _)
  have hd : G.deg (x::U) x = G.deg U x := by simp [Graph.deg,G.loopless]
  rw [hd] at hh2
  change 206 ≤ G.edges2 U at he
  change G.deg U x≤3
  omega

include hb in
theorem dense15_external_pair {U : List (Fin 226)} (hn : U.Nodup) (hUL : U.length=15)
    (he : 206 ≤ (colorGraph c hs i).edges2 U) {x y : Fin 226} (hx : x∉U) (hy : y∉U) (hne : x≠y) :
    (colorGraph c hs i).deg U x+(colorGraph c hs i).deg U y≤5 := by
  let G := colorGraph c hs i
  have hN : ([x,y]++U).Nodup := by simp [hne,hx,hy,hn]
  have hh := color_tur_cap_general hs hb i hN 1
  change G.edges2 ([x,y]++U) ≤ _ at hh
  rw [show ([x,y]++U).length=17 from by simp [hUL]] at hh
  have hD := edges2_partition G (List.Perm.refl ([x,y]++U))
  have hp := G.cross_nonneg [x,y] [x,y]
  change 0 ≤ G.edges2 [x,y] at hp
  change 206 ≤ G.edges2 U at he
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hD
  change G.deg U x+G.deg U y≤5
  omega


include hb in
theorem dense15_remainder {R U : List (Fin 226)} (hu : U.Nodup)
    (hUR : U⊆R) (hUL : U.length=15) (he : 206≤(colorGraph c hs i).edges2 U)
    {b : Nat} (hb' : b≤6) (hB : (colorGraph c hs i).Bound R b) :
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
  have hCR : G.cross I U ≤ 13 := by
    by_cases h3 : ∃ x∈I, 3≤G.deg U x
    · obtain ⟨x,hx,hx'⟩ := h3
      have hh := G.cross_le_of_deg (I.erase x) U 2 (fun y hy => by
        have hI := List.erase_sublist.subset hy
        have hne : x≠y := fun e => hi.1.not_mem_erase (e ▸ hy)
        have h := dense15_external_pair hs hb i hu hUL he (hdis x hx) (hdis y hI) hne
        change G.deg U x+G.deg U y≤5 at h
        omega)
      have hcap := dense15_external_one hs hb i hu hUL he (hdis x hx)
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
theorem core91_no_dense15 {H U : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hu : U.Nodup) (hUH : U⊆H) (hUL : U.length=15) :
    (colorGraph c hs i).edges2 U≤204 := by
  let G := colorGraph c hs i
  change G.edges2 U≤204
  have hEven := G.edges2_even U
  by_cases he : 206≤G.edges2 U
  · have hB := dense15_remainder hs hb i hu hUH hUL he (by decide : 6≤6) hc.2.1.1
    have hlen := diff_len hc.1 hu hUH
    have hHL := G.min_length hc
    change H.length=91 at hHL
    have hL : (diff H U).length=76 := by omega
    have ht := G.min_bound hc (diff_nodup hc.1 : (diff H U).Nodup) diff_sub (by omega) hB
    omega
  · omega

include hb in
theorem core91_min16_pair {H : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hp : (colorGraph c hs i).pot 15 H 6≤211)
    (hm : ∀ x∈H, 16≤(colorGraph c hs i).deg H x)
    (bound60 : ∀ S : List (Fin 226), S.Nodup → S ⊆ H →
      (colorGraph c hs i).Bound S 4 → S.length = 60 → 970 ≤ (colorGraph c hs i).edges2 S)
    {x y : Fin 226} (hx : x∈H) (hy : y∈H) (hxy : x≠y)
    (h0 : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    let T := G.outside H [x,y]
    T.length≤59 ∧
    ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-30 := by
  let G := colorGraph c hs i
  let T := G.outside H [x,y]
  let U := diff H T
  have hi := ind_pair G hxy h0
  have hI : [x,y]⊆H := by simpa using And.intro hx hy
  have hT := G.min_outside hc hc.1 (fun _ hz => hz) hc.2.1.1 hi hI (show x∈[x,y] by simp)
  change T.length≤60 at hT
  have hHL : H.length=91 := G.min_length hc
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
      14*(4*(U.length : Int)-90) at hcap
  have hE : G.edges2 H≤1500 := by
    change G.pot 15 H 6≤211 at hp
    unfold Graph.pot at hp
    omega
  have hcut := G.removed_exact H U T hUT
  have hM := G.cross_ge_of_deg U H 16 (fun z hz => hm z (hUS hz))
  have hDom : T.length≤59 := by
    by_cases h : T.length=60
    · exfalso
      have hh := bound60 T hTN hTS hBT h
      change 970 ≤ G.edges2 T at hh
      have hU31 : U.length=31 := by omega
      rw [hU31] at hcap hM
      omega
    · omega
  have hPair := EG617R13Finish.outside_pair_common G hc.1 hx hy hxy h0
  change T.length+2+G.deg H x+G.deg H y =
    H.length+(H.filter (fun z => G.adj x z && G.adj y z)).length at hPair
  have hC : ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-30 := by omega
  exact ⟨hDom,hC⟩

end Dense

section GeneralCosts
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The completion budget for a closed neighbourhood of size seventeen.
The parameter b controls how many neighbours a vertex can have in K. -/
theorem loss_from_completion17 (b : Int) {H C F K : List V} (hp : C++F~H)
    (hCn : C.Nodup) (hCL : C.length=17)
    (hkN : K.Nodup) (hkC : K⊆C)
    (hd : ∀ z∈C, z∉K → (G.deg K z : Int)≤(G.deg H z : Int)-16+b) :
    272+2*((K.length : Int)-b)*(17-(K.length : Int)) +
      2*(G.cross K H-16*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
      ((17-(K.length : Int))*(17-(K.length : Int)-1)-G.edges2 (diff C K))
      ≤G.edges2 H-G.edges2 F := by
  let R := diff C K
  have hRN : R.Nodup := (List.filter_sublist ..).nodup hCn
  have hRC : R⊆C := (List.filter_sublist ..).subset
  have hRK : ∀ z∈R, z∉K := fun z hz => by simpa [R,diff] using (List.mem_filter.mp hz).2
  have hpart := diff_perm hCn hkN hkC
  have hL := diff_len hCn hkN hkC
  change R.length+K.length=C.length at hL
  have hBound : G.cross R K≤G.cross R H+(b-16)*(R.length : Int) := by
    have hh := ls_le (A := R) (f := fun z => (G.deg K z : Int))
      (g := fun z => 1*(G.deg H z : Int)+(b-16)) (fun z hz => by have h := hd z (hRC hz) (hRK z hz); omega)
    change G.cross R K≤ls R (fun z => 1*(G.deg H z : Int)+(b-16)) at hh
    rw [ls_lin] at hh
    change G.cross R K≤1*G.cross R H+(b-16)*(R.length : Int) at hh
    omega
  have hC := G.removed_exact H C F hp
  have hCross := G.cross_perm_left hpart H
  rw [G.cross_append_left] at hCross
  change G.cross R H+G.cross K H=G.cross C H at hCross
  have hCe := edges2_partition G hpart
  change G.edges2 C=G.edges2 R+G.edges2 K+2*G.cross R K at hCe
  have hRcap := G.cross_self_bound R
  change G.edges2 R≤_ at hRcap
  have hLI : (R.length : Int)=17-(K.length : Int) := by omega
  rw [hLI] at hBound hRcap
  have hAlg : 32*(K.length : Int)+(32-2*b)*(17-(K.length : Int)) -
      (K.length : Int)*((K.length : Int)-1) -
      (17-(K.length : Int))*(17-(K.length : Int)-1)
      =272+2*((K.length : Int)-b)*(17-(K.length : Int)) := by grind
  change 272+2*((K.length : Int)-b)*(17-(K.length : Int)) +
      2*(G.cross K H-16*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
      ((17-(K.length : Int))*(17-(K.length : Int)-1)-G.edges2 R) ≤ G.edges2 H-G.edges2 F
  have hLinear : 2*((b-16)*(17-(K.length : Int))) = -((32-2*b)*(17-(K.length : Int))) := by grind
  omega
end GeneralCosts
#print axioms core91_min16_pair
#print axioms loss_from_completion17
#print axioms core91_no_dense15
#print axioms exclude_boundary_regular15
#print axioms clique5_mixed16
section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

def NoInd15 (S : List V) : Prop :=
  ∀ I : List V, I ⊆ S → L.Ind I → I.length = 15 → False

omit [DecidableEq V] in
theorem noInd15_bound {S : List V} (h : NoInd15 L S) : L.Bound S 14 := by
  intro I hsub hi
  by_cases hh : I.length ≤ 14
  · exact hh
  · let J := I.take 15
    have hJI : J ⊆ I := (List.take_sublist ..).subset
    have hj : L.Ind J := ind_restrict L hi ((List.take_sublist ..).nodup hi.1) hJI
    have hL : J.length = 15 := by
      simp [J,List.length_take,Nat.min_eq_left (show 15 ≤ I.length by omega)]
    exact False.elim (h J (fun _ hx => hsub (hJI hx)) hj hL)

omit [DecidableEq V] in
theorem deg_at_most14 {S : List V} (hn : S.Nodup) (ht : TriangleFreeOn L S)
    (h : NoInd15 L S) {x : V} (hx : x ∈ S) : L.deg S x ≤ 14 :=
  noInd15_bound L h _ ((List.filter_sublist ..).subset) (trianglefree_neighbor_ind L hn ht hx)

omit [DecidableEq V] in
theorem two_degree14 {S : List V} (hn : S.Nodup) (hL : S.length = 29)
    (ht : TriangleFreeOn L S) (hI : NoInd15 L S)
    (he : 392 ≤ L.edges2 S) :
    ∃ x ∈ S, ∃ y ∈ S, L.adj x y = true ∧ L.deg S x = 14 ∧ L.deg S y = 14 := by
  let A := S.filter fun x => decide (L.deg S x = 14)
  let B := S.filter fun x => !decide (L.deg S x = 14)
  have hp : A++B ~ S := List.filter_append_perm _ _
  have hsum := hp.length_eq
  simp only [List.length_append] at hsum
  rw [hL] at hsum
  have hDA : ∀ x ∈ A, L.deg S x ≤ 14 := fun x hx =>
    deg_at_most14 L hn ht hI (List.mem_filter.mp hx).1
  have hDB : ∀ x ∈ B, L.deg S x ≤ 13 := by
    intro x hx
    have hu := deg_at_most14 L hn ht hI (List.mem_filter.mp hx).1
    have hne : L.deg S x ≠ 14 := by simpa using (List.mem_filter.mp hx).2
    omega
  have h1 := L.cross_le_of_deg A S 14 hDA
  have h2 := L.cross_le_of_deg B S 13 hDB
  have hs := L.cross_perm_left hp S
  rw [L.cross_append_left] at hs
  change _ = L.edges2 S at hs
  have hAl : 15 ≤ A.length := by omega
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hsub : A ⊆ S := (List.filter_sublist ..).subset
  have hn₁ : ¬ L.Ind A := fun h =>
    (by omega : ¬ A.length ≤ 14) (noInd15_bound L hI A hsub h)
  have hxy : ∃ x ∈ A, ∃ y ∈ A, L.adj x y = true := by
    apply Classical.byContradiction
    intro hno
    apply hn₁
    refine ⟨hnA,?_⟩
    intro x hx y hy
    cases hh : L.adj x y
    · rfl
    · exact False.elim (hno ⟨x,hx,y,hy,hh⟩)
  obtain ⟨x,hx,y,hy,hxy⟩ := hxy
  exact ⟨x,hsub hx,y,hsub hy,hxy,by simpa using (List.mem_filter.mp hx).2,
    by simpa using (List.mem_filter.mp hy).2⟩

/-- Two 14-vertex independent neighborhoods of adjacent vertices, plus one
    remaining vertex. Both sets of its neighbors are nonempty. -/
structure Shores29 (S : List V) where
  A : List V
  B : List V
  z : V
  hA : L.Ind A
  hB : L.Ind B
  hAL : A.length = 14
  hBL : B.length = 14
  split : (A++B)++[z] ~ S
  h1 : 1 ≤ L.deg A z
  h2 : 1 ≤ L.deg B z

theorem shores29 {S : List V} (hn : S.Nodup) (hL : S.length = 29)
    (ht : TriangleFreeOn L S) (hI : NoInd15 L S)
    (he : 392 ≤ L.edges2 S) : Nonempty (Shores29 L S) := by
  obtain ⟨x,hx,y,hy,hxy,hxd,hyd⟩ := two_degree14 L hn hL ht hI he
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have hA := trianglefree_neighbor_ind L hn ht hx
  have hB := trianglefree_neighbor_ind L hn ht hy
  have hnAB : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,by
    intro z hz w hw h
    subst w
    exact ht x hx y hy z (List.mem_filter.mp hz).1 hxy
      (List.mem_filter.mp hz).2 (List.mem_filter.mp hw).2⟩
  have hAB : A++B ⊆ S := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
  let T := diff S (A++B)
  have hp : T++(A++B) ~ S := diff_perm hn hnAB hAB
  have hf := diff_len hn hnAB hAB
  simp only [List.length_append] at hf
  have hAL : A.length = 14 := hxd
  have hBL : B.length = 14 := hyd
  have hTL : T.length = 1 := by
    change T.length+(A.length+B.length)=S.length at hf
    omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hTL
  have hzT : z ∈ T := by simp [hz]
  have ⟨hzS,hzAB⟩ := mem_diff.mp hzT
  have h₁ : 1 ≤ L.deg A z := by
    by_cases h : L.deg A z = 0
    · exfalso
      have hh := L.ind_cons hA (fun h => hzAB (List.mem_append.mpr (Or.inl h)))
        (fun _ hw => deg_zero L h hw)
      have hs : z::A ⊆ S := fun _ h => (List.mem_cons.mp h).elim
        (fun h => h ▸ hzS) (fun h => hAB (List.mem_append.mpr (Or.inl h)))
      exact hI _ hs hh (by simp [hAL])
    · omega
  have h₂ : 1 ≤ L.deg B z := by
    by_cases h : L.deg B z = 0
    · exfalso
      have hh := L.ind_cons hB (fun h => hzAB (List.mem_append.mpr (Or.inr h)))
        (fun _ hw => deg_zero L h hw)
      have hs : z::B ⊆ S := fun _ h => (List.mem_cons.mp h).elim
        (fun h => h ▸ hzS) (fun h => hAB (List.mem_append.mpr (Or.inr h)))
      exact hI _ hs hh (by simp [hBL])
    · omega
  rw [hz] at hp
  exact ⟨⟨A,B,z,hA,hB,hAL,hBL,(List.perm_append_comm).trans hp,h₁,h₂⟩⟩

omit [DecidableEq V] in
/-- The missing rectangle between the two neighbor sets of z forces
    the exact edge budget for the 29-vertex case. -/
theorem shore_cross_budget {S : List V} (D : Shores29 L S)
    (ht : TriangleFreeOn L S) :
    L.cross D.A D.B + (L.deg D.A D.z : Int)*(L.deg D.B D.z : Int) ≤ 196 := by
  let A := D.A.filter (L.adj D.z)
  let A' := D.A.filter (fun x => !L.adj D.z x)
  let B := D.B.filter (L.adj D.z)
  let B' := D.B.filter (fun x => !L.adj D.z x)
  have hpa : A++A' ~ D.A := List.filter_append_perm _ _
  have hpb : B++B' ~ D.B := List.filter_append_perm _ _
  have hz : D.z ∈ S := D.split.mem_iff.mp (by simp)
  have hzero := cross_zero_of_no_edges L (A := A) (B := B) (by
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hxa := (List.mem_filter.mp hx).1
      have hyb := (List.mem_filter.mp hy).1
      exact False.elim (ht D.z hz x (D.split.mem_iff.mp (by simp [hxa])) y
        (D.split.mem_iff.mp (by simp [hyb])) (List.mem_filter.mp hx).2
        (List.mem_filter.mp hy).2 hxy))
  have h1 := cross_le_size L A B'
  have h2 := cross_le_size L A' B
  have h3 := cross_le_size L A' B'
  have h4 : L.cross D.A D.B =
      L.cross A B + L.cross A B' + L.cross A' B + L.cross A' B' := by
    rw [← L.cross_perm_left hpa D.B,L.cross_append_left]
    have right (T : List V) : L.cross T D.B = L.cross T B + L.cross T B' := by
      rw [L.cross_sym T D.B,← L.cross_perm_left hpb T,L.cross_sym (B++B') T,
        L.cross_append_right]
    rw [right A,right A']
    omega
  have hAL := hpa.length_eq
  have hBL := hpb.length_eq
  simp only [List.length_append,D.hAL,D.hBL] at hAL hBL
  have hprod : (A.length : Int)*B.length+(A.length : Int)*B'.length+
      (A'.length : Int)*B.length+(A'.length : Int)*B'.length=196 := by
    have ha : (A.length : Int)+A'.length=14 := by omega
    have hb : (B.length : Int)+B'.length=14 := by omega
    calc _ = ((A.length : Int)+A'.length)*((B.length : Int)+B'.length) := by grind
      _ = 196 := by rw [ha,hb]; decide
  change L.cross D.A D.B + (A.length : Int)*B.length ≤ 196
  omega

omit [DecidableEq V] in
theorem shore_total_edges {S : List V} (D : Shores29 L S) :
    L.edges2 S = 2*(L.cross D.A D.B + L.deg D.A D.z + L.deg D.B D.z) := by
  have he := edges2_partition L D.split
  have hab := edges2_partition L (List.Perm.refl (D.A++D.B))
  rw [edges2_ind L D.hA, edges2_ind L D.hB] at hab
  rw [L.deg_self_single, hab, L.deg_singleton, L.deg_append] at he
  omega

omit [DecidableEq V] in
theorem shore_missing_at_most_one_extra {S : List V} (D : Shores29 L S)
    (ht : TriangleFreeOn L S) (he : 392 ≤ L.edges2 S) :
    0 ≤ (196-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ∧
    (196-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ≤ 1 := by
  have h := shore_cross_budget L D ht
  have hsum := shore_total_edges L D
  have hp := Int.mul_nonneg (a := (L.deg D.A D.z : Int)-1)
    (b := (L.deg D.B D.z : Int)-1)
    (show 0 ≤ (L.deg D.A D.z : Int)-1 from by have := D.h1; omega)
    (show 0 ≤ (L.deg D.B D.z : Int)-1 from by have := D.h2; omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hp
  omega

def Shores29.swap {S : List V} (D : Shores29 L S) : Shores29 L S :=
  ⟨D.B,D.A,D.z,D.hB,D.hA,D.hBL,D.hAL,
    (List.Perm.append_right [D.z] List.perm_append_comm).trans D.split,D.h2,D.h1⟩

omit [DecidableEq V] in
theorem shores_small_first {S : List V} (D : Shores29 L S) (ht : TriangleFreeOn L S)
    (he : 392 ≤ L.edges2 S) : ∃ T : Shores29 L S, L.deg T.A T.z ≤ 2 := by
  by_cases h : L.deg D.A D.z ≤ 2
  · exact ⟨D,h⟩
  · refine ⟨D.swap,?_⟩
    change L.deg D.B D.z ≤ 2
    by_cases h' : L.deg D.B D.z ≤ 2
    · exact h'
    · have h₁ : 2 ≤ (L.deg D.A D.z : Int)-1 := by omega
      have h₂ : 2 ≤ (L.deg D.B D.z : Int)-1 := by omega
      have hprod := Int.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (L.deg D.B D.z : Int)-1 by omega)
      have hprod' := Int.mul_le_mul_of_nonneg_left h₂ (show (0:Int) ≤ 2 by decide)
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hprod hprod'
      have hcross := shore_cross_budget L D ht
      have htotal := shore_total_edges L D
      omega

theorem shore_no_two_extra {S : List V} (D : Shores29 L S)
    (ht : TriangleFreeOn L S) (he : 392 ≤ L.edges2 S)
    {u v b : V} (hu : u ∈ D.A) (hv : v ∈ D.A) (hb : b ∈ D.B) (hne : u ≠ v)
    (huz : L.adj D.z u = false) (hvz : L.adj D.z v = false)
    (hub : L.adj b u = false) (hvb : L.adj b v = false) : False := by
  let A := D.A.filter (L.adj D.z)
  let A' := D.A.filter (fun x => !L.adj D.z x)
  let B := D.B.filter (L.adj D.z)
  let B' := D.B.filter (fun x => !L.adj D.z x)
  let R := D.B.erase b
  have hpa : A++A' ~ D.A := List.filter_append_perm _ _
  have hpb : B++B' ~ D.B := List.filter_append_perm _ _
  have hz : D.z ∈ S := D.split.mem_iff.mp (by simp)
  have hzero := cross_zero_of_no_edges L (A := A) (B := B) (by
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hxa := (List.mem_filter.mp hx).1
      have hyb := (List.mem_filter.mp hy).1
      exact False.elim (ht D.z hz x (D.split.mem_iff.mp (by simp [hxa])) y
        (D.split.mem_iff.mp (by simp [hyb])) (List.mem_filter.mp hx).2
        (List.mem_filter.mp hy).2 hxy))
  have h1 := cross_le_size L A B'
  have hu' : u ∈ A' := List.mem_filter.mpr ⟨hu,by simp [huz]⟩
  have hv' : v ∈ A' := List.mem_filter.mpr ⟨hv,by simp [hvz]⟩
  have hd := deg_missing_two L hu' hv' hne hub hvb
  have hR : R.length=13 := by rw [show R=D.B.erase b by rfl,List.length_erase_of_mem hb,D.hBL]
  have h2 := cross_le_size L R A'
  rw [hR] at h2
  have hcol : L.cross A' D.B = (L.deg A' b : Int)+L.cross R A' := by
    rw [L.cross_sym A' D.B, L.cross_perm_left (List.perm_cons_erase hb) A',L.cross_cons]
  have hcol' : L.cross A' D.B ≤ 14*(A'.length : Int)-2 := by omega
  have h4 : L.cross D.A D.B = L.cross A B + L.cross A B' + L.cross A' D.B := by
    rw [← L.cross_perm_left hpa D.B,L.cross_append_left]
    have right : L.cross A D.B = L.cross A B + L.cross A B' := by
      rw [L.cross_sym A D.B,← L.cross_perm_left hpb A,L.cross_sym (B++B') A,
        L.cross_append_right]
    rw [right]
  have hAL := hpa.length_eq
  have hBL := hpb.length_eq
  simp only [List.length_append,D.hAL,D.hBL] at hAL hBL
  have hprod : (A.length : Int)*B.length+(A.length : Int)*B'.length+
      14*(A'.length : Int)=196 := by
    have ha : (A.length : Int)+A'.length=14 := by omega
    have hb' : (B.length : Int)+B'.length=14 := by omega
    calc _ = (A.length : Int)*((B.length : Int)+B'.length)+14*(A'.length : Int) := by grind
      _ = 14*((A.length : Int)+A'.length) := by rw [hb']; grind
      _ = 196 := by rw [ha]; decide
  have hQ := shore_missing_at_most_one_extra L D ht he
  change _ ∧ (196-L.cross D.A D.B) - (A.length : Int)*(B.length : Int) ≤ 1 at hQ
  omega

end Generic


section Colours

variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)

include hb in
theorem b29_structure {S : List (Fin 226)} (hn : S.Nodup) (hS : S.length=29)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 226), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 15 → False) :
    let G := colorGraph c hs i
    let L := opposite G
    TriangleFreeOn L S ∧ NoInd15 L S ∧ 392 ≤ L.edges2 S := by
  let G := colorGraph c hs i
  let L := opposite G
  have ht : TriangleFreeOn L S := trianglefree_of_bound2 G hB
  have hI : NoInd15 L S := by
    intro I hsub hi hL
    exact hK I hsub (red_clique_of_opposite G hi) hL
  have he := color_tur_cap_general hs hb i hn 1
  change G.edges2 S ≤ _ at he
  rw [hS] at he
  have hcomp := complement_edges G hn
  change G.edges2 S + L.edges2 S = _ at hcomp
  rw [hS] at hcomp
  change TriangleFreeOn L S ∧ NoInd15 L S ∧ 392 ≤ L.edges2 S
  exact ⟨ht,hI,by omega⟩

theorem clique_edges14 (G : Graph (Fin 226)) {P : List (Fin 226)}
    (hP : Clique G P) (hPL : P.length=14) : G.edges2 P = 182 := by
  have hg : ∀ x ∈ P, G.deg P x = 13 := fun x hx => by rw [clique_deg_eq G hP hx,hPL]
  have h1 := G.cross_ge_of_deg P P 13 (fun x hx => Nat.le_of_eq (hg x hx).symm)
  have h2 := G.cross_le_of_deg P P 13 (fun x hx => Nat.le_of_eq (hg x hx))
  rw [hPL] at h1 h2
  unfold Graph.edges2
  omega

include hb in
theorem hit_bound_on_seventeen {P : List (Fin 226)} (hP : Clique (colorGraph c hs i) P)
    (hPL : P.length=14) {x y u : Fin 226} (hN : (P++[u,x,y]).Nodup) :
    ((colorGraph c hs i).deg P u : Int) +
      (touch (colorGraph c hs i) [x,y] P).length ≤ 17 := by
  let G := colorGraph c hs i
  have hu := color_tur_cap_general hs hb i hN 1
  have hlen : (P++[u,x,y]).length=17 := by simp [hPL]
  rw [hlen] at hu
  have hdec := edges2_partition G (List.Perm.refl (P++[u,x,y]))
  change G.edges2 (P++[u,x,y]) = _ at hdec
  rw [clique_edges14 G hP hPL,G.cross_sym P [u,x,y],G.cross_cons] at hdec
  have hDom := count_dominated_le_cross G P [x,y]
  have hE := G.cross_nonneg [u,x,y] [u,x,y]
  change 0 ≤ G.edges2 [u,x,y] at hE
  change G.edges2 (P++[u,x,y]) ≤ _ at hu
  change (G.deg P u : Int) + (touch G [x,y] P).length ≤ 17
  change (touch G [x,y] P).length ≤ G.cross [x,y] P at hDom
  omega

include hb in
/-- A 29-point set with red independence number at most two includes 15
vertices inducing 103 or 104 red edges. Uses two adjacent maximum-degree
vertices in the complement, not a shortest odd cycle. -/
theorem b29_dense15 {S : List (Fin 226)} (hn : S.Nodup) (hS : S.length=29)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 226), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 15 → False) :
    ∃ U : List (Fin 226), U.Nodup ∧ U ⊆ S ∧ U.length=15 ∧
      206 ≤ (colorGraph c hs i).edges2 U ∧ (colorGraph c hs i).edges2 U ≤ 208 := by
  let G := colorGraph c hs i
  let L := opposite G
  obtain ⟨ht,hI,he⟩ := b29_structure hs hb i hn hS hB hK
  change TriangleFreeOn L S at ht
  change NoInd15 L S at hI
  change 392 ≤ L.edges2 S at he
  obtain ⟨D⟩ := shores29 L hn hS ht hI he
  obtain ⟨E,hsmall⟩ := shores_small_first L D ht he
  have Hz : E.z ∈ S := E.split.mem_iff.mp (by simp)
  have hAS : E.A ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
  have hN := List.nodup_append.mp (E.split.nodup_iff.mpr hn)
  have hnz : E.z ∉ E.A := fun hh =>
    hN.2.2 E.z (List.mem_append.mpr (Or.inl hh)) E.z (by simp) rfl
  have hcl := red_clique_of_opposite G E.hA
  have hcomp := deg_external_complement G hnz
  change G.deg E.A E.z + L.deg E.A E.z = E.A.length at hcomp
  have hpos := E.h1
  have hc := clique_edges14 G hcl E.hAL
  have hdec := edges2_partition G (List.Perm.refl (E.A++[E.z]))
  rw [G.deg_self_single,G.deg_singleton,hc] at hdec
  refine ⟨E.A++[E.z], List.nodup_append.mpr ⟨E.hA.1, by simp, ?_⟩,
    ?_,by simp [E.hAL],?_⟩
  · intro x hx y hy hxy
    have heq : x = E.z := hxy.trans (List.mem_singleton.mp hy)
    exact hnz (heq ▸ hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hAS hx
    · simpa only [List.mem_singleton.mp hx] using Hz
  · change 206 ≤ G.edges2 (E.A++[E.z]) ∧ G.edges2 (E.A++[E.z]) ≤ 208
    rw [E.hAL] at hcomp
    omega

end Colours

theorem ac2a_r15 {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
    {R S : List (Fin 226)} (hr : R.Nodup) (hS : S.Nodup) (hSL : S.length=29)
    (hSR : S ⊆ R) (hB : (colorGraph c hs i).Bound R 3)
    (hSb : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 226), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 15 → False) :
    Clique (colorGraph c hs i) (diff R S) := by
  let G := colorGraph c hs i
  let L := opposite G
  let T := diff R S
  have hTN : T.Nodup := diff_nodup hr
  by_cases hh : Clique G T
  · exact hh
  · exfalso
    obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hh hTN
    have hxI := mem_diff.mp hx
    have hyI := mem_diff.mp hy
    obtain ⟨ht,hI,he⟩ := b29_structure hs hb i hS hSL hSb
      (fun I hh hC hL => hK I (fun _ hx => hSR (hh hx)) hC hL)
    change TriangleFreeOn L S at ht
    change NoInd15 L S at hI
    change 392 ≤ L.edges2 S at he
    obtain ⟨D⟩ := shores29 L hS hSL ht hI he
    obtain ⟨E,hsmall⟩ := shores_small_first L D ht he
    have hEA : E.A ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
    have hEB : E.B ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
    have hzS : E.z ∈ S := E.split.mem_iff.mp (by simp)
    have hN := List.nodup_append.mp (E.split.nodup_iff.mpr hS)
    have hzA : E.z ∉ E.A := fun hh => hN.2.2 E.z (List.mem_append.mpr (Or.inl hh)) E.z (by simp) rfl
    have hzB : E.z ∉ E.B := fun hh => hN.2.2 E.z (List.mem_append.mpr (Or.inr hh)) E.z (by simp) rfl
    have hab : ∀ x ∈ E.A, x ∉ E.B := fun x hx hy =>
      (List.nodup_append.mp hN.1).2.2 _ hx _ hy rfl
    have mkN (P : List (Fin 226)) (hP : P.Nodup) (hPS : P ⊆ S)
        (u : Fin 226) (huS : u ∈ S) (hu : u ∉ P) : (P++[u,x,y]).Nodup := by
      refine List.nodup_append.mpr ⟨hP,by
        have hux : u ≠ x := fun h => hxI.2 (h ▸ huS)
        have huy : u ≠ y := fun h => hyI.2 (h ▸ huS)
        simp [hux,huy,hxy],?_⟩
      intro q hq v hv he
      subst v
      simp at hv
      rcases hv with rfl|rfl|rfl
      · exact hu hq
      · exact hxI.2 (hPS hq)
      · exact hyI.2 (hPS hq)
    have hcover {u v : Fin 226} (hu : u ∈ S) (hv : v ∈ S)
        (hU : u ∉ touch G [x,y] S) (hV : v ∉ touch G [x,y] S) :
        L.adj v u = false :=
      cover_for_pair G hB hSR hxI.1 hyI.1 hxI.2 hyI.2 hxy hgap hu hv hU hV
    by_cases hA : 6 ≤ (touch G [x,y] E.A).length
    · have h := hit_bound_on_seventeen hs hb i (red_clique_of_opposite G E.hA) E.hAL
        (mkN E.A E.hA.1 hEA E.z hzS hzA)
      have hd := deg_external_complement G hzA
      change G.deg E.A E.z + L.deg E.A E.z = E.A.length at hd
      change (G.deg E.A E.z : Int)+(touch G [x,y] E.A).length ≤ 17 at h
      rw [E.hAL] at hd
      omega
    · have hfull : (touch G [x,y] E.B).length = 14 := by
        have hmem : ∀ b ∈ E.B, b ∈ touch G [x,y] E.B := by
          intro b hb'
          by_cases h : b ∈ touch G [x,y] E.B
          · exact h
          · exfalso
            let A' := E.A.filter (fun x => !L.adj E.z x)
            let T := diff A' (touch G [x,y] E.A)
            have hn' : A'.Nodup := (List.filter_sublist ..).nodup E.hA.1
            have hd := (List.filter_append_perm (L.adj E.z) E.A).length_eq
            simp only [List.length_append] at hd
            change L.deg E.A E.z+A'.length=E.A.length at hd
            rw [E.hAL] at hd
            have hU : 2 ≤ T.length := by
              let W := A'.filter (fun z => (touch G [x,y] E.A).contains z)
              have hh := (List.filter_append_perm (fun z => (touch G [x,y] E.A).contains z) A').length_eq
              simp only [List.length_append] at hh
              change W.length+T.length=A'.length at hh
              have hnW : W.Nodup := (List.filter_sublist ..).nodup hn'
              have hsW : W ⊆ touch G [x,y] E.A :=
                fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
              have hu := hnW.length_le_of_subset hsW
              omega
            obtain ⟨u,hu,v,hv,huv⟩ := two_members (diff_nodup hn') hU
            obtain ⟨huA',hu0⟩ := mem_diff.mp hu
            obtain ⟨hvA',hv0⟩ := mem_diff.mp hv
            obtain ⟨huA,huZ⟩ := List.mem_filter.mp huA'
            obtain ⟨hvA,hvZ⟩ := List.mem_filter.mp hvA'
            have h1 := hcover (hEA huA) (hEB hb') (touch_restrict G hEA huA hu0)
              (touch_restrict G hEB hb' h)
            have h2 := hcover (hEA hvA) (hEB hb') (touch_restrict G hEA hvA hv0)
              (touch_restrict G hEB hb' h)
            exact shore_no_two_extra L E ht he huA hvA hb' huv
              (by simpa using huZ) (by simpa using hvZ) h1 h2
        have hnB := E.hB.1.length_le_of_subset hmem
        have hup := (List.filter_sublist (p := fun z => [x,y].any (fun w => G.adj w z))
          (l := E.B)).length_le
        change (touch G [x,y] E.B).length ≤ E.B.length at hup
        rw [E.hBL] at hnB hup
        omega
      by_cases hq : L.deg E.B E.z ≤ 10
      · have h := hit_bound_on_seventeen hs hb i (red_clique_of_opposite G E.hB) E.hBL
          (mkN E.B E.hB.1 hEB E.z hzS hzB)
        have hd := deg_external_complement G hzB
        change G.deg E.B E.z + L.deg E.B E.z = E.B.length at hd
        change (G.deg E.B E.z : Int)+(touch G [x,y] E.B).length ≤ 17 at h
        rw [E.hBL] at hd
        omega
      · obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp
          (show 0 < (E.A.filter (L.adj E.z)).length from E.h1)
        obtain ⟨hwA,hzw⟩ := List.mem_filter.mp hw
        have hW : (E.B.filter (L.adj E.z)) ⊆ E.B.filter (G.adj w) := by
          intro v hv
          obtain ⟨hvB,hzv⟩ := List.mem_filter.mp hv
          have hne : w ≠ v := fun h => hab w hwA (h ▸ hvB)
          have hh : L.adj w v = false := by
            cases he' : L.adj w v
            · rfl
            · exact False.elim (ht E.z hzS w (hEA hwA) v (hEB hvB) hzw hzv he')
          exact List.mem_filter.mpr ⟨hvB,by simpa [L,opposite,hne] using hh⟩
        have hD := ((List.filter_sublist ..).nodup E.hB.1).length_le_of_subset hW
        change L.deg E.B E.z ≤ G.deg E.B w at hD
        have h := hit_bound_on_seventeen hs hb i (red_clique_of_opposite G E.hB) E.hBL
          (mkN E.B E.hB.1 hEB w (hEA hwA) (hab w hwA))
        change (G.deg E.B w : Int)+(touch G [x,y] E.B).length ≤ 17 at h
        omega

#print axioms b29_dense15
#print axioms ac2a_r15

variable {V : Type} [DecidableEq V] (L : Graph V)

section Split28
variable {V : Type} [DecidableEq V] (L : Graph V)

/-- A dense triangle-free 28-vertex complement with no independent
15-set splits into 14+14 when the degree sums on its edges are ≥25. -/
theorem trianglefree28_edge_sums {S : List V} (hn : S.Nodup) (hL : S.length=28)
    (ht : TriangleFreeOn L S) (hI : NoInd15 L S) (he : 364 ≤ L.edges2 S)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, L.adj x y = true → 25 ≤ L.deg S x + L.deg S y) :
    ∃ A B : List V, L.Ind A ∧ L.Ind B ∧ A.length=14 ∧ B.length=14 ∧ A++B ~ S := by
  have up : ∀ x ∈ S, L.deg S x ≤ 14 := fun x hx => deg_at_most14 L hn ht hI hx
  have split (A : List V) (hA : L.Ind A) (hAL : A.length=14) (hAS : A ⊆ S)
      (deg : Nat) (het : L.edges2 S ≤ 28*(deg : Int))
      (hda : ∀ x ∈ A, deg ≤ L.deg S x) :
      ∃ B : List V, L.Ind B ∧ B.length=14 ∧ A++B ~ S := by
    let B := diff S A
    have hb := diff_perm hn hA.1 hAS
    have hBL : B.length=14 := by
      have h := diff_len hn hA.1 hAS
      change B.length+A.length=S.length at h
      omega
    have hcross := L.cross_ge_of_deg A S deg hda
    rw [hAL] at hcross
    have hh := edges2_partition L hb
    change L.edges2 S = L.edges2 B+L.edges2 A+2*L.cross B A at hh
    rw [edges2_ind L hA,L.cross_sym B A] at hh
    have hca : L.cross A S = L.cross A B := by
      rw [L.cross_sym A S, ← L.cross_perm_left hb A, L.cross_append_left,
        L.cross_sym B A]
      have h0 := edges2_ind L hA
      change L.cross A A = 0 at h0
      omega
    rw [hca] at hcross
    have hB0 : L.edges2 B = 0 := by
      have hh0 := L.cross_nonneg B B
      change 0 ≤ L.edges2 B at hh0
      omega
    have hB : L.Ind B := by
      refine ⟨diff_nodup hn,?_⟩
      intro x hx y hy
      cases hxy : L.adj x y
      · rfl
      · exfalso
        have h1 := deg_pos L hy hxy
        have hc := L.cross_perm_left (List.perm_cons_erase hx) B
        rw [L.cross_cons] at hc
        change L.edges2 B = _ at hc
        have hg := L.cross_nonneg (B.erase x) B
        omega
    exact ⟨B,hB,hBL,List.perm_append_comm.trans hb⟩
  by_cases ex13 : ∃ x ∈ S, L.deg S x=14
  · obtain ⟨x,hx,hxD⟩ := ex13
    let A := S.filter (L.adj x)
    let C := diff S A
    have hA := trianglefree_neighbor_ind L hn ht hx
    have hAL : A.length=14 := hxD
    have hAS : A ⊆ S := (List.filter_sublist ..).subset
    have hC := diff_perm hn hA.1 hAS
    have hCL : C.length=14 := by
      have h := diff_len hn hA.1 hAS
      change C.length+A.length=S.length at h
      omega
    have hCS : C ⊆ S := diff_sub
    by_cases ey : ∃ y ∈ A, 13 ≤ L.deg S y
    · obtain ⟨y,hyA,hyD⟩ := ey
      obtain ⟨hy,hxy⟩ := List.mem_filter.mp hyA
      let B := S.filter (L.adj y)
      have hB := trianglefree_neighbor_ind L hn ht hy
      have hBS : B ⊆ S := (List.filter_sublist ..).subset
      have hBA : ∀ z ∈ B, z ∉ A := by
        intro z hz hza
        exact ht x hx y hy z (hBS hz) hxy (List.mem_filter.mp hza).2 (List.mem_filter.mp hz).2
      have habN : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
        fun x hx y hy h => hBA y hy (h ▸ hx)⟩
      have hsub : A++B ⊆ S := by
        intro z hz
        exact (List.mem_append.mp hz).elim (fun h => hAS h) (fun h => hBS h)
      have hBd : B.length=13 ∨ B.length=14 := by
        have hh := up y hy
        change 13 ≤ B.length at hyD
        change B.length ≤ 14 at hh
        omega
      rcases hBd with hBL|hBL
      · let T := diff S (A++B)
        have hT := diff_perm hn habN hsub
        have hTL : T.length=1 := by
          have hh := diff_len hn habN hsub
          simp only [List.length_append,hAL,hBL,hL] at hh
          change T.length+27=28 at hh
          omega
        obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hTL
        have hzT : z ∈ T := by simp [hz]
        have ⟨hzS,hzAB⟩ := mem_diff.mp hzT
        have hzA : z ∉ A := fun h => hzAB (List.mem_append.mpr (Or.inl h))
        have hzB : z ∉ B := fun h => hzAB (List.mem_append.mpr (Or.inr h))
        rw [show diff S (A++B) = [z] from hz] at hT
        have hp : (A++B)++[z] ~ S := List.perm_append_comm.trans hT
        have hza : 1 ≤ L.deg A z := by
          by_cases h : L.deg A z=0
          · have hi := L.ind_cons hA hzA (fun _ hx => deg_zero L h hx)
            have hs : z::A ⊆ S := fun _ h => (List.mem_cons.mp h).elim
              (fun h => h ▸ hzS) (fun h => hAS h)
            exact False.elim (hI _ hs hi (by simp [hAL]))
          · omega
        have hzb : L.deg B z=0 := by
          by_cases h : L.deg B z=0
          · exact h
          · exfalso
            obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp
              (show 0 < (A.filter (L.adj z)).length from hza)
            obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp
              (show 0 < (B.filter (L.adj z)).length from Nat.pos_of_ne_zero h)
            obtain ⟨huA,hzu⟩ := List.mem_filter.mp hu
            obtain ⟨hwB,hzw⟩ := List.mem_filter.mp hw
            have hh (P : List V) (hPS : P ⊆ S) (hPN : P.Nodup) {v : V}
                (hv : v ∈ S) (hzv : L.adj z v=true) := trianglefree_disjoint_degrees L hPN ht hPS hzS hv hzv
            have huB := hh B hBS hB.1 (hAS huA) hzu
            have hwA := hh A hAS hA.1 (hBS hwB) hzw
            have hzD := deg_split L hp z
            have huD := deg_split L hp u
            have hwD := deg_split L hp w
            rw [L.deg_append] at hzD huD hwD
            have hzero (P : List V) (hP : L.Ind P) {v : V} (hv : v ∈ P) : L.deg P v=0 := by
              unfold Graph.deg
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro x hx
              simp [hP.2 v hv x hx]
            have h0 := hzero A hA huA
            have h1 := hzero B hB hwB
            have hdz : L.deg [z] z=0 := by simp [Graph.deg,L.loopless]
            have hd1 := List.length_filter_le (L.adj u) [z]
            have hd2 := List.length_filter_le (L.adj w) [z]
            change L.deg [z] u ≤ 1 at hd1
            change L.deg [z] w ≤ 1 at hd2
            have hzup := up z hzS
            have hpu := hpair z hzS u (hAS huA) hzu
            have hpw := hpair z hzS w (hBS hwB) hzw
            omega
        refine ⟨A,z::B,hA,L.ind_cons hB hzB (fun _ hv => deg_zero L hzb hv),
          hAL,by simp [hBL],?_⟩
        have hr : A++(z::B) ~ (z::A)++B := by simp
        exact hr.trans (by simp at hT ⊢; exact hT)
      · refine ⟨A,B,hA,hB,hAL,hBL,?_⟩
        apply (List.perm_ext_iff_of_nodup habN hn).mpr
        have hh : S ⊆ A++B := subset_of_equal_size habN hn hsub (by simp [hAL,hBL,hL])
        exact fun _ => ⟨fun h => hsub h,fun h => hh h⟩
    · have hDA : ∀ y ∈ A, L.deg S y ≤ 12 := fun y hy => by
        have hy' : ¬ 13 ≤ L.deg S y := fun h => ey ⟨y,hy,h⟩
        omega
      have hca := L.cross_perm_left hC S
      rw [L.cross_append_left] at hca
      change L.cross C S+L.cross A S=L.edges2 S at hca
      have hsa := L.cross_le_of_deg A S 12 hDA
      rw [hAL] at hsa
      have hReg : ∀ y ∈ C, L.deg S y=14 := by
        intro y hy
        let R := C.erase y
        have hRn : R ⊆ C := List.erase_sublist.subset
        have hRL : R.length=13 := by rw [show R=C.erase y from rfl,List.length_erase_of_mem hy,hCL]
        have hCr := L.cross_perm_left (List.perm_cons_erase hy) S
        rw [L.cross_cons] at hCr
        change L.cross C S = (L.deg S y : Int)+L.cross R S at hCr
        have hsr := L.cross_le_of_deg R S 14 (fun z hz => up z (hCS (hRn hz)))
        rw [hRL] at hsr
        have huy := up y (hCS hy)
        omega
      have hCi : L.Ind C := by
        refine ⟨diff_nodup hn,?_⟩
        intro y hy z hz
        cases hh : L.adj y z
        · rfl
        · exfalso
          let Y := S.filter (L.adj y)
          let Z := S.filter (L.adj z)
          have hyI := trianglefree_neighbor_ind L hn ht (hCS hy)
          have hzI := trianglefree_neighbor_ind L hn ht (hCS hz)
          have hYZ : (Y++Z).Nodup := List.nodup_append.mpr ⟨hyI.1,hzI.1,by
            intro u hu v hv heq
            subst v
            exact ht y (hCS hy) z (hCS hz) u (List.mem_filter.mp hu).1 hh
              (List.mem_filter.mp hu).2 (List.mem_filter.mp hv).2⟩
          have hSub : Y++Z ⊆ S := fun u hu => (List.mem_append.mp hu).elim
            (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
          have hLEN : (Y++Z).length=S.length := by
            simp only [List.length_append]
            change L.deg S y+L.deg S z=S.length
            rw [hReg y hy,hReg z hz,hL]
          have hAll := subset_of_equal_size hYZ hn hSub hLEN
          rcases List.mem_append.mp (hAll hx) with hxY|hxZ
          · exact (mem_diff.mp hy).2 (List.mem_filter.mpr ⟨hCS hy,
              (L.symm x y).trans (List.mem_filter.mp hxY).2⟩)
          · exact (mem_diff.mp hz).2 (List.mem_filter.mpr ⟨hCS hz,
              (L.symm x z).trans (List.mem_filter.mp hxZ).2⟩)
      exact ⟨A,C,hA,hCi,hAL,hCL,List.perm_append_comm.trans hC⟩
  · have hD : ∀ x ∈ S, L.deg S x ≤ 13 := fun x hx => by
      have hh := up x hx
      have hne : L.deg S x ≠ 14 := fun h => ex13 ⟨x,hx,h⟩
      omega
    have hTot := L.cross_le_of_deg S S 13 hD
    change L.edges2 S ≤ (S.length : Int)*13 at hTot
    rw [hL] at hTot
    have hReg : ∀ y ∈ S, L.deg S y=13 := by
      intro y hy
      let R := S.erase y
      have hRL : R.length=27 := by rw [show R=S.erase y from rfl,List.length_erase_of_mem hy,hL]
      have hE := L.cross_le_of_deg R S 13 (fun x hx => hD x (List.erase_sublist.subset hx))
      rw [hRL] at hE
      have hs := L.cross_perm_left (List.perm_cons_erase hy) S
      rw [L.cross_cons] at hs
      change L.edges2 S=(L.deg S y : Int)+L.cross R S at hs
      have h := hD y hy
      omega
    obtain ⟨A,hAS,hA,hAL⟩ := trianglefree_regular_plus_two 13 (by decide) L hn hL ht hReg
    obtain ⟨B,hB,hBL,hp⟩ := split A hA hAL hAS 13 (by omega)
      (fun x hx => Nat.le_of_eq (hReg x (hAS hx)).symm)
    exact ⟨A,B,hA,hB,hAL,hBL,hp⟩

#print axioms trianglefree28_edge_sums
end Split28

section GenericClique
variable {V : Type} [DecidableEq V] (G : Graph V)
omit [DecidableEq V] in
theorem clique_len_le14 {R C : List V} (hC : Clique G C) (hCR : C ⊆ R)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=15 → False) : C.length≤14 := by
  by_cases h : C.length≤14
  · exact h
  · let Q := C.take 15
    have hQC : Q ⊆ C := (List.take_sublist ..).subset
    exact False.elim (hK Q (fun _ hx => hCR (hQC hx))
      ⟨(List.take_sublist ..).nodup hC.1,fun x hx y hy => hC.2 x (hQC hx) y (hQC hy)⟩
      (by simp [Q,List.length_take,Nat.min_eq_left (show 15≤C.length by omega)]))
end GenericClique

section Threshold45
open EG617R13Finish
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)

include hb in
theorem noB29_in_large {R T : List (Fin 226)} (hr : R.Nodup) (hlarge : 44 ≤ R.length)
    (ht : T.Nodup) (hTR : T ⊆ R)
    (hB : (colorGraph c hs i).Bound R 3) (hTb : (colorGraph c hs i).Bound T 2)
    (hK : ∀ I : List (Fin 226), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 15 → False) : T.length ≤ 28 := by
  by_cases hh : T.length ≤ 28
  · exact hh
  · exfalso
    let S := T.take 29
    have hST : S ⊆ T := (List.take_sublist ..).subset
    have hSR : S ⊆ R := fun _ h => hTR (hST h)
    have hSN : S.Nodup := (List.take_sublist ..).nodup ht
    have hSL : S.length=29 := by simp [S,List.length_take,Nat.min_eq_left (show 29 ≤ T.length by omega)]
    let U := diff R S
    have hU := ac2a_r15 hs hb i hr hSN hSL hSR hB
      ((colorGraph c hs i).bound_mono hTb hST) hK
    have hDL := diff_len hr hSN hSR
    change U.length+S.length=R.length at hDL
    let I := U.take 15
    have hIS : I ⊆ U := (List.take_sublist ..).subset
    have hIL : I.length=15 := by simp [I,List.length_take,Nat.min_eq_left (show 15 ≤ U.length by omega)]
    exact hK I (fun _ hx => (mem_diff.mp (hIS hx)).1)
      ⟨(List.take_sublist ..).nodup hU.1,fun x hx y hy => hU.2 x (hIS hx) y (hIS hy)⟩ hIL

include hb in
theorem residue_r15_degree {R : List (Fin 226)} (hr : R.Nodup) (hlarge : 44 ≤ R.length)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ I : List (Fin 226), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 15 → False) {v : Fin 226} (hv : v ∈ R) :
    R.length ≤ (colorGraph c hs i).deg R v+29 := by
  let G := colorGraph c hs i
  let F := G.outside R [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFR : F ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hc := noB29_in_large hs hb i hr hlarge hFN hFR hB hBF hK
  have hL := (G.closed_perm R v).length_eq
  simp only [List.length_append,G.closed_length hr hv] at hL
  change G.deg R v+1+F.length=R.length at hL
  change R.length ≤ G.deg R v+29
  omega

include hb in
theorem no45_r15 {R : List (Fin 226)} (hn : R.Nodup) (hL : R.length=45)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 226), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=15 → False) : False := by
  let G := colorGraph c hs i
  have hd : ∀ x ∈ R, 16 ≤ G.deg R x := by
    intro x hx
    have h := residue_r15_degree hs hb i hn (by omega) hB hK hx
    change R.length ≤ G.deg R x + 29 at h
    omega
  have he := color_tur_cap_general hs hb i hn 3
  change G.edges2 R ≤ _ at he
  rw [hL] at he
  have hreg : ∀ x ∈ R, G.deg R x=16 := by
    intro x hx
    let T := R.erase x
    have hTL : T.length=44 := by rw [show T=R.erase x from rfl,List.length_erase_of_mem hx,hL]
    have hT := G.cross_ge_of_deg T R 16 (fun y hy => hd y (List.erase_sublist.subset hy))
    rw [hTL] at hT
    have hsum := G.cross_perm_left (List.perm_cons_erase hx) R
    rw [G.cross_cons] at hsum
    change G.edges2 R = (G.deg R x : Int)+G.cross T R at hsum
    have hl := hd x hx
    omega
  have common {x y : Fin 226} (hx : x∈R) (hy : y∈R) (hxy : x≠y)
      (h0 : G.adj x y=false) : (R.filter (fun z => G.adj x z && G.adj y z)).length ≤ 3 := by
    let Q := G.outside R [x,y]
    have ht : Q.Nodup := (List.filter_sublist ..).nodup hn
    have hQR : Q ⊆ R := fun _ h => (G.outside_mem.mp h).1
    have hbQ : G.Bound Q 1 := G.outside_bound hB (ind_pair G hxy h0) (by simpa using And.intro hx hy)
    have hq := clique_len_le14 G (bound_one_clique G ht hbQ) hQR hK
    have h := outside_pair_common G hn hx hy hxy h0
    change Q.length+2+G.deg R x+G.deg R y = _ at h
    rw [hreg x hx,hreg y hy,hL] at h
    omega
  have non : R ≠ [] := by intro hf; simp [hf] at hL
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < R.length)
  let C := G.closed R v
  let Z := G.outside R [v]
  let L := opposite G
  have hp : C++Z~R := G.closed_perm R v
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hCR : C ⊆ R := (List.filter_sublist ..).subset
  have hZR : Z ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hCL : C.length=17 := by rw [show C=G.closed R v from rfl,G.closed_length hn hv,hreg v hv]
  have hZL : Z.length=28 := by
    have h := hp.length_eq
    simp only [List.length_append,hCL,hL] at h
    omega
  have hZB : G.Bound Z 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have heC := color_tur_cap_general hs hb i hCN 1
  change G.edges2 C ≤ _ at heC
  rw [hCL] at heC
  have hxC := G.cross_ge_of_deg C R 16 (fun x hx => hd x (hCR hx))
  rw [hCL] at hxC
  have hecut := G.removed_exact R C Z hp
  have hze : G.edges2 Z ≤ 392 := by omega
  have hle : 364 ≤ L.edges2 Z := by
    have he := complement_edges G hZN
    change G.edges2 Z+L.edges2 Z=_ at he
    rw [hZL] at he
    omega
  have hInd : NoInd15 L Z := by
    intro I hsub hi hL
    exact hK I (fun _ hx => hZR (hsub hx)) (red_clique_of_opposite G hi) hL
  have hpair : ∀ x ∈ Z, ∀ y ∈ Z, L.adj x y=true → 25 ≤ L.deg Z x+L.deg Z y := by
    intro x hx y hy hxy
    have hh : x≠y ∧ G.adj x y=false := by simpa [L,opposite] using hxy
    have hC := common (hZR hx) (hZR hy) hh.1 hh.2
    have hsub : Z.filter (fun z => G.adj x z && G.adj y z) ⊆
        R.filter (fun z => G.adj x z && G.adj y z) := by
      intro z hz
      obtain ⟨hzZ,hzc⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨hZR hzZ,hzc⟩
    have hcl := ((List.filter_sublist ..).nodup hZN).length_le_of_subset hsub
    have hcount := filter_or_and Z (L.adj x) (L.adj y)
    have hZero : (Z.filter (fun z => L.adj x z && L.adj y z)).length=0 := by
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro z hz
      cases h1 : L.adj x z <;> cases h2 : L.adj y z <;> simp
      exact trianglefree_of_bound2 G hZB x hx y hy z hz hxy h1 h2
    have hComplement : (Z.filter (fun z => !(L.adj x z || L.adj y z))) =
        (Z.filter (fun z => G.adj x z && G.adj y z)) := by
      apply List.filter_congr
      intro z hz
      by_cases hzx : x=z
      · subst z; simp [G.loopless,L,opposite,Ne.symm hh.1, (G.symm y x).trans hh.2]
      · by_cases hzy : y=z
        · subst z; simp [G.loopless,L,opposite,hh.1,hh.2]
        · simp [L,opposite,hzx,hzy]
    have hf := (List.filter_append_perm (fun z => L.adj x z || L.adj y z) Z).length_eq
    simp only [List.length_append,hComplement,hZL] at hf
    change L.deg Z x+L.deg Z y = _ at hcount
    omega
  obtain ⟨A,B,hA,hBB,hAL,hBL,hAB⟩ := trianglefree28_edge_sums L hZN hZL
    (trianglefree_of_bound2 G hZB) hInd hle hpair
  have hAZ : A ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hBZ : B ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hAR : A ⊆ R := fun _ hx => hZR (hAZ hx)
  have hBR : B ⊆ R := fun _ hx => hZR (hBZ hx)
  have hdis : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    (List.nodup_append.mp (hAB.nodup_iff.mpr hZN)).2.2 _ ha _ hb rfl
  have hAk := red_clique_of_opposite G hA
  have hBk := red_clique_of_opposite G hBB
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G
    (fun hc => hK (C.take 15) (fun _ hx => hCR ((List.take_sublist ..).subset hx))
      ⟨(List.take_sublist ..).nodup hCN,
        fun u hu w hw hn => hc.2 u ((List.take_sublist ..).subset hu)
          w ((List.take_sublist ..).subset hw) hn⟩ (by simp [List.length_take,hCL])) hCN
  have hxR := hCR hx
  have hyR := hCR hy
  have hCZ : ∀ z ∈ C, z ∉ Z := fun z hz hz' =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ hz _ hz' rfl
  have ext (P : List (Fin 226)) (hP : Clique G P) (hPR : P ⊆ R) (hPL : P.length=14)
      {u : Fin 226} (huR : u ∈ R) (huP : u ∉ P) : G.deg P u ≤ 3 := by
    have hg : ∃ w ∈ P, G.adj u w=false := by
      apply Classical.byContradiction
      intro hh
      have ha : ∀ w ∈ P, G.adj u w=true := by
        intro w hw
        cases h0 : G.adj u w
        · exact False.elim (hh ⟨w,hw,h0⟩)
        · rfl
      have hk : Clique G (u::P) := by
        refine ⟨List.nodup_cons.mpr ⟨huP,hP.1⟩,?_⟩
        intro p hp q hq hn
        rcases List.mem_cons.mp hp with hpu|hp
        · rcases List.mem_cons.mp hq with hqu|hq
          · exact False.elim (hn (hpu.trans hqu.symm))
          · rw [hpu]; exact ha _ hq
        · rcases List.mem_cons.mp hq with hqu|hq
          · rw [hqu]; exact (G.symm _ _).trans (ha _ hp)
          · exact hP.2 _ hp _ hq hn
      exact hK _ (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ huR) (fun h => hPR h))
        hk (by simp [hPL])
    obtain ⟨w,hw,hw0⟩ := hg
    have hne : u≠w := fun h => huP (h ▸ hw)
    have ht := common huR (hPR hw) hne hw0
    have hsub : P.filter (G.adj u) ⊆ R.filter (fun z => G.adj u z && G.adj w z) := by
      intro z hz
      obtain ⟨hzP,huz⟩ := List.mem_filter.mp hz
      have hh : w≠z := by intro he; subst z; simp [hw0] at huz
      exact List.mem_filter.mpr ⟨hPR hzP,by simp [huz,hP.2 _ hw _ hzP hh]⟩
    have ht' := ((List.filter_sublist ..).nodup hP.1).length_le_of_subset hsub
    change G.deg P u ≤ _ at ht'
    omega
  have candidates (P : List (Fin 226)) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=14)
      (hxP : x∉P) (hyP : y∉P) : 7 ≤ (G.outside P [x,y]).length := by
    have ha := ext P hP hPR hPL hxR hxP
    have hb := ext P hP hPR hPL hyR hyP
    have h := count_dominated_le_cross G P [x,y]
    have ht := (List.filter_append_perm (fun z => [x,y].any (fun u => G.adj u z)) P).length_eq
    simp only [List.length_append] at ht
    have hF : G.outside P [x,y] = P.filter (fun z => !([x,y].any (fun u => G.adj u z))) := by
      unfold Graph.outside
      apply List.filter_congr
      intro z hz
      have hxz : z≠x := fun hh => hxP (hh ▸ hz)
      have hyz : z≠y := fun hh => hyP (hh ▸ hz)
      simp [hxz,hyz]
    rw [← hF,hPL] at ht
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h
    omega
  let A' := G.outside A [x,y]
  let B' := G.outside B [x,y]
  have hA' : 7 ≤ A'.length := candidates A hAk hAR hAL
    (fun h => hCZ x hx (hAZ h)) (fun h => hCZ y hy (hAZ h))
  have hB' : 7 ≤ B'.length := candidates B hBk hBR hBL
    (fun h => hCZ x hx (hBZ h)) (fun h => hCZ y hy (hBZ h))
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A'.length)
  have huA := (G.outside_mem.mp hu).1
  have hDs := deg_split G (diff_perm hn hAk.1 hAR) u
  have h12 := clique_deg_eq G hAk huA
  rw [hAL] at h12
  have hBsub : B' ⊆ diff R A := by
    intro z hz
    have hzB := (G.outside_mem.mp hz).1
    exact mem_diff.mpr ⟨hBR hzB,fun hh => hdis z hh hzB⟩
  have hdeg := deg_mono G ((List.filter_sublist ..).nodup hBk.1) hBsub (x := u)
  have hru := hreg u (hAR huA)
  have hw : ∃ w ∈ B', G.adj u w=false := by
    apply Classical.byContradiction
    intro hno
    have hh : ∀ z ∈ B', G.adj u z=true := by
      intro z hz
      cases h0 : G.adj u z
      · exact False.elim (hno ⟨z,hz,h0⟩)
      · rfl
    have hf : B'.filter (G.adj u) = B' := List.filter_eq_self.mpr hh
    change (B'.filter (G.adj u)).length ≤ _ at hdeg
    rw [hf] at hdeg
    omega
  obtain ⟨w,hw,huw⟩ := hw
  have hwB := (G.outside_mem.mp hw).1
  have hnuw : u≠w := fun hh => hdis u huA (hh ▸ hwB)
  have hind := G.ind_append (ind_pair G hxy hgap) (ind_pair G hnuw huw)
    (by
      intro a ha hb
      simp at hb
      rcases hb with h | h
      · exact (G.outside_mem.mp hu).2.1 (h ▸ ha)
      · exact (G.outside_mem.mp hw).2.1 (h ▸ ha))
    (by intro a ha b hb; simp at hb; rcases hb with rfl|rfl
        · exact (G.outside_mem.mp hu).2.2 a ha
        · exact (G.outside_mem.mp hw).2.2 a ha)
  have hs : [x,y]++[u,w] ⊆ R := by
    simpa using And.intro hxR (And.intro hyR (And.intro (hAR huA) (hBR hwB)))
  have hh := hB _ hs hind
  simp at hh
#print axioms no45_r15
end Threshold45
section Core91
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
include hb in
theorem core91_no_b29 {H S : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hSn : S.Nodup) (hSH : S⊆H) (hSL : S.length=29)
    (hSb : (colorGraph c hs i).Bound S 2) : False := by
  obtain ⟨U,hu,hUS,hUL,he,_⟩ := b29_dense15 hs hb i hSn hSL hSb
    (fun I hIS hC hL => no_core_clique hs hb hc (by decide) (by decide)
      hC (fun _ hz => hSH (hIS hz)) hL)
  have hc' := core91_no_dense15 hs hb i hc hu (fun _ hz => hSH (hUS hz)) hUL
  omega
end Core91
#print axioms core91_no_b29
end EG617R15
