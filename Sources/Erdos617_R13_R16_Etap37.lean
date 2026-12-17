import Erdos617_R13_R16_Etap36
namespace EG617R3
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R14Boundary EG617R14End EG617R14Terminal EG617Regular6
section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem leaf_count3 {H I : List V} (hc : G.MinCore 3 H 3)
    (hi : G.Ind I) (hIS : I ⊆ H) (hL : I.length = 3)
    (hd : ∀ x ∈ H, G.deg H x = 3) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧
      G.deg (shared G H I) x = 1 ∧ G.deg (shared G H I) y = 1 := by
  let U := diff H I
  let D := shared G H I
  let V' := diff U D
  have hU : U.length = 7 := by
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
  have eIH : G.cross I H = 9 := by
    have hlo := G.cross_ge_of_deg I H 3 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    have hup := G.cross_le_of_deg I H 3 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    rw [hL] at hlo hup
    omega
  have eUI : G.cross U I = 9 := by
    have hp : U++I ~ H := diff_perm hc.1 hi.1 hIS
    rw [G.cross_sym I H, ← G.cross_perm_left hp I, G.cross_append_left] at eIH
    change G.cross U I + G.edges2 I = 9 at eIH
    omega
  have eU : G.cross V' I + G.cross D I = 9 := by
    rw [← G.cross_append_left, G.cross_perm_left hhp I, eUI]
  have hA := G.cross_ge_of_deg V' I 1 (fun z hz => hpos z (mem_diff.mp hz).1)
  have hB := G.cross_ge_of_deg D I 2 (fun z hz => ((mem_shared G).mp hz).2.2)
  have hD : G.cross I D ≤ 4 := by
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


theorem leafBlock_len3 {H I : List V} (hn : H.Nodup) {x : V}
    (hd : G.deg H x = 3) (he : G.deg (shared G H I) x = 1) :
    (leafBlock G H I x).length = 3 := by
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
  change B.length+1 = 3
  omega

theorem leafBlock_properties3 {H I : List V} (hn : H.Nodup)
    (hi : G.Ind I) (hIS : I ⊆ H) (hB : G.Bound H 3) (hL : I.length = 3)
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
      change 2 + (I.erase x).length ≤ 3 at hh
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

theorem clique_ext_degree_internal3 {H A : List V} (hn : H.Nodup)
    (hA : Clique G A) (hAH : A ⊆ H) (hAL : A.length = 3)
    (hd : ∀ x ∈ H, G.deg H x ≤ 3) {x : V} (hx : x ∈ A) :
    G.deg (diff H A) x ≤ 1 := by
  let T := A.erase x
  have hTL : T.length = 2 := by rw [show T=A.erase x by rfl,List.length_erase_of_mem hx,hAL]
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

theorem unblocked_nonempty3 {A J : List V} (hAL : A.length = 3) (hJL : J.length = 2)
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

theorem no_extension_forces_footprint3 {H A B J : List V}
    (hn : H.Nodup) (hA : Clique G A)
    (hAH : A ⊆ H) (hBH : B ⊆ H) (hAL : A.length = 3) (hBL : B.length = 3)
    (hdis : ∀ x ∈ A, x ∉ B) (hD : ∀ x ∈ H, G.deg H x ≤ 3)
    (hExtA : ∀ x ∈ H, x ∉ A → G.deg A x ≤ 1)
    (hExtB : ∀ x ∈ H, x ∉ B → G.deg B x ≤ 1)
    (hbound : G.Bound H 3)
    (hJU : J ⊆ diff H (A++B)) (hJ : G.Ind J) (hJL : J.length = 2) :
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
  obtain ⟨p,hp⟩ := unblocked_nonempty3 G hAL hJL hcolA hAub
  obtain ⟨q,hq⟩ := unblocked_nonempty3 G hBL hJL hcolB hBub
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
  have hdom : 2 ≤ G.cross J A := by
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
    have hyD := clique_ext_degree_internal3 G hn hA hAH hAL hD hyA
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

end Generic
section End
variable {c : Fin 10 → Fin 10 → Fin 3}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 3 c) (i : Fin 3)
local notation "G" => (colorGraph c hs i)

include hb in
theorem no_core_a2_r3 {H : List (Fin 10)} (hc : (colorGraph c hs i).MinCore 3 H 2) : False := by
  let L := G
  have hn := hc.1
  have hL : H.length=7 := L.min_length hc
  have hB := hc.2.1.1
  have hno : ∀ Q : List (Fin 10), Q⊆H → Clique L Q → Q.length=3 → False := fun Q hQ hcl hq =>
    no_core_clique hs hb hc (by decide) (by decide) hcl hQ hq
  have hclique : ∀ C : List (Fin 10), C⊆H → Clique L C → C.length≤2 := by
    intro C hCH hC
    by_cases h : C.length≤2
    · exact h
    · let P := C.take 3
      have hPC : P⊆C := (List.take_sublist ..).subset
      exact False.elim (hno P (fun _ hz => hCH (hPC hz))
        ⟨(List.take_sublist ..).nodup hC.1,fun x hx y hy => hC.2 x (hPC hx) y (hPC hy)⟩
        (by simp [P,List.length_take,Nat.min_eq_left (show 3≤C.length by omega)]))
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<H.length)
  have hlo : L.deg H x≤2 := by
    have hh := hB _ (List.filter_sublist ..).subset (trianglefree_neighbor_ind L hn
      (by
        intro a ha b hb' d hd e1 e2 e3
        have hne1 : a≠b := fun e => by subst b; rw [L.loopless] at e1; contradiction
        have hne2 : a≠d := fun e => by subst d; rw [L.loopless] at e2; contradiction
        have hne3 : b≠d := fun e => by subst d; rw [L.loopless] at e3; contradiction
        exact hno [a,b,d] (by simpa using And.intro ha (And.intro hb' hd))
          ⟨by simp [hne1,hne2,hne3],by
            intro u hu v hv hne
            simp at hu hv
            rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> subst u <;> subst v
            all_goals first | exact False.elim (hne rfl) | exact e1 | exact e2 | exact e3 |
              exact (L.symm _ _).trans e1 | exact (L.symm _ _).trans e2 | exact (L.symm _ _).trans e3⟩ rfl) hx)
    exact hh
  have hout := L.outside_bound hB (L.ind_single x) (by simpa using hx)
  have ho := hclique _ (fun _ hz => (L.outside_mem.mp hz).1)
    (bound_one_clique L ((List.filter_sublist ..).nodup hn) hout)
  have hp := (L.closed_perm H x).length_eq
  simp only [List.length_append,L.closed_length hn hx] at hp
  omega

include hb in
theorem exclude_boundary_regular3 {H : List (Fin 10)} (hc : (colorGraph c hs i).MinCore 3 H 3)
    (hP : (colorGraph c hs i).pot 3 H 3≤7) : False := by
  let L := G
  have hreg : ∀ x∈H,L.deg H x=3 := fun x hx => core_boundary_regular L hc hP hx
  have hD : ∀ x∈H,L.deg H x≤3 := fun x hx => Nat.le_of_eq (hreg x hx)
  obtain ⟨I,hIH,hI,hIL⟩ := hc.2.1.2
  obtain ⟨x,hx,y,hy,hxy,he,he'⟩ := leaf_count3 L hc hI hIH hIL hreg
  let A := leafBlock L H I x
  let B := leafBlock L H I y
  have hAL : A.length=3 := leafBlock_len3 L hc.1 (hreg x (hIH hx)) he
  have hBL : B.length=3 := leafBlock_len3 L hc.1 (hreg y (hIH hy)) he'
  obtain ⟨hA,hAH,_⟩ := leafBlock_properties3 L hc.1 hI hIH hc.2.1.1 hIL hx
  obtain ⟨hB,hBH,_⟩ := leafBlock_properties3 L hc.1 hI hIH hc.2.1.1 hIL hy
  have hdis : ∀ z∈A,z∉B := leafBlock_disjoint L hI hx hy hxy
  have hnAB : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun z hz w hw h => hdis z hz (h ▸ hw)⟩
  have hAB : A++B⊆H := fun _ hz => (List.mem_append.mp hz).elim (fun h => hAH h) (fun h => hBH h)
  let U := diff H (A++B)
  have hU : U.Nodup := diff_nodup hc.1
  have hUH : U⊆H := diff_sub
  have hHL : H.length=10 := L.min_length hc
  have hUL : U.length=4 := by
    have h := diff_len hc.1 hnAB hAB
    simp only [List.length_append,hAL,hBL] at h
    change U.length+6=H.length at h
    omega
  have hnB : ¬L.Bound U (2-1) := by
    intro hh
    have h := L.min_bound hc hU hUH (by omega) hh
    omega
  obtain ⟨J,hJU,hJ,hJL⟩ := exact_ind L hnB (by decide)
  have hExtA : ∀ z∈H,z∉A → L.deg A z≤1 := fun z _ hz => clique_external_degree hs hb i hA hAL hz
  have hExtB : ∀ z∈H,z∉B → L.deg B z≤1 := fun z _ hz => clique_external_degree hs hb i hB hBL hz
  have eqA {P : List (Fin 10)} (hPU : P⊆U) (hp : L.Ind P) (hPL : P.length=2) :=
    no_extension_forces_footprint3 L hc.1 hA hAH hBH hAL hBL hdis hD hExtA hExtB hc.2.1.1 hPU hp hPL
  have hcomm : A++B~B++A := List.perm_append_comm
  have hperm : diff H (B++A)~U := by
    apply (List.perm_ext_iff_of_nodup (diff_nodup hc.1) hU).mpr
    intro z
    constructor
    · intro hz
      exact mem_diff.mpr ⟨(mem_diff.mp hz).1,fun h => (mem_diff.mp hz).2 (hcomm.mem_iff.mp h)⟩
    · intro hz
      exact mem_diff.mpr ⟨(mem_diff.mp hz).1,fun h => (mem_diff.mp hz).2 (hcomm.mem_iff.mpr h)⟩
  have eqB := no_extension_forces_footprint3 L hc.1 hB hBH hAH hBL hAL (fun z hz h => hdis z h hz)
    hD hExtB hExtA hc.2.1.1 (show J⊆diff H (B++A) from fun _ hz => hperm.mem_iff.mpr (hJU hz)) hJ hJL
  let T := diff U J
  have hTL' := diff_len hU hJ.1 hJU
  change T.length+J.length=U.length at hTL'
  have hTL : 2≤T.length := by omega
  obtain ⟨z,hz,w,hw,hzw⟩ := two_members (Q:=T) (diff_nodup hU) hTL
  obtain ⟨j,hj⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<J.length)
  have sees (z : Fin 10) (hz : z∈T) : L.adj j z=true := by
    cases he : L.adj j z
    · exfalso
      have hne : j≠z := fun e => (mem_diff.mp hz).2 (e ▸ hj)
      have hh := eqA (P:=[j,z]) (by simpa using And.intro (hJU hj) (mem_diff.mp hz).1)
        (ind_pair L hne he) rfl
      have hzfoot := hh.1 (show z∈[j,z] by simp)
      exact (mem_diff.mp hz).2 ((eqA hJU hJ hJL).2 hzfoot)
    · rfl
  have hdu := deg_two L (mem_diff.mp hz).1 (mem_diff.mp hw).1 hzw (sees z hz) (sees w hw)
  have ha := (eqA hJU hJ hJL).1 hj
  have hb' := eqB.1 hj
  obtain ⟨a,haA,haJ⟩ := List.any_eq_true.mp (List.mem_filter.mp ha).2
  obtain ⟨b,hbB,hbJ⟩ := List.any_eq_true.mp (List.mem_filter.mp hb').2
  have hda := deg_pos L haA haJ
  have hdb := deg_pos L hbB hbJ
  change 1≤L.deg A j at hda
  change 1≤L.deg B j at hdb
  have hp := deg_split L (diff_perm hc.1 hnAB hAB) j
  change L.deg H j=L.deg U j+L.deg (A++B) j at hp
  rw [L.deg_append] at hp
  have h := hD j (hUH (hJU hj))
  omega

end End

theorem erdos617_r3 : EG617.P 3 := by
  apply conjecture_of_core_exclusion 3 (by decide)
  intro c hs hb i H a ha hhi hc hL hD hP
  rcases (show a=2 ∨ a=3 by omega) with h|h
  · subst a; exact no_core_a2_r3 hs hb i hc
  · subst a; exact exclude_boundary_regular3 hs hb i hc hP

theorem erdos617_K10 (c : Fin 10 → Fin 10 → Fin 3)
    (hs : ∀ x y, c x y=c y x) :
    ∃ (s : Fin 4 → Fin 10) (k : Fin 3),
      (∀ x y, s x=s y → x=y) ∧ ∀ x y, x≠y → c (s x) (s y)≠k :=
  erdos617_r3 c hs

#print axioms erdos617_K10
#print axioms erdos617_r3
end EG617R3
