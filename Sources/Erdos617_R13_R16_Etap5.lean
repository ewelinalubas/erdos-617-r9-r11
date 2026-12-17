import Erdos617_R13_R16_Etap4

namespace EG617Regular
open List EG617Core EG617Local EG617Small
variable {V : Type} [DecidableEq V] (G : Graph V)

def diff (S I : List V) : List V := S.filter fun x => !I.contains x
@[simp] theorem mem_diff {S I : List V} {x : V} :
    x ∈ diff S I ↔ x ∈ S ∧ x ∉ I := by simp [diff]

theorem diff_sub {S I : List V} : diff S I ⊆ S := fun _ h => (mem_diff.mp h).1

theorem diff_nodup {S I : List V} (h : S.Nodup) : (diff S I).Nodup :=
  (List.filter_sublist ..).nodup h

theorem diff_perm {S I : List V} (hn : S.Nodup) (hi : I.Nodup) (hs : I ⊆ S) :
    diff S I ++ I ~ S := Graph.subset_perm _ _ hn hi hs

theorem diff_len {S I : List V} (hn : S.Nodup) (hi : I.Nodup) (hs : I ⊆ S) :
    (diff S I).length + I.length = S.length := by
  simpa only [List.length_append] using (diff_perm hn hi hs).length_eq

omit [DecidableEq V] in
theorem deg_mono {S T : List V} {x : V} (hn : S.Nodup) (hs : S ⊆ T) :
    G.deg S x ≤ G.deg T x := by
  unfold Graph.deg
  exact ((List.filter_sublist ..).nodup hn).length_le_of_subset (fun _ hx =>
    List.mem_filter.mpr ⟨hs (List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩)

omit [DecidableEq V] in
theorem deg_split {S A B : List V} (hp : A++B ~ S) (x : V) :
    G.deg S x = G.deg A x+G.deg B x := by
  have he := (hp.filter (G.adj x)).length_eq
  simpa [Graph.deg,List.filter_append] using he.symm

omit [DecidableEq V] in
theorem deg_pos {S : List V} {x y : V} (hy : y ∈ S) (h : G.adj x y = true) :
    1 ≤ G.deg S x := List.length_pos_iff_exists_mem.mpr ⟨y,List.mem_filter.mpr ⟨hy,h⟩⟩

omit [DecidableEq V] in
theorem deg_two {S : List V} {x y z : V} (hy : y ∈ S) (hz : z ∈ S)
    (hyz : y ≠ z) (hxy : G.adj x y = true) (hxz : G.adj x z = true) :
    2 ≤ G.deg S x := by
  have hn : ([y,z] : List V).Nodup := by simp [hyz]
  have hsub : [y,z] ⊆ S.filter (G.adj x) := by
    intro w hw
    simp at hw
    rcases hw with rfl | rfl
    · exact List.mem_filter.mpr ⟨hy,hxy⟩
    · exact List.mem_filter.mpr ⟨hz,hxz⟩
  simpa [Graph.deg] using hn.length_le_of_subset hsub

omit [DecidableEq V] in
theorem deg_zero {S : List V} {x : V} (h : G.deg S x = 0) {y : V} (hy : y ∈ S) :
    G.adj x y = false := by
  cases hh : G.adj x y
  · rfl
  · have := deg_pos G hy hh
    omega

theorem subset_of_equal_size {S T : List V} (hn : S.Nodup) (hm : T.Nodup)
    (hsub : S ⊆ T) (hL : S.length = T.length) : T ⊆ S := by
  intro x hx
  by_cases h : x ∈ S
  · exact h
  · have hh := diff_len hm hn hsub
    have hpos := List.length_pos_of_mem (mem_diff.mpr ⟨hx,h⟩)
    omega

omit [DecidableEq V] in
theorem ind_restrict {S T : List V} (hi : G.Ind S) (hn : T.Nodup) (hsub : T ⊆ S) :
    G.Ind T := ⟨hn, fun x hx y hy => hi.2 x (hsub hx) y (hsub hy)⟩

theorem ind_erase {S : List V} (hi : G.Ind S) (x : V) : G.Ind (S.erase x) :=
  ind_restrict G hi (List.erase_sublist.nodup hi.1) List.erase_sublist.subset

omit [DecidableEq V] in
theorem exact_ind {S : List V} {b : Nat} (h : ¬ G.Bound S (b-1)) (hb : 1 ≤ b) :
    ∃ I : List V, I ⊆ S ∧ G.Ind I ∧ I.length = b := by
  obtain ⟨n,hA⟩ := G.alpha_exists S
  have hh : b ≤ n := by
    by_cases hn : n ≤ b-1
    · exact False.elim (h (fun I hs hi => Nat.le_trans (hA.1 I hs hi) hn))
    · omega
  obtain ⟨I,hIS,hi,hL⟩ := hA.2
  let T := I.take b
  have hsub : T ⊆ I := (List.take_sublist ..).subset
  have hn : T.Nodup := (List.take_sublist ..).nodup hi.1
  exact ⟨T,fun _ hx => hIS (hsub hx),ind_restrict G hi hn hsub,
    by simp [T,List.length_take,hL,Nat.min_eq_left hh]⟩

def shared (H I : List V) : List V :=
  (diff H I).filter fun z => decide (2 ≤ G.deg I z)
theorem mem_shared {H I : List V} {z : V} :
    z ∈ shared G H I ↔ z ∈ H ∧ z ∉ I ∧ 2 ≤ G.deg I z := by
  simp [shared, and_assoc]

theorem unique_degree (H I : List V) {x z : V} (hi : G.Ind I) (hx : x ∈ I)
    (hz : z ∈ H) (h : G.adj x z = true) (hu : z ∉ shared G H I)
    {y : V} (hy : y ∈ I) (hyx : y ≠ x) : G.adj y z = false := by
  have hzI : z ∉ I := fun hm => by have h' := hi.2 x hx z hm; simp_all
  cases hh : G.adj y z
  · rfl
  · have h2 := deg_two G hx hy (Ne.symm hyx) ((G.symm z x).trans h) ((G.symm z y).trans hh)
    exact False.elim (hu ((mem_shared G).mpr ⟨hz,hzI,h2⟩))

theorem shared_positive {H I : List V} {r : Nat} (hc : G.MinCore r H r)
    (hi : G.Ind I) (hIS : I ⊆ H) (hL : I.length = r) (hr : 2 ≤ r)
    {x : V} (hx : x ∈ I) (hd : G.deg H x = r) : 1 ≤ G.deg (shared G H I) x := by
  by_cases h : G.deg (shared G H I) x = 0
  · let J := I.erase x
    have hJN : J.Nodup := List.erase_sublist.nodup hi.1
    have hjI : J ⊆ I := List.erase_sublist.subset
    have hjL : J.length = r-1 := by rw [show J=I.erase x by rfl,List.length_erase_of_mem hx,hL]
    have hjpos : 0 < J.length := by omega
    obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp hjpos
    have hJH : J ⊆ H := fun _ hh => hIS (hjI hh)
    have hOut := G.min_outside hc hc.1 (fun _ hz => hz) hc.2.1.1
      (ind_erase G hi x) hJH hw
    rw [hjL] at hOut
    have heq : r-(r-1)=1 := by omega
    rw [heq,Nat.mul_one] at hOut
    change (G.outside H J).length ≤ r at hOut
    have hsub : G.closed H x ⊆ G.outside H J := by
      intro z hz
      have ⟨hzH,hzC⟩ := List.mem_filter.mp hz
      have helper : z = x ∨ G.adj x z = true := by simpa using hzC
      rcases helper with hzx | hzA
      · subst z
        refine (G.outside_mem).mpr ⟨hzH,hi.1.not_mem_erase,?_⟩
        intro y hy
        exact hi.2 y (hjI hy) x hx
      · have hzI : z ∉ I := fun hzI => by have hh := hi.2 x hx z hzI; simp_all
        have hns : z ∉ shared G H I := fun hs => by have hh := deg_zero G h hs; simp_all
        refine G.outside_mem.mpr ⟨hzH,fun hj => hzI (hjI hj),?_⟩
        intro y hy
        exact unique_degree G H I hi hx hzH hzA hns (hjI hy)
          (fun he => hi.1.not_mem_erase (he ▸ hy))
    have hClosed : (G.closed H x).Nodup := (List.filter_sublist ..).nodup hc.1
    have hh := hClosed.length_le_of_subset hsub
    rw [G.closed_length hc.1 (hIS hx),hd] at hh
    omega
  · omega

theorem leaf_count {H I : List V} (hc : G.MinCore 13 H 13)
    (hi : G.Ind I) (hIS : I ⊆ H) (hL : I.length = 13)
    (hd : ∀ x ∈ H, G.deg H x = 13) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧
      G.deg (shared G H I) x = 1 ∧ G.deg (shared G H I) y = 1 := by
  let U := diff H I
  let D := shared G H I
  let V' := diff U D
  have hU : U.length = 157 := by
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
  have eIH : G.cross I H = 169 := by
    have hlo := G.cross_ge_of_deg I H 13 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    have hup := G.cross_le_of_deg I H 13 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    rw [hL] at hlo hup
    omega
  have eUI : G.cross U I = 169 := by
    have hp : U++I ~ H := diff_perm hc.1 hi.1 hIS
    rw [G.cross_sym I H, ← G.cross_perm_left hp I, G.cross_append_left] at eIH
    change G.cross U I + G.edges2 I = 169 at eIH
    omega
  have eU : G.cross V' I + G.cross D I = 169 := by
    rw [← G.cross_append_left, G.cross_perm_left hhp I, eUI]
  have hA := G.cross_ge_of_deg V' I 1 (fun z hz => hpos z (mem_diff.mp hz).1)
  have hB := G.cross_ge_of_deg D I 2 (fun z hz => ((mem_shared G).mp hz).2.2)
  have hD : G.cross I D ≤ 24 := by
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

end EG617Regular

namespace EG617Regular
open List EG617Core EG617Local EG617Small
variable {V : Type} [DecidableEq V] (G : Graph V)

def leafBlock (H I : List V) (x : V) : List V :=
  x::diff (H.filter (G.adj x)) (shared G H I)

theorem leafBlock_len {H I : List V} (hn : H.Nodup) {x : V}
    (hd : G.deg H x = 13) (he : G.deg (shared G H I) x = 1) :
    (leafBlock G H I x).length = 13 := by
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
  change B.length+1 = 13
  omega

theorem leafBlock_properties {H I : List V} (hn : H.Nodup)
    (hi : G.Ind I) (hIS : I ⊆ H) (hB : G.Bound H 13) (hL : I.length = 13)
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
      change 2 + (I.erase x).length ≤ 13 at hh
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

theorem leafBlock_disjoint {H I : List V} (hi : G.Ind I) {x y : V}
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    ∀ z ∈ leafBlock G H I x, z ∉ leafBlock G H I y := by
  intro z hz hw
  change z ∈ x::diff (H.filter (G.adj x)) (shared G H I) at hz
  change z ∈ y::diff (H.filter (G.adj y)) (shared G H I) at hw
  rcases List.mem_cons.mp hz with hz|hz <;> rcases List.mem_cons.mp hw with hw|hw
  · exact hxy (hz.symm.trans hw)
  · have hh := (List.mem_filter.mp (mem_diff.mp hw).1).2
    rw [hz,hi.2 y hy x hx] at hh
    contradiction
  · have hh := (List.mem_filter.mp (mem_diff.mp hz).1).2
    rw [hw,hi.2 x hx y hy] at hh
    contradiction
  · have ⟨hzN,hzD⟩ := mem_diff.mp hz
    have ⟨hzH,hxz⟩ := List.mem_filter.mp hzN
    have h := unique_degree G H I hi hx hzH hxz hzD hy (Ne.symm hxy)
    have hh := (List.mem_filter.mp (mem_diff.mp hw).1).2
    rw [h] at hh
    contradiction

end EG617Regular

namespace EG617Regular
open List EG617Core EG617Local EG617Small
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem clique_ext_degree_internal {H A : List V} (hn : H.Nodup)
    (hA : Clique G A) (hAH : A ⊆ H) (hAL : A.length = 13)
    (hd : ∀ x ∈ H, G.deg H x ≤ 13) {x : V} (hx : x ∈ A) :
    G.deg (diff H A) x ≤ 1 := by
  let T := A.erase x
  have hTL : T.length = 12 := by rw [show T=A.erase x by rfl,List.length_erase_of_mem hx,hAL]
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

theorem unblocked_nonempty {A J : List V} (hAL : A.length = 13) (hJL : J.length = 12)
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

end EG617Regular

namespace EG617Regular
open List EG617Core EG617Local EG617Small
variable {V : Type} [DecidableEq V] (G : Graph V)

def footprints (H A B : List V) : List V :=
  (diff H (A++B)).filter (fun z => A.any (G.adj z))

theorem no_extension_forces_footprint {H A B J : List V}
    (hn : H.Nodup) (hA : Clique G A)
    (hAH : A ⊆ H) (hBH : B ⊆ H) (hAL : A.length = 13) (hBL : B.length = 13)
    (hdis : ∀ x ∈ A, x ∉ B) (hD : ∀ x ∈ H, G.deg H x ≤ 13)
    (hExtA : ∀ x ∈ H, x ∉ A → G.deg A x ≤ 1)
    (hExtB : ∀ x ∈ H, x ∉ B → G.deg B x ≤ 1)
    (hbound : G.Bound H 13)
    (hJU : J ⊆ diff H (A++B)) (hJ : G.Ind J) (hJL : J.length = 12) :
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
  obtain ⟨p,hp⟩ := unblocked_nonempty G hAL hJL hcolA hAub
  obtain ⟨q,hq⟩ := unblocked_nonempty G hBL hJL hcolB hBub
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
  have hdom : 12 ≤ G.cross J A := by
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
    have hyD := clique_ext_degree_internal G hn hA hAH hAL hD hyA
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

end EG617Regular

namespace EG617Regular
open List EG617Core EG617Local EG617Small
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem swap_independent12 {H U J : List V} (hn : U.Nodup) (hUH : U ⊆ H)
    (hUL : U.length = 144) (hJU : J ⊆ U) (hJ : G.Ind J) (hJL : J.length = 12)
    (hD : ∀ x ∈ H, G.deg H x ≤ 13) :
    ∃ J' : List V, J' ⊆ U ∧ G.Ind J' ∧ J'.length = 12 ∧ ¬J' ⊆ J := by
  let T := diff U J
  have hTL : T.length = 132 := by
    have hh := diff_len hn hJ.1 hJU
    change T.length+J.length=U.length at hh
    omega
  have hTH : T ⊆ H := fun _ h => hUH (mem_diff.mp h).1
  have hTN : T.Nodup := diff_nodup hn
  have hcap : G.cross T J ≤ 156 := by
    rw [G.cross_sym T J]
    have h := G.cross_le_of_deg J T 13 (fun x hx =>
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

theorem exclude_boundary_regular {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 13)
    (hP : (colorGraph c hs i).pot 13 H 13 ≤ 157) : False := by
  let G := colorGraph c hs i
  have hreg : ∀ x ∈ H, G.deg H x = 13 := fun x hx => core_boundary_regular G hc
    (show G.pot 13 H 13 ≤ (13:Int)*13-13+1 from hP) hx
  have hD : ∀ x ∈ H, G.deg H x ≤ 13 := fun x hx => Nat.le_of_eq (hreg x hx)
  obtain ⟨I,hIH,hI,hIL⟩ := hc.2.1.2
  obtain ⟨x,hx,y,hy,hxy,he,he'⟩ := leaf_count G hc hI hIH hIL hreg
  let A := leafBlock G H I x
  let B := leafBlock G H I y
  have hAL : A.length = 13 := leafBlock_len G hc.1 (hreg x (hIH hx)) he
  have hBL : B.length = 13 := leafBlock_len G hc.1 (hreg y (hIH hy)) he'
  obtain ⟨hA,hAH,_⟩ := leafBlock_properties G hc.1 hI hIH hc.2.1.1 hIL hx
  obtain ⟨hB,hBH,_⟩ := leafBlock_properties G hc.1 hI hIH hc.2.1.1 hIL hy
  have hdis : ∀ z ∈ A, z ∉ B := leafBlock_disjoint G hI hx hy hxy
  have hnAB : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun z hz w hw h => hdis z hz (h ▸ hw)⟩
  have hAB : A++B ⊆ H := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => hAH h) (fun h => hBH h)
  let U := diff H (A++B)
  have hU : U.Nodup := diff_nodup hc.1
  have hUH : U ⊆ H := diff_sub
  have hHL : H.length = 170 := G.min_length hc
  have hUL : U.length = 144 := by
    have h := diff_len hc.1 hnAB hAB
    simp only [List.length_append,hAL,hBL] at h
    change U.length+26=H.length at h
    omega
  have hnB : ¬ G.Bound U (12-1) := by
    intro hh
    have h := G.min_bound hc hU hUH (by omega) hh
    omega
  obtain ⟨J,hJU,hJ,hJL⟩ := exact_ind G hnB (by decide)
  have hExtA : ∀ z ∈ H, z ∉ A → G.deg A z ≤ 1 :=
    fun z _ hz => clique_external_degree hs hb i hA hAL hz
  have hExtB : ∀ z ∈ H, z ∉ B → G.deg B z ≤ 1 :=
    fun z _ hz => clique_external_degree hs hb i hB hBL hz
  have hyp (L : List (Fin 170)) (hLU : L ⊆ U) (hI : G.Ind L) (hL : L.length = 12) :
      L ⊆ footprints G H A B ∧ footprints G H A B ⊆ L :=
    no_extension_forces_footprint G hc.1 hA hAH hBH hAL hBL hdis hD
      hExtA hExtB hc.2.1.1 hLU hI hL
  have hJ' := hyp J hJU hJ hJL
  obtain ⟨K,hKU,hK,hKL,hneq⟩ := swap_independent12 G hU hUH hUL hJU hJ hJL hD
  have hK' := hyp K hKU hK hKL
  exact hneq (fun _ hz => hJ'.2 (hK'.1 hz))

theorem core13_only_5_or_6 {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) :
    ∃ (i : Fin 13) (H : List (Fin 170)) (a : Nat),
      (a = 5 ∨ a = 6) ∧ (colorGraph c hs i).MinCore 13 H a ∧
        H.length = 13*a+1 ∧ (colorGraph c hs i).pot 13 H a ≤ 157 := by
  obtain ⟨i,H,a,hcases,hC,hL,hP⟩ := core13_only_5_6_13 hs hb
  refine ⟨i,H,a,?_,hC,hL,hP⟩
  rcases hcases with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hC hP
    exact False.elim (exclude_boundary_regular hs hb i hC hP)

#print axioms leaf_count
#print axioms leafBlock_properties
#print axioms no_extension_forces_footprint
#print axioms swap_independent12
#print axioms exclude_boundary_regular
#print axioms core13_only_5_or_6

end EG617Regular
