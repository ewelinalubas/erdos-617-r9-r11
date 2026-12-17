import Erdos617_R13_R16_Etap18

namespace EG617Higher
open List EG617Core EG617Local EG617Small

/-- A hereditary edge bound in any colour of a balanced colouring.
The conclusion counts ordered edges, i.e. twice the ordinary edge count. -/
theorem color_tur_cap_general {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced r c) (i : Fin r)
    {S : List (Fin (r*r+1))} (hn : S.Nodup) (k : Nat) :
    (colorGraph c hs i).edges2 S ≤ (S.length : Int)*((S.length : Int)-1) -
      ((r-1 : Nat) : Int)*(2*(k : Int)*S.length - (k : Int)*(k+1)*r) := by
  apply red_edge_cap hs i hn
  intro j _
  have h := score_nonneg (colorGraph c hs j) k r S hn (balanced_bounds hs hb j S)
  unfold score at h
  omega

section
variable {V : Type} [DecidableEq V]

/-- At order 2k+2, a triangle-free k-regular graph with k≥7 has an
independent set of size k+1. The proof uses two disjoint neighbourhoods. -/
theorem trianglefree_regular_plus_two (k : Nat) (hk : 7 ≤ k) (L : Graph V) {S : List V} (hn : S.Nodup)
    (hL : S.length = 2*k+2) (ht : TriangleFreeOn L S)
    (hd : ∀ x ∈ S, L.deg S x = k) :
    ∃ I : List V, I ⊆ S ∧ L.Ind I ∧ I.length = k+1 := by
  have hpos : 0 < S.length := by omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hpos
  let A := S.filter (L.adj x)
  have hAL : A.length = k := hd x hx
  obtain ⟨y,hyA⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  obtain ⟨hy,hxy⟩ := List.mem_filter.mp hyA
  let B := S.filter (L.adj y)
  have hBL : B.length = k := hd y hy
  have hA : L.Ind A := trianglefree_neighbor_ind L hn ht hx
  have hB : L.Ind B := trianglefree_neighbor_ind L hn ht hy
  have hab : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,by
    intro z hz z' hz' he
    subst z'
    exact ht x hx y hy z (List.mem_filter.mp hz).1 hxy
      (List.mem_filter.mp hz).2 (List.mem_filter.mp hz').2⟩
  have hAB : A++B ⊆ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
  let D := S.filter fun z => !(A++B).contains z
  have hp := Graph.subset_perm S (A++B) hn hab hAB
  have hDL := hp.length_eq
  simp only [List.length_append] at hDL
  have hD : D.length = 2 := by
    change D.length + (A.length+B.length) = S.length at hDL
    omega
  obtain ⟨w,hwD⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < D.length)
  have hwS := (List.mem_filter.mp hwD).1
  have hwAB : w ∉ A++B := by simpa using (List.mem_filter.mp hwD).2
  have degs (z : V) :
      L.deg S z = L.deg A z + L.deg B z + L.deg D z := by
    have hh := (hp.filter (L.adj z)).length_eq
    change (List.filter (L.adj z) (D++(A++B))).length = _ at hh
    simp only [List.filter_append,List.length_append] at hh
    unfold Graph.deg
    omega
  have degD (z : V) : L.deg D z ≤ 2 := by
    have h := List.length_filter_le (L.adj z) D
    unfold Graph.deg
    omega
  have zero_deg (T : List V) (hi : L.Ind T) {z : V} (hz : z ∈ T) :
      L.deg T z = 0 := by
    unfold Graph.deg
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u hu
    simp [hi.2 z hz u hu]
  have no_both : L.deg A w = 0 ∨ L.deg B w = 0 := by
    by_cases hwa : L.deg A w = 0
    · exact Or.inl hwa
    by_cases hwb : L.deg B w = 0
    · exact Or.inr hwb
    exfalso
    obtain ⟨p,hpA⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (A.filter (L.adj w)).length from by exact Nat.pos_of_ne_zero hwa)
    obtain ⟨q,hqB⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (B.filter (L.adj w)).length from by exact Nat.pos_of_ne_zero hwb)
    obtain ⟨hp0,hwp⟩ := List.mem_filter.mp hpA
    obtain ⟨hq0,hwq⟩ := List.mem_filter.mp hqB
    have hpS := (List.mem_filter.mp hp0).1
    have hqS := (List.mem_filter.mp hq0).1
    have hpa := zero_deg A hA hp0
    have hqb := zero_deg B hB hq0
    have hsa := trianglefree_disjoint_degrees L hA.1 ht (List.filter_sublist ..).subset hwS hqS hwq
    have hsb := trianglefree_disjoint_degrees L hB.1 ht (List.filter_sublist ..).subset hwS hpS hwp
    have hpDeg := degs p
    have hqDeg := degs q
    have hwDeg := degs w
    have h1 := degD p
    have h2 := degD q
    have h3 := degD w
    have h4 := hd p hpS
    have h5 := hd q hqS
    have h6 := hd w hwS
    omega
  have build (T : List V) (hsub : T ⊆ S) (hh : T.length = k)
      (hi : L.Ind T) (hnot : w ∉ T) (hz : L.deg T w = 0) :
      ∃ I : List V, I ⊆ S ∧ L.Ind I ∧ I.length = k+1 := by
    have hf := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz)
    refine ⟨w::T, ?_, L.ind_cons hi hnot (fun z hz => by simpa using hf z hz),
      by simp [hh]⟩
    intro z hz
    exact (List.mem_cons.mp hz).elim (fun h => h ▸ hwS) (fun h => hsub h)
  rcases no_both with h | h
  · exact build A (List.filter_sublist ..).subset hAL hA
      (fun hh => hwAB (List.mem_append.mpr (Or.inl hh))) h
  · exact build B (List.filter_sublist ..).subset hBL hB
      (fun hh => hwAB (List.mem_append.mpr (Or.inr hh))) h
end

theorem no28_of_balanced {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 14 c)
    (i : Fin 14) {S : List (Fin 197)} (hn : S.Nodup) (hL : S.length = 28)
    (hB : (colorGraph c hs i).Bound S 2)
    (no13 : ∀ I : List (Fin 197), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 14 → False) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  have hTF : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have split (p q : Fin 197) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxyn,hxy0⟩ := split x y hxy
    obtain ⟨hxzn,hxz0⟩ := split x z hxz
    obtain ⟨hyzn,hyz0⟩ := split y z hyz
    have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
    have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
    simp at hh
  have oppToClique {I : List (Fin 197)} (hi : L.Ind I) : Clique G I := by
    refine ⟨hi.1, ?_⟩
    intro x hx y hy hxy
    have h := hi.2 x hx y hy
    simpa [L,opposite,hxy] using h
  have upper : ∀ v ∈ S, L.deg S v ≤ 13 := by
    intro v hv
    by_cases h : L.deg S v ≤ 13
    · exact h
    · let N := S.filter (L.adj v)
      let I := N.take 14
      have hN : L.Ind N := trianglefree_neighbor_ind L hn hTF hv
      have hsub : I ⊆ N := (List.take_sublist ..).subset
      have hIN : I.Nodup := (List.take_sublist ..).nodup hN.1
      have hI : L.Ind I := ⟨hIN, fun x hx y hy => hN.2 x (hsub hx) y (hsub hy)⟩
      have hIL : I.length = 14 := by
        change (N.take 14).length = 14
        rw [List.length_take, Nat.min_eq_left]
        change 14 ≤ L.deg S v
        omega
      exact False.elim (no13 I (fun _ hx => (List.mem_filter.mp (hsub hx)).1)
        (oppToClique hI) hIL)
  have hedge := color_tur_cap_general hs hb i hn 2
  rw [hL] at hedge
  change G.edges2 S ≤ 392 at hedge
  have hecomp := complement_edges G hn
  rw [hL] at hecomp
  have heL : 364 ≤ L.edges2 S := by change 364 ≤ (opposite G).edges2 S; omega
  have regular : ∀ x ∈ S, L.deg S x = 13 := by
    intro x hx
    let T := S.erase x
    have hsT : T ⊆ S := List.erase_sublist.subset
    have htL : T.length = 27 := by rw [show T = S.erase x by rfl, List.length_erase_of_mem hx,hL]
    have hcalc := L.cross_perm_left (List.perm_cons_erase hx) S
    rw [L.cross_cons] at hcalc
    change L.edges2 S = (L.deg S x : Int)+L.cross T S at hcalc
    have hu := L.cross_le_of_deg T S 13 (fun z hz => upper z (hsT hz))
    rw [htL] at hu
    have hh := upper x hx
    omega
  obtain ⟨I,hIS,hI,hIL⟩ := trianglefree_regular_plus_two 13 (by decide) L hn hL hTF regular
  exact no13 I hIS (oppToClique hI) hIL

theorem deg_lower_r14 {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)
    {S : List (Fin 197)} (hn : S.Nodup) (hB : (colorGraph c hs i).Bound S 3)
    (no13 : ∀ I : List (Fin 197), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 14 → False) {v : Fin 197} (hv : v ∈ S) :
    S.length ≤ (colorGraph c hs i).deg S v+28 := by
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
  by_cases h : F.length ≤ 27
  · change S.length ≤ G.deg S v+28
    omega
  · let T := F.take 28
    have hTS : T ⊆ F := (List.take_sublist ..).subset
    have hTn : T.Nodup := (List.take_sublist ..).nodup hFn
    have hTL : T.length = 28 := by
      change (F.take 28).length = 28
      rw [List.length_take,Nat.min_eq_left (show 28 ≤ F.length by omega)]
    exact False.elim (no28_of_balanced hs hb i hTn hTL (G.bound_mono hBF hTS)
      (fun I hi hK hL => no13 I (fun _ hx => hsub (hTS (hi hx))) hK hL))

theorem no_core_a2_r14 {c : Fin 197 → Fin 197 → Fin 14} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 14 c) (i : Fin 14) {H : List (Fin 197)}
    (hc : (colorGraph c hs i).MinCore 14 H 2) : False := by
  let G := colorGraph c hs i
  have he : H.length = 29 := G.min_length hc
  let S := H.take 28
  have hSH : S ⊆ H := (List.take_sublist ..).subset
  have hSN : S.Nodup := (List.take_sublist ..).nodup hc.1
  have hSL : S.length = 28 := by simp [S,he]
  exact no28_of_balanced hs hb i hSN hSL (G.bound_mono hc.2.1.1 hSH)
    (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hx => hSH (hi hx)) hL)

theorem no_core_a3_r14 {c : Fin 197 → Fin 197 → Fin 14} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 14 c) (i : Fin 14) {H : List (Fin 197)}
    (hc : (colorGraph c hs i).MinCore 14 H 3) : False := by
  let G := colorGraph c hs i
  have hH : H.length = 43 := G.min_length hc
  have hdeg : ∀ x ∈ H, 15 ≤ G.deg H x := by
    intro x hx
    have hh := deg_lower_r14 hs hb i hc.1 hc.2.1.1
      (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK hi hL) hx
    change H.length ≤ G.deg H x+28 at hh
    omega
  have hlow := G.cross_ge_of_deg H H 15 hdeg
  change (H.length : Int)*15 ≤ G.edges2 H at hlow
  have hhi := color_tur_cap_general hs hb i hc.1 3
  change G.edges2 H ≤ _ at hhi
  rw [hH] at hlow hhi
  omega

#print axioms no_core_a2_r14
#print axioms no_core_a3_r14

theorem no30_of_balanced {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 15 c)
    (i : Fin 15) {S : List (Fin 226)} (hn : S.Nodup) (hL : S.length = 30)
    (hB : (colorGraph c hs i).Bound S 2)
    (no13 : ∀ I : List (Fin 226), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 15 → False) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  have hTF : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have split (p q : Fin 226) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxyn,hxy0⟩ := split x y hxy
    obtain ⟨hxzn,hxz0⟩ := split x z hxz
    obtain ⟨hyzn,hyz0⟩ := split y z hyz
    have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
    have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
    simp at hh
  have oppToClique {I : List (Fin 226)} (hi : L.Ind I) : Clique G I := by
    refine ⟨hi.1, ?_⟩
    intro x hx y hy hxy
    have h := hi.2 x hx y hy
    simpa [L,opposite,hxy] using h
  have upper : ∀ v ∈ S, L.deg S v ≤ 14 := by
    intro v hv
    by_cases h : L.deg S v ≤ 14
    · exact h
    · let N := S.filter (L.adj v)
      let I := N.take 15
      have hN : L.Ind N := trianglefree_neighbor_ind L hn hTF hv
      have hsub : I ⊆ N := (List.take_sublist ..).subset
      have hIN : I.Nodup := (List.take_sublist ..).nodup hN.1
      have hI : L.Ind I := ⟨hIN, fun x hx y hy => hN.2 x (hsub hx) y (hsub hy)⟩
      have hIL : I.length = 15 := by
        change (N.take 15).length = 15
        rw [List.length_take, Nat.min_eq_left]
        change 15 ≤ L.deg S v
        omega
      exact False.elim (no13 I (fun _ hx => (List.mem_filter.mp (hsub hx)).1)
        (oppToClique hI) hIL)
  have hedge := color_tur_cap_general hs hb i hn 2
  rw [hL] at hedge
  change G.edges2 S ≤ 450 at hedge
  have hecomp := complement_edges G hn
  rw [hL] at hecomp
  have heL : 420 ≤ L.edges2 S := by change 420 ≤ (opposite G).edges2 S; omega
  have regular : ∀ x ∈ S, L.deg S x = 14 := by
    intro x hx
    let T := S.erase x
    have hsT : T ⊆ S := List.erase_sublist.subset
    have htL : T.length = 29 := by rw [show T = S.erase x by rfl, List.length_erase_of_mem hx,hL]
    have hcalc := L.cross_perm_left (List.perm_cons_erase hx) S
    rw [L.cross_cons] at hcalc
    change L.edges2 S = (L.deg S x : Int)+L.cross T S at hcalc
    have hu := L.cross_le_of_deg T S 14 (fun z hz => upper z (hsT hz))
    rw [htL] at hu
    have hh := upper x hx
    omega
  obtain ⟨I,hIS,hI,hIL⟩ := trianglefree_regular_plus_two 14 (by decide) L hn hL hTF regular
  exact no13 I hIS (oppToClique hI) hIL

theorem deg_lower_r15 {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
    {S : List (Fin 226)} (hn : S.Nodup) (hB : (colorGraph c hs i).Bound S 3)
    (no13 : ∀ I : List (Fin 226), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 15 → False) {v : Fin 226} (hv : v ∈ S) :
    S.length ≤ (colorGraph c hs i).deg S v+30 := by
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
  by_cases h : F.length ≤ 29
  · change S.length ≤ G.deg S v+30
    omega
  · let T := F.take 30
    have hTS : T ⊆ F := (List.take_sublist ..).subset
    have hTn : T.Nodup := (List.take_sublist ..).nodup hFn
    have hTL : T.length = 30 := by
      change (F.take 30).length = 30
      rw [List.length_take,Nat.min_eq_left (show 30 ≤ F.length by omega)]
    exact False.elim (no30_of_balanced hs hb i hTn hTL (G.bound_mono hBF hTS)
      (fun I hi hK hL => no13 I (fun _ hx => hsub (hTS (hi hx))) hK hL))

theorem no_core_a2_r15 {c : Fin 226 → Fin 226 → Fin 15} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 15 c) (i : Fin 15) {H : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 2) : False := by
  let G := colorGraph c hs i
  have he : H.length = 31 := G.min_length hc
  let S := H.take 30
  have hSH : S ⊆ H := (List.take_sublist ..).subset
  have hSN : S.Nodup := (List.take_sublist ..).nodup hc.1
  have hSL : S.length = 30 := by simp [S,he]
  exact no30_of_balanced hs hb i hSN hSL (G.bound_mono hc.2.1.1 hSH)
    (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hx => hSH (hi hx)) hL)

theorem no_core_a3_r15 {c : Fin 226 → Fin 226 → Fin 15} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 15 c) (i : Fin 15) {H : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 3) : False := by
  let G := colorGraph c hs i
  have hH : H.length = 46 := G.min_length hc
  have hdeg : ∀ x ∈ H, 16 ≤ G.deg H x := by
    intro x hx
    have hh := deg_lower_r15 hs hb i hc.1 hc.2.1.1
      (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK hi hL) hx
    change H.length ≤ G.deg H x+30 at hh
    omega
  have hlow := G.cross_ge_of_deg H H 16 hdeg
  change (H.length : Int)*16 ≤ G.edges2 H at hlow
  have hhi := color_tur_cap_general hs hb i hc.1 3
  change G.edges2 H ≤ _ at hhi
  rw [hH] at hlow hhi
  omega

#print axioms no_core_a2_r15
#print axioms no_core_a3_r15

theorem no32_of_balanced {c : Fin 257 → Fin 257 → Fin 16}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 16 c)
    (i : Fin 16) {S : List (Fin 257)} (hn : S.Nodup) (hL : S.length = 32)
    (hB : (colorGraph c hs i).Bound S 2)
    (no13 : ∀ I : List (Fin 257), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 16 → False) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  have hTF : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have split (p q : Fin 257) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxyn,hxy0⟩ := split x y hxy
    obtain ⟨hxzn,hxz0⟩ := split x z hxz
    obtain ⟨hyzn,hyz0⟩ := split y z hyz
    have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
    have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
    simp at hh
  have oppToClique {I : List (Fin 257)} (hi : L.Ind I) : Clique G I := by
    refine ⟨hi.1, ?_⟩
    intro x hx y hy hxy
    have h := hi.2 x hx y hy
    simpa [L,opposite,hxy] using h
  have upper : ∀ v ∈ S, L.deg S v ≤ 15 := by
    intro v hv
    by_cases h : L.deg S v ≤ 15
    · exact h
    · let N := S.filter (L.adj v)
      let I := N.take 16
      have hN : L.Ind N := trianglefree_neighbor_ind L hn hTF hv
      have hsub : I ⊆ N := (List.take_sublist ..).subset
      have hIN : I.Nodup := (List.take_sublist ..).nodup hN.1
      have hI : L.Ind I := ⟨hIN, fun x hx y hy => hN.2 x (hsub hx) y (hsub hy)⟩
      have hIL : I.length = 16 := by
        change (N.take 16).length = 16
        rw [List.length_take, Nat.min_eq_left]
        change 16 ≤ L.deg S v
        omega
      exact False.elim (no13 I (fun _ hx => (List.mem_filter.mp (hsub hx)).1)
        (oppToClique hI) hIL)
  have hedge := color_tur_cap_general hs hb i hn 2
  rw [hL] at hedge
  change G.edges2 S ≤ 512 at hedge
  have hecomp := complement_edges G hn
  rw [hL] at hecomp
  have heL : 480 ≤ L.edges2 S := by change 480 ≤ (opposite G).edges2 S; omega
  have regular : ∀ x ∈ S, L.deg S x = 15 := by
    intro x hx
    let T := S.erase x
    have hsT : T ⊆ S := List.erase_sublist.subset
    have htL : T.length = 31 := by rw [show T = S.erase x by rfl, List.length_erase_of_mem hx,hL]
    have hcalc := L.cross_perm_left (List.perm_cons_erase hx) S
    rw [L.cross_cons] at hcalc
    change L.edges2 S = (L.deg S x : Int)+L.cross T S at hcalc
    have hu := L.cross_le_of_deg T S 15 (fun z hz => upper z (hsT hz))
    rw [htL] at hu
    have hh := upper x hx
    omega
  obtain ⟨I,hIS,hI,hIL⟩ := trianglefree_regular_plus_two 15 (by decide) L hn hL hTF regular
  exact no13 I hIS (oppToClique hI) hIL

theorem deg_lower_r16 {c : Fin 257 → Fin 257 → Fin 16}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 16 c) (i : Fin 16)
    {S : List (Fin 257)} (hn : S.Nodup) (hB : (colorGraph c hs i).Bound S 3)
    (no13 : ∀ I : List (Fin 257), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 16 → False) {v : Fin 257} (hv : v ∈ S) :
    S.length ≤ (colorGraph c hs i).deg S v+32 := by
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
  by_cases h : F.length ≤ 31
  · change S.length ≤ G.deg S v+32
    omega
  · let T := F.take 32
    have hTS : T ⊆ F := (List.take_sublist ..).subset
    have hTn : T.Nodup := (List.take_sublist ..).nodup hFn
    have hTL : T.length = 32 := by
      change (F.take 32).length = 32
      rw [List.length_take,Nat.min_eq_left (show 32 ≤ F.length by omega)]
    exact False.elim (no32_of_balanced hs hb i hTn hTL (G.bound_mono hBF hTS)
      (fun I hi hK hL => no13 I (fun _ hx => hsub (hTS (hi hx))) hK hL))

theorem no_core_a2_r16 {c : Fin 257 → Fin 257 → Fin 16} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 16 c) (i : Fin 16) {H : List (Fin 257)}
    (hc : (colorGraph c hs i).MinCore 16 H 2) : False := by
  let G := colorGraph c hs i
  have he : H.length = 33 := G.min_length hc
  let S := H.take 32
  have hSH : S ⊆ H := (List.take_sublist ..).subset
  have hSN : S.Nodup := (List.take_sublist ..).nodup hc.1
  have hSL : S.length = 32 := by simp [S,he]
  exact no32_of_balanced hs hb i hSN hSL (G.bound_mono hc.2.1.1 hSH)
    (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hx => hSH (hi hx)) hL)

theorem no_core_a3_r16 {c : Fin 257 → Fin 257 → Fin 16} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 16 c) (i : Fin 16) {H : List (Fin 257)}
    (hc : (colorGraph c hs i).MinCore 16 H 3) : False := by
  let G := colorGraph c hs i
  have hH : H.length = 49 := G.min_length hc
  have hdeg : ∀ x ∈ H, 17 ≤ G.deg H x := by
    intro x hx
    have hh := deg_lower_r16 hs hb i hc.1 hc.2.1.1
      (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK hi hL) hx
    change H.length ≤ G.deg H x+32 at hh
    omega
  have hlow := G.cross_ge_of_deg H H 17 hdeg
  change (H.length : Int)*17 ≤ G.edges2 H at hlow
  have hhi := color_tur_cap_general hs hb i hc.1 3
  change G.edges2 H ≤ _ at hhi
  rw [hH] at hlow hhi
  omega

#print axioms no_core_a2_r16
#print axioms no_core_a3_r16

section
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem cost_zero_from_no14 {H S : List V} {a b : Nat} {d : Int} {v : V}
    (hc : G.MinCore 14 H a)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 14 → False)
    (hs : S.Nodup) (hSH : S ⊆ H) (hL : (S.length : Int) = 14*(b : Int)-d)
    (hB : G.Bound S b) (hv : v ∈ S)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hm : G.deg S v = 13) :
    26-2*d + G.pot 14 (G.outside S [v]) (b-1) ≤ G.pot 14 S b := by
  classical
  let C := G.closed S v
  let F := G.outside S [v]
  have hCL : C.length = 14 := by
    change (G.closed S v).length = 14
    rw [G.closed_length hs hv, hm]
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hs
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hp : C++F ~ S := G.closed_perm S v
  have Hmiss : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.adj x y = false := by
    apply Classical.byContradiction
    intro hn
    apply no14 C (fun _ hx => hSH (hCS hx)) ⟨hCN, ?_⟩ hCL
    intro x hx y hy hxy
    cases h : G.adj x y
    · exact False.elim (hn ⟨x,hx,y,hy,hxy,h⟩)
    · rfl
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := Hmiss
  have hind : G.Ind [x,y] := G.ind_cons (G.ind_single y) (by simpa using hxy)
    (by simpa using hgap)
  have hui : [x,y] ⊆ C := by simpa using And.intro hx hy
  have hmin' : ∀ w ∈ C, C.length-1 ≤ G.deg S w := by
    intro w hw
    have hh := hmin w (hCS hw)
    omega
  have hcost := cut_cost G hp hCN hind.1 hui hmin' (by omega)
  have hdom := cut_domination G hc hs hSH hB hp hui hind (by simp)
  have hflen := hp.length_eq
  simp only [List.length_append] at hflen
  change C.length+F.length=S.length at hflen
  have hb : 2 ≤ b := by
    have hh := hB [x,y] (fun _ hz => hCS (hui hz)) hind
    simpa using hh
  have hcast : ((b-1 : Nat) : Int) = (b : Int)-1 := by omega
  have hcast2 : ((b-2 : Nat) : Int) = (b : Int)-2 := by omega
  simp only [List.length_cons, List.length_nil] at hcost hdom
  change (F.length : Int)-14*((b-2 : Nat) : Int) ≤ G.cross [x,y] F at hdom
  rw [hcast2] at hdom
  have hfE : G.edges2 [x,y] = 0 := by
    simp [Graph.edges2, Graph.cross, Graph.deg, G.loopless, hgap, (G.symm y x).trans hgap]
  rw [hCL, hfE] at hcost
  change 26-2*d + G.pot 14 F (b-1) ≤ G.pot 14 S b
  unfold Graph.pot
  rw [hcast]
  omega

theorem cost_one_from_no14 {H S : List V} {a b : Nat} {d : Int} {v : V}
    (hc : G.MinCore 14 H a)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 14 → False)
    (hs : S.Nodup) (hSH : S ⊆ H) (hL : (S.length : Int) = 14*(b : Int)-d)
    (hB : G.Bound S b) (hv : v ∈ S)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hm : G.deg S v = 14)
    (hd : -1 ≤ d) :
    45-4*d + G.pot 14 (G.outside S [v]) (b-1) ≤ G.pot 14 S b := by
  classical
  let C := G.closed S v
  let F := G.outside S [v]
  have hCL : C.length = 15 := by
    change (G.closed S v).length = 15
    rw [G.closed_length hs hv, hm]
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hs
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hCH : C ⊆ H := fun _ h => hSH (hCS h)
  have hp : C++F ~ S := G.closed_perm S v
  have hmin' : ∀ w ∈ C, C.length-1 ≤ G.deg S w := by
    intro w hw
    have hh := hmin w (hCS hw)
    omega
  have hflen := hp.length_eq
  simp only [List.length_append] at hflen
  have hCLpos : 0 < C.length := by omega
  by_cases htri : ∃ I : List V, I ⊆ C ∧ I.length = 3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := htri
    have hb : 3 ≤ b := by
      have hh := hB I (fun _ hz => hCS (hIC hz)) hInd
      omega
    have hcst := cut_cost G hp hCN hInd.1 hIC hmin' hCLpos
    have hd0 := cut_domination G hc hs hSH hB hp hIC hInd
      (by intro h; simp [h] at hIL)
    rw [hCL, hIL, edges2_ind G hInd] at hcst
    rw [hIL, Int.ofNat_sub hb] at hd0
    change 45-4*d + G.pot 14 F (b-1) ≤ G.pot 14 S b
    unfold Graph.pot
    rw [Int.ofNat_sub (show 1 ≤ b by omega)]
    omega
  · have hnot : ¬ Clique G C := by
      intro h
      exact no14 (C.erase v) (fun _ hx => hCH (List.erase_sublist.subset hx))
        ⟨List.erase_sublist.nodup hCN, fun x hx y hy => h.2 x (List.erase_sublist.subset hx)
          y (List.erase_sublist.subset hy)⟩ (by
            have hev : v ∈ C := by simp [C,Graph.closed,hv]
            rw [List.length_erase_of_mem hev,hCL])
    obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hnot hCN
    have hag (z : V) (hz : z ∈ C) :
        ∃ u ∈ C, ∃ w ∈ C, u ≠ z ∧ w ≠ z ∧ u ≠ w ∧ G.adj u w = false := by
      have hn : (C.erase z).Nodup := List.erase_sublist.nodup hCN
      have hno : ¬Clique G (C.erase z) := fun h =>
        no14 _ (fun _ hh => hCH (List.erase_sublist.subset hh)) h (by
          rw [List.length_erase_of_mem hz, hCL])
      obtain ⟨u,hu,w,hw,huw,hg⟩ := has_gap G hno hn
      have huz : u ≠ z := fun h => hCN.not_mem_erase (h ▸ hu)
      have hwz : w ≠ z := fun h => hCN.not_mem_erase (h ▸ hw)
      exact ⟨u,List.erase_sublist.subset hu,w,List.erase_sublist.subset hw,huz,hwz,huw,hg⟩
    have disjointPair : ∃ x' y' z w : V,
        [x',y',z,w].Nodup ∧ [x',y',z,w] ⊆ C ∧
        G.adj x' y' = false ∧ G.adj z w = false := by
      obtain ⟨u,hu,w,hw,hux,hwx,huw,hg⟩ := hag x hx
      by_cases hUy : u = y
      · subst u
        obtain ⟨s,hS,t,hT,hsy,hty,hst,hg'⟩ := hag y hy
        by_cases hsx : s = x
        · subst s
          have htw : t ≠ w := by
            intro hh
            subst t
            apply htri
            exact ⟨[x,y,w],by simpa using And.intro hx (And.intro hy hw),rfl,
              ind_triple G hxy (Ne.symm hwx) huw hgap hg' hg⟩
          exact ⟨x,t,y,w,by simp [hst,hxy,Ne.symm hwx,hty,htw,huw],
            by simpa using And.intro hx (And.intro hT (And.intro hy hw)),hg',hg⟩
        · by_cases htx : t = x
          · subst t
            have hsw : s ≠ w := by
              intro hh
              subst s
              apply htri
              exact ⟨[x,y,w],by simpa using And.intro hx (And.intro hy hw),rfl,
                ind_triple G hxy (Ne.symm hwx) huw hgap
                  ((G.symm _ _).trans hg') hg⟩
            exact ⟨x,s,y,w,by simp [Ne.symm hst,hxy,Ne.symm hwx,hsy,hsw,huw],
              by simpa using And.intro hx (And.intro hS (And.intro hy hw)),
              (G.symm _ _).trans hg',hg⟩
          · exact ⟨x,y,s,t,by simp [hxy,Ne.symm hsx,Ne.symm htx,Ne.symm hsy,Ne.symm hty,hst],
              by simpa using And.intro hx (And.intro hy (And.intro hS hT)),hgap,hg'⟩
      · by_cases hWy : w = y
        · subst w
          obtain ⟨s,hS,t,hT,hsy,hty,hst,hg'⟩ := hag y hy
          by_cases hsx : s = x
          · subst s
            have htu : t ≠ u := by
              intro hh
              subst t
              apply htri
              exact ⟨[x,y,u],by simpa using And.intro hx (And.intro hy hu),rfl,
                ind_triple G hxy (Ne.symm hux) (Ne.symm huw) hgap hg'
                  ((G.symm _ _).trans hg)⟩
            exact ⟨x,t,y,u,by simp [hst,hxy,Ne.symm hux,hty,htu,Ne.symm huw],
              by simpa using And.intro hx (And.intro hT (And.intro hy hu)),hg',
              (G.symm _ _).trans hg⟩
          · by_cases htx : t = x
            · subst t
              have hsu : s ≠ u := by
                intro hh
                subst s
                apply htri
                exact ⟨[x,y,u],by simpa using And.intro hx (And.intro hy hu),rfl,
                  ind_triple G hxy (Ne.symm hux) (Ne.symm huw) hgap
                    ((G.symm _ _).trans hg') ((G.symm _ _).trans hg)⟩
              exact ⟨x,s,y,u,by simp [Ne.symm hst,hxy,Ne.symm hux,hsy,hsu,Ne.symm huw],
                by simpa using And.intro hx (And.intro hS (And.intro hy hu)),
                (G.symm _ _).trans hg',(G.symm _ _).trans hg⟩
            · exact ⟨x,y,s,t,by simp [hxy,Ne.symm hsx,Ne.symm htx,Ne.symm hsy,Ne.symm hty,hst],
                by simpa using And.intro hx (And.intro hy (And.intro hS hT)),hgap,hg'⟩
        · exact ⟨x,y,u,w,by simp [hxy,Ne.symm hux,Ne.symm hwx,Ne.symm hUy,Ne.symm hWy,huw],
            by simpa using And.intro hx (And.intro hy (And.intro hu hw)),hgap,hg⟩
    obtain ⟨p,q,z,w,hU,hUC,hpq,hzw⟩ := disjointPair
    have hxC : p ∈ C ∧ q ∈ C ∧ z ∈ C ∧ w ∈ C := by simpa using hUC
    have hneq : p ≠ q ∧ p ≠ z ∧ p ≠ w ∧ q ≠ z ∧ q ≠ w ∧ z ≠ w := by
      simp at hU
      grind
    have hI : G.Ind [p,q] := ind_pair G hneq.1 hpq
    have hJ : G.Ind [z,w] := ind_pair G hneq.2.2.2.2.2 hzw
    have hIC : [p,q] ⊆ C := by simpa using And.intro hxC.1 hxC.2.1
    have hJC : [z,w] ⊆ C := by simpa using And.intro hxC.2.2.1 hxC.2.2.2
    have hb : 2 ≤ b := by
      have hh := hB [p,q] (fun _ hz => hCS (hIC hz)) hI
      simpa using hh
    have hDz := cut_domination G hc hs hSH hB hp hIC hI (by simp)
    have hDw := cut_domination G hc hs hSH hB hp hJC hJ (by simp)
    have hcut := cut_cost G hp hCN hU hUC hmin' hCLpos
    have haud (u : V) (hu : u ∈ C) (hpu : p ≠ u) (hqu : q ≠ u) :
        1 ≤ G.deg [p,q] u := by
      by_cases hx : G.adj u p = true
      · simp [Graph.deg,hx]
      · by_cases hy : G.adj u q = true
        · cases h : G.adj u p <;> simp [Graph.deg,hy,h]
        · have hx' : G.adj u p = false := by cases h : G.adj u p <;> simp_all
          have hy' : G.adj u q = false := by cases h : G.adj u q <;> simp_all
          exfalso
          apply htri
          refine ⟨[p,q,u], ?_, rfl, ind_triple G hneq.1 hpu hqu hpq
            ((G.symm _ _).trans hx') ((G.symm _ _).trans hy')⟩
          simpa using And.intro hxC.1 (And.intro hxC.2.1 hu)
    have hzwpq := G.cross_ge_of_deg [z,w] [p,q] 1 (by
      intro u h
      simp at h
      rcases h with h | h
      · rw [h]; exact haud z hxC.2.2.1 hneq.2.1 hneq.2.2.2.1
      · rw [h]; exact haud w hxC.2.2.2 hneq.2.2.1 hneq.2.2.2.2.1)
    have hquad : 4 ≤ G.edges2 [p,q,z,w] := by
      change 4 ≤ G.edges2 ([p,q]++[z,w])
      unfold Graph.edges2
      simp only [Graph.cross_append_left, Graph.cross_append_right]
      rw [G.cross_sym [p,q] [z,w]]
      have hb₁ := G.cross_nonneg [p,q] [p,q]
      have hb₂ := G.cross_nonneg [z,w] [z,w]
      simp at hzwpq
      omega
    have hcross : G.cross [p,q,z,w] F = G.cross [p,q] F+G.cross [z,w] F :=
      G.cross_append_left [p,q] [z,w] F
    simp only [List.length_cons, List.length_nil] at hcut hDz hDw
    rw [hCL,hcross] at hcut
    rw [Int.ofNat_sub hb] at hDz hDw
    change 45-4*d + G.pot 14 F (b-1) ≤ G.pot 14 S b
    unfold Graph.pot
    rw [Int.ofNat_sub (show 1 ≤ b by omega)]
    omega

#print axioms cost_zero_from_no14
#print axioms cost_one_from_no14

end

/-- Under a counterexample to the fourteen-colour statement, a minimal
core exists with independence number at least four. -/
theorem core14_a_ge_four {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 14 c) :
    ∃ (i : Fin 14) (H : List (Fin 197)) (a : Nat),
      4 ≤ a ∧ a ≤ 14 ∧ (colorGraph c hs i).MinCore 14 H a ∧
        H.length = 14*a+1 ∧ (colorGraph c hs i).pot 14 H a ≤ 183 := by
  obtain ⟨i,H,a,hhi,hC,hL,_,hP⟩ := core_of_balanced (by decide : 0 < 14) hs hb
  have ha := core_alpha_ge_two (by decide : 2 ≤ 14) hs hb i hC
  have h2 : a ≠ 2 := by
    intro he
    subst a
    exact no_core_a2_r14 hs hb i hC
  have h3 : a ≠ 3 := by
    intro he
    subst a
    exact no_core_a3_r14 hs hb i hC
  exact ⟨i,H,a,by omega,hhi,hC,hL,hP⟩

#print axioms core14_a_ge_four
end EG617Higher


namespace EG617Higher
open List EG617Core EG617Local
section
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The residual induction in manuscript 44, §6. The two base bounds are
explicit hypotheses, to be proved from the small-residue geometry of §5. -/
theorem r14_residual_induction {H : List V} {a : Nat} (hc : G.MinCore 14 H a)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 14 → False)
    (base0 : ∀ S : List V, S.Nodup → S ⊆ H → G.Bound S 5 →
      S.length = 70 → 136 ≤ G.pot 14 S 5)
    (base1 : ∀ S : List V, S.Nodup → S ⊆ H → G.Bound S 5 →
      S.length = 69 → 91 ≤ G.pot 14 S 5) (k : Nat) :
    (∀ S : List V, S.Nodup → S ⊆ H → G.Bound S (k+5) →
      S.length = 14*(k+5) → 136 ≤ G.pot 14 S (k+5)) ∧
    (∀ S : List V, S.Nodup → S ⊆ H → G.Bound S (k+5) →
      S.length+1 = 14*(k+5) → 91 ≤ G.pot 14 S (k+5)) := by
  induction k with
  | zero =>
    exact ⟨fun S hn hsub hB hL => base0 S hn hsub hB (by omega),
      fun S hn hsub hB hL => base1 S hn hsub hB (by omega)⟩
  | succ k ih =>
    let b := k+5+1
    have hb : 1 ≤ b := by dsimp [b]; omega
    have reduced : b-1 = k+5 := by dsimp [b]
    constructor
    · intro S hn hsub hB hL
      change G.Bound S b at hB
      change S.length = 14*b at hL
      change 136 ≤ G.pot 14 S b
      have hne : S ≠ [] := by intro hf; simp [hf] at hL
      obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S hne
      let F := G.outside S [v]
      have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
      have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
      have hFH : F ⊆ H := fun _ h => hsub (hFS h)
      have hBF : G.Bound F (b-1) := G.outside_bound hB (G.ind_single v) (by simpa using hv)
      have hdom := G.min_outside hc hn hsub hB (G.ind_single v) (by simpa using hv) (by simp : v ∈ [v])
      change F.length ≤ 14*(b-1) at hdom
      have hsplit := (G.closed_perm S v).length_eq
      simp only [List.length_append, G.closed_length hn hv] at hsplit
      change G.deg S v+1+F.length=S.length at hsplit
      have hred : G.Bound F (k+5) := by simpa only [reduced] using hBF
      rcases (show G.deg S v = 13 ∨ G.deg S v = 14 ∨ 15 ≤ G.deg S v by omega) with hz|hz|hz
      · have hchild := ih.1 F hFN hFH hred (by omega)
        have hstep := cost_zero_from_no14 G hc no14 hn hsub (b := b) (d := 0)
          (by omega) hB hv hm hz
        change 26-2*0 + G.pot 14 F (b-1) ≤ _ at hstep
        rw [reduced] at hstep
        omega
      · have hchild := ih.2 F hFN hFH hred (by omega)
        have hstep := cost_one_from_no14 G hc no14 hn hsub (b := b) (d := 0)
          (by omega) hB hv hm hz (by decide)
        change 45-4*0 + G.pot 14 F (b-1) ≤ _ at hstep
        rw [reduced] at hstep
        omega
      · have hE := G.cross_ge_of_deg S S 15 (fun x hx => Nat.le_trans hz (hm x hx))
        change (S.length : Int)*15 ≤ G.edges2 S at hE
        unfold Graph.pot
        dsimp [b] at *
        omega
    · intro S hn hsub hB hL
      change G.Bound S b at hB
      change S.length+1 = 14*b at hL
      change 91 ≤ G.pot 14 S b
      have hne : S ≠ [] := by intro hf; simp [hf] at hL; omega
      obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S hne
      let F := G.outside S [v]
      have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
      have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
      have hFH : F ⊆ H := fun _ h => hsub (hFS h)
      have hBF : G.Bound F (b-1) := G.outside_bound hB (G.ind_single v) (by simpa using hv)
      have hdom := G.min_outside hc hn hsub hB (G.ind_single v) (by simpa using hv) (by simp : v ∈ [v])
      change F.length ≤ 14*(b-1) at hdom
      have hsplit := (G.closed_perm S v).length_eq
      simp only [List.length_append, G.closed_length hn hv] at hsplit
      change G.deg S v+1+F.length=S.length at hsplit
      have hred : G.Bound F (k+5) := by simpa only [reduced] using hBF
      have hstep := drop_closed G 14 b S hn hv hm hb
      change G.pot 14 F (b-1) + _ ≤ _ at hstep
      rw [reduced] at hstep
      rcases (show G.deg S v = 12 ∨ G.deg S v = 13 ∨ 14 ≤ G.deg S v by omega) with hz|hz|hz
      · have hchild := ih.1 F hFN hFH hred (by omega)
        rw [hz] at hstep
        omega
      · have hchild := ih.2 F hFN hFH hred (by omega)
        rw [hz] at hstep
        omega
      · have hE := G.cross_ge_of_deg S S 14 (fun x hx => Nat.le_trans hz (hm x hx))
        change (S.length : Int)*14 ≤ G.edges2 S at hE
        unfold Graph.pot
        dsimp [b] at *
        omega

/-- Core orders 99 and above, apart from the regular boundary where
the no-K14 premise need not hold, are excluded once §5 is available. -/
theorem r14_no_large_core {H : List V} {a : Nat} (hc : G.MinCore 14 H a)
    (ha : 7 ≤ a) (hP : G.pot 14 H a ≤ 183)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 14 → False)
    (base0 : ∀ S : List V, S.Nodup → S ⊆ H → G.Bound S 5 →
      S.length = 70 → 136 ≤ G.pot 14 S 5)
    (base1 : ∀ S : List V, S.Nodup → S ⊆ H → G.Bound S 5 →
      S.length = 69 → 91 ≤ G.pot 14 S 5) : False := by
  have hL : H.length = 14*a+1 := G.min_length hc
  have hne : H ≠ [] := by intro he; simp [he] at hL
  obtain ⟨v,hv,hmin⟩ := Graph.argmin_list (G.deg H) H hne
  have hd := G.min_degree hc hv
  by_cases hv14 : G.deg H v = 14
  · let F := G.outside H [v]
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
    have hFH : F ⊆ H := fun _ h => (G.outside_mem.mp h).1
    have hBF : G.Bound F (a-1) := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
    have hsplit := (G.closed_perm H v).length_eq
    simp only [List.length_append, G.closed_length hc.1 hv, hv14] at hsplit
    change 14+1+F.length = H.length at hsplit
    have hstep := cost_one_from_no14 G hc no14 hc.1 (fun _ hx => hx)
      (b := a) (d := -1) (by omega) hc.2.1.1 hv hmin hv14 (by decide)
    change 49 + G.pot 14 F (a-1) ≤ _ at hstep
    have hK : a-6+5=a-1 := by omega
    have hchild := (r14_residual_induction G hc no14 base0 base1 (a-6)).1 F hFN hFH
      (by simpa only [hK] using hBF) (by omega)
    rw [hK] at hchild
    omega
  · have hh : 15 ≤ G.deg H v := by omega
    have he := G.cross_ge_of_deg H H 15 (fun x hx => Nat.le_trans hh (hmin x hx))
    change (H.length : Int)*15 ≤ G.edges2 H at he
    unfold Graph.pot at hP
    omega

end

#print axioms r14_residual_induction
#print axioms r14_no_large_core
end EG617Higher
