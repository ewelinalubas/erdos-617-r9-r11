import Erdos617_R13_R16_Etap13
namespace EG617F64
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical EG617Min14

theorem opp_ind_of_clique {V : Type} [DecidableEq V] (G : Graph V)
    {K : List V} (hK : Clique G K) : (opposite G).Ind K := by
  refine ⟨hK.1,?_⟩
  intro x hx y hy
  by_cases h : x=y
  · subst y; exact (opposite G).loopless x
  · simp [opposite,h,hK.2 x hx y hy h]

theorem Center.leaf_ext {G : Graph (Fin 170)} {S C F : List (Fin 170)} (h : Center G S C F)
    {z : Fin 170} (hz : z∈C) :
    (opposite G).deg C z≤G.deg F z := by
  have hc := complement_degree G h.cn hz
  have hm := h.smin z (h.cs hz)
  have he := deg_split G h.p z
  have hl := h.cl
  omega

theorem Center.hub_pair_bound {G : Graph (Fin 170)} {S C F K : List (Fin 170)}
    (h : Center G S C F) (cap : G.edges2 C≤158) (hk : Clique G K) (hkL : K.length=12)
    {p q v : Fin 170} (hn : (K++[p,q]).Nodup) (hs : K++[p,q]~C)
    (hv : v∈K) (hIso : ∀ z∈C, (opposite G).adj v z=false) :
    G.deg F p+G.deg [p,q] p≤11 := by
  let L := opposite G
  have hN := List.nodup_append.mp hn
  have hpqN : p≠q := by simpa using hN.2.1
  have hpK : p∉K := fun hp => hN.2.2 p hp p (by simp) rfl
  have hqK : q∉K := fun hq => hN.2.2 q hq q (by simp) rfl
  have hpC : p∈C := hs.mem_iff.mp (by simp)
  have hqC : q∈C := hs.mem_iff.mp (by simp)
  have hKC : K⊆C := fun _ hz => hs.mem_iff.mp (List.mem_append.mpr (Or.inl hz))
  have hInd : L.Ind K := opp_ind_of_clique G hk
  have leaf {u : Fin 170} (hu : u∈C) (hUK : u∉K) : ∃ z∈K, L.adj u z=true := by
    apply Classical.byContradiction
    intro hn
    have H : ∀ z∈K, L.adj u z=false := by
      intro z hz
      cases he : L.adj u z
      · rfl
      · exact False.elim (hn ⟨z,hz,he⟩)
    exact h.cn13 (u::K) (by simpa using And.intro hu hKC) (L.ind_cons hInd hUK H) (by simp [hkL])
  have matchB {z w : Fin 170} (hz : z∈K) (hw : w∈K) (hzw : z≠w)
      (hpz : L.adj p z=true) (hqw : L.adj q w=true) : G.cross [p,z] F≤12 := by
    have h1 : p≠z := fun he => hpK (he ▸ hz)
    have h2 : p≠w := fun he => hpK (he ▸ hw)
    have h3 : q≠z := fun he => hqK (he ▸ hz)
    have h4 : q≠w := fun he => hqK (he ▸ hw)
    have hN4 : [p,z,q,w].Nodup := by simp [h1,h2,hpqN,Ne.symm h3,hzw,h4]
    exact (h.match_bounds hN4
      (by simpa using And.intro hpC (And.intro (hKC hz) (And.intro hqC (hKC hw))))
      (opp_split G hpz).2 (opp_split G hqw).2).1
  by_cases hpq : G.adj p q=false
  · obtain ⟨z,hz,hpz⟩ := leaf hpC hpK
    obtain ⟨w,hw,hqw⟩ := leaf hqC hqK
    have hpqL : L.adj p q=true := by simp [L,opposite,hpqN,hpq]
    have hnzw : z≠w := by
      intro e
      subst w
      exact h.tf p hpC q hqC z (hKC hz) hpqL hpz hqw
    have he := matchB hz hw hnzw hpz hqw
    have hzL : L.adj z p=true := (L.symm _ _).trans hpz
    have hh := deg_pos L hpC hzL
    have hh' := h.leaf_ext (hKC hz)
    change L.deg C z≤G.deg F z at hh'
    have h1 : G.deg [p,q] p=0 := by simp [Graph.deg,G.loopless,hpq]
    simp [Graph.cross] at he
    omega
  · have hpq' : G.adj p q=true := by cases he : G.adj p q <;> simp_all
    have hpL : L.adj p q=false := by simp [L,opposite,hpq']
    have hqL : L.adj q p=false := (L.symm _ _).trans hpL
    have h1 : G.deg [p,q] p=1 := by simp [Graph.deg,G.loopless,hpq']
    have h2 : L.edges2 [p,q]=0 := edges2_ind L (ind_pair L hpqN hpL)
    have he := edges2_partition L hs
    rw [edges2_ind L hInd,h2,L.cross_sym K [p,q]] at he
    have hE := h.lo
    change 24≤L.edges2 C at hE
    have hCcount : 12≤L.deg K p+L.deg K q := by
      simp [Graph.cross] at he
      omega
    let W := K.filter (fun z => L.adj p z || L.adj q z)
    have hWle : W.length≤11 := by
      have hvp : L.adj p v=false := (L.symm _ _).trans (hIso p hpC)
      have hvq : L.adj q v=false := (L.symm _ _).trans (hIso q hqC)
      have hsub : W⊆K.erase v := by
        intro z hz
        obtain ⟨hzK,he⟩ := List.mem_filter.mp hz
        have hne : z≠v := by intro h; subst z; simp [hvp,hvq] at he
        exact (List.mem_erase_of_ne hne).mpr hzK
      have hh := ((List.filter_sublist ..).nodup hk.1).length_le_of_subset hsub
      rw [List.length_erase_of_mem hv,hkL] at hh
      exact hh
    let J := K.filter (fun z => L.adj p z && L.adj q z)
    have hh := filter_or_and K (L.adj p) (L.adj q)
    change L.deg K p+L.deg K q=W.length+J.length at hh
    have hJL : 0<J.length := by omega
    obtain ⟨z,hzj⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hJL)
    have hz : z∈K := (List.mem_filter.mp hzj).1
    have hpz : L.adj p z=true := by
      have hh := (List.mem_filter.mp hzj).2
      cases e : L.adj p z <;> simp_all
    have hqz : L.adj q z=true := by
      have hh := (List.mem_filter.mp hzj).2
      cases e : L.adj q z <;> simp_all
    have other : ∃ w∈K, z≠w ∧ L.adj q w=true := by
      apply Classical.byContradiction
      intro hno
      have hsub : K.filter (L.adj q)⊆[z] := by
        intro w hw
        obtain ⟨hwK,he⟩ := List.mem_filter.mp hw
        by_cases he' : w=z
        · simp [he']
        · exact False.elim (hno ⟨w,hwK,Ne.symm he',he⟩)
      have hq1 : L.deg K q≤1 := ((List.filter_sublist ..).nodup hk.1).length_le_of_subset hsub
      have hqSp := deg_split L hs q
      have hq0 : L.deg [p,q] q=0 := by simp [Graph.deg,L.loopless,hqL]
      have hqC1 : L.deg C q≤1 := by omega
      have hz0 : L.deg K z=0 := by
        have hEmpty : K.filter (L.adj z)=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
          obtain ⟨hxK,hzx⟩ := List.mem_filter.mp hx
          rw [hInd.2 z hz x hxK] at hzx
          contradiction)
        simp [Graph.deg,hEmpty]
      have hzSp := deg_split L hs z
      have hz2 : L.deg [p,q] z≤2 := (List.filter_sublist ..).length_le
      have hzC2 : L.deg C z≤2 := by omega
      have hne : q≠z := fun he => hqK (he ▸ hz)
      have hl := h.gap q hqC z (hKC hz) hne (opp_split G hqz).2
      have hu := h.ext_budget cap (I := [q,z]) (by simp [hne])
        (by simpa using And.intro hqC (hKC hz))
      change G.cross [q,z] F≤L.cross [q,z] C+7 at hu
      simp [Graph.cross] at hu hl
      omega
    obtain ⟨w,hw,hnzw,hqw⟩ := other
    have hM := matchB hz hw hnzw hpz hqw
    have hzL : L.adj z p=true := (L.symm _ _).trans hpz
    have hzL' : L.adj z q=true := (L.symm _ _).trans hqz
    have h2 := deg_two L hpC hqC hpqN hzL hzL'
    have h2' := h.leaf_ext (hKC hz)
    change L.deg C z≤G.deg F z at h2'
    simp [Graph.cross] at hM
    omega

#print axioms Center.hub_pair_bound

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem hub_bound_of_bad {H S : List (Fin 170)} (b : Bad64 (colorGraph c hs i) H S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    HubBound (colorGraph c hs i) S ((colorGraph c hs i).closed S v) := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  let L := opposite G
  have h := center_of_bad hs hb i b hv hd
  change Center G S C F at h
  have hCL := h.cl
  have cap := color_tur_cap hs hb i h.cn 1
  change G.edges2 C≤_ at cap
  rw [hCL] at cap
  have hCap : G.edges2 C≤158 := by omega
  have hvC : v∈C := by simp [C,Graph.closed,hv]
  have hIso : ∀ z∈C, L.adj v z=false := by
    intro z hz
    by_cases he : z=v
    · subst z; exact L.loopless v
    · have h' := (List.mem_filter.mp hz).2
      have hh : G.adj v z=true := by simpa [C,Graph.closed,he] using h'
      simp [L,opposite,hh]
  intro K hKC hK hKL p hp hpK
  change K⊆C at hKC
  change p∈C at hp
  change G.deg (diff S K) p≤11
  have hvK : v∈K := by
    by_cases hvK : v∈K
    · exact hvK
    · exfalso
      exact h.cn13 (v::K) (by simpa using And.intro hvC hKC)
        (L.ind_cons (opp_ind_of_clique G hK) hvK (fun z hz => hIso z (hKC hz))) (by simp [hKL])
  let W := diff C K
  have hWL := diff_len h.cn hK.1 hKC
  change W.length+K.length=C.length at hWL
  have hW2 : W.length=2 := by omega
  have hpW : p∈W := List.mem_filter.mpr ⟨hp,by simp [hpK]⟩
  let W' := W.erase p
  have hW'L : W'.length=1 := by rw [List.length_erase_of_mem hpW,hW2]
  obtain ⟨q,hq⟩ : ∃ q, W'=[q] := by
    cases he : W' with
    | nil => simp [he] at hW'L
    | cons q R =>
      have e : R=[] := List.length_eq_zero_iff.mp
        (by simp only [he,List.length_cons] at hW'L; omega)
      exact ⟨q,by simp [e]⟩
  have hPair : [p,q]~W := by
    have hh := List.perm_cons_erase hpW
    change W~p::W' at hh
    rw [hq] at hh
    exact hh.symm
  have hs : K++[p,q]~C :=
    ((List.Perm.append_left K hPair).trans List.perm_append_comm).trans (diff_perm h.cn hK.1 hKC)
  have hn := hs.nodup_iff.mpr h.cn
  have hBound := h.hub_pair_bound hCap hK hKL hn hs hvK hIso
  have hSub : diff S K⊆[p,q]++F := by
    intro z hz
    obtain ⟨hzS,hzK⟩ := List.mem_filter.mp hz
    have hzK' : z∉K := by simpa using hzK
    rcases List.mem_append.mp (h.p.mem_iff.mpr hzS) with hzC|hzF
    · rcases List.mem_append.mp (hs.mem_iff.mpr hzC) with hzK|hzQ
      · exact False.elim (hzK' hzK)
      · exact List.mem_append.mpr (Or.inl hzQ)
    · exact List.mem_append.mpr (Or.inr hzF)
  have hDeg := deg_mono G (x := p) ((List.filter_sublist ..).nodup b.nd) hSub
  change G.deg (diff S K) p≤G.deg ([p,q]++F) p at hDeg
  rw [G.deg_append] at hDeg
  omega

include hb in
theorem residue64_lower87 {H S : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hL : S.length=64)
    (hB : (colorGraph c hs i).Bound S 5)
    (hmin : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    87≤(colorGraph c hs i).pot 13 S 5 := by
  let G := colorGraph c hs i
  by_cases h : 87≤G.pot 13 S 5
  · exact h
  · exfalso
    have hPar := pot_r13_parity G (b := 5) (d := 1) (S := S) (by simp [hL])
    have hP : G.pot 13 S 5≤85 := by omega
    let b : Bad64 G H S := ⟨hc,hn,hSH,hL,hB,hmin,hP⟩
    exact bad64_impossible_of_hub_bound hs hb i b hv hd (fun u hu hu' => hub_bound_of_bad hs hb i b hu hu')

#print axioms hub_bound_of_bad
#print axioms residue64_lower87

include hb in
theorem core79_min14_center_cost {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x)
    {v : Fin 170} (hv : v∈H) (hd : (colorGraph c hs i).deg H v=14) :
    let G := colorGraph c hs i
    let F := G.outside H [v]
    87≤G.pot 13 F 5 ∧ G.edges2 H-G.edges2 F≤276 ∧
      (∀ z∈F, G.deg F z=12 → G.edges2 H-G.edges2 F≤268) := by
  let G := colorGraph c hs i
  let F := G.outside H [v]
  obtain ⟨hFL,hBF,_,⟨z,hz,hzD,hmin⟩,h12,_⟩ :=
    core79_min14_residue64 hs hb i hc hP hm hv hd
  change F.length=64 at hFL
  change G.Bound F 5 at hBF
  change z∈F at hz
  change G.deg F z=12 ∨ G.deg F z=13 at hzD
  change (∀ x∈F, G.deg F z≤G.deg F x) at hmin
  change (∀ x∈F, G.deg F x=12 → 95≤G.pot 13 F 5) at h12
  have hL : H.length=79 := G.min_length hc
  change G.pot 13 H 6≤157 at hP
  have hlo : 87≤G.pot 13 F 5 := by
    rcases hzD with he|he
    · have hh := h12 z hz he
      omega
    · have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
      have hFH : F⊆H := fun _ h => (G.outside_mem.mp h).1
      exact residue64_lower87 hs hb i hc hFN hFH hFL hBF
        (fun x hx => Nat.le_trans (Nat.le_of_eq he.symm) (hmin x hx)) hz he
  change 87≤G.pot 13 F 5 ∧ G.edges2 H-G.edges2 F≤276 ∧
    (∀ z∈F, G.deg F z=12 → G.edges2 H-G.edges2 F≤268)
  refine ⟨hlo,?_,?_⟩
  · unfold Graph.pot at hlo hP
    omega
  · intro z hz hdz
    have hh := h12 z hz hdz
    unfold Graph.pot at hh hP
    omega

theorem core79_sparse_regular {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    let X := H.filter (fun z => 14 < G.deg H z)
    ∃ v∈H, G.deg H v=14 ∧ G.deg X v≤2 := by
  let G := colorGraph c hs i
  let X := H.filter (fun z => 14 < G.deg H z)
  let T := H.filter (fun z => !(decide (14 < G.deg H z)))
  have hp : X++T~H := List.filter_append_perm (fun z => decide (14<G.deg H z)) H
  have hL : H.length=79 := G.min_length hc
  have hXL := hp.length_eq
  simp only [List.length_append] at hXL
  have hXS : X⊆H := (List.filter_sublist ..).subset
  have hTS : T⊆H := (List.filter_sublist ..).subset
  have hX15 : ∀ z∈X, 15≤G.deg H z := fun z hz => by
    have hh := (List.mem_filter.mp hz).2
    have hh' : 14<G.deg H z := by simpa using hh
    omega
  have hT14 : ∀ z∈T, G.deg H z=14 := fun z hz => by
    have h1 := (List.mem_filter.mp hz).2
    have h2 := hm z (hTS hz)
    change 14≤G.deg H z at h2
    have h3 : G.deg H z≤14 := by simpa using h1
    omega
  have hXE := G.cross_ge_of_deg X H 15 hX15
  have hTE := G.cross_ge_of_deg T H 14 (fun z hz => Nat.le_of_eq (hT14 z hz).symm)
  have he := G.cross_perm_left hp H
  rw [G.cross_append_left] at he
  change G.cross X H+G.cross T H=G.edges2 H at he
  have hCap : G.edges2 H≤1118 := by
    change G.pot 13 H 6≤157 at hP
    unfold Graph.pot at hP
    omega
  have hX12 : X.length≤12 := by omega
  have hT67 : 67≤T.length := by omega
  have hXT : G.cross T X≤180 := by
    have hh := G.cross_perm_left hp X
    rw [G.cross_append_left,G.cross_sym H X] at hh
    have h0 := G.cross_nonneg X X
    omega
  have hex : ∃ v∈T, G.deg X v≤2 := by
    apply Classical.byContradiction
    intro hn
    have hT3 (z : Fin 170) (hz : z∈T) : 3≤G.deg X z := by
      by_cases h : G.deg X z≤2
      · exact False.elim (hn ⟨z,hz,h⟩)
      · omega
    have hh := G.cross_ge_of_deg T X 3 hT3
    omega
  obtain ⟨v,hv,hd⟩ := hex
  exact ⟨v,hTS hv,hT14 v hv,hd⟩

#print axioms core79_min14_center_cost
#print axioms core79_sparse_regular

include hb in
theorem core79_regular_open_neighborhood {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    ∃ v∈H, G.deg H v=14 ∧
      let J := H.filter (fun z => G.adj v z && G.deg H z==14)
      J.Nodup ∧ 12≤J.length ∧ J.length≤14 ∧
        (J.length : Int)*((J.length : Int)-1)-66≤G.edges2 J ∧
        ∀ x∈J, ∀ y∈J, x≠y → G.adj x y=false →
          (J.filter (fun z => G.adj x z && G.adj y z)).length≤1 := by
  let G := colorGraph c hs i
  obtain ⟨v,hv,hd,hx⟩ := core79_sparse_regular hs i hc hP hm
  let X := H.filter (fun z => 14 < G.deg H z)
  change G.deg X v≤2 at hx
  change G.deg H v=14 at hd
  let C := G.closed H v
  let F := G.outside H [v]
  let J := H.filter (fun z => G.adj v z && G.deg H z==14)
  have hJ (z : Fin 170) : z∈J ↔ z∈H ∧ G.adj v z=true ∧ G.deg H z=14 := by simp [J]
  have hJN : J.Nodup := (List.filter_sublist ..).nodup hc.1
  have hJC : J⊆C := fun z hz => by
    obtain ⟨h1,h2,_⟩ := (hJ z).mp hz
    exact List.mem_filter.mpr ⟨h1,by simp [h2]⟩
  let N := H.filter (G.adj v)
  have hNL : N.length=14 := hd
  have hSplit := (List.filter_append_perm (fun z => G.deg H z==14) N).length_eq
  simp only [List.length_append] at hSplit
  have hS : N.filter (fun z => G.deg H z==14)=J := by simp [N,J,List.filter_filter,Bool.and_comm]
  rw [hS] at hSplit
  have hEq : N.filter (fun z => !(G.deg H z==14))=X.filter (G.adj v) := by
    simp only [N,X,List.filter_filter]
    apply List.filter_congr
    intro z hz
    have hh := hm z hz
    change 14≤G.deg H z at hh
    by_cases h : G.deg H z=14
    · simp [h]
    · have h' : 14<G.deg H z := by omega
      simp [h,h']
  rw [hEq] at hSplit
  change J.length+G.deg X v=N.length at hSplit
  have hCL : C.length=15 := (G.closed_length hc.1 hv).trans (by rw [hd])
  have hp : C++F~H := G.closed_perm H v
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hc.1)
  have hCut := G.removed_exact H C F hp
  have hCross := G.cross_ge_of_deg C H 14 (fun z hz => hm z ((List.mem_filter.mp hz).1))
  have hLoss := (core79_min14_center_cost hs hb i hc hP hm hv hd).2.1
  change G.edges2 H-G.edges2 F≤276 at hLoss
  have hC144 : 144≤G.edges2 C := by rw [hCL] at hCross; omega
  have hComp := complement_edges G hN.1
  rw [hCL] at hComp
  have hE := edges2_mono (opposite G) hJN hN.1 hJC
  have hCompJ := complement_edges G hJN
  have hJE : (J.length : Int)*((J.length : Int)-1)-66≤G.edges2 J := by omega
  refine ⟨v,hv,hd,hJN,?_,?_,hJE,?_⟩
  · change 12≤J.length; omega
  · change J.length≤14; omega
  intro x hx y hy hxy h0
  have hxD := (hJ x).mp hx
  have hyD := (hJ y).mp hy
  have hB := (core79_min14_pair hs hb i hc hP hm hxD.1 hyD.1 hxy h0).2
  change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
    (G.deg H x : Int)+G.deg H y-26 at hB
  have hx14 : G.deg H x=14 := hxD.2.2
  have hy14 : G.deg H y=14 := hyD.2.2
  rw [hx14,hy14] at hB
  let Q := J.filter (fun z => G.adj x z && G.adj y z)
  have hQn : Q.Nodup := (List.filter_sublist ..).nodup hJN
  have hvQ : v∉Q := by
    intro h
    have h' := (hJ v).mp (List.mem_filter.mp h).1
    rw [G.loopless] at h'
    exact Bool.noConfusion h'.2.1
  have hSub : v::Q⊆H.filter (fun z => G.adj x z && G.adj y z) := by
    intro z hz
    rcases List.mem_cons.mp hz with he|hz'
    · subst z
      refine List.mem_filter.mpr ⟨hv,?_⟩
      have h1 := (G.symm x v).trans hxD.2.1
      have h2 := (G.symm y v).trans hyD.2.1
      rw [h1,h2]
      rfl
    · obtain ⟨h1,h2⟩ := List.mem_filter.mp hz'
      exact List.mem_filter.mpr ⟨((hJ z).mp h1).1,h2⟩
  have hLl := (List.nodup_cons.mpr ⟨hvQ,hQn⟩).length_le_of_subset hSub
  change Q.length+1≤_ at hLl
  change Q.length≤1
  omega

#print axioms core79_regular_open_neighborhood

section RegularNeighborhood
variable {V : Type} [DecidableEq V] (G : Graph V)

def FewCommon (J : List V) : Prop :=
  ∀ x∈J, ∀ y∈J, x≠y → G.adj x y=false →
    (J.filter (fun z => G.adj x z && G.adj y z)).length≤1

theorem neighborhood_internal_degree_le_two {J : List V} (hn : J.Nodup)
    (hCommon : FewCommon G J)
    (hNo : ∀ K : List V, K⊆J → Clique G K → K.length=5 → False)
    {u : V} (hu : u∈J) :
    ∀ w∈J.filter (G.adj u), G.deg (J.filter (G.adj u)) w≤2 := by
  let N := J.filter (G.adj u)
  intro w hw
  change w∈N at hw
  let M := G.closed N w
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hMn : M.Nodup := (List.filter_sublist ..).nodup hNn
  have hMsub : M⊆N := (List.filter_sublist ..).subset
  have hNS : N⊆J := (List.filter_sublist ..).subset
  have hwu : u≠w := by
    intro he
    subst w
    have hh := (List.mem_filter.mp hw).2
    rw [G.loopless] at hh
    contradiction
  have huN : u∉N := by
    intro h
    have hh := (List.mem_filter.mp h).2
    rw [G.loopless] at hh
    contradiction
  have hCommon2 {x y : V} (hx : x∈M) (hy : y∈M) (hxy : x≠y) : G.adj x y=true := by
    by_cases h : x=w
    · subst x
      have hh := (List.mem_filter.mp hy).2
      simpa [Graph.closed,Ne.symm hxy] using hh
    by_cases h' : y=w
    · subst y
      have hh := (List.mem_filter.mp hx).2
      have h' : G.adj w x=true := by simpa [Graph.closed,hxy] using hh
      exact (G.symm _ _).trans h'
    cases he : G.adj x y
    · exfalso
      let Q := J.filter (fun z => G.adj x z && G.adj y z)
      have hQ : Q.length≤1 :=
        hCommon x (hNS (hMsub hx)) y (hNS (hMsub hy)) hxy he
      have hU : u∈Q := by
        have h1 := (G.symm x u).trans (List.mem_filter.mp (hMsub hx)).2
        have h2 := (G.symm y u).trans (List.mem_filter.mp (hMsub hy)).2
        exact List.mem_filter.mpr ⟨hu,by rw [h1,h2]; rfl⟩
      have hW : w∈Q := by
        have h1 : G.adj w x=true := by simpa [Graph.closed,h] using (List.mem_filter.mp hx).2
        have h2 : G.adj w y=true := by simpa [Graph.closed,h'] using (List.mem_filter.mp hy).2
        have h1' := (G.symm x w).trans h1
        have h2' := (G.symm y w).trans h2
        exact List.mem_filter.mpr ⟨hNS hw,by rw [h1',h2']; rfl⟩
      have hh := (show [u,w].Nodup from by simp [hwu]).length_le_of_subset
        (show [u,w]⊆Q from by simpa using And.intro hU hW)
      change 2≤Q.length at hh
      omega
    · rfl
  have hBig : Clique G (u::M) := ⟨List.nodup_cons.mpr ⟨fun h => huN (hMsub h),hMn⟩,
    fun x hx y hy he => by
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        rcases List.mem_cons.mp hy with hy|hy
        · exact False.elim (he hy.symm)
        · exact (List.mem_filter.mp (hMsub hy)).2
      · rcases List.mem_cons.mp hy with hy|hy
        · subst y
          exact (G.symm _ _).trans (List.mem_filter.mp (hMsub hx)).2
        · exact hCommon2 hx hy he⟩
  have hSub : u::M⊆J := fun x hx => (List.mem_cons.mp hx).elim
    (fun h => h.symm ▸ hu) (fun h => hNS (hMsub h))
  have hLen : M.length=G.deg N w+1 := G.closed_length hNn hw
  change G.deg N w≤2
  by_cases hh : G.deg N w≤2
  · exact hh
  · exfalso
    let K := (u::M).take 5
    have hKsub : K⊆u::M := List.take_subset ..
    have hKlen : K.length=5 := by
      have h5 : 5≤(u::M).length := by simp only [List.length_cons]; omega
      change ((u::M).take 5).length=5
      rw [List.length_take,Nat.min_eq_left h5]
    exact hNo K (fun _ hx => hSub (hKsub hx)) ⟨(List.take_sublist ..).nodup hBig.1,
      fun x hx y hy => hBig.2 x (hKsub hx) y (hKsub hy)⟩ hKlen

end RegularNeighborhood
#print axioms neighborhood_internal_degree_le_two

end EG617F64
