import Erdos617_R13_R16_Etap16
namespace EG617F51Strong
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical EG617Min14 EG617F64 EG617Regular6

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

structure Low51 (G : Graph (Fin 170)) (S : List (Fin 170)) : Prop where
  nodup : S.Nodup
  size : S.length=51
  indep : G.Bound S 4
  noclique : ∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False
  min : ∀ x∈S, 13≤G.deg S x
  budget : G.pot 13 S 4≤77

include hb in
theorem low_center_constraints {S : List (Fin 170)} (hS : Low51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    let G := colorGraph c hs i
    let C := G.closed S v
    let F := G.outside S [v]
    C.Nodup ∧ C.length=14 ∧
    (∀ I : List (Fin 170), I.Nodup → I⊆C →
      2*G.cross I F + G.edges2 I - (I.length : Int)*((I.length : Int)-1) ≤ 52) ∧
    (∀ I : List (Fin 170), G.Ind I → I⊆C →
      (I.length=2 → 12≤G.cross I F) ∧ (I.length=3 → 25≤G.cross I F) ∧
      (I.length=4 → 37≤G.cross I F)) := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F~S := G.closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ h => (G.outside_mem.mp h).1
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hS.nodup)
  have hCL : C.length=14 := (G.closed_length hS.nodup hv).trans (by rw [hd])
  have hFL : F.length=37 := by
    have hh := hp.length_eq
    have hL := hS.size
    simp only [List.length_append] at hh
    omega
  have hBF : G.Bound F 3 := G.outside_bound hS.indep (G.ind_single v) (by simpa using hv)
  have hLo := residue37_lower hs hb i hN.2.1 hFL hBF
    (fun K hKF => hS.noclique K (fun _ hz => hFS (hKF hz)))
  change 24≤G.pot 13 F 3 at hLo
  have hh := hS.budget
  change G.pot 13 S 4≤77 at hh
  unfold Graph.pot at hh hLo
  have hS51 := hS.size
  have hLoss : G.edges2 S-G.edges2 F≤234 := by omega
  have hmin : ∀ x∈C, C.length-1≤G.deg S x := fun x hx => by rw [hCL]; exact hS.min x (hCS hx)
  refine ⟨hN.1,hCL,?_,?_⟩
  · intro I hI hIC
    have hh := cut_cost G hp hN.1 hI hIC hmin (by omega)
    rw [hCL] at hh
    change 2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤52
    omega
  · intro I hI hIC
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
    have hTS : T⊆S := fun _ h => hFS (G.outside_mem.mp h).1
    have hT : T⊆G.outside S I := fun _ h => by
      obtain ⟨h1,h2,h3⟩ := G.outside_mem.mp h
      exact G.outside_mem.mpr ⟨hFS h1,h2,h3⟩
    have hBT := G.bound_mono (G.outside_bound hS.indep hI (fun _ hx => hCS (hIC hx))) hT
    have hdis : ∀ z∈F, z∉I := fun z hz hh => hN.2.2 z (hIC hh) z hz rfl
    refine ⟨?_,?_,?_⟩
    · intro hI2
      have hB : G.Bound T 2 := by rw [hI2] at hBT; exact hBT
      have h25 : T.length≤25 := by
        by_cases h : T.length≤25
        · exact h
        · exfalso
          let Q := T.take 26
          have hQT : Q⊆T := List.take_subset ..
          have hQN : Q.Nodup := (List.take_sublist ..).nodup hTN
          have hQL : Q.length=26 := by simp [Q,Nat.min_eq_left (show 26≤T.length by omega)]
          exact no26_of_balanced hs hb i hQN hQL (G.bound_mono hB hQT)
            (fun K hK => hS.noclique K (fun _ hz => hTS (hQT (hK hz))))
      have hh := cut_domination_simple G hdis h25
      rw [hFL] at hh
      exact hh
    · intro hI3
      have hB : G.Bound T 1 := by rw [hI3] at hBT; exact hBT
      have h12 := clique_len_le12 G (bound_one_clique G hTN hB) hTS hS.noclique
      have hh := cut_domination_simple G hdis h12
      rw [hFL] at hh
      exact hh
    · intro hI4
      have hB : G.Bound T 0 := by rw [hI4] at hBT; exact hBT
      have hzero : T.length≤0 := by
        cases ht : T with
        | nil => simp
        | cons z zs =>
          have hz : z∈T := by simp [ht]
          have hh := hB [z] (by simpa using hz) (G.ind_single z)
          simp at hh
      have hh := cut_domination_simple G hdis hzero
      rw [hFL] at hh
      exact hh
include hb in
theorem low_center_no_three_gaps_trianglefree {S : List (Fin 170)} (hS : Low51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {a b p q x y : Fin 170}
    (hn : [a,b,p,q,x,y].Nodup) (hC : [a,b,p,q,x,y]⊆(colorGraph c hs i).closed S v)
    (h1 : (colorGraph c hs i).adj a b=false)
    (htri : ¬∃ I : List (Fin 170), I⊆(colorGraph c hs i).closed S v ∧ I.length=3 ∧ (colorGraph c hs i).Ind I)
    (h2 : (colorGraph c hs i).adj p q=false) (h3 : (colorGraph c hs i).adj x y=false) : False := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  let A := [a,b]
  let B := [p,q]
  let D := [x,y]
  let U := A++B++D
  have hUn : U.Nodup := hn
  have hUC : U⊆C := hC
  have hUL : U.length=6 := rfl
  have hAB : A++B⊆U := List.subset_append_left _ _
  have hAD : A++D⊆U := by simp [A,B,D,U]
  have hBD : B++D⊆U := by simp [A,B,D,U]
  have hAU : A⊆U := fun _ hz => hAB (List.mem_append.mpr (Or.inl hz))
  have hBU : B⊆U := fun _ hz => hAB (List.mem_append.mpr (Or.inr hz))
  have hDU : D⊆U := List.subset_append_right _ _
  have hN : (A++B).Nodup ∧ (A++D).Nodup ∧ (B++D).Nodup := by
    change [a,b,p,q].Nodup ∧ [a,b,x,y].Nodup ∧ [p,q,x,y].Nodup
    simp at hn ⊢
    grind
  have hABne : a≠b ∧ p≠q ∧ x≠y := by simp at hn; grind
  have hIA := ind_pair G hABne.1 h1
  have hIB := ind_pair G hABne.2.1 h2
  have hID := ind_pair G hABne.2.2 h3
  obtain ⟨_,_,hcut,hdom⟩ := low_center_constraints hs hb i hS hv hd
  change (∀ I : List (Fin 170), I.Nodup→I⊆C→
    2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤52) at hcut
  change (∀ I : List (Fin 170), G.Ind I→I⊆C→
    (I.length=2→12≤G.cross I F) ∧ (I.length=3→25≤G.cross I F) ∧
    (I.length=4→37≤G.cross I F)) at hdom
  have hX1 := (hdom A hIA (fun _ hz => hUC (hAU hz))).1 rfl
  have hX2 := (hdom B hIB (fun _ hz => hUC (hBU hz))).1 rfl
  have hX3 := (hdom D hID (fun _ hz => hUC (hDU hz))).1 rfl
  have hcu := hcut U hUn hUC
  rw [hUL] at hcu
  change 2*G.cross (A++B++D) F+G.edges2 U-30≤52 at hcu
  rw [G.cross_append_left,G.cross_append_left] at hcu
  have h12 := pair_cross_of_no_triple G hN.1 (fun _ hz => hUC (hAB hz)) h1 h2 htri
  have h13 := pair_cross_of_no_triple G hN.2.1 (fun _ hz => hUC (hAD hz)) h1 h3 htri
  have h23 := pair_cross_of_no_triple G hN.2.2 (fun _ hz => hUC (hBD hz)) h2 h3 htri
  change 2≤G.cross A B at h12
  change 2≤G.cross A D at h13
  change 2≤G.cross B D at h23
  have hE := edges2_three_parts G A B D
  change G.edges2 U=_ at hE
  rw [show G.edges2 A=0 from edges2_ind G hIA,show G.edges2 B=0 from edges2_ind G hIB,
    show G.edges2 D=0 from edges2_ind G hID] at hE
  omega

include hb in
theorem low_center_trianglefree_has_k12 {S : List (Fin 170)}
    (hS : Low51 (colorGraph c hs i) S) {v : Fin 170} (hv : v∈S)
    (hd : (colorGraph c hs i).deg S v=13)
    (ht : TriangleFreeOn (opposite (colorGraph c hs i)) ((colorGraph c hs i).closed S v)) :
    ∃ K : List (Fin 170), K⊆(colorGraph c hs i).closed S v ∧
      K.length=12 ∧ Clique (colorGraph c hs i) K ∧ v∈K := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let L := opposite G
  have hn : C.Nodup := (List.filter_sublist ..).nodup hS.nodup
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCL : C.length=14 := (G.closed_length hS.nodup hv).trans (by rw [hd])
  have hcap := color_tur_cap hs hb i hn 1
  change G.edges2 C ≤ _ at hcap
  rw [hCL] at hcap
  have hc := complement_edges G hn
  change G.edges2 C+L.edges2 C=_ at hc
  rw [hCL] at hc
  have hE : 24≤L.edges2 C := by omega
  have hNo : NoInd13 L C := noInd13_of_noClique G hCS hS.noclique
  obtain ⟨a,b,p,q,hN,hC,hab,hpq⟩ := disjoint_edges_14 L hn hCL hNo (by omega)
  have htri : ¬∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I := by
    rintro ⟨I,hIC,hIL,hI⟩
    obtain ⟨x,y,z,hr⟩ : ∃ x y z, I=[x,y,z] := by
      cases I with
      | nil => simp at hIL
      | cons x I =>
        cases I with
        | nil => simp at hIL
        | cons y I =>
          cases I with
          | nil => simp at hIL
          | cons z I =>
            have e : I=[] := List.length_eq_zero_iff.mp
              (by simp only [List.length_cons] at hIL; omega)
            exact ⟨x,y,z,by simp [e]⟩
    subst I
    have hN : x≠y ∧ x≠z ∧ y≠z := by have h' := hI.1; simp at h'; grind
    have hAdj {u w : Fin 170} (hu : u∈[x,y,z]) (hw : w∈[x,y,z]) (he : u≠w) :
        L.adj u w=true := by simp [L,opposite,he,hI.2 u hu w hw]
    exact ht x (hIC (by simp)) y (hIC (by simp)) z (hIC (by simp))
      (hAdj (by simp) (by simp) hN.1) (hAdj (by simp) (by simp) hN.2.1)
      (hAdj (by simp) (by simp) hN.2.2)
  have h3 : NoThreeGaps L C := by
    intro a b p q x y hn hu h1 h2 h3
    exact low_center_no_three_gaps_trianglefree hs hb i hS hv hd hn hu
      (opp_split G h1).2 htri (opp_split G h2).2 (opp_split G h3).2
  obtain ⟨w,hw,hdeg⟩ := trianglefree_high_degree_of_gaps L hn ht h3 hE hN hC hab hpq
  obtain ⟨Q,hQ,hCov⟩ := cover_two_of_high_degree L hn ht h3 hw hdeg
  let T := C.filter (fun x => !Q.contains x || x==v)
  have hTS : T⊆C := (List.filter_sublist ..).subset
  have hvC : v∈C := by simp [C,Graph.closed,hv]
  have hvT : v∈T := List.mem_filter.mpr ⟨hvC,by simp⟩
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
  have hT : L.Ind T := by
    refine ⟨hTn,?_⟩
    intro x hx y hy
    have hV (z : Fin 170) (hz : z∈C) : L.adj v z=false := by
      by_cases h : v=z
      · subst z; exact L.loopless v
      · have hh := (List.mem_filter.mp hz).2
        have ha : G.adj v z=true := by simpa [C,Graph.closed,Ne.symm h] using hh
        simp [L,opposite,ha]
    cases he : L.adj x y
    · rfl
    · exfalso
      have hh := hCov x (hTS hx) y (hTS hy) he
      rcases hh with hh|hh
      · have h := (List.mem_filter.mp hx).2
        have hEq : x=v := by simpa [List.contains_iff_mem,hh] using h
        subst x
        rw [hV y (hTS hy)] at he
        contradiction
      · have h := (List.mem_filter.mp hy).2
        have hEq : y=v := by simpa [List.contains_iff_mem,hh] using h
        subst y
        rw [L.symm x v,hV x (hTS hx)] at he
        contradiction
  have hK := red_clique_of_opposite G hT
  let W := C.filter Q.contains
  have hWL : W.length≤Q.length :=
    ((List.filter_sublist ..).nodup hn).length_le_of_subset
      (fun _ hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2)
  have hSplit := (List.filter_append_perm Q.contains C).length_eq
  simp only [List.length_append] at hSplit
  have hsub : C.filter (fun z => !Q.contains z) ⊆ T := fun _ hz => by
    obtain ⟨hm,hz'⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hm,by
      change (!Q.contains _ || _==v)=true
      rw [hz']
      rfl⟩
  have hll := ((List.filter_sublist ..).nodup hn).length_le_of_subset hsub
  change W.length+(C.filter (fun z => !Q.contains z)).length=C.length at hSplit
  have hTk := clique_len_le12 G hK (fun _ hx => hCS (hTS hx)) hS.noclique
  exact ⟨T,hTS,by omega,hK,hvT⟩

#print axioms low_center_trianglefree_has_k12

section General
variable {V : Type} [DecidableEq V] (G : Graph V)
omit [DecidableEq V] in
theorem low_clique_outside_triangle {C F T : List V}
    (hT : G.Ind T) (hTC : T⊆C) (hTL : T.length=3)
    (hcut : ∀ I : List V, I.Nodup → I⊆C →
      2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤52)
    (hdom : ∀ I : List V, G.Ind I → I⊆C →
      (I.length=2 → 12≤G.cross I F) ∧ (I.length=3 → 25≤G.cross I F) ∧
      (I.length=4 → 37≤G.cross I F))
    {x y : V} (hx : x∈C) (hy : y∈C) (hxy : x≠y) (hxT : x∉T) (hyT : y∉T) :
    G.adj x y=true := by
  cases h : G.adj x y
  · exfalso
    have hI := ind_pair G hxy h
    have hIC : [x,y]⊆C := by simpa using And.intro hx hy
    have hN : (T++[x,y]).Nodup := by
      refine List.nodup_append.mpr ⟨hT.1,hI.1,?_⟩
      intro a ha b hb' he
      subst a
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb'
      rcases hb' with rfl|rfl
      · exact hxT ha
      · exact hyT ha
    have hU : T++[x,y]⊆C := List.append_subset.mpr ⟨hTC,hIC⟩
    have hCut := hcut _ hN hU
    have hL : (T++[x,y]).length=5 := by simp [hTL]
    rw [hL,G.cross_append_left] at hCut
    have hPair := (hdom _ hI hIC).1 rfl
    have hTri := (hdom _ hT hTC).2.1 hTL
    have hE := G.cross_nonneg (T++[x,y]) (T++[x,y])
    change 0≤G.edges2 (T++[x,y]) at hE
    omega
  · rfl
end General

include hb in
theorem low_center_no_three_gaps {S : List (Fin 170)} (hS : Low51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {a b p q x y : Fin 170}
    (hn : [a,b,p,q,x,y].Nodup) (hC : [a,b,p,q,x,y]⊆(colorGraph c hs i).closed S v)
    (h1 : (colorGraph c hs i).adj a b=false)
    (h2 : (colorGraph c hs i).adj p q=false) (h3 : (colorGraph c hs i).adj x y=false) : False := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  let A := [a,b]
  let B := [p,q]
  let D := [x,y]
  let U := A++B++D
  have hUn : U.Nodup := hn
  have hUC : U⊆C := hC
  have hUL : U.length=6 := rfl
  have hAB : A++B⊆U := List.subset_append_left _ _
  have hAD : A++D⊆U := by simp [A,B,D,U]
  have hBD : B++D⊆U := by simp [A,B,D,U]
  have hAU : A⊆U := fun _ hz => hAB (List.mem_append.mpr (Or.inl hz))
  have hBU : B⊆U := fun _ hz => hAB (List.mem_append.mpr (Or.inr hz))
  have hDU : D⊆U := List.subset_append_right _ _
  have hN : (A++B).Nodup ∧ (A++D).Nodup ∧ (B++D).Nodup := by
    change [a,b,p,q].Nodup ∧ [a,b,x,y].Nodup ∧ [p,q,x,y].Nodup
    simp at hn ⊢
    grind
  have hABne : a≠b ∧ p≠q ∧ x≠y := by simp at hn; grind
  have hIA := ind_pair G hABne.1 h1
  have hIB := ind_pair G hABne.2.1 h2
  have hID := ind_pair G hABne.2.2 h3
  obtain ⟨_,_,hcut,hdom⟩ := low_center_constraints hs hb i hS hv hd
  change (∀ I : List (Fin 170), I.Nodup→I⊆C→
    2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤52) at hcut
  change (∀ I : List (Fin 170), G.Ind I→I⊆C→
    (I.length=2→12≤G.cross I F) ∧ (I.length=3→25≤G.cross I F) ∧
    (I.length=4→37≤G.cross I F)) at hdom
  have hX1 := (hdom A hIA (fun _ hz => hUC (hAU hz))).1 rfl
  have hX2 := (hdom B hIB (fun _ hz => hUC (hBU hz))).1 rfl
  have hX3 := (hdom D hID (fun _ hz => hUC (hDU hz))).1 rfl
  have hcu := hcut U hUn hUC
  rw [hUL] at hcu
  change 2*G.cross (A++B++D) F+G.edges2 U-30≤52 at hcu
  rw [G.cross_append_left,G.cross_append_left] at hcu

  have he : G.edges2 U≤10 := by omega
  by_cases hh : ∃ T : List (Fin 170), T⊆C ∧ T.length=3 ∧ G.Ind T
  · obtain ⟨T,hTC,hTL,hT⟩ := hh
    let J := U.filter T.contains
    let R := diff U J
    have hJU : J⊆U := (List.filter_sublist ..).subset
    have hJn : J.Nodup := (List.filter_sublist ..).nodup hUn
    have hJT : J⊆T := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
    have hJl := hJn.length_le_of_subset hJT
    have hRn : R.Nodup := (List.filter_sublist ..).nodup hUn
    have hRU : R⊆U := (List.filter_sublist ..).subset
    have hRL := diff_len hUn hJn hJU
    change R.length+J.length=U.length at hRL
    have jmem {w : Fin 170} : w∈J ↔ w∈U ∧ w∈T := by simp [J]
    have hRT : ∀ z∈R, z∉T := by
      intro z hz hzt
      have hh := (List.mem_filter.mp hz).2
      have hJ : z∈J := jmem.mpr ⟨hRU hz,hzt⟩
      simp [hJ] at hh
    have hK : Clique G R := ⟨hRn,fun s hs' t ht' hst =>
      low_clique_outside_triangle G hT hTC hTL hcut hdom
        (hUC (hRU hs')) (hUC (hRU ht')) hst (hRT s hs') (hRT t ht')⟩
    have hJT3 : J.length=3 := by
      have hit {s t : Fin 170} (hs : s∈U) (ht : t∈U) (hne : s≠t) (h0 : G.adj s t=false) :
          s∈J ∨ t∈J := by
        by_cases h : s∈J
        · exact Or.inl h
        by_cases h' : t∈J
        · exact Or.inr h'
        exfalso
        have h1 : s∉T := fun hh => h (jmem.mpr ⟨hs,hh⟩)
        have h2 : t∉T := fun hh => h' (jmem.mpr ⟨ht,hh⟩)
        have he := low_clique_outside_triangle G hT hTC hTL hcut hdom
          (hUC hs) (hUC ht) hne h1 h2
        rw [he] at h0
        contradiction
      have hA := hit (s := a) (t := b) (hAU (by simp [A])) (hAU (by simp [A])) hABne.1 h1
      have hB := hit (s := p) (t := q) (hBU (by simp [B])) (hBU (by simp [B])) hABne.2.1 h2
      have hD := hit (s := x) (t := y) (hDU (by simp [D])) (hDU (by simp [D])) hABne.2.2 h3
      have hNe : a≠p ∧ a≠q ∧ a≠x ∧ a≠y ∧ b≠p ∧ b≠q ∧ b≠x ∧ b≠y ∧
          p≠x ∧ p≠y ∧ q≠x ∧ q≠y := by simp at hn; grind
      have g {a b d : Fin 170} (ha : a∈J) (hb : b∈J) (hd : d∈J) (h1 : a≠b) (h2 : a≠d) (h3 : b≠d) :
          3≤J.length :=
        (show [a,b,d].Nodup from by simp [h1,h2,h3]).length_le_of_subset
          (show [a,b,d]⊆J from by simpa using And.intro ha (And.intro hb hd))
      have h3' : 3≤J.length := by
        rcases hA with ha|hb <;> rcases hB with hp|hq <;> rcases hD with hx|hy
        · exact g ha hp hx hNe.1 hNe.2.2.1 hNe.2.2.2.2.2.2.2.2.1
        · exact g ha hp hy hNe.1 hNe.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.1
        · exact g ha hq hx hNe.2.1 hNe.2.2.1 hNe.2.2.2.2.2.2.2.2.2.2.1
        · exact g ha hq hy hNe.2.1 hNe.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.2.2
        · exact g hb hp hx hNe.2.2.2.2.1 hNe.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.1
        · exact g hb hp hy hNe.2.2.2.2.1 hNe.2.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.1
        · exact g hb hq hx hNe.2.2.2.2.2.1 hNe.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.2.1
        · exact g hb hq hy hNe.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.1 hNe.2.2.2.2.2.2.2.2.2.2.2
      omega
    have hR3 : R.length=3 := by omega
    have hJperm : T~J := by
      have hh := diff_len hT.1 hJn hJT
      have he : diff T J=[] := List.length_eq_zero_iff.mp (by omega)
      have hp := diff_perm hT.1 hJn hJT
      rw [he,List.nil_append] at hp
      exact hp.symm
    have hCross : 3≤G.cross R J := by
      have hdeg (z : Fin 170) (hz : z∈R) : 1≤G.deg J z := by
        by_cases hpos : 1≤G.deg J z
        · exact hpos
        · exfalso
          have hzero : G.deg T z=0 := by
            have hh := (hJperm.filter (G.adj z)).length_eq
            change G.deg T z=G.deg J z at hh
            omega
          have hTI : G.Ind (z::T) := G.ind_cons hT (hRT z hz)
            (fun w hw => deg_zero G hzero hw)
          have hSub : z::T⊆C := by simpa using And.intro (hUC (hRU hz)) hTC
          have hlen : (z::T).length=4 := by simp [hTL]
          have hcst := hcut _ hTI.1 hSub
          have hLo := (hdom _ hTI hSub).2.2 hlen
          rw [hlen,edges2_ind G hTI] at hcst
          omega
      have h := G.cross_ge_of_deg R J 1 hdeg
      rw [hR3] at h
      exact h
    have hER := clique_edges2 G hK
    rw [hR3] at hER
    have hpart := edges2_partition G (diff_perm hUn hJn hJU)
    change G.edges2 U=G.edges2 R+G.edges2 J+2*G.cross R J at hpart
    have he0 := G.cross_nonneg J J
    change 0≤G.edges2 J at he0
    omega
  ·
    have h12 := pair_cross_of_no_triple G hN.1 (fun _ hz => hUC (hAB hz)) h1 h2 hh
    have h13 := pair_cross_of_no_triple G hN.2.1 (fun _ hz => hUC (hAD hz)) h1 h3 hh
    have h23 := pair_cross_of_no_triple G hN.2.2 (fun _ hz => hUC (hBD hz)) h2 h3 hh
    change 2≤G.cross A B at h12
    change 2≤G.cross A D at h13
    change 2≤G.cross B D at h23
    have hE := edges2_three_parts G A B D
    change G.edges2 U=_ at hE
    rw [show G.edges2 A=0 from edges2_ind G hIA,show G.edges2 B=0 from edges2_ind G hIB,
      show G.edges2 D=0 from edges2_ind G hID] at hE
    omega


#print axioms low_center_no_three_gaps

theorem low_center_ext_budget {S : List (Fin 170)} (hS : Low51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {I : List (Fin 170)} (hN : I.Nodup) (hIC : I⊆(colorGraph c hs i).closed S v) :
    let G := colorGraph c hs i
    G.cross I (G.outside S [v]) ≤ (opposite G).cross I (G.closed S v)+13 := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hIS : I⊆S := fun _ h => hCS (hIC h)
  let W := diff S I
  have hWS : W⊆S := (List.filter_sublist ..).subset
  have hWI := diff_perm hS.nodup hN hIS
  have hWL := diff_len hS.nodup hN hIS
  have hmin := G.cross_ge_of_deg W S 13 (fun z hz => hS.min z (hWS hz))
  have hEd : G.edges2 S≤676 := by
    have hh := hS.budget
    change G.pot 13 S 4≤77 at hh
    unfold Graph.pot at hh
    have hL := hS.size
    omega
  have hEdEq := G.cross_perm_left hWI S
  rw [G.cross_append_left] at hEdEq
  change G.cross W S+G.cross I S=G.edges2 S at hEdEq
  have hp := G.closed_perm S v
  have he := G.cross_perm_left hp I
  change G.cross (C++F) I=G.cross S I at he
  rw [G.cross_append_left,G.cross_sym C I,G.cross_sym F I,G.cross_sym S I] at he
  have hc := cross_complement_rows G (show C.Nodup from (List.filter_sublist ..).nodup hS.nodup) hIC
  have hCL : C.length=14 := (G.closed_length hS.nodup hv).trans (by rw [hd])
  rw [hCL] at hc
  change W.length+I.length=S.length at hWL
  have hL := hS.size
  change G.cross I F≤(opposite G).cross I C+13
  omega

include hb in
theorem low_center_triangle_cover {S : List (Fin 170)}
    (hS : Low51 (colorGraph c hs i) S) {v : Fin 170} (hv : v∈S)
    (hd : (colorGraph c hs i).deg S v=13)
    {a b d : Fin 170} (hT : (colorGraph c hs i).Ind [a,b,d])
    (hTC : [a,b,d]⊆(colorGraph c hs i).closed S v) :
    let G := colorGraph c hs i
    let C := G.closed S v
    let L := opposite G
    ∃ Q : List (Fin 170), Q.length≤2 ∧ ∀ x∈C, ∀ y∈C,
      L.adj x y=true → x∈Q ∨ y∈Q := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  let L := opposite G
  let T := [a,b,d]
  let W := diff C T
  let N := fun u z => z∈W ∧ L.adj u z=true
  obtain ⟨hn,hCL,hcut,hdom⟩ := low_center_constraints hs hb i hS hv hd
  change C.Nodup at hn
  change C.length=14 at hCL
  change T⊆C at hTC
  change G.Ind T at hT
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWC : W⊆C := (List.filter_sublist ..).subset
  have hwp := diff_perm hn hT.1 hTC
  have hMem {x : Fin 170} : x∈W ↔ x∈C ∧ x∉T := by simp [W,diff]
  have hW : L.Ind W := by
    refine ⟨hWn,?_⟩
    intro x hx y hy
    by_cases h : x=y
    · subst y; exact L.loopless x
    · have hG := low_clique_outside_triangle G hT hTC (show T.length=3 by rfl) hcut hdom
        (hWC hx) (hWC hy) h (hMem.mp hx).2 (hMem.mp hy).2
      simp [L,opposite,hG]
  have hE : 24≤L.edges2 C := by
    have hu := color_tur_cap hs hb i hn 1
    change G.edges2 C≤_ at hu
    have he := complement_edges G hn
    change G.edges2 C+L.edges2 C=_ at he
    rw [hCL] at he hu
    omega
  have hABC : a∈C ∧ b∈C ∧ d∈C := by simpa [T] using hTC
  have hTn : a≠b ∧ a≠d ∧ b≠d := by
    have hh := hT.1
    change [a,b,d].Nodup at hh
    simp at hh
    grind
  have hAdj {x y : Fin 170} (hx : x∈T) (hy : y∈T) (hxy : x≠y) : L.adj x y=true := by
    have hh := hT.2 x hx y hy
    simp [L,opposite,hxy,hh]
  have hOff {u p q : Fin 170} (h : T~[u,p,q]) (hu : ¬∃ z, N u z) :
      ∃ Q : List (Fin 170), Q.length≤2 ∧ ∀ x∈C, ∀ y∈C,
        L.adj x y=true → x∈Q ∨ y∈Q := by
    refine ⟨[p,q],by simp,?_⟩
    intro x hx y hy hxy
    by_cases hx' : x∈[p,q]
    · exact Or.inl hx'
    by_cases hy' : y∈[p,q]
    · exact Or.inr hy'
    exfalso
    have hX : x=u ∨ x∈W := by
      by_cases m : x∈T
      · have hh := h.mem_iff.mp m
        simp at hh hx'
        grind
      · exact Or.inr (hMem.mpr ⟨hx,m⟩)
    have hY : y=u ∨ y∈W := by
      by_cases m : y∈T
      · have hh := h.mem_iff.mp m
        simp at hh hy'
        grind
      · exact Or.inr (hMem.mpr ⟨hy,m⟩)
    rcases hX with rfl|hxW <;> rcases hY with rfl|hyW
    · rw [L.loopless] at hxy; contradiction
    · exact hu ⟨y,hyW,hxy⟩
    · exact hu ⟨x,hxW,(L.symm _ _).trans hxy⟩
    · rw [hW.2 x hxW y hyW] at hxy; contradiction
  by_cases ha : ∃ z, N a z
  · by_cases hb' : ∃ z, N b z
    · by_cases hd' : ∃ z, N d z
      · exfalso
        have pair {x y : Fin 170} (hx : x∈T) (hy : y∈T) (hxy : x≠y)
            (hX : ∃ z, N x z) (hY : ∃ z, N y z) :
            ∃ p q, N x p ∧ N y q ∧ p≠q := by
          apply Classical.byContradiction
          intro hno
          obtain ⟨z,hxz⟩ := hX
          obtain ⟨w,hyw⟩ := hY
          have hzEq : w=z := Classical.byContradiction
            (fun he => hno ⟨z,w,hxz,hyw,Ne.symm he⟩)
          subst w
          have hzW := hxz.1
          have hzt := (hMem.mp hzW).2
          have hxzN : x≠z := fun h => hzt (h ▸ hx)
          have hyzN : y≠z := fun h => hzt (h ▸ hy)
          have hI : G.Ind [x,y,z] := ind_triple G hxy hxzN hyzN
            (opp_split G (hAdj hx hy hxy)).2 (opp_split G hxz.2).2 (opp_split G hyw.2).2
          have hIC : [x,y,z]⊆C := by simpa using And.intro (hTC hx) (And.intro (hTC hy) (hWC hzW))
          have hLower := (hdom _ hI hIC).2.1 rfl
          have hUpper := low_center_ext_budget hs i hS hv hd hI.1 hIC
          change G.cross [x,y,z] F≤L.cross [x,y,z] C+13 at hUpper
          have hSmall (u : Fin 170) (hu : u∈T) (hzOnly : ∀ t, N u t → t=z) :
              L.deg C u≤3 := by
            have hh := deg_split L hwp u
            change L.deg C u=L.deg W u+L.deg T u at hh
            have h1 := L.deg_lt_size hu
            have h2 : L.deg W u≤1 := by
              have hh' := ((List.filter_sublist ..).nodup hWn).length_le_of_subset
                (show W.filter (L.adj u)⊆[z] from fun t ht => by
                  have ht' := List.mem_filter.mp ht
                  simp [hzOnly t ht'])
              exact hh'
            change L.deg T u<3 at h1
            omega
          have hdx := hSmall x hx (fun t ht => Classical.byContradiction
            (fun he => hno ⟨t,z,ht,hyw,he⟩))
          have hdy := hSmall y hy (fun t ht => Classical.byContradiction
            (fun he => hno ⟨z,t,hxz,ht,Ne.symm he⟩))
          have hdz : L.deg C z≤3 := by
            have hh := deg_split L hwp z
            change L.deg C z=L.deg W z+L.deg T z at hh
            have h0 := L.cross_le_of_deg [z] W 0 (fun t ht => by
              have htz : t=z := by simpa using ht
              subst t
              unfold Graph.deg
              have e : W.filter (L.adj z)=[] := List.eq_nil_iff_forall_not_mem.mpr
                (fun u hu => by
                  have hu' := List.mem_filter.mp hu
                  rw [hW.2 z hzW u hu'.1] at hu'
                  exact Bool.noConfusion hu'.2)
              simp [e])
            simp [Graph.cross] at h0
            have hLen : L.deg T z≤3 := by
              unfold Graph.deg
              exact (List.filter_sublist ..).length_le
            omega
          change 25≤G.cross [x,y,z] F at hLower
          simp [Graph.cross] at hUpper hLower
          omega
        have hLarge : ∀ x y, ∃ z, (N a z ∨ N b z ∨ N d z) ∧ z≠x ∧ z≠y := by
          intro x y
          apply Classical.byContradiction
          intro hh
          have hD (u : Fin 170) (hu : u∈T) : L.deg W u≤2 := by
            have hSub : W.filter (L.adj u)⊆[x,y] := by
              intro z hz
              have hz' := List.mem_filter.mp hz
              have hN : N a z ∨ N b z ∨ N d z := by
                change u∈[a,b,d] at hu
                simp at hu
                rcases hu with rfl|rfl|rfl
                · exact Or.inl hz'
                · exact Or.inr (Or.inl hz')
                · exact Or.inr (Or.inr hz')
              by_cases h : z=x
              · simp [h]
              by_cases h' : z=y
              · simp [h']
              exact False.elim (hh ⟨z,hN,h,h'⟩)
            exact ((List.filter_sublist ..).nodup hWn).length_le_of_subset hSub
          have hCross := L.cross_le_of_deg T W 2 hD
          have hIn := L.cross_self_bound T
          have hpart := edges2_partition L hwp
          rw [edges2_ind L hW,L.cross_sym W T] at hpart
          change L.cross T W≤6 at hCross
          change L.edges2 T≤6 at hIn
          omega
        obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := EG617Critical.erdos617_hall3 (N a) (N b) (N d) hd'
          (pair (by simp [T]) (by simp [T]) hTn.1 ha hb')
          (pair (by simp [T]) (by simp [T]) hTn.2.1 ha hd')
          (pair (by simp [T]) (by simp [T]) hTn.2.2 hb' hd') hLarge
        have hwNe (z : Fin 170) (hz : z∈W) : z≠a ∧ z≠b ∧ z≠d := by
          simpa [T] using (hMem.mp hz).2
        have hX := hwNe x hx.1
        have hY := hwNe y hy.1
        have hZ := hwNe z hz.1
        have hN6 : [a,x,b,y,d,z].Nodup := by simp; grind
        have hC6 : [a,x,b,y,d,z]⊆C := by simp; exact ⟨hABC.1,hWC hx.1,hABC.2.1,hWC hy.1,hABC.2.2,hWC hz.1⟩
        exact low_center_no_three_gaps hs hb i hS hv hd hN6 hC6
          (opp_split G hx.2).2 (opp_split G hy.2).2 (opp_split G hz.2).2
      · exact hOff (by
          change [a,b,d]~[d,a,b]
          exact List.perm_append_comm (l₁ := [a,b]) (l₂ := [d])) hd'
    · exact hOff (by
        change [a,b,d]~[b,a,d]
        exact List.Perm.swap ..) hb'
  · exact hOff (List.Perm.refl _) ha

#print axioms low_center_triangle_cover
include hb in
theorem low_center_has_k12 {S : List (Fin 170)}
    (hS : Low51 (colorGraph c hs i) S) {v : Fin 170} (hv : v∈S)
    (hd : (colorGraph c hs i).deg S v=13) :
    ∃ K : List (Fin 170), K⊆(colorGraph c hs i).closed S v ∧
      K.length=12 ∧ Clique (colorGraph c hs i) K ∧ v∈K := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let L := opposite G
  have hn : C.Nodup := (List.filter_sublist ..).nodup hS.nodup
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCL : C.length=14 := (G.closed_length hS.nodup hv).trans (by rw [hd])
  by_cases ht : TriangleFreeOn L C
  · exact low_center_trianglefree_has_k12 hs hb i hS hv hd ht
  have witness : ∃ T : List (Fin 170), T.length=3 ∧ T⊆C ∧ G.Ind T := by
    apply Classical.byContradiction
    intro hh
    apply ht
    intro a ha b hb' d hd' hab had hbd
    have e1 := opp_split G hab
    have e2 := opp_split G had
    have e3 := opp_split G hbd
    exact hh ⟨[a,b,d],rfl,by simpa using And.intro ha (And.intro hb' hd'),
      ind_triple G e1.1 e2.1 e3.1 e1.2 e2.2 e3.2⟩
  obtain ⟨T,hL,hTC,hI⟩ := witness
  obtain ⟨a,b,d,hT⟩ : ∃ a b d, T=[a,b,d] := by
    cases T with
    | nil => simp at hL
    | cons a T =>
      cases T with
      | nil => simp at hL
      | cons b T =>
        cases T with
        | nil => simp at hL
        | cons d T =>
          have he : T=[] := List.length_eq_zero_iff.mp
            (by simp only [List.length_cons] at hL; omega)
          exact ⟨a,b,d,by simp [he]⟩
  subst T
  obtain ⟨Q,hQ,hCov⟩ := low_center_triangle_cover hs hb i hS hv hd hI hTC
  let T := C.filter (fun x => !Q.contains x || x==v)
  have hTS : T⊆C := (List.filter_sublist ..).subset
  have hvC : v∈C := by simp [C,Graph.closed,hv]
  have hvT : v∈T := List.mem_filter.mpr ⟨hvC,by simp⟩
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
  have hT : L.Ind T := by
    refine ⟨hTn,?_⟩
    intro x hx y hy
    have hV (z : Fin 170) (hz : z∈C) : L.adj v z=false := by
      by_cases h : v=z
      · subst z; exact L.loopless v
      · have hh := (List.mem_filter.mp hz).2
        have ha : G.adj v z=true := by simpa [C,Graph.closed,Ne.symm h] using hh
        simp [L,opposite,ha]
    cases he : L.adj x y
    · rfl
    · exfalso
      have hh := hCov x (hTS hx) y (hTS hy) he
      rcases hh with hh|hh
      · have h := (List.mem_filter.mp hx).2
        have hEq : x=v := by simpa [List.contains_iff_mem,hh] using h
        subst x
        rw [hV y (hTS hy)] at he
        contradiction
      · have h := (List.mem_filter.mp hy).2
        have hEq : y=v := by simpa [List.contains_iff_mem,hh] using h
        subst y
        rw [L.symm x v,hV x (hTS hx)] at he
        contradiction
  have hK := red_clique_of_opposite G hT
  let W := C.filter Q.contains
  have hWL : W.length≤Q.length :=
    ((List.filter_sublist ..).nodup hn).length_le_of_subset
      (fun _ hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2)
  have hSplit := (List.filter_append_perm Q.contains C).length_eq
  simp only [List.length_append] at hSplit
  have hsub : C.filter (fun z => !Q.contains z) ⊆ T := fun _ hz => by
    obtain ⟨hm,hz'⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hm,by
      change (!Q.contains _ || _==v)=true
      rw [hz']
      rfl⟩
  have hll := ((List.filter_sublist ..).nodup hn).length_le_of_subset hsub
  change W.length+(C.filter (fun z => !Q.contains z)).length=C.length at hSplit
  have hTk := clique_len_le12 G hK (fun _ hx => hCS (hTS hx)) hS.noclique
  exact ⟨T,hTS,by omega,hK,hvT⟩


#print axioms low_center_has_k12


include hb in
theorem cliques_intersection_restriction {S A B : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hBnd : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    (hP : (colorGraph c hs i).pot 13 S 4≤79)
    (hm : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    (hA : Clique (colorGraph c hs i) A) (hB : Clique (colorGraph c hs i) B)
    (hAS : A⊆S) (hBS : B⊆S) (hAL : A.length=12) (hBL : B.length=12)
    (hneq : ¬ A ~ B) :
    let t := (A.filter B.contains).length
    t=0 ∨ t=1 ∨ t=10 ∨ t=11 := by
  let G := colorGraph c hs i
  let R := A.filter B.contains
  let U := diff A R ++ B
  have hRn : R.Nodup := (List.filter_sublist ..).nodup hA.1
  have hRA : R⊆A := (List.filter_sublist ..).subset
  have hRB : R⊆B := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hRS : R⊆S := fun _ h => hAS (hRA h)
  have hRmem {z : Fin 170} : z∈R ↔ z∈A ∧ z∈B := by simp [R]
  have hDmem {z : Fin 170} : z∈diff A R ↔ z∈A ∧ z∉B := by
    simp [diff,hRmem]; grind
  have hUn : U.Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup hA.1,hB.1,?_⟩
    intro x hx y hy he
    subst y
    exact (hDmem.mp hx).2 hy
  have hUlen : U.length + R.length = 24 := by
    have hh := diff_len hA.1 hRn hRA
    change (diff A R ++ B).length + R.length = 24
    simp only [List.length_append]
    omega
  have hUS {z : Fin 170} : z∈U ↔ z∈A ∨ z∈B := by
    simp [U,hDmem]
    grind
  have hUSub : U⊆S := fun _ hz => (hUS.mp hz).elim (hAS ·) (hBS ·)
  have ht11 : R.length≤11 := by
    by_cases h : R.length≤11
    · exact h
    · exfalso
      have hh := diff_len hA.1 hRn hRA
      have hDA : diff A R = [] := List.length_eq_zero_iff.mp (by omega)
      have hAR := diff_perm hA.1 hRn hRA
      rw [hDA,List.nil_append] at hAR
      have hDB : diff B R = [] := List.length_eq_zero_iff.mp (by have hh := diff_len hB.1 hRn hRB; omega)
      have hBR := diff_perm hB.1 hRn hRB
      rw [hDB,List.nil_append] at hBR
      exact hneq (hAR.symm.trans hBR)
  change R.length=0 ∨ R.length=1 ∨ R.length=10 ∨ R.length=11
  by_cases he : R.length=0 ∨ R.length=1 ∨ R.length=10 ∨ R.length=11
  · exact he
  · exfalso
    have ht2 : 2≤R.length := by omega
    have ht9 : R.length≤9 := by omega
    have hUbig : 13≤U.length := by omega
    obtain ⟨x,hx,y,hy,hxy,h0⟩ := has_gap G
      (fun h => by have hh := clique_len_le12 G h hUSub hK; omega) hUn
    have hcases : (x∈A ∧ x∉B ∧ y∈B ∧ y∉A) ∨ (x∈B ∧ x∉A ∧ y∈A ∧ y∉B) := by
      have ha : ¬(x∈A ∧ y∈A) := fun h => by rw [hA.2 x h.1 y h.2 hxy] at h0; contradiction
      have hb' : ¬(x∈B ∧ y∈B) := fun h => by rw [hB.2 x h.1 y h.2 hxy] at h0; contradiction
      exact by have h1 := hUS.mp hx; have h2 := hUS.mp hy; grind
    have hnx : x∉R := fun h => by have hh := hRmem.mp h; grind
    have hny : y∉R := fun h => by have hh := hRmem.mp h; grind
    have hxS := hUSub hx
    have hyS := hUSub hy
    have hCm : R⊆S.filter (fun w => G.adj x w && G.adj y w) := by
      intro w hw
      have hh := hRmem.mp hw
      have h1 : x≠w := fun he => hnx (he ▸ hw)
      have h2 : y≠w := fun he => hny (he ▸ hw)
      refine List.mem_filter.mpr ⟨hRS hw,?_⟩
      rcases hcases with h|h
      · have hax : G.adj x w = true := hA.2 x h.1 w hh.1 h1
        have hby : G.adj y w = true := hB.2 y h.2.2.1 w hh.2 h2
        change (G.adj x w && G.adj y w)=true
        rw [hax,hby] <;> decide
      · have hbx : G.adj x w = true := hB.2 x h.1 w hh.2 h1
        have hay : G.adj y w = true := hA.2 y h.2.2.1 w hh.1 h2
        change (G.adj x w && G.adj y w)=true
        rw [hbx,hay] <;> decide
    have hcm := hRn.length_le_of_subset hCm
    have hxyDeg := critical51_pair_common hs hb i hn hL hBnd hK hxS hyS hxy h0
    change ((S.filter (fun w => G.adj x w && G.adj y w)).length : Int) ≤
      (G.deg S x : Int)+G.deg S y-24 at hxyDeg
    have hRdeg : ∀ w∈R, 23-R.length≤G.deg S w := by
      intro w hw
      have hUi : w∈U := hUS.mpr (Or.inl (hRA hw))
      have hsub : U.erase w ⊆ S.filter (G.adj w) := by
        intro q hq
        have hqw : w≠q := fun he => hUn.not_mem_erase (he ▸ hq)
        have hqU := List.erase_sublist.subset hq
        refine List.mem_filter.mpr ⟨hUSub hqU,?_⟩
        rcases hUS.mp hqU with h|h
        · exact hA.2 w (hRA hw) q h hqw
        · exact hB.2 w (hRB hw) q h hqw
      have h := (List.erase_sublist.nodup hUn).length_le_of_subset hsub
      rw [List.length_erase_of_mem hUi] at h
      change U.length-1≤G.deg S w at h
      omega
    let Q := R++[x,y]
    have hQn : Q.Nodup := by
      refine List.nodup_append.mpr ⟨hRn,(by simp [hxy]),?_⟩
      intro u hu w hw h
      subst u
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
      rcases hw with rfl|rfl
      · exact hnx hu
      · exact hny hu
    have hQS : Q⊆S := by simpa [Q,List.append_subset] using And.intro hRS (show [x,y]⊆S by simpa using And.intro hxS hyS)
    let W := diff S Q
    have hWL := diff_len hn hQn hQS
    change W.length+Q.length=S.length at hWL
    have hQL : Q.length=R.length+2 := by simp [Q]
    have hWs : W⊆S := (List.filter_sublist ..).subset
    have hW := G.cross_ge_of_deg W S 13 (fun w hw => hm w (hWs hw))
    have hSplit : G.edges2 S = G.cross W S + G.cross R S + (G.deg S x : Int)+G.deg S y := by
      unfold Graph.edges2
      rw [← G.cross_perm_left (diff_perm hn hQn hQS) S, G.cross_append_left]
      change G.cross W S + G.cross (R++[x,y]) S = _
      rw [G.cross_append_left]
      simp [Graph.cross,Int.add_assoc]
    change G.pot 13 S 4≤79 at hP
    unfold Graph.pot at hP
    have hBase : G.edges2 S≤678 := by omega
    have hR2 := G.cross_ge_of_deg R S (23-R.length) hRdeg
    have hQ : R.length=2 ∨ R.length=3 ∨ R.length=4 ∨
      R.length=5 ∨ R.length=6 ∨ R.length=7 ∨ R.length=8 ∨ R.length=9 := by omega
    rcases hQ with h|h|h|h|h|h|h|h <;> rw [h] at hR2 <;> omega

#print axioms cliques_intersection_restriction


include hb in
theorem no_large_clique_intersection {S A B : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hBnd : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    (hP : (colorGraph c hs i).pot 13 S 4≤79)
    (hm : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    (hA : Clique (colorGraph c hs i) A) (hB : Clique (colorGraph c hs i) B)
    (hAS : A⊆S) (hBS : B⊆S) (hAL : A.length=12) (hBL : B.length=12)
    (hlarge : (A.filter B.contains).length=10 ∨ (A.filter B.contains).length=11) : False := by
  let G := colorGraph c hs i
  let R := A.filter B.contains
  let D := diff B R
  let U := D++A
  let F := diff S U
  have hRn : R.Nodup := (List.filter_sublist ..).nodup hA.1
  have hRA : R⊆A := (List.filter_sublist ..).subset
  have hRB : R⊆B := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hDn : D.Nodup := (List.filter_sublist ..).nodup hB.1
  have hDB : D⊆B := (List.filter_sublist ..).subset
  have hDis {z : Fin 170} (hz : z∈D) : z∉A := by
    intro he
    have hh := (List.mem_filter.mp hz).2
    have hh' : z∈R := List.mem_filter.mpr ⟨he,List.contains_iff_mem.mpr (hDB hz)⟩
    simp [hh'] at hh
  have hUn : U.Nodup := List.nodup_append.mpr ⟨hDn,hA.1,fun x hx y hy he => hDis hx (he.symm ▸ hy)⟩
  have hUS : U⊆S := List.append_subset.mpr ⟨fun _ h => hBS (hDB h),hAS⟩
  have hDL := diff_len hB.1 hRn hRB
  change D.length+R.length=B.length at hDL
  have hUL : U.length=D.length+A.length := List.length_append ..
  have hAE := clique_edges2 G hA
  rw [hAL] at hAE
  have hDC : Clique G D := ⟨hDn,fun x hx y hy => hB.2 x (hDB hx) y (hDB hy)⟩
  have hDE := clique_edges2 G hDC
  have hCross : (D.length : Int)*R.length≤G.cross D A := by
    apply G.cross_ge_of_deg
    intro z hz
    have hSub : R⊆A.filter (G.adj z) := by
      intro w hw
      have hne : z≠w := fun he => hDis hz (he.symm ▸ hRA hw)
      exact List.mem_filter.mpr ⟨hRA hw,hB.2 z (hDB hz) w (hRB hw) hne⟩
    exact hRn.length_le_of_subset hSub
  have hUe := edges2_partition G (List.Perm.refl U)
  change G.edges2 U=G.edges2 D+G.edges2 A+2*G.cross D A at hUe
  change R.length=10 ∨ R.length=11 at hlarge
  rcases hlarge with h10|h11
  · have hD2 : D.length=2 := by omega
    have hU14 : U.length=14 := by omega
    have hcap := color_tur_cap hs hb i hUn 1
    change G.edges2 U≤_ at hcap
    rw [hU14] at hcap
    rw [hD2,h10] at hCross
    rw [hD2] at hDE
    omega
  · have hD1 : D.length=1 := by omega
    have hU13 : U.length=13 := by omega
    rw [hD1,h11] at hCross
    rw [hD1] at hDE
    have hU154 : 154≤G.edges2 U := by omega
    have hU156 : G.edges2 U≤156 := by
      have hh := G.cross_self_bound U
      rw [hU13] at hh
      exact hh
    have hFV : F⊆S := (List.filter_sublist ..).subset
    have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
    have hFdis {z : Fin 170} (hz : z∈F) : z∉U := by simpa [F,diff] using (List.mem_filter.mp hz).2
    have hUFX := diff_perm hn hUn hUS
    have hUF : U++F~S := List.perm_append_comm.trans hUFX
    have hFL : F.length=38 := by
      have hh := diff_len hn hUn hUS
      change F.length+U.length=S.length at hh
      omega
    have hOutside (z : Fin 170) (hz : z∈F) : G.deg U z≤2 := by
      have hXn : (z::U).Nodup := List.nodup_cons.mpr ⟨hFdis hz,hUn⟩
      have hcap := color_tur_cap hs hb i hXn 1
      change G.edges2 (z::U)≤_ at hcap
      have hh : (z::U).length=14 := by simp [hU13]
      rw [hh] at hcap
      have he := edges2_partition G (List.Perm.refl ([z]++U))
      rw [G.deg_self_single] at he
      change G.edges2 (z::U)=0+G.edges2 U+2*(G.deg U z : Int) at he
      omega
    have hBF : G.Bound F 3 := by
      intro I hIF hI
      by_cases hg : I.length≤3
      · exact hg
      · exfalso
        let J := I.take 4
        have hJI : J⊆I := List.take_subset ..
        have hJF : J⊆F := fun _ h => hIF (hJI h)
        have hJL : J.length=4 := by simp [J,Nat.min_eq_left (show 4≤I.length by omega)]
        have hJi : G.Ind J := ⟨(List.take_sublist ..).nodup hI.1,fun x hx y hy => hI.2 x (hJI hx) y (hJI hy)⟩
        have hDom := count_dominated_le_cross G U J
        have hCap := G.cross_le_of_deg J U 2 (fun z hz => hOutside z (hJF hz))
        rw [hJL] at hCap
        have hGap : ∃ w∈U, ∀ z∈J, G.adj z w=false := by
          apply Classical.byContradiction
          intro h
          have hSub : U⊆U.filter (fun x => J.any (fun y => G.adj y x)) := by
            intro x hx
            cases he : J.any (fun y => G.adj y x)
            · have hh (z : Fin 170) (hz : z∈J) : G.adj z x=false := by
                cases h' : G.adj z x
                · rfl
                · have hh : J.any (fun y => G.adj y x)=true := List.any_eq_true.mpr ⟨z,hz,h'⟩
                  rw [he] at hh
                  contradiction
              exact False.elim (h ⟨x,hx,hh⟩)
            · exact List.mem_filter.mpr ⟨hx,he⟩
          have hh := hUn.length_le_of_subset hSub
          omega
        obtain ⟨w,hw,hW⟩ := hGap
        have hwJ : w∉J := fun h => hFdis (hJF h) hw
        have he := hBnd (w::J) (List.cons_subset.mpr ⟨hUS hw,fun _ hz => hFV (hJF hz)⟩)
          (G.ind_cons hJi hwJ (fun x hx => (G.symm _ _).trans (hW x hx)))
        simp [hJL] at he
    have hLo := residue38_lower hs hb i hFn hFL hBF
      (fun I hIF => hK I (fun _ hz => hFV (hIF hz)))
    change 61≤G.pot 13 F 3 at hLo
    have hMin := G.cross_ge_of_deg U S 13 (fun z hz => hm z (hUS hz))
    have hLoss := G.removed_exact S U F hUF
    change G.pot 13 S 4≤79 at hP
    unfold Graph.pot at hLo hP
    rw [hU13] at hMin
    omega

#print axioms no_large_clique_intersection


include hb in
theorem distinct_cliques_overlap_small {S A B : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hBnd : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    (hP : (colorGraph c hs i).pot 13 S 4≤79)
    (hm : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    (hA : Clique (colorGraph c hs i) A) (hB : Clique (colorGraph c hs i) B)
    (hAS : A⊆S) (hBS : B⊆S) (hAL : A.length=12) (hBL : B.length=12)
    (hneq : ¬A ~ B) :
    (A.filter B.contains).length≤1 ∧
      ∀ z∈A, z∈B → 22≤(colorGraph c hs i).deg S z := by
  let G := colorGraph c hs i
  let R := A.filter B.contains
  let U := diff A R ++ B
  have hRl : R.length≤1 := by
    have hh := cliques_intersection_restriction hs hb i hn hL hBnd hK hP hm hA hB hAS hBS hAL hBL hneq
    change R.length=0 ∨ R.length=1 ∨ R.length=10 ∨ R.length=11 at hh
    rcases hh with h|h|h|h
    · omega
    · omega
    · exact False.elim (no_large_clique_intersection hs hb i hn hL hBnd hK hP hm hA hB hAS hBS hAL hBL (Or.inl h))
    · exact False.elim (no_large_clique_intersection hs hb i hn hL hBnd hK hP hm hA hB hAS hBS hAL hBL (Or.inr h))
  refine ⟨hRl,?_⟩
  intro z hzA hzB
  have hRm {x : Fin 170} : x∈R ↔ x∈A ∧ x∈B := by simp [R]
  have hRn : R.Nodup := (List.filter_sublist ..).nodup hA.1
  have hRA : R⊆A := (List.filter_sublist ..).subset
  have hDm {x : Fin 170} : x∈diff A R ↔ x∈A ∧ x∉B := by simp [diff,hRm]; grind
  have hUn : U.Nodup := List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup hA.1,hB.1,
    fun x hx y hy he => (hDm.mp hx).2 (he.symm ▸ hy)⟩
  have hUL : U.length+R.length=24 := by
    have hh := diff_len hA.1 hRn hRA
    change (diff A R++B).length+R.length=24
    rw [List.length_append]
    omega
  have hzU : z∈U := List.mem_append.mpr (Or.inr hzB)
  have hSub : U.erase z⊆S.filter (G.adj z) := by
    intro w hw
    have hwU : w∈U := List.erase_sublist.subset hw
    have hne : z≠w := fun he => hUn.not_mem_erase (he ▸ hw)
    rcases List.mem_append.mp hwU with hwA|hwB
    · exact List.mem_filter.mpr ⟨hAS (hDm.mp hwA).1,hA.2 z hzA w (hDm.mp hwA).1 hne⟩
    · exact List.mem_filter.mpr ⟨hBS hwB,hB.2 z hzB w hwB hne⟩
  have hh := (List.erase_sublist.nodup hUn).length_le_of_subset hSub
  rw [List.length_erase_of_mem hzU] at hh
  change U.length-1≤G.deg S z at hh
  change 22≤G.deg S z
  omega

theorem at_most_one_high_overlap {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hP : (colorGraph c hs i).pot 13 S 4≤79)
    (hm : ∀ x∈S, 13≤(colorGraph c hs i).deg S x) :
    ∀ x∈S, ∀ y∈S, 22≤(colorGraph c hs i).deg S x → 22≤(colorGraph c hs i).deg S y → x=y := by
  let G := colorGraph c hs i
  intro x hx y hy h1 h2
  by_cases he : x=y
  · exact he
  · exfalso
    let W := diff S [x,y]
    have hn2 : [x,y].Nodup := by simp [he]
    have hsub : [x,y]⊆S := by simpa using And.intro hx hy
    have hW := diff_len hn hn2 hsub
    change W.length+2=S.length at hW
    have hWe := G.cross_ge_of_deg W S 13 (fun z hz => hm z (List.mem_filter.mp hz).1)
    have hE := G.cross_perm_left (diff_perm hn hn2 hsub) S
    rw [G.cross_append_left] at hE
    change G.cross W S + G.cross [x,y] S=G.edges2 S at hE
    have hXY := G.cross_ge_of_deg [x,y] S 22 (fun z hz => by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with e|e
      · subst z; exact h1
      · subst z; exact h2)
    change (2 : Int)*22≤G.cross [x,y] S at hXY
    change G.pot 13 S 4≤79 at hP
    unfold Graph.pot at hP
    omega

#print axioms distinct_cliques_overlap_small
#print axioms at_most_one_high_overlap

end EG617F51Strong
