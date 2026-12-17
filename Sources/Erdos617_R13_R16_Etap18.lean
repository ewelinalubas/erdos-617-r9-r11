import Erdos617_R13_R16_Etap17
namespace EG617F51Eq
open EG617F51Strong
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical EG617Min14 EG617F64 EG617Regular6

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

structure Edge51 (G : Graph (Fin 170)) (S : List (Fin 170)) : Prop where
  nodup : S.Nodup
  size : S.length=51
  indep : G.Bound S 4
  noclique : ∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False
  min : ∀ x∈S, 13≤G.deg S x
  budget : G.pot 13 S 4≤79

include hb in
theorem edge_center_constraints {S : List (Fin 170)} (hS : Edge51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    let G := colorGraph c hs i
    let C := G.closed S v
    let F := G.outside S [v]
    C.Nodup ∧ C.length=14 ∧
    (∀ I : List (Fin 170), I.Nodup → I⊆C →
      2*G.cross I F + G.edges2 I - (I.length : Int)*((I.length : Int)-1) ≤ 54) ∧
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
  change G.pot 13 S 4≤79 at hh
  unfold Graph.pot at hh hLo
  have hS51 := hS.size
  have hLoss : G.edges2 S-G.edges2 F≤236 := by omega
  have hmin : ∀ x∈C, C.length-1≤G.deg S x := fun x hx => by rw [hCL]; exact hS.min x (hCS hx)
  refine ⟨hN.1,hCL,?_,?_⟩
  · intro I hI hIC
    have hh := cut_cost G hp hN.1 hI hIC hmin (by omega)
    rw [hCL] at hh
    change 2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤54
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
theorem edge_center_matching_eq {S : List (Fin 170)} (hS : Edge51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {a b p q x y : Fin 170}
    (hn : [a,b,p,q,x,y].Nodup) (hC : [a,b,p,q,x,y]⊆(colorGraph c hs i).closed S v)
    (h1 : (colorGraph c hs i).adj a b=false)
    (htri : ¬∃ I : List (Fin 170), I⊆(colorGraph c hs i).closed S v ∧ I.length=3 ∧ (colorGraph c hs i).Ind I)
    (h2 : (colorGraph c hs i).adj p q=false) (h3 : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    let C := G.closed S v
    let F := G.outside S [v]
    let U := [a,b,p,q,x,y]
    G.pot 13 S 4=79 ∧ G.pot 13 F 3=24 ∧
    G.edges2 U=12 ∧ G.cross [a,b] F=12 ∧ G.cross [p,q] F=12 ∧ G.cross [x,y] F=12 ∧
    (∀ z∈diff C U, G.deg S z=13) ∧ Clique G (diff C U) := by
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
  obtain ⟨_,_,hcut,hdom⟩ := edge_center_constraints hs hb i hS hv hd
  change (∀ I : List (Fin 170), I.Nodup→I⊆C→
    2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤54) at hcut
  change (∀ I : List (Fin 170), G.Ind I→I⊆C→
    (I.length=2→12≤G.cross I F) ∧ (I.length=3→25≤G.cross I F) ∧
    (I.length=4→37≤G.cross I F)) at hdom
  have hX1 := (hdom A hIA (fun _ hz => hUC (hAU hz))).1 rfl
  have hX2 := (hdom B hIB (fun _ hz => hUC (hBU hz))).1 rfl
  have hX3 := (hdom D hID (fun _ hz => hUC (hDU hz))).1 rfl
  have hcu := hcut U hUn hUC
  rw [hUL] at hcu
  change 2*G.cross (A++B++D) F+G.edges2 U-30≤54 at hcu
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

  have hcross : G.cross U F=G.cross A F+G.cross B F+G.cross D F := by
    change G.cross (A++B++D) F=_
    rw [G.cross_append_left,G.cross_append_left]
  have hEdge : G.edges2 U=12 := by omega
  have hEa : G.cross A F=12 := by omega
  have hEb : G.cross B F=12 := by omega
  have hEd : G.cross D F=12 := by omega
  have hp : C++F~S := G.closed_perm S v
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hS.nodup)
  have hCL : C.length=14 := (G.closed_length hS.nodup hv).trans (by rw [hd])
  have hFL : F.length=37 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    have hL := hS.size
    omega
  have hFS : F⊆S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 3 := G.outside_bound hS.indep (G.ind_single v) (by simpa using hv)
  have hLo := residue37_lower hs hb i hN.2.1 hFL hBF
    (fun K hKF => hS.noclique K (fun _ hz => hFS (hKF hz)))
  change 24≤G.pot 13 F 3 at hLo
  let W := diff C U
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hN.1
  have hWC : W⊆C := (List.filter_sublist ..).subset
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hDeg : ∀ z∈W, 13≤G.deg S z := fun z hz => hS.min z (hCS (hWC hz))
  have hLossMin := cut_cost G hp hN.1 hUn hUC
    (fun z hz => by rw [hCL]; exact hS.min z (hCS hz)) (by omega)
  rw [hUL,hCL,hEdge,hcross,hEa,hEb,hEd] at hLossMin
  have hBdg := hS.budget
  change G.pot 13 S 4≤79 at hBdg
  have hP : G.pot 13 S 4=79 ∧ G.pot 13 F 3=24 ∧ G.edges2 S-G.edges2 F=236 := by
    unfold Graph.pot at hBdg hLo ⊢
    have hL := hS.size
    omega
  have hSlack := cut_slack_exact G hp hN.1 hUn hUC
  change G.edges2 S-G.edges2 F-(C.length : Int)*((C.length : Int)-1)-
      (2*G.cross U F+G.edges2 U-30)=
      2*(G.cross W S-(W.length : Int)*((C.length : Int)-1))+
      ((W.length : Int)*((W.length : Int)-1)-G.edges2 W) at hSlack
  rw [hP.2.2,hCL,hcross,hEa,hEb,hEd,hEdge] at hSlack
  have hWd := G.cross_ge_of_deg W S 13 hDeg
  have hWcap := G.cross_self_bound W
  change G.edges2 W≤_ at hWcap
  have hWde : G.cross W S=(W.length : Int)*13 := by omega
  have hWe : G.edges2 W=(W.length : Int)*((W.length : Int)-1) := by omega
  have hWcl : Clique G W := by
    by_cases h : Clique G W
    · exact h
    · have h' := missing_one_ordered G h hWn
      omega
  exact ⟨hP.1,hP.2.1,hEdge,hEa,hEb,hEd,degree_sum_exact G hWn 13 hDeg hWde,hWcl⟩
#print axioms edge_center_matching_eq


section Bipartite
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem trianglefree_matching_k33 {U : List V} (hn : U.Nodup) (hL : U.length=6)
    (ht : TriangleFreeOn L U)
    (he : L.edges2 U=18)
    {a b p q x y : V} (hU : U=[a,b,p,q,x,y])
    (hab : L.adj a b=true) (hpq : L.adj p q=true) (hxy : L.adj x y=true) :
    (∀ z∈U, L.deg U z=3) ∧ ∃ P Q : List V, P++Q~U ∧ P.length=3 ∧ Q.length=3 ∧ L.Ind P ∧ L.Ind Q ∧
      ∀ s∈P, ∀ t∈Q, L.adj s t=true := by
  have ha : a∈U := by simp [hU]
  have hb : b∈U := by simp [hU]
  have hp : p∈U := by simp [hU]
  have hq : q∈U := by simp [hU]
  have hx : x∈U := by simp [hU]
  have hy : y∈U := by simp [hU]
  have hPair {u w : V} (hu : u∈U) (hw : w∈U) (he : L.adj u w=true) (z : V) (hz : z∈U) :
      L.deg [u,w] z≤1 := by
    by_cases h1 : L.adj z u=true
    · by_cases h2 : L.adj z w=true
      · exact False.elim (ht u hu w hw z hz he ((L.symm _ _).trans h1) ((L.symm _ _).trans h2))
      · have hh : L.adj z w=false := by cases h : L.adj z w <;> simp_all
        simp [Graph.deg,h1,hh]
    · have h0 : L.adj z u=false := by cases h : L.adj z u <;> simp_all
      cases h : L.adj z w <;> simp [Graph.deg,h0,h]
  have h3 : ∀ z∈U, L.deg U z≤3 := by
    intro z hz
    have h1 := hPair ha hb hab z hz
    have h2 := hPair hp hq hpq z hz
    have h3 := hPair hx hy hxy z hz
    have hh : L.deg U z=L.deg [a,b] z+L.deg [p,q] z+L.deg [x,y] z := by
      rw [hU]
      change L.deg ([a,b]++[p,q]++[x,y]) z=_
      rw [L.deg_append,L.deg_append]
    omega
  have hreg := degree_sum_exact L hn 3 (fun z hz => by
    by_cases h : 3≤L.deg U z
    · exact h
    · exfalso
      let T := U.erase z
      have hTL : T.length=5 := by rw [List.length_erase_of_mem hz,hL]
      have hTS : T⊆U := List.erase_sublist.subset
      have heq := L.cross_perm_left (List.perm_cons_erase hz) U
      rw [L.cross_cons] at heq
      change L.edges2 U=(L.deg U z : Int)+L.cross T U at heq
      have hbound := L.cross_le_of_deg T U 3 (fun y hy => h3 y (hTS hy))
      rw [hTL] at hbound
      omega) (by change L.edges2 U=_; rw [he,hL]; decide)
  let P := U.filter (L.adj a)
  let Q := U.filter (L.adj b)
  have hPL : P.length=3 := hreg a ha
  have hQL : Q.length=3 := hreg b hb
  have hPS : P⊆U := (List.filter_sublist ..).subset
  have hQS : Q⊆U := (List.filter_sublist ..).subset
  have hPn : P.Nodup := (List.filter_sublist ..).nodup hn
  have hQn : Q.Nodup := (List.filter_sublist ..).nodup hn
  have hPI : L.Ind P := trianglefree_neighbor_ind L hn ht ha
  have hQI : L.Ind Q := trianglefree_neighbor_ind L hn ht hb
  have hPQn : (P++Q).Nodup := List.nodup_append.mpr ⟨hPn,hQn,fun s hs t ht' he => by
    subst t
    exact ht a ha b hb s (hPS hs) hab (List.mem_filter.mp hs).2 (List.mem_filter.mp ht').2⟩
  have hPQS : P++Q⊆U := List.append_subset.mpr ⟨hPS,hQS⟩
  have hpp := diff_perm hn hPQn hPQS
  have hLen := diff_len hn hPQn hPQS
  simp only [List.length_append] at hLen
  have hEmpty : diff U (P++Q)=[] := List.length_eq_zero_iff.mp (by omega)
  rw [hEmpty,List.nil_append] at hpp
  refine ⟨hreg,P,Q,hpp,hPL,hQL,hPI,hQI,?_⟩
  intro s hs t ht'
  have hDeg := deg_split L hpp s
  have hDegP : L.deg P s=0 := by
    have emp : P.filter (L.adj s)=[] := List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
      obtain ⟨hzP,he⟩ := List.mem_filter.mp hz
      rw [hPI.2 s hs z hzP] at he
      contradiction)
    simp [Graph.deg,emp]
  have hdQ : L.deg Q s=3 := by
    have hh := hreg s (hPS hs)
    omega
  cases h : L.adj s t
  · have hsub : Q.filter (L.adj s)⊆Q.erase t := fun z hz => by
      obtain ⟨hzQ,he⟩ := List.mem_filter.mp hz
      have hne : z≠t := fun h' => by subst z; rw [h] at he; contradiction
      exact (List.mem_erase_of_ne hne).mpr hzQ
    have hh := ((List.filter_sublist ..).nodup hQn).length_le_of_subset hsub
    rw [List.length_erase_of_mem ht',hQL] at hh
    change L.deg Q s≤2 at hh
    omega
  · rfl
end Bipartite
#print axioms trianglefree_matching_k33

include hb in
theorem edge_center_no_four_gaps_trianglefree {S : List (Fin 170)} (hS : Edge51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {a b p q x y z w : Fin 170}
    (hn : [a,b,p,q,x,y,z,w].Nodup) (hC : [a,b,p,q,x,y,z,w]⊆(colorGraph c hs i).closed S v)
    (h1 : (colorGraph c hs i).adj a b=false)
    (htri : ¬∃ I : List (Fin 170), I⊆(colorGraph c hs i).closed S v ∧ I.length=3 ∧ (colorGraph c hs i).Ind I)
    (h2 : (colorGraph c hs i).adj p q=false) (h3 : (colorGraph c hs i).adj x y=false) (h4 : (colorGraph c hs i).adj z w=false) :
    False := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  let A := [a,b]
  let B := [p,q]
  let D := [x,y]
  let E := [z,w]
  let U := A++B++D++E
  have hUn : U.Nodup := hn
  have hUC : U⊆C := hC
  have hUL : U.length=8 := rfl
  have hAB : A++B⊆U := by simp [A,B,D,E,U]
  have hAD : A++D⊆U := by simp [A,B,D,E,U]
  have hBD : B++D⊆U := by simp [A,B,D,E,U]
  have hAU : A⊆U := fun _ hz => hAB (List.mem_append.mpr (Or.inl hz))
  have hBU : B⊆U := fun _ hz => hAB (List.mem_append.mpr (Or.inr hz))
  have hDU : D⊆U := by simp [A,B,D,E,U]
  have hEU : E⊆U := List.subset_append_right _ _
  have hN : (A++B).Nodup ∧ (A++D).Nodup ∧ (B++D).Nodup := by
    change [a,b,p,q].Nodup ∧ [a,b,x,y].Nodup ∧ [p,q,x,y].Nodup
    simp at hn ⊢
    grind
  have hABne : a≠b ∧ p≠q ∧ x≠y ∧ z≠w := by simp at hn; grind
  have hIA := ind_pair G hABne.1 h1
  have hIB := ind_pair G hABne.2.1 h2
  have hIE := ind_pair G hABne.2.2.2 h4
  have hID := ind_pair G hABne.2.2.1 h3
  obtain ⟨_,_,hcut,hdom⟩ := edge_center_constraints hs hb i hS hv hd
  change (∀ I : List (Fin 170), I.Nodup→I⊆C→
    2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤54) at hcut
  change (∀ I : List (Fin 170), G.Ind I→I⊆C→
    (I.length=2→12≤G.cross I F) ∧ (I.length=3→25≤G.cross I F) ∧
    (I.length=4→37≤G.cross I F)) at hdom
  have hX1 := (hdom A hIA (fun _ hz => hUC (hAU hz))).1 rfl
  have hX2 := (hdom B hIB (fun _ hz => hUC (hBU hz))).1 rfl
  have hX3 := (hdom D hID (fun _ hz => hUC (hDU hz))).1 rfl
  have hX4 := (hdom E hIE (fun _ hz => hUC (hEU hz))).1 rfl
  have hcu := hcut U hUn hUC
  rw [hUL] at hcu
  change 2*G.cross (A++B++D++E) F+G.edges2 U-56≤54 at hcu
  rw [G.cross_append_left,G.cross_append_left,G.cross_append_left] at hcu
  have h12 := pair_cross_of_no_triple G hN.1 (fun _ hz => hUC (hAB hz)) h1 h2 htri
  have h13 := pair_cross_of_no_triple G hN.2.1 (fun _ hz => hUC (hAD hz)) h1 h3 htri
  have h23 := pair_cross_of_no_triple G hN.2.2 (fun _ hz => hUC (hBD hz)) h2 h3 htri
  change 2≤G.cross A B at h12
  change 2≤G.cross A D at h13
  change 2≤G.cross B D at h23
  have hE := edges2_three_parts G A B D
  change G.edges2 (A++B++D)=_ at hE
  rw [show G.edges2 A=0 from edges2_ind G hIA,show G.edges2 B=0 from edges2_ind G hIB,
    show G.edges2 D=0 from edges2_ind G hID] at hE

  have h14 := pair_cross_of_no_triple G
    (show [a,b,z,w].Nodup from by simp at hn ⊢; grind)
    (show [a,b,z,w]⊆C from fun _ hz => hUC (by simp [A,B,D,E,U] at hz ⊢; grind))
    h1 h4 htri
  change 2≤G.cross A E at h14
  have h24 := pair_cross_of_no_triple G
    (show [p,q,z,w].Nodup from by simp at hn ⊢; grind)
    (show [p,q,z,w]⊆C from fun _ hz => hUC (by simp [A,B,D,E,U] at hz ⊢; grind))
    h2 h4 htri
  change 2≤G.cross B E at h24
  have h34 := pair_cross_of_no_triple G
    (show [x,y,z,w].Nodup from by simp at hn ⊢; grind)
    (show [x,y,z,w]⊆C from fun _ hz => hUC (by simp [A,B,D,E,U] at hz ⊢; grind))
    h3 h4 htri
  change 2≤G.cross D E at h34
  have hParts := edges2_partition G (List.Perm.refl U)
  change G.edges2 U=G.edges2 (A++B++D)+G.edges2 E+2*G.cross (A++B++D) E at hParts
  rw [G.cross_append_left,G.cross_append_left,show G.edges2 E=0 from edges2_ind G hIE] at hParts
  omega
#print axioms edge_center_no_four_gaps_trianglefree


include hb in
theorem edge_center_matching_structure {S : List (Fin 170)} (hS : Edge51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {a b p q x y : Fin 170}
    (hn : [a,b,p,q,x,y].Nodup) (hC : [a,b,p,q,x,y]⊆(colorGraph c hs i).closed S v)
    (ht : TriangleFreeOn (opposite (colorGraph c hs i)) ((colorGraph c hs i).closed S v))
    (h1 : (opposite (colorGraph c hs i)).adj a b=true)
    (h2 : (opposite (colorGraph c hs i)).adj p q=true)
    (h3 : (opposite (colorGraph c hs i)).adj x y=true) :
    let G := colorGraph c hs i
    let L := opposite G
    let U := [a,b,p,q,x,y]
    (∀ z∈U, L.deg U z=3) ∧ ∃ P Q : List (Fin 170),
      P++Q~U ∧ P.length=3 ∧ Q.length=3 ∧ L.Ind P ∧ L.Ind Q ∧
        ∀ s∈P, ∀ t∈Q, L.adj s t=true := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let L := opposite G
  let U := [a,b,p,q,x,y]
  have htri : ¬∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I := by
    rintro ⟨I,hIC,hIL,hI⟩
    obtain ⟨s,t,u,hr⟩ : ∃ s t u, I=[s,t,u] := by
      cases I with
      | nil => simp at hIL
      | cons s I =>
        cases I with
        | nil => simp at hIL
        | cons t I =>
          cases I with
          | nil => simp at hIL
          | cons u I =>
            have e : I=[] := List.length_eq_zero_iff.mp
              (by simp only [List.length_cons] at hIL; omega)
            exact ⟨s,t,u,by simp [e]⟩
    subst I
    have hN : s≠t ∧ s≠u ∧ t≠u := by have h' := hI.1; simp at h'; grind
    have hAdj {x y : Fin 170} (hx : x∈[s,t,u]) (hy : y∈[s,t,u]) (he : x≠y) :
        L.adj x y=true := by simp [L,opposite,he,hI.2 x hx y hy]
    exact ht s (hIC (by simp)) t (hIC (by simp)) u (hIC (by simp))
      (hAdj (by simp) (by simp) hN.1) (hAdj (by simp) (by simp) hN.2.1)
      (hAdj (by simp) (by simp) hN.2.2)
  have he := edge_center_matching_eq hs hb i hS hv hd hn hC (opp_split G h1).2 htri
    (opp_split G h2).2 (opp_split G h3).2
  have he12 := he.2.2.1
  change G.edges2 U=12 at he12
  have he' := complement_edges G hn
  change G.edges2 U+L.edges2 U=30 at he'
  have hu : TriangleFreeOn L U := fun a ha b hb d hd => ht a (hC ha) b (hC hb) d (hC hd)
  exact trianglefree_matching_k33 L hn rfl hu (by change L.edges2 U=18; omega) rfl h1 h2 h3

#print axioms edge_center_matching_structure


theorem neighbor_attaches_to_whole_shore {V : Type} [DecidableEq V] (L : Graph V)
    {C P Q : List V} (hN : (P++Q).Nodup) (hPC : P++Q⊆C)
    (hPL : P.length=3) (hQL : Q.length=3)
    (ht : TriangleFreeOn L C)
    (hK : ∀ a b p q x y : V, [a,b,p,q,x,y].Nodup → [a,b,p,q,x,y]⊆C →
      L.adj a b=true → L.adj p q=true → L.adj x y=true →
        ∀ z∈[a,b,p,q,x,y], L.deg [a,b,p,q,x,y] z=3)
    (hAll : ∀ x∈P, ∀ y∈Q, L.adj x y=true)
    {z p : V} (hz : z∈C) (hzP : z∉P++Q) (hp : p∈P) (he : L.adj z p=true) :
    ∀ x∈P, L.adj z x=true := by
  let R := P.erase p
  have hRl : R.length=2 := by rw [List.length_erase_of_mem hp,hPL]
  have pair_list (T : List V) (hT : T.length=2) : ∃ a b, T=[a,b] := by
    cases T with
    | nil => simp at hT
    | cons a T =>
      cases T with
      | nil => simp at hT
      | cons b T =>
        have e : T=[] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hT; omega)
        exact ⟨a,b,by simp [e]⟩
  obtain ⟨a,b,hr⟩ := pair_list R hRl
  obtain ⟨d,e,f,hQ⟩ : ∃ d e f, Q=[d,e,f] := by
    cases Q with
    | nil => simp at hQL
    | cons d Q =>
      cases Q with
      | nil => simp at hQL
      | cons e Q =>
        cases Q with
        | nil => simp at hQL
        | cons f Q =>
          have he : Q=[] := List.length_eq_zero_iff.mp
            (by simp only [List.length_cons] at hQL; omega)
          exact ⟨d,e,f,by simp [he]⟩
  have hP := List.perm_cons_erase hp
  change P~p::R at hP
  rw [hr] at hP
  have hPerm : P++Q~[p,a,b,d,e,f] := by rw [hQ]; exact List.Perm.append_right _ hP
  have hn : [p,a,b,d,e,f].Nodup := hPerm.nodup_iff.mp hN
  have hC : [p,a,b,d,e,f]⊆C := fun _ h => hPC (hPerm.mem_iff.mpr h)
  have hzU : z∉[p,a,b,d,e,f] := fun h => hzP (hPerm.mem_iff.mpr h)
  have hD (t : V) (htQ : t∈Q) : L.adj z t=false := by
    cases he' : L.adj z t
    · rfl
    · exact False.elim (ht z hz p (hPC (List.mem_append.mpr (Or.inl hp))) t
        (hPC (List.mem_append.mpr (Or.inr htQ))) he he' (hAll p hp t htQ))
  have hdQ : d∈Q := by simp [hQ]
  have heQ : e∈Q := by simp [hQ]
  have haP : a∈P := hP.mem_iff.mpr (by simp)
  have hbP : b∈P := hP.mem_iff.mpr (by simp)
  have hZd := hD d hdQ
  have hZe := hD e heQ
  have hN6 : [z,p,a,d,b,e].Nodup := by
    simp at hn hzU ⊢
    grind
  have hS6 : [z,p,a,d,b,e]⊆C := by
    simp
    exact ⟨hz,hC (by simp),hC (by simp),hC (by simp),hC (by simp),hC (by simp)⟩
  have hh := hK z p a d b e hN6 hS6 he (hAll a haP d hdQ) (hAll b hbP e heQ) z (by simp)
  have h1 : L.adj z a=true ∧ L.adj z b=true := by
    cases ha : L.adj z a <;> cases hb : L.adj z b <;>
      simp [Graph.deg,L.loopless,he,hZd,hZe,ha,hb] at hh ⊢
  intro t ht
  have h := hP.mem_iff.mp ht
  simp at h
  rcases h with hp|ha|hb
  · rw [hp]; exact he
  · rw [ha]; exact h1.1
  · rw [hb]; exact h1.2

#print axioms neighbor_attaches_to_whole_shore


include hb in
theorem edge_center_shore_attachments {S : List (Fin 170)} (hS : Edge51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {a b p q x y : Fin 170}
    (hn : [a,b,p,q,x,y].Nodup) (hC : [a,b,p,q,x,y]⊆(colorGraph c hs i).closed S v)
    (ht : TriangleFreeOn (opposite (colorGraph c hs i)) ((colorGraph c hs i).closed S v))
    (h1 : (opposite (colorGraph c hs i)).adj a b=true)
    (h2 : (opposite (colorGraph c hs i)).adj p q=true)
    (h3 : (opposite (colorGraph c hs i)).adj x y=true) :
    let G := colorGraph c hs i
    let L := opposite G
    let C := G.closed S v
    let U := [a,b,p,q,x,y]
    ∃ P Q : List (Fin 170), P++Q~U ∧ P.length=3 ∧ Q.length=3 ∧ L.Ind P ∧ L.Ind Q ∧
        (∀ s∈P, ∀ t∈Q, L.adj s t=true) ∧
        ∀ z∈C, z∉U →
          (∀ s∈U, L.adj z s=false) ∨
          ((∀ s∈P, L.adj z s=true) ∧ (∀ t∈Q, L.adj z t=false)) ∨
          ((∀ s∈P, L.adj z s=false) ∧ (∀ t∈Q, L.adj z t=true)) := by
  let G := colorGraph c hs i
  let L := opposite G
  let C := G.closed S v
  let U := [a,b,p,q,x,y]
  obtain ⟨_,P,Q,hPQ,hP3,hQ3,hPI,hQI,hAll⟩ :=
    edge_center_matching_structure hs hb i hS hv hd hn hC ht h1 h2 h3
  change P++Q~U at hPQ
  have hPC : P++Q⊆C := fun _ hz => hC (hPQ.mem_iff.mp hz)
  have hN : (P++Q).Nodup := hPQ.nodup_iff.mpr hn
  have hRev : Q++P⊆C := fun _ hz => hPC (List.perm_append_comm.mem_iff.mp hz)
  have hNr : (Q++P).Nodup := List.perm_append_comm.nodup_iff.mpr hN
  have all6 (a b p q x y : Fin 170) (hN : [a,b,p,q,x,y].Nodup) (hC : [a,b,p,q,x,y]⊆C)
      (h1 : L.adj a b=true) (h2 : L.adj p q=true) (h3 : L.adj x y=true) :
      ∀ z∈[a,b,p,q,x,y], L.deg [a,b,p,q,x,y] z=3 :=
    (edge_center_matching_structure hs hb i hS hv hd hN hC ht h1 h2 h3).1
  refine ⟨P,Q,hPQ,hP3,hQ3,hPI,hQI,hAll,?_⟩
  intro z hz hzu
  by_cases ha : ∃ p∈P, L.adj z p=true
  · obtain ⟨p,hp,hzp⟩ := ha
    apply Or.inr
    apply Or.inl
    refine ⟨neighbor_attaches_to_whole_shore L hN hPC hP3 hQ3 ht all6 hAll
      hz (fun h => hzu (hPQ.mem_iff.mp h)) hp hzp,?_⟩
    intro w hw
    cases he : L.adj z w
    · rfl
    · exact False.elim (ht z hz p (hPC (List.mem_append.mpr (Or.inl hp))) w
        (hPC (List.mem_append.mpr (Or.inr hw))) hzp he (hAll p hp w hw))
  · have hFalseP : ∀ p∈P, L.adj z p=false := by
      intro p hp
      cases he : L.adj z p
      · rfl
      · exact False.elim (ha ⟨p,hp,he⟩)
    by_cases hB : ∃ q∈Q, L.adj z q=true
    · obtain ⟨q,hq,hzq⟩ := hB
      exact Or.inr (Or.inr ⟨hFalseP,neighbor_attaches_to_whole_shore L hNr hRev hQ3 hP3 ht all6
        (fun s hs t ht => (L.symm _ _).trans (hAll t ht s hs)) hz
        (fun h => hzu (hPQ.mem_iff.mp (List.perm_append_comm.mem_iff.mp h))) hq hzq⟩)
    · apply Or.inl
      intro s hs
      rcases List.mem_append.mp (hPQ.mem_iff.mpr hs) with hs|hs
      · exact hFalseP s hs
      · cases he : L.adj z s
        · rfl
        · exact False.elim (hB ⟨s,hs,he⟩)

#print axioms edge_center_shore_attachments

end EG617F51Eq
