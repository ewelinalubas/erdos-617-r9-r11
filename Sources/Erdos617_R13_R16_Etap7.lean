import Erdos617_R13_R16_Etap6

namespace EG617H66
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The cut bound PRZ also records the slack of vertices omitted from U. -/
theorem cut_slack_exact {S C F U : List V} (hp : C++F ~ S) (hn : C.Nodup)
    (hu : U.Nodup) (hs : U ⊆ C) :
    let W := diff C U
    G.edges2 S-G.edges2 F-(C.length : Int)*((C.length : Int)-1) -
      (2*G.cross U F + G.edges2 U - (U.length : Int)*((U.length : Int)-1)) =
      2*(G.cross W S-(W.length : Int)*((C.length : Int)-1)) +
      ((W.length : Int)*((W.length : Int)-1)-G.edges2 W) := by
  let W := diff C U
  have hw : W++U ~ C := diff_perm hn hu hs
  have hlen := hw.length_eq
  simp only [List.length_append] at hlen
  have hlenI : (C.length : Int) = (W.length : Int)+U.length := by omega
  have h1 := G.removed_exact S C F hp
  have h2 : G.cross C S = G.edges2 C + G.cross C F := by
    unfold Graph.edges2
    rw [G.cross_sym C S, ← G.cross_perm_left hp C, G.cross_sym (C++F) C,
      G.cross_append_right]
  have h3 : G.cross C F = G.cross W F + G.cross U F := by
    rw [← G.cross_perm_left hw F, G.cross_append_left]
  have h4 := edges2_partition G hw
  have h5 : G.cross W S = G.edges2 W + G.cross W U + G.cross W F := by
    rw [G.cross_sym W S, ← G.cross_perm_left hp W, G.cross_sym (C++F) W,
      G.cross_append_right, G.cross_sym W C, ← G.cross_perm_left hw W,
      G.cross_append_left, G.cross_sym U W]
    rfl
  have hpol : 2*((W.length : Int)*((C.length : Int)-1)) -
        (W.length : Int)*((W.length : Int)-1) =
      (C.length : Int)*((C.length : Int)-1) -
        (U.length : Int)*((U.length : Int)-1) := by
    rw [hlenI]
    grind
  change _ = 2*(G.cross W S-(W.length : Int)*((C.length : Int)-1)) +
    ((W.length : Int)*((W.length : Int)-1)-G.edges2 W)
  omega

/-- If the sum of degrees meets the minimum-degree lower bound, every
    vertex counted in the sum attains that minimum. -/
theorem degree_sum_exact {S W : List V} (_hn : W.Nodup) (k : Nat)
    (hmin : ∀ x ∈ W, k ≤ G.deg S x)
    (heq : G.cross W S = (W.length : Int)*k) :
    ∀ x ∈ W, G.deg S x = k := by
  intro x hx
  let T := W.erase x
  have hs : T ⊆ W := List.erase_sublist.subset
  have hh := G.cross_ge_of_deg T S k (fun y hy => hmin y (hs hy))
  have hl : T.length+1=W.length := by
    have hh := List.length_erase_of_mem hx
    have hp := List.length_pos_of_mem hx
    change T.length=W.length-1 at hh
    omega
  have hp := G.cross_perm_left (List.perm_cons_erase hx) S
  rw [G.cross_cons] at hp
  change G.cross W S = (G.deg S x : Int)+G.cross T S at hp
  rw [heq] at hp
  have hprod : (W.length : Int)*k = (T.length : Int)*k+k := by
    have h : (W.length : Int) = (T.length : Int)+1 := by omega
    rw [h,Int.add_mul,Int.one_mul]
  have hxD := hmin x hx
  omega

/-- For nonadjacent x,y in a cut, degree of y in the child of x is
    bounded by the two cross-degrees when x has degree |C|-1. -/
theorem change_center_degree {S C F : List V} (hn : S.Nodup)
    (hp : C++F ~ S) {x y : V} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x≠y) (h0 : G.adj x y=false)
    (hd : G.deg S x+1=C.length) :
    G.deg (G.outside S [x]) y+1 ≤ G.deg F x+G.deg F y := by
  let W := G.outside C [x]
  have hCn := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).1
  have hyW : y ∈ W := G.outside_mem.mpr ⟨hy,by simpa using Ne.symm hxy,
    by simpa using h0⟩
  have hsub : G.outside S [x] ⊆ F++W := by
    intro z hz
    obtain ⟨hzS,hzI,hz0⟩ := G.outside_mem.mp hz
    have hzC := List.mem_append.mp (hp.mem_iff.mpr hzS)
    exact List.mem_append.mpr (hzC.elim
      (fun h => Or.inr (G.outside_mem.mpr ⟨h,hzI,hz0⟩)) Or.inl)
  have hn' : (G.outside S [x]).Nodup := (List.filter_sublist ..).nodup hn
  have hdy := deg_mono G hn' hsub (x := y)
  rw [G.deg_append] at hdy
  have hW := (G.closed_perm C x).length_eq
  simp only [List.length_append,G.closed_length hCn hx] at hW
  change G.deg C x+1+W.length=C.length at hW
  have hpart := deg_split G hp x
  have hWdy := G.deg_lt_size hyW
  omega

#print axioms cut_slack_exact
#print axioms change_center_degree
end EG617H66

namespace EG617H66
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues

section Balanced
variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem center66_tight {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 5)
    {v : Fin 170} (hv : v ∈ H) (h13 : (colorGraph c hs i).deg H v=13) :
    let G := colorGraph c hs i
    let C := G.closed H v
    let F := G.outside H [v]
    TriangleFreeOn (opposite G) C ∧ 6 < (opposite G).edges2 C ∧
      (∀ y ∈ F, G.deg F y=14) ∧ G.edges2 H-G.edges2 F=226 := by
  let G := colorGraph c hs i
  let C := G.closed H v
  let F := G.outside H [v]
  have hL : H.length=66 := G.min_length hc
  have hp : C++F ~ H := G.closed_perm H v
  have hCL : C.length=14 := (G.closed_length hc.1 hv).trans (by rw [h13])
  have hFL : F.length=52 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    omega
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hc.1)
  have hCS : C⊆H := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hFS : F⊆H := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hBF : G.Bound F 4 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hFK : ∀ I : List (Fin 170), I⊆F → Clique G I → I.length=13 → False :=
    fun I hIF hK hIL => no_core_clique hs hb hc (by decide) (by decide)
      hK (fun _ hx => hFS (hIF hx)) hIL
  have hF := residue52_lower hs hb i hN.2.1 hFL hBF hFK
  change 104≤G.pot 13 F 4 ∧ _ at hF
  have hFe : 728≤G.edges2 F := by
    have hh := hF.1
    unfold Graph.pot at hh
    rw [hFL] at hh
    omega
  have hHe := core66_budget hs hb i hc
  change G.edges2 H≤954 at hHe
  have hLoss : G.edges2 H-G.edges2 F≤226 := by omega
  have hm : ∀ x ∈ C, C.length-1≤G.deg H x := fun x hx => by
    rw [hCL]; exact G.min_degree hc (hCS hx)
  have hTriangle : TriangleFreeOn (opposite G) C := by
    intro x hx y hy z hz hxy hxz hyz
    obtain ⟨hn1,he1⟩ := opp_split G hxy
    obtain ⟨hn2,he2⟩ := opp_split G hxz
    obtain ⟨hn3,he3⟩ := opp_split G hyz
    have hI := ind_triple G hn1 hn2 hn3 he1 he2 he3
    have hIC : [x,y,z]⊆C := by simpa using And.intro hx (And.intro hy hz)
    have hDom := cut_domination G hc hc.1 (fun _ h => h) hc.2.1.1 hp hIC hI (by simp)
    have hcut := cut_cost G hp hN.1 hI.1 hIC hm (by omega)
    rw [hCL,edges2_ind G hI] at hcut
    rw [hFL] at hDom
    change 26≤G.cross [x,y,z] F at hDom
    change 2*G.cross [x,y,z] F+0-6 ≤ G.edges2 H-G.edges2 F-182 at hcut
    omega
  have hCt := color_tur_cap hs hb i hN.1 1
  change G.edges2 C≤_ at hCt
  rw [hCL] at hCt
  have hOpp : 6 < (opposite G).edges2 C := by
    have hh := complement_edges G hN.1
    rw [hCL] at hh
    omega
  have hIC : NoInd13 (opposite G) C :=
    noInd13_of_noClique G hCS (fun I hi hK hIL =>
      no_core_clique hs hb hc (by decide) (by decide) hK hi hIL)
  obtain ⟨a,b,p,q,hN',hSub,hab,hpq⟩ := disjoint_edges_14 (opposite G) hN.1 hCL hIC hOpp
  have h1 := opp_split G hab
  have h2 := opp_split G hpq
  have hAB : [a,b]⊆C := fun z h => by
    have hh : z∈[a,b]++[p,q] := List.mem_append.mpr (Or.inl h)
    exact hSub hh
  have hPQ : [p,q]⊆C := fun z h => by
    have hh : z∈[a,b]++[p,q] := List.mem_append.mpr (Or.inr h)
    exact hSub hh
  have hdom1 := cut_domination G hc hc.1 (fun _ h => h) hc.2.1.1 hp
    hAB (ind_pair G h1.1 h1.2) (by simp)
  have hdom2 := cut_domination G hc hc.1 (fun _ h => h) hc.2.1.1 hp
    hPQ (ind_pair G h2.1 h2.2) (by simp)
  rw [hFL] at hdom1 hdom2
  change 13≤G.cross [a,b] F at hdom1
  change 13≤G.cross [p,q] F at hdom2
  have hNo3 : ¬∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I := by
    rintro ⟨I,hIS,hIL,hInd⟩
    cases I with
    | nil => simp at hIL
    | cons x I =>
      cases I with
      | nil => simp at hIL
      | cons y I =>
        cases I with
        | nil => simp at hIL
        | cons z I =>
          have hnil : I=[] := by simpa using hIL
          subst I
          have hN : x≠y ∧ x≠z ∧ y≠z := by have h := hInd.1; simp at h; grind
          have hx := hIS (show x∈[x,y,z] by simp)
          have hy := hIS (show y∈[x,y,z] by simp)
          have hz := hIS (show z∈[x,y,z] by simp)
          have e1 := hInd.2 x (by simp) y (by simp)
          have e2 := hInd.2 x (by simp) z (by simp)
          have e3 := hInd.2 y (by simp) z (by simp)
          exact hTriangle x hx y hy z hz (by simp [opposite,hN.1,e1])
            (by simp [opposite,hN.2.1,e2]) (by simp [opposite,hN.2.2,e3])
  have hQuad := no_triangle_red_quad G hN' hSub h1.2 hNo3
  have hcut := cut_cost G hp hN.1 hN' hSub hm (by omega)
  have hsum : G.cross [a,b,p,q] F=G.cross [a,b] F+G.cross [p,q] F :=
    G.cross_append_left [a,b] [p,q] F
  rw [hsum,hCL] at hcut
  change 2*(G.cross [a,b] F+G.cross [p,q] F)+G.edges2 [a,b,p,q]-12 ≤
    G.edges2 H-G.edges2 F-182 at hcut
  have hFe' : G.edges2 F=728 := by omega
  have hReq : G.pot 13 F 4=104 := by unfold Graph.pot; rw [hFe',hFL]; decide
  change _ ∧ _ ∧ (∀ y∈F, G.deg F y=14) ∧ _
  refine ⟨hTriangle,hOpp,?_,?_⟩
  · have hh : (colorGraph c hs i).pot 13 F 4=104 := hReq
    exact hF.2 hh
  · change G.edges2 H-G.edges2 F=226
    omega

#print axioms center66_tight
end Balanced
end EG617H66

namespace EG617H66
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues
variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem matching66_tight {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 5)
    {v : Fin 170} (hv : v∈H) (h13 : (colorGraph c hs i).deg H v=13)
    {a b p q : Fin 170}
    (hN : [a,b,p,q].Nodup) (hSub : [a,b,p,q]⊆(colorGraph c hs i).closed H v)
    (hab : (colorGraph c hs i).adj a b=false)
    (hpq : (colorGraph c hs i).adj p q=false) :
    let G := colorGraph c hs i
    let C := G.closed H v
    (∀ x∈diff C [a,b,p,q], G.deg H x=13) ∧ G.deg H a≠13 := by
  let G := colorGraph c hs i
  let C := G.closed H v
  let F := G.outside H [v]
  let U := [a,b,p,q]
  let W := diff C U
  have hp : C++F ~ H := G.closed_perm H v
  have hN' := List.nodup_append.mp (hp.nodup_iff.mpr hc.1)
  have hCL : C.length=14 := (G.closed_length hc.1 hv).trans (by rw [h13])
  have hHL : H.length=66 := G.min_length hc
  have hFL : F.length=52 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    omega
  have hCS : C⊆H := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hMin : ∀ x∈C, 13≤G.deg H x := fun x hx => G.min_degree hc (hCS hx)
  obtain ⟨hTri,_,_,hLoss⟩ := center66_tight hs hb i hc hv h13
  change TriangleFreeOn (opposite G) C at hTri
  change G.edges2 H-G.edges2 F=226 at hLoss
  have hne : a≠b ∧ p≠q := by simp at hN; grind
  have hAB : [a,b]⊆C := fun z h => by
    have hh : z∈[a,b]++[p,q] := List.mem_append.mpr (Or.inl h)
    exact hSub hh
  have hPQ : [p,q]⊆C := fun z h => by
    have hh : z∈[a,b]++[p,q] := List.mem_append.mpr (Or.inr h)
    exact hSub hh
  have h1 := cut_domination G hc hc.1 (fun _ h => h) hc.2.1.1 hp
    hAB (ind_pair G hne.1 hab) (by simp)
  have h2 := cut_domination G hc hc.1 (fun _ h => h) hc.2.1.1 hp
    hPQ (ind_pair G hne.2 hpq) (by simp)
  rw [hFL] at h1 h2
  change 13≤G.cross [a,b] F at h1
  change 13≤G.cross [p,q] F at h2
  have hNo3 : ¬∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I := by
    rintro ⟨I,hIS,hIL,hInd⟩
    cases I with
    | nil => simp at hIL
    | cons x I =>
      cases I with
      | nil => simp at hIL
      | cons y I =>
        cases I with
        | nil => simp at hIL
        | cons z I =>
          have hnil : I=[] := by simpa using hIL
          subst I
          have hN : x≠y ∧ x≠z ∧ y≠z := by have h := hInd.1; simp at h; grind
          have hx := hIS (show x∈[x,y,z] by simp)
          have hy := hIS (show y∈[x,y,z] by simp)
          have hz := hIS (show z∈[x,y,z] by simp)
          have e1 := hInd.2 x (by simp) y (by simp)
          have e2 := hInd.2 x (by simp) z (by simp)
          have e3 := hInd.2 y (by simp) z (by simp)
          exact hTri x hx y hy z hz (by simp [opposite,hN.1,e1])
            (by simp [opposite,hN.2.1,e2]) (by simp [opposite,hN.2.2,e3])
  have hQuad := no_triangle_red_quad G hN hSub hab hNo3
  have he := cut_slack_exact G hp hN'.1 hN hSub
  dsimp only at he
  change _ = 2*(G.cross W H-(W.length : Int)*((C.length : Int)-1))+
    ((W.length : Int)*((W.length : Int)-1)-G.edges2 W) at he
  have hsum : G.cross U F = G.cross [a,b] F+G.cross [p,q] F :=
    G.cross_append_left [a,b] [p,q] F
  change G.edges2 H - G.edges2 F - _ -
    (2*G.cross U F + G.edges2 U-(U.length : Int)*((U.length : Int)-1)) = _ at he
  rw [hLoss,hCL] at he
  have hWmin : ∀ x∈W, 13≤G.deg H x := fun x hx => hMin x (mem_diff.mp hx).1
  have hWlow := G.cross_ge_of_deg W H 13 hWmin
  have hWup := G.cross_self_bound W
  have hExact : 44-(2*G.cross U F+G.edges2 U-12)=
      2*(G.cross W H-(W.length : Int)*13)+
        ((W.length : Int)*((W.length : Int)-1)-G.edges2 W) := he
  have hBoth : 26≤G.cross U F := by rw [hsum]; omega
  have hQU : 4≤G.edges2 U := hQuad
  have hc' : G.cross W H=(W.length : Int)*13 := by omega
  have habsum : G.cross [a,b] F=13 := by
    have hh : G.cross U F=26 := by omega
    rw [hsum] at hh
    omega
  change (∀ x∈W, G.deg H x=13) ∧ G.deg H a≠13
  refine ⟨degree_sum_exact G (diff_nodup hN'.1) 13 hWmin hc',?_⟩
  intro ha13
  have haC := hAB (by simp : a∈[a,b])
  have hbC := hAB (by simp : b∈[a,b])
  obtain ⟨_,_,hFa,_⟩ := center66_tight hs hb i hc (hCS haC) ha13
  have hbF : b∈G.outside H [a] :=
    G.outside_mem.mpr ⟨hCS hbC,by simpa using Ne.symm hne.1,
      by simpa using hab⟩
  have hbad := change_center_degree G hc.1 hp haC hbC hne.1 hab (by rw [ha13,hCL])
  have hreg := hFa b hbF
  change G.deg (G.outside H [a]) b=14 at hreg
  rw [G.cross_cons,G.cross_cons,G.cross_nil_left] at habsum
  omega

include hb in
theorem exclude66_degree13 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 5)
    {v : Fin 170} (hv : v∈H) (h13 : (colorGraph c hs i).deg H v=13) : False := by
  let G := colorGraph c hs i
  let C := G.closed H v
  let L := opposite G
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hc.1
  have hCS : C⊆H := (List.filter_sublist ..).subset
  have hCL : C.length=14 := (G.closed_length hc.1 hv).trans (by rw [h13])
  obtain ⟨_,hOpp,_,_⟩ := center66_tight hs hb i hc hv h13
  have hIC : NoInd13 L C := noInd13_of_noClique G hCS
    (fun I hi hK hIL => no_core_clique hs hb hc (by decide) (by decide) hK hi hIL)
  obtain ⟨a,b,p,q,hN,hU,hab,hpq⟩ := disjoint_edges_14 L hCn hCL hIC hOpp
  let U := [a,b,p,q]
  let W := diff C U
  obtain ⟨hW,_⟩ := matching66_tight hs hb i hc hv h13 hN hU
    (opp_split G hab).2 (opp_split G hpq).2
  have hu : ∀ x∈W, ∀ y∈C, L.adj x y=false := by
    intro x hx y hy
    cases he : L.adj x y
    · rfl
    · exfalso
      have ⟨hxC,hxU⟩ := mem_diff.mp hx
      have hxy := (opp_split G he).1
      have hxy0 := (opp_split G he).2
      have hC4 : a∈C ∧ b∈C ∧ p∈C ∧ q∈C := by simpa using hU
      have hN4 : a≠b ∧ a≠p ∧ a≠q ∧ b≠p ∧ b≠q ∧ p≠q := by simp at hN; grind
      have hnotA : x≠a ∧ x≠b ∧ x≠p ∧ x≠q := by simpa [U] using hxU
      by_cases hyab : y=a ∨ y=b
      · have hyn : y≠p ∧ y≠q := by grind
        have hN' : [x,y,p,q].Nodup := by simp [hxy,hnotA.2.2.1,hnotA.2.2.2,hyn.1,hyn.2,hN4.2.2.2.2.2]
        have hSub' : [x,y,p,q]⊆C := by
          simpa using And.intro hxC (And.intro hy (And.intro hC4.2.2.1 hC4.2.2.2))
        have hh := (matching66_tight hs hb i hc hv h13 hN' hSub' hxy0 (opp_split G hpq).2).2
        exact hh (hW x hx)
      · have hyn : y≠a ∧ y≠b := by simpa using hyab
        have hN' : [x,y,a,b].Nodup := by simp [hxy,hnotA.1,hnotA.2.1,hyn.1,hyn.2,hN4.1]
        have hSub' : [x,y,a,b]⊆C := by
          simpa using And.intro hxC (And.intro hy (And.intro hC4.1 hC4.2.1))
        have hh := (matching66_tight hs hb i hc hv h13 hN' hSub' hxy0 (opp_split G hab).2).2
        exact hh (hW x hx)
  have hWc := cross_zero_of_no_edges L hu
  have hp : W++U~C := diff_perm hCn hN hU
  have hh := L.cross_perm_left hp C
  rw [L.cross_append_left,hWc,L.cross_sym U C,← L.cross_perm_left hp U,L.cross_append_left] at hh
  have hWU := cross_zero_of_no_edges L (fun x hx y hy => hu x hx y (hU hy))
  rw [hWU] at hh
  change _ = L.edges2 C at hh
  have hUc := L.cross_self_bound U
  change L.edges2 U≤12 at hUc
  have hCt := color_tur_cap hs hb i hCn 1
  change G.edges2 C≤_ at hCt
  rw [hCL] at hCt
  have hm := complement_edges G hCn
  rw [hCL] at hm
  change G.edges2 C+L.edges2 C=_ at hm
  change 0+(0+L.edges2 U)=L.edges2 C at hh
  omega

include hb in
theorem h66_must_have_min14 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 5) :
    ∃ v∈H, (colorGraph c hs i).deg H v=14 ∧
      ∀ x∈H, 14≤(colorGraph c hs i).deg H x := by
  let G := colorGraph c hs i
  have hHL : H.length=66 := G.min_length hc
  have hne : H≠[] := by intro hf; simp [hf] at hHL
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hMin := G.min_degree hc hv
  have hMin' : 14≤G.deg H v := by
    by_cases h : G.deg H v=13
    · exact False.elim (exclude66_degree13 hs hb i hc hv h)
    · omega
  have Hmin : ∀ x∈H, 14≤G.deg H x := fun x hx => Nat.le_trans hMin' (hm x hx)
  refine ⟨v,hv,?_,Hmin⟩
  by_cases h : G.deg H v=14
  · exact h
  · have hh : ∀ x∈H, 15≤G.deg H x := fun x hx => by
      have hh := hm x hx
      omega
    have hlow := G.cross_ge_of_deg H H 15 hh
    rw [hHL] at hlow
    change _≤G.edges2 H at hlow
    have hu := core66_budget hs hb i hc
    change G.edges2 H≤954 at hu
    omega

#print axioms matching66_tight
#print axioms exclude66_degree13
#print axioms h66_must_have_min14
end EG617H66

