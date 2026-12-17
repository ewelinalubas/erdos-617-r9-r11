import Erdos617_R13_R16_Etap12
namespace EG617F64
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical EG617Min14

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
structure Bad64 (G : Graph (Fin 170)) (H S : List (Fin 170)) : Prop where
  core : G.MinCore 13 H 6
  nd : S.Nodup
  sub : S⊆H
  size : S.length=64
  ind : G.Bound S 5
  min : ∀ x∈S, 13≤G.deg S x
  budget : G.pot 13 S 5≤85

structure Center (G : Graph (Fin 170)) (S C F : List (Fin 170)) : Prop where
  cn : C.Nodup
  cl : C.length=14
  cs : C⊆S
  p : C++F~S
  tf : TriangleFreeOn (opposite G) C
  d3 : NoThreeGaps (opposite G) C
  cut : ∀ I : List (Fin 170), I.Nodup → I⊆C →
    2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤38
  gap : ∀ x∈C, ∀ y∈C, x≠y → G.adj x y=false → 11≤G.cross [x,y] F
  cn13 : NoInd13 (opposite G) C
  lo : 24≤(opposite G).edges2 C
  loss : G.edges2 S-G.edges2 F≤220
  smin : ∀ x∈S, 13≤G.deg S x
  fm : ∀ x∈F, 12≤G.deg F x

include hb in
theorem center_of_bad {H S : List (Fin 170)} (b : Bad64 (colorGraph c hs i) H S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    let G := colorGraph c hs i
    Center G S (G.closed S v) (G.outside S [v]) := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  obtain ⟨hFL,_,_,ht,h3⟩ := residue64_bad_center hs hb i b.core b.nd b.sub b.size b.ind b.min b.budget hv hd
  change F.length=50 at hFL
  have hp : C++F~S := G.closed_perm S v
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr b.nd)
  have hCL : C.length=14 := (G.closed_length b.nd hv).trans (by rw [hd])
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 4 := G.outside_bound b.ind (G.ind_single v) (by simpa using hv)
  have hK : ∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False :=
    fun K hKS hK hKl => no_core_clique hs hb b.core (by decide) (by decide) hK
      (fun _ hz => b.sub (hKS hz)) hKl
  have hLo := residue50_lower hs hb i hN.2.1 hFL hBF (fun K hKF => hK K (fun _ hz => hFS (hKF hz)))
  change 46≤G.pot 13 F 4 at hLo
  have hHi := b.budget
  change G.pot 13 S 5≤85 at hHi
  unfold Graph.pot at hHi hLo
  have hL : S.length=64 := b.size
  have hLoss : G.edges2 S-G.edges2 F≤220 := by omega
  have hcap := color_tur_cap hs hb i hN.1 1
  change G.edges2 C≤_ at hcap
  have hce := complement_edges G hN.1
  rw [hCL] at hcap hce
  have hlow : 24≤(opposite G).edges2 C := by omega
  have hh := residue64_bad_center hs hb i b.core b.nd b.sub b.size b.ind b.min b.budget hv hd
  refine ⟨hN.1,hCL,hCS,hp,ht,h3,?_,?_,noInd13_of_noClique G hCS hK,hlow,hLoss,b.min,?_⟩
  · intro I hI hIC
    have hh := cut_cost G hp hN.1 hI hIC
      (fun z hz => by rw [hCL]; exact b.min z (hCS hz)) (by omega)
    rw [hCL] at hh
    change 2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤38
    omega
  · intro x hx y hy hxy h0
    have hI := ind_pair G hxy h0
    have hIC : [x,y]⊆C := by simpa using And.intro hx hy
    have hh := cut_domination G b.core b.nd b.sub b.ind hp hIC hI (by simp)
    rw [hFL] at hh
    exact hh
  · obtain ⟨w,hw,_,hW⟩ := hh.2.2.1
    exact hW

theorem Center.match_bounds {G : Graph (Fin 170)} {S C F : List (Fin 170)} (h : Center G S C F)
    {a b p q : Fin 170} (hn : [a,b,p,q].Nodup) (hs : [a,b,p,q]⊆C)
    (hab : G.adj a b=false) (hpq : G.adj p q=false) :
    let W := diff C [a,b,p,q]
    G.cross [a,b] F≤12 ∧ G.cross [p,q] F≤12 ∧
      G.cross W S≤13*(W.length : Int)+1 := by
  let U := [a,b,p,q]
  let W := diff C U
  have hN : a≠b ∧ p≠q := by simp at hn; grind
  have hC : a∈C ∧ b∈C ∧ p∈C ∧ q∈C := by simpa using hs
  have h1 := h.gap a hC.1 b hC.2.1 hN.1 hab
  have h2 := h.gap p hC.2.2.1 q hC.2.2.2 hN.2 hpq
  have ht : ¬∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I := by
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
        (opposite G).adj u w=true := by simp [opposite,he,hI.2 u hu w hw]
    exact h.tf x (hIC (by simp)) y (hIC (by simp)) z (hIC (by simp))
      (hAdj (by simp) (by simp) hN.1) (hAdj (by simp) (by simp) hN.2.1)
      (hAdj (by simp) (by simp) hN.2.2)
  have h4 := no_triangle_red_quad G hn hs hab ht
  have hh := h.cut U hn hs
  have hcross : G.cross U F=G.cross [a,b] F+G.cross [p,q] F := G.cross_append_left [a,b] [p,q] F
  change 2*G.cross U F+G.edges2 U-12≤38 at hh
  change 4≤G.edges2 U at h4
  have hW := cut_slack_exact G h.p h.cn hn hs
  have hWN : W.Nodup := (List.filter_sublist ..).nodup h.cn
  have hWb := G.cross_self_bound W
  have hL := h.cl
  change G.edges2 S-G.edges2 F-(C.length : Int)*((C.length : Int)-1)-
      (2*G.cross U F+G.edges2 U-12)=
      2*(G.cross W S-(W.length : Int)*((C.length : Int)-1))+
      ((W.length : Int)*((W.length : Int)-1)-G.edges2 W) at hW
  rw [hL] at hW
  change G.edges2 W ≤ _ at hWb
  have hLoss := h.loss
  change G.cross [a,b] F≤12 ∧ G.cross [p,q] F≤12 ∧ G.cross W S≤13*(W.length : Int)+1
  exact ⟨by omega,by omega,by omega⟩

#print axioms center_of_bad
#print axioms Center.match_bounds

theorem Center.clique_regular {G : Graph (Fin 170)} {S C F K : List (Fin 170)}
    (h : Center G S C F) (hk : Clique G K) (hkL : K.length=12) (hkC : K⊆C) :
    9≤(K.filter (fun z => G.deg S z==13)).length := by
  let L := opposite G
  obtain ⟨a,b,p,q,hn,hs,hab,hpq⟩ := disjoint_edges_14 L h.cn h.cl h.cn13 (by have hh:=h.lo; change 24≤L.edges2 C at hh; omega)
  let U := [a,b,p,q]
  let W := diff C U
  have hN : W.Nodup := (List.filter_sublist ..).nodup h.cn
  have hW : W⊆C := (List.filter_sublist ..).subset
  have hM : G.cross W S≤13*(W.length : Int)+1 :=
    (h.match_bounds hn hs (opp_split G hab).2 (opp_split G hpq).2).2.2
  have hPart := diff_perm h.cn hn hs
  have hWL := diff_len h.cn hn hs
  change W.length+4=C.length at hWL
  have hC := h.cl
  let X := W.filter (fun z => !(G.deg S z==13))
  let Y := diff W X
  have hXn : X.Nodup := (List.filter_sublist ..).nodup hN
  have hXW : X⊆W := (List.filter_sublist ..).subset
  have hYW : Y⊆W := (List.filter_sublist ..).subset
  have hXY := diff_perm hN hXn hXW
  have hYL := diff_len hN hXn hXW
  change Y.length+X.length=W.length at hYL
  have hXdeg : ∀ z∈X, 14≤G.deg S z := by
    intro z hz
    have hh := h.smin z (h.cs (hW (hXW hz)))
    have hh' : G.deg S z≠13 := by simpa using (List.mem_filter.mp hz).2
    omega
  have hXd := G.cross_ge_of_deg X S 14 hXdeg
  have hYd := G.cross_ge_of_deg Y S 13 (fun z hz => h.smin z (h.cs (hW (hYW hz))))
  have hXYc := G.cross_perm_left hXY S
  rw [G.cross_append_left] at hXYc
  change G.cross Y S+G.cross X S=G.cross W S at hXYc
  have hXl : X.length≤1 := by omega
  let K0 := K.filter U.contains
  let K1 := K.filter (fun z => !U.contains z)
  have hK0n : K0.Nodup := (List.filter_sublist ..).nodup hk.1
  have hK0U : K0⊆U := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hPair {x y : Fin 170} (he : L.adj x y=true) : ([x,y].filter K.contains).length≤1 := by
    by_cases hx : x∈K <;> by_cases hy : y∈K
    · exfalso
      have hh := opp_split G he
      rw [hk.2 x hx y hy hh.1] at hh
      exact Bool.noConfusion hh.2
    · simp [hx,hy]
    · simp [hx,hy]
    · simp [hx,hy]
  have hUlen : (U.filter K.contains).length≤2 := by
    change (([a,b]++[p,q]).filter K.contains).length≤2
    rw [List.filter_append,List.length_append]
    have h1 := hPair hab
    have h2 := hPair hpq
    omega
  have hK0sub : K0⊆U.filter K.contains := by
    intro x hx
    refine List.mem_filter.mpr ⟨hK0U hx,?_⟩
    exact List.contains_iff_mem.mpr (List.mem_filter.mp hx).1
  have hK0L := hK0n.length_le_of_subset hK0sub
  have hKsplit := (List.filter_append_perm U.contains K).length_eq
  simp only [List.length_append] at hKsplit
  change K0.length+K1.length=K.length at hKsplit
  let N := K1.filter (fun z => !(G.deg S z==13))
  let R := K1.filter (fun z => G.deg S z==13)
  have hK1K : K1⊆K := (List.filter_sublist ..).subset
  have hK1n : K1.Nodup := (List.filter_sublist ..).nodup hk.1
  have hK1W : K1⊆W := by
    intro z hz
    obtain ⟨hzK,hzU⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hkC hzK,hzU⟩
  have hNX : N⊆X := fun z hz => by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hK1W h1,h2⟩
  have hNL := ((List.filter_sublist ..).nodup hK1n).length_le_of_subset hNX
  have hRsplit := (List.filter_append_perm (fun z => G.deg S z==13) K1).length_eq
  simp only [List.length_append] at hRsplit
  change R.length+N.length=K1.length at hRsplit
  have hRsub : R⊆K.filter (fun z => G.deg S z==13) := fun z hz => by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hK1K h1,h2⟩
  have hR := ((List.filter_sublist ..).nodup hK1n).length_le_of_subset hRsub
  change N.length≤X.length at hNL
  change R.length≤_ at hR
  omega

#print axioms Center.clique_regular

def HubBound (G : Graph (Fin 170)) (S C : List (Fin 170)) : Prop :=
  ∀ K : List (Fin 170), K⊆C → Clique G K → K.length=12 →
    ∀ y∈C, y∉K → G.deg (diff S K) y≤11

include hb in
theorem bad64_impossible_of_hub_bound {H S : List (Fin 170)} (b : Bad64 (colorGraph c hs i) H S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    (hub : ∀ u∈S, (colorGraph c hs i).deg S u=13 →
      HubBound (colorGraph c hs i) S ((colorGraph c hs i).closed S u)) : False := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let L := opposite G
  have hC := center_of_bad hs hb i b hv hd
  change Center G S C (G.outside S [v]) at hC
  obtain ⟨K,hKC,hKL,hK,_⟩ := residue64_bad_k12 hs hb i b.core b.nd b.sub b.size b.ind b.min b.budget hv hd
  have hKS : K⊆S := fun _ h => hC.cs (hKC h)
  let W := diff C K
  let T := K.filter (fun z => G.deg S z==13)
  let X := diff K T
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hK.1
  have hTK : T⊆K := (List.filter_sublist ..).subset
  have hT9 : 9≤T.length := hC.clique_regular hK hKL hKC
  have hWX := diff_perm hC.cn hK.1 hKC
  have hWL := diff_len hC.cn hK.1 hKC
  change W.length+K.length=C.length at hWL
  have hCL := hC.cl
  have hW2 : W.length=2 := by omega
  have hXS := diff_perm hK.1 hTN hTK
  have hXL := diff_len hK.1 hTN hTK
  change X.length+T.length=K.length at hXL
  have hX3 : X.length≤3 := by omega
  have hWS : W⊆C := (List.filter_sublist ..).subset
  have hWdis {z : Fin 170} (hz : z∈W) : z∉K := by simpa [W,diff] using (List.mem_filter.mp hz).2
  have hFill : ∀ y∈W, ∀ u∈T, G.adj y u=true := by
    intro y hy u hu
    have huK := hTK hu
    have huS := hKS huK
    have hyS := hC.cs (hWS hy)
    have hdu : G.deg S u=13 := by simpa using (List.mem_filter.mp hu).2
    have hKCu : K⊆G.closed S u := by
      intro z hz
      have hh := hKS hz
      apply List.mem_filter.mpr
      refine ⟨hh,?_⟩
      by_cases he : z=u
      · simp [he]
      · have hz' : G.adj u z=true := hK.2 u huK z hz (Ne.symm he)
        simp [hz']
    have hyne : y≠u := fun h => hWdis hy (h.symm ▸ huK)
    have hy' := hub v hv hd K hKC hK hKL y (hWS hy) (hWdis hy)
    change G.deg (diff S K) y≤11 at hy'
    by_cases hAdj : G.adj y u=true
    · exact hAdj
    · exfalso
      have hA : G.adj u y=false := by
        cases hh : G.adj u y
        · rfl
        · exact False.elim (hAdj ((G.symm _ _).trans hh))
      let F := G.outside S [u]
      have hyF : y∈F := by
        refine G.outside_mem.mpr ⟨hyS,by simp [hyne],?_⟩
        intro z hz
        have h : z=u := by simpa using hz
        subst z
        exact hA
      have hSub : F⊆diff S K := by
        intro z hz
        obtain ⟨hzS,hzu,hNo⟩ := G.outside_mem.mp hz
        have hzK : z∉K := by
          intro h
          have hh := (List.mem_filter.mp (hKCu h)).2
          have he : z≠u := by simpa using hzu
          simp [he,hNo u (by simp)] at hh
        exact List.mem_filter.mpr ⟨hzS,by simp [hzK]⟩
      have hFn : F.Nodup := (List.filter_sublist ..).nodup b.nd
      have hh := deg_mono G (x := y) hFn hSub
      have hLo := (center_of_bad hs hb i b huS hdu).fm y hyF
      change 12≤G.deg F y at hLo
      omega
  have hCross : L.cross W T=0 := by
    have h1 := L.cross_le_of_deg W T 0 (fun y hy => by
      show (T.filter (L.adj y)).length≤0
      have hEmpty : T.filter (L.adj y)=[] := List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
        obtain ⟨hzT,he⟩ := List.mem_filter.mp hz
        have hh := hFill y hy z hzT
        simp [L,opposite,hh] at he)
      simp [hEmpty])
    have h0 := L.cross_nonneg W T
    omega
  have hCrossX : L.cross W X≤6 := by
    have h1 := L.cross_le_of_deg W X 3 (fun y _ => by
      have hh : L.deg X y≤X.length := (List.filter_sublist ..).length_le
      omega)
    rw [hW2] at h1
    exact h1
  have hWK := L.cross_perm_left hXS W
  rw [L.cross_append_left,L.cross_sym X W,L.cross_sym T W,L.cross_sym K W,hCross] at hWK
  have hKInd : L.Ind K := ⟨hK.1,fun x hx y hy => by
    by_cases he : x=y
    · subst y; exact L.loopless x
    · have hxy : G.adj x y=true := hK.2 x hx y hy he
      simp [L,opposite,he,hxy]⟩
  have hWcap := L.cross_self_bound W
  change L.edges2 W≤_ at hWcap
  rw [hW2] at hWcap
  have hSplit := edges2_partition L hWX
  change L.edges2 C=L.edges2 W+L.edges2 K+2*L.cross W K at hSplit
  rw [edges2_ind L hKInd] at hSplit
  have hlo := hC.lo
  change 24≤L.edges2 C at hlo
  omega

#print axioms bad64_impossible_of_hub_bound

theorem Center.ext_budget {G : Graph (Fin 170)} {S C F I : List (Fin 170)}
    (h : Center G S C F) (cap : G.edges2 C≤158) (hn : I.Nodup) (hs : I⊆C) :
    G.cross I F≤(opposite G).cross I C+7 := by
  let W := diff C I
  have hp := diff_perm h.cn hn hs
  have hL := diff_len h.cn hn hs
  change W.length+I.length=C.length at hL
  have hCL := h.cl
  have hUp := h.loss
  have hC := G.removed_exact S C F h.p
  have hLo := G.cross_ge_of_deg W S 13 (fun x hx => h.smin x (h.cs (List.mem_filter.mp hx).1))
  have hsplit := G.cross_perm_left hp S
  rw [G.cross_append_left] at hsplit
  change G.cross W S+G.cross I S=G.cross C S at hsplit
  have hExt := G.cross_perm_left h.p I
  rw [G.cross_append_left,G.cross_sym C I,G.cross_sym F I,G.cross_sym S I] at hExt
  have hz := cross_complement_rows G h.cn hs
  rw [hCL] at hz
  omega

include hb in
theorem center_ext_budget_of_bad {H S : List (Fin 170)} (b : Bad64 (colorGraph c hs i) H S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {I : List (Fin 170)} (hn : I.Nodup) (hIC : I⊆(colorGraph c hs i).closed S v) :
    let G := colorGraph c hs i
    G.cross I (G.outside S [v])≤(opposite G).cross I (G.closed S v)+7 := by
  let G := colorGraph c hs i
  let C := G.closed S v
  have h := center_of_bad hs hb i b hv hd
  change Center G S C (G.outside S [v]) at h
  have hh := color_tur_cap hs hb i h.cn 1
  change G.edges2 C≤_ at hh
  have hCL := h.cl
  rw [hCL] at hh
  exact h.ext_budget (by omega) hn hIC

#print axioms Center.ext_budget
#print axioms center_ext_budget_of_bad

end EG617F64
