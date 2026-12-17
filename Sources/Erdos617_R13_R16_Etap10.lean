import Erdos617_R13_R16_Etap9

namespace EG617Critical
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish

/-- A three-set version of the marriage condition; no finiteness assumption. -/
theorem erdos617_hall3 {V : Type} (A B C : V → Prop)
    (hC : ∃ c, C c)
    (hAB : ∃ a b, A a ∧ B b ∧ a≠b)
    (hAC : ∃ a c, A a ∧ C c ∧ a≠c)
    (hBC : ∃ b c, B b ∧ C c ∧ b≠c)
    (hL : ∀ a b, ∃ d, (A d ∨ B d ∨ C d) ∧ d≠a ∧ d≠b) :
    ∃ a b c, A a ∧ B b ∧ C c ∧ a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨a,b,ha,hb,hab⟩ := hAB
  apply Classical.byContradiction
  intro hn
  have hc' (c : V) (hc : C c) : c=a ∨ c=b := by
    by_cases hca : c=a
    · exact Or.inl hca
    by_cases hcb : c=b
    · exact Or.inr hcb
    exact False.elim (hn ⟨a,b,c,ha,hb,hc,hab,Ne.symm hca,Ne.symm hcb⟩)
  obtain ⟨d,hd,hda,hdb⟩ := hL a b
  have hdc : ¬C d := fun hc => (hc' d hc).elim hda hdb
  by_cases hC1 : C a
  · have hnotA : ¬A d := fun h => hn ⟨d,b,a,h,hb,hC1,hdb,hda,Ne.symm hab⟩
    have hBd : B d := hd.elim (fun h => False.elim (hnotA h)) (fun h => h.elim id (fun h => False.elim (hdc h)))
    have hnotCb : ¬C b := fun h => hn ⟨a,d,b,ha,hBd,h,Ne.symm hda,hab,hdb⟩
    have hCa (c : V) (h : C c) : c=a :=
      (hc' c h).elim id (fun he => False.elim (hnotCb (he ▸ h)))
    obtain ⟨e,c,he,hc,hec⟩ := hAC
    have hea : e≠a := by rw [← hCa c hc]; exact hec
    by_cases heb : e=b
    · subst e
      exact hn ⟨b,d,a,he,hBd,hC1,Ne.symm hdb,Ne.symm hab,hda⟩
    · exact hn ⟨e,b,a,he,hb,hC1,heb,hea,Ne.symm hab⟩
  · obtain ⟨c,hc⟩ := hC
    have hC2 : C b := (hc' c hc).elim (fun h => False.elim (hC1 (h ▸ hc))) (fun h => h ▸ hc)
    have hnotB : ¬B d := fun h => hn ⟨a,d,b,ha,h,hC2,Ne.symm hda,hab,hdb⟩
    have hAd : A d := hd.elim id (fun h => h.elim (fun h => False.elim (hnotB h)) (fun h => False.elim (hdc h)))
    have hCb (c : V) (hc : C c) : c=b :=
      (hc' c hc).elim (fun h => False.elim (hC1 (h ▸ hc))) id
    obtain ⟨e,c,he,hc,hec⟩ := hBC
    have heb : e≠b := by rw [← hCb c hc]; exact hec
    by_cases hea : e=a
    · subst e
      exact hn ⟨d,a,b,hAd,he,hC2,hda,hdb,hab⟩
    · exact hn ⟨a,e,b,ha,he,hC2,Ne.symm hea,hab,heb⟩
#print axioms erdos617_hall3


variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem critical_center_triangle_cover {S : List (Fin 170)}
    (hS : Critical51 (colorGraph c hs i) S) {v : Fin 170} (hv : v∈S)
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
  obtain ⟨hn,hCL,hcut,hdom⟩ := critical_center_constraints hs hb i hS hv hd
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
    · have hG := clique_outside_triangle G hT hTC (show T.length=3 by rfl) hcut hdom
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
          have hUpper := critical_center_ext_budget hs i hS hv hd hI.1 hIC
          change G.cross [x,y,z] F≤L.cross [x,y,z] C+7 at hUpper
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
        obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := erdos617_hall3 (N a) (N b) (N d) hd'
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
        exact critical_center_no_three_gaps hs hb i hS hv hd hN6 hC6
          (opp_split G hx.2).2 (opp_split G hy.2).2 (opp_split G hz.2).2
      · exact hOff (by
          change [a,b,d]~[d,a,b]
          exact List.perm_append_comm (l₁ := [a,b]) (l₂ := [d])) hd'
    · exact hOff (by
        change [a,b,d]~[b,a,d]
        exact List.Perm.swap ..) hb'
  · exact hOff (List.Perm.refl _) ha

#print axioms critical_center_triangle_cover
include hb in
theorem critical_center_has_k12 {S : List (Fin 170)}
    (hS : Critical51 (colorGraph c hs i) S) {v : Fin 170} (hv : v∈S)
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
  · exact critical_center_trianglefree_has_k12 hs hb i hS hv hd ht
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
  obtain ⟨Q,hQ,hCov⟩ := critical_center_triangle_cover hs hb i hS hv hd hI hTC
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

#print axioms critical_center_has_k12

include hb in
theorem critical51_four_cliques {S : List (Fin 170)} (hS : Critical51 (colorGraph c hs i) S) :
    let G := colorGraph c hs i
    ∃ A B C D : List (Fin 170),
      A.length=12 ∧ B.length=12 ∧ C.length=12 ∧ D.length=12 ∧
      Clique G A ∧ Clique G B ∧ Clique G C ∧ Clique G D ∧
      (A++B++C++D).Nodup ∧ A++B++C++D⊆S := by
  let G := colorGraph c hs i
  have he : G.edges2 S≤670 := by
    have hh := hS.budget
    change G.pot 13 S 4≤71 at hh
    unfold Graph.pot at hh
    have hL := hS.size
    omega
  have reg {U : List (Fin 170)} (hUN : U.Nodup) (hUS : U⊆S) (hUL : U.length≤36) :
      ∃ x∈S, x∉U ∧ G.deg S x=13 := by
    let W := diff S U
    have hW : W⊆S := (List.filter_sublist ..).subset
    have hPart := diff_perm hS.nodup hUN hUS
    have hWL := diff_len hS.nodup hUN hUS
    change W.length+U.length=S.length at hWL
    by_cases h : ∃ x∈W, G.deg S x=13
    · obtain ⟨x,hx,he⟩ := h
      exact ⟨x,hW hx,by simpa [diff,W] using (List.mem_filter.mp hx).2,he⟩
    · exfalso
      have hW14 : ∀ x∈W, 14≤G.deg S x := fun x hx => by
        have h1 := hS.min x (hW hx)
        change 13≤G.deg S x at h1
        by_cases hh : G.deg S x=13
        · exact False.elim (h ⟨x,hx,hh⟩)
        · omega
      have hX := G.cross_ge_of_deg W S 14 hW14
      have hY := G.cross_ge_of_deg U S 13 (fun x hx => hS.min x (hUS hx))
      have hh := G.cross_perm_left hPart S
      rw [G.cross_append_left] at hh
      change G.cross W S+G.cross U S=G.edges2 S at hh
      have hL := hS.size
      omega
  have step {U : List (Fin 170)} (hUN : U.Nodup) (hUS : U⊆S) (hUL : U.length≤36)
      (hParts : ∀ z∈U, ∃ K : List (Fin 170), K⊆U ∧ K.length=12 ∧ Clique G K ∧ z∈K) :
      ∃ K : List (Fin 170), K⊆S ∧ K.length=12 ∧ Clique G K ∧ (U++K).Nodup ∧ U++K⊆S := by
    obtain ⟨v,hv,hvU,hd⟩ := reg hUN hUS hUL
    obtain ⟨K,hKC,hKL,hK,hvK⟩ := critical_center_has_k12 hs hb i hS hv hd
    have hKS : K⊆S := fun _ h => (List.mem_filter.mp (hKC h)).1
    refine ⟨K,hKS,hKL,hK,?_,List.append_subset.mpr ⟨hUS,hKS⟩⟩
    refine List.nodup_append.mpr ⟨hUN,hK.1,?_⟩
    intro x hx y hy he'
    subst y
    obtain ⟨J,hJU,hJL,hJ,hxJ⟩ := hParts x hx
    have hne : ¬J~K := fun h => hvU (hJU (h.mem_iff.mpr hvK))
    exact critical51_cliques_disjoint hs hb i hS.nodup hS.size hS.indep hS.noclique hS.budget hS.min
      hJ hK (fun _ hz => hUS (hJU hz)) hKS hJL hKL hne x hxJ hy
  obtain ⟨A,hAS,hAL,hA,_,_⟩ := step (U := []) (by simp) (by simp) (by simp) (by simp)
  have pa : ∀ x∈A, ∃ K : List (Fin 170), K⊆A ∧ K.length=12 ∧ Clique G K ∧ x∈K :=
    fun x hx => ⟨A,(fun _ hz => hz),hAL,hA,hx⟩
  obtain ⟨B,hBS,hBL,hB,hAB,hABS⟩ := step hA.1 hAS (by omega) pa
  have pab : ∀ x∈A++B, ∃ K : List (Fin 170), K⊆A++B ∧ K.length=12 ∧ Clique G K ∧ x∈K := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ⟨A,List.subset_append_left ..,hAL,hA,hx⟩
    · exact ⟨B,List.subset_append_right ..,hBL,hB,hx⟩
  obtain ⟨C,hCS,hCL,hC,hABC,hABCS⟩ := step hAB hABS (by simp [hAL,hBL]) pab
  have pabc : ∀ x∈A++B++C, ∃ K : List (Fin 170), K⊆A++B++C ∧ K.length=12 ∧ Clique G K ∧ x∈K := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨K,hK,hl,hcl,hxK⟩ := pab x hx
      exact ⟨K,fun _ hz => List.mem_append.mpr (Or.inl (hK hz)),hl,hcl,hxK⟩
    · exact ⟨C,List.subset_append_right ..,hCL,hC,hx⟩
  obtain ⟨D,_hDS,hDL,hD,hABCD,hABCDS⟩ := step hABC hABCS (by simp [hAL,hBL,hCL]) pabc
  exact ⟨A,B,C,D,hAL,hBL,hCL,hDL,hA,hB,hC,hD,hABCD,hABCDS⟩

#print axioms critical51_four_cliques

end EG617Critical
