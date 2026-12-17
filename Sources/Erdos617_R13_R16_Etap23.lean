
import Erdos617_R13_R16_Etap22
namespace EG617R14F55
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues
open EG617R13Finish EG617Higher EG617R14F27 EG617R14F41

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

def NoB27 (S : List V) : Prop :=
  ∀ T : List V, T.Nodup → T ⊆ S → T.length=27 → G.Bound T 2 → False

omit [DecidableEq V] in
theorem noB27_mono {S T : List V} (h : NoB27 G S) (hTS : T ⊆ S) : NoB27 G T :=
  fun Q hn hQ hL hB => h Q hn (fun _ hx => hTS (hQ hx)) hL hB

omit [DecidableEq V] in
theorem length_cap {S : List V} {n b : Nat} (hn : S.Nodup) (hb : G.Bound S b)
    (h : ∀ T : List V, T.Nodup → T ⊆ S → T.length=n → G.Bound T b → False) :
    S.length < n := by
  by_cases hh : S.length < n
  · exact hh
  · let T := S.take n
    have hsub : T ⊆ S := (List.take_sublist ..).subset
    exact False.elim (h T ((List.take_sublist ..).nodup hn) hsub
      (by simp [T,List.length_take,Nat.min_eq_left (show n ≤ S.length by omega)])
      (G.bound_mono hb hsub))

theorem remainder_ind {R C F I : List V} {b : Nat} (hp : C++F~R) (hB : G.Bound R b)
    (hIC : I ⊆ C) (hi : G.Ind I) : G.Bound (G.outside F I) (b-I.length) := by
  have hIR : I⊆R := fun _ hz => hp.mem_iff.mp (List.mem_append.mpr (Or.inl (hIC hz)))
  apply G.bound_mono (G.outside_bound hB hi hIR)
  intro x hx
  obtain ⟨hxF,hx0,hx1⟩ := G.outside_mem.mp hx
  exact G.outside_mem.mpr ⟨hp.mem_iff.mp (List.mem_append.mpr (Or.inr hxF)),hx0,hx1⟩

theorem cross_of_remainder_cap {R C F I : List V} (hr : R.Nodup) (hp : C++F~R)
    (hIC : I ⊆ C) {k : Nat} (h : (G.outside F I).length≤k) :
    (F.length : Int)-k ≤ G.cross I F :=
  cut_domination_simple G (fun _x hx hx' =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.2 _ (hIC hx') _ hx rfl) h

theorem split_cut_pair {R C F : List V} (hr : R.Nodup) (hp : C++F~R)
    (hd : ∀ x∈C,C.length-1≤G.deg R x) (hC : 0<C.length) (hnot : ¬ Clique G C)
    (p : Int) (hpair : ∀ I : List V, I⊆C → G.Ind I → I.length=2 → p ≤ G.cross I F) :
    (C.length : Int)*((C.length : Int)-1)+2*p-2 ≤ G.edges2 R-G.edges2 F := by
  have hnC := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).1
  obtain ⟨x,hx,y,hy,hn,hxy⟩ := has_gap G hnot hnC
  have hi := ind_pair G hn hxy
  have hiC : [x,y]⊆C := by simpa using And.intro hx hy
  have hc := cut_cost G hp hnC hi.1 hiC hd hC
  rw [edges2_ind G hi] at hc
  change 2*G.cross [x,y] F+0-2*(2-1) ≤ _ at hc
  have hh := hpair [x,y] hiC hi rfl
  omega

theorem split_cut_fifteen {R C F : List V} (hr : R.Nodup) (hp : C++F~R)
    (hd : ∀ x∈C,14≤G.deg R x) (hCL : C.length=15)
    (hno : ∀ T : List V,T⊆R → Clique G T → T.length=14 → False)
    (p q : Int) (hpair : ∀ I : List V, I⊆C → G.Ind I → I.length=2 → p ≤ G.cross I F)
    (htri : ∀ I : List V, I⊆C → G.Ind I → I.length=3 → q ≤ G.cross I F) :
    210+min (4*p-8) (2*q-6) ≤ G.edges2 R-G.edges2 F := by
  have hnC := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).1
  have hCsub : C⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inl hx))
  have hd' : ∀ x∈C,C.length-1≤G.deg R x := by rw [hCL]; exact hd
  by_cases hT : ∃ I : List V,I⊆C ∧ I.length=3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := hT
    have h := htri I hIC hInd hIL
    have hc := cut_cost G hp hnC hInd.1 hIC hd' (by omega)
    rw [hIL,hCL,edges2_ind G hInd] at hc
    exact Int.le_trans (Int.add_le_add_left (Int.min_le_right _ _) _) (by omega)
  · have hnot : ∀ x∈C, ¬ (opposite G).Ind (C.erase x) := by
      intro x hx hxI
      exact hno _ (fun _ hz => hCsub (List.erase_sublist.subset hz))
        (red_clique_of_opposite G hxI) (by rw [List.length_erase_of_mem hx,hCL])
    have hTF : TriangleFreeOn (opposite G) C := by
      intro x hx y hy z hz hxy hxz hyz
      obtain ⟨hxy',hxy0⟩ := opp_split G hxy
      obtain ⟨hxz',hxz0⟩ := opp_split G hxz
      obtain ⟨hyz',hyz0⟩ := opp_split G hyz
      exact hT ⟨[x,y,z],by simpa using And.intro hx (And.intro hy hz),rfl,
        ind_triple G hxy' hxz' hyz' hxy0 hxz0 hyz0⟩
    obtain ⟨a,b,c,d,hU,hUC,hab,hcd⟩ := disjoint_or_star (opposite G) hnC (by omega) hnot hTF
    obtain ⟨hab',hab0⟩ := opp_split G hab
    obtain ⟨hcd',hcd0⟩ := opp_split G hcd
    have habC : [a,b] ⊆ C := fun x hx => hUC (by simp at hx ⊢; grind)
    have hcdC : [c,d] ⊆ C := fun x hx => hUC (by simp at hx ⊢; grind)
    have ha := hpair [a,b] habC (ind_pair G hab' hab0) rfl
    have hb := hpair [c,d] hcdC (ind_pair G hcd' hcd0) rfl
    have hc := cut_cost G hp hnC hU hUC hd' (by omega)
    have hlow := no_triangle_red_quad G hU hUC hab0 hT
    have hs := G.cross_append_left [a,b] [c,d] F
    change G.cross [a,b,c,d] F = _ at hs
    rw [hCL] at hc
    change 2*G.cross [a,b,c,d] F+G.edges2 [a,b,c,d]-4*(4-1) ≤ _ at hc
    exact Int.le_trans (Int.add_le_add_left (Int.min_le_left _ _) _) (by omega)

end Generic

section Colour
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem degree_ge_alpha4 {R : List (Fin 197)} (hn : R.Nodup)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    {x : Fin 197} (hx : x∈R) : R.length ≤ (colorGraph c hs i).deg R x+42 := by
  let G := colorGraph c hs i
  let T := G.outside R [x]
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
  have hTR : T⊆R := fun _ h => (G.outside_mem.mp h).1
  have hBT : G.Bound T 3 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
  have hl := length_cap G hTn hBT (n := 42) (fun Q hn hs' hL hB' =>
    no42_r14 hs hb i hn hL hB' (fun I hi hK' hIL => hK I (fun _ hx => hTR (hs' (hi hx))) hK' hIL))
  have hp := (G.closed_perm R x).length_eq
  simp only [List.length_append,G.closed_length hn hx] at hp
  change G.deg R x+1+T.length=R.length at hp
  change R.length ≤ G.deg R x+42
  omega

include hb in
theorem alpha2_lt28 {R T : List (Fin 197)} (hn : T.Nodup) (hTR : T⊆R)
    (hB : (colorGraph c hs i).Bound T 2)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False) :
    T.length<28 := by
  apply length_cap _ hn hB
  intro Q hQ hQT hQL hQB
  exact no28_of_balanced hs hb i hQ hQL hQB
    (fun I hIQ hIC hIL => hK I (fun _ hx => hTR (hQT (hIQ hx))) hIC hIL)

include hb in
theorem alpha3_lt42 {R T : List (Fin 197)} (hn : T.Nodup) (hTR : T⊆R)
    (hB : (colorGraph c hs i).Bound T 3)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False) :
    T.length<42 := by
  apply length_cap _ hn hB
  intro Q hQ hQT hQL hQB
  exact no42_r14 hs hb i hQ hQL hQB
    (fun I hIQ hIC hIL => hK I (fun _ hx => hTR (hQT (hIQ hx))) hIC hIL)

include hb in
theorem dense14_external_one {U : List (Fin 197)} (hn : U.Nodup) (hUL : U.length=14)
    (he : 178 ≤ (colorGraph c hs i).edges2 U) {x : Fin 197} (hx : x∉U) :
    (colorGraph c hs i).deg U x ≤ 3 := by
  let G := colorGraph c hs i
  have hh := color_tur_cap_general hs hb i (List.nodup_cons.mpr ⟨hx,hn⟩) 1
  change G.edges2 (x::U) ≤ _ at hh
  simp only [List.length_cons,hUL] at hh
  have hh2 := G.removed_vertex (x::U) U x (List.Perm.refl _)
  have hd : G.deg (x::U) x = G.deg U x := by simp [Graph.deg,G.loopless]
  rw [hd] at hh2
  change 178 ≤ G.edges2 U at he
  change G.deg U x≤3
  omega

include hb in
theorem dense14_external_pair {U : List (Fin 197)} (hn : U.Nodup) (hUL : U.length=14)
    (he : 178 ≤ (colorGraph c hs i).edges2 U) {x y : Fin 197} (hx : x∉U) (hy : y∉U) (hne : x≠y) :
    (colorGraph c hs i).deg U x+(colorGraph c hs i).deg U y≤5 := by
  let G := colorGraph c hs i
  have hN : ([x,y]++U).Nodup := by simp [hne,hx,hy,hn]
  have hh := color_tur_cap_general hs hb i hN 1
  change G.edges2 ([x,y]++U) ≤ _ at hh
  rw [show ([x,y]++U).length=16 from by simp [hUL]] at hh
  have hD := edges2_partition G (List.Perm.refl ([x,y]++U))
  have hp := G.cross_nonneg [x,y] [x,y]
  change 0 ≤ G.edges2 [x,y] at hp
  change 178 ≤ G.edges2 U at he
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hD
  change G.deg U x+G.deg U y≤5
  omega

include hb in
theorem dense14_remainder {R U : List (Fin 197)} (_hr : R.Nodup) (hu : U.Nodup)
    (hUR : U⊆R) (hUL : U.length=14) (he : 178≤(colorGraph c hs i).edges2 U)
    {b : Nat} (hb' : b=4 ∨ b=5) (hB : (colorGraph c hs i).Bound R b) :
    (colorGraph c hs i).Bound (diff R U) (b-1) := by
  let G := colorGraph c hs i
  let T := diff R U
  change G.Bound T (b-1)
  apply Classical.byContradiction
  intro h
  obtain ⟨I,hIT,hi,hIL⟩ := exact_ind G h (by omega)
  have hdis : ∀ x∈I,x∉U := fun x hx => (mem_diff.mp (hIT hx)).2
  have hCR : G.cross I U ≤ 12 := by
    rcases hb' with rfl|rfl
    · have hdeg : ∀ x∈I, G.deg U x≤3 := fun x hx => dense14_external_one hs hb i hu hUL he (hdis x hx)
      have hh := G.cross_le_of_deg I U 3 hdeg
      rw [hIL] at hh
      omega
    · obtain ⟨a,d,e,f,g,rfl⟩ : ∃ a d e f g : Fin 197,I=[a,d,e,f,g] := by
        cases I with
        | nil => simp at hIL
        | cons a I =>
          cases I with
          | nil => simp at hIL
          | cons d I =>
            cases I with
            | nil => simp at hIL
            | cons e I =>
              cases I with
              | nil => simp at hIL
              | cons f I =>
                cases I with
                | nil => simp at hIL
                | cons g I =>
                  have hlen : I.length=0 := by simp only [List.length_cons] at hIL; omega
                  have hNil := List.length_eq_zero_iff.mp hlen
                  subst I
                  exact ⟨a,d,e,f,g,rfl⟩
      have pn : ∀ x∈([a,d,e,f,g] : List (Fin 197)),∀ y∈([a,d,e,f,g] : List (Fin 197)),
          x≠y → G.deg U x+G.deg U y≤5 := fun x hx y hy hne =>
        dense14_external_pair hs hb i hu hUL he (hdis x hx) (hdis y hy) hne
      have hn : [a,d,e,f,g].Nodup := hi.1
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at hn
      have h1 := pn a (by simp) d (by simp) (by grind)
      have h2 := pn a (by simp) e (by simp) (by grind)
      have h3 := pn a (by simp) f (by simp) (by grind)
      have h4 := pn a (by simp) g (by simp) (by grind)
      have h5 := pn d (by simp) e (by simp) (by grind)
      have h6 := pn d (by simp) f (by simp) (by grind)
      have h7 := pn d (by simp) g (by simp) (by grind)
      have h8 := pn e (by simp) f (by simp) (by grind)
      have h9 := pn e (by simp) g (by simp) (by grind)
      have h10 := pn f (by simp) g (by simp) (by grind)
      simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero]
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

end Colour

section Fifty
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem alpha4_fifteen_cut {R C F : List (Fin 197)} (hr : R.Nodup) (hp : C++F~R)
    (hCL : C.length=15) (hd : ∀ x∈C,14≤(colorGraph c hs i).deg R x)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    (k : Nat) (hk : k=27 ∨ (k=26 ∧ NoB27 (colorGraph c hs i) F)) :
    210+min (4*((F.length : Int)-k)-8) (2*((F.length : Int)-13)-6) ≤
      (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F := by
  let G := colorGraph c hs i
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.1
  have hFR : F⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  apply split_cut_fifteen G hr hp hd hCL hK
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTF : T⊆F := fun _ hx => (G.outside_mem.mp hx).1
    have hTR : T⊆R := fun _ hx => hFR (hTF hx)
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    have hT : T.length≤k := by
      rcases hk with rfl | ⟨rfl,hNo⟩
      · have hh := alpha2_lt28 hs hb i hTN hTR hTB hK
        omega
      · have hh := length_cap G hTN hTB (n := 27)
          (fun Q hn hQT hQL hB => hNo Q hn (fun _ hx => hTF (hQT hx)) hQL hB)
        omega
    exact cross_of_remainder_cap G hr hp hIC hT
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    exact cross_of_remainder_cap G hr hp hIC (clique_len_le13 G (bound_one_clique G hTN hTB) hTR hK)

include hb in
theorem noB27_in_low55 {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=55)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    (hd : ∀ x∈R,14≤(colorGraph c hs i).deg R x)
    (he : (colorGraph c hs i).edges2 R≤788) : NoB27 (colorGraph c hs i) R := by
  let G := colorGraph c hs i
  intro T hn hTR hTL hTB
  obtain ⟨U,hUN,hUT,hUL,heU,heU'⟩ := b27_dense14 hs hb i hn hTL hTB
    (fun I hIT hI hL => hK I (fun _ hx => hTR (hIT hx)) hI hL)
  have hUR : U⊆R := fun _ hx => hTR (hUT hx)
  let F := diff R U
  have hFN : F.Nodup := diff_nodup hr
  have hFR : F⊆R := diff_sub
  have hFL : F.length=41 := by
    have h := diff_len hr hUN hUR
    change F.length+U.length=R.length at h
    omega
  have hBF := dense14_remainder hs hb i hr hUN hUR hUL heU (b := 4) (by decide) hB
  have hpot := f41_potential hs hb i hFN hFL hBF
    (fun I hIF hI hL => hK I (fun _ hx => hFR (hIF hx)) hI hL)
  change 63≤G.pot 14 F 3 at hpot
  unfold Graph.pot at hpot
  rw [hFL] at hpot
  have hE := G.removed_exact R U F (List.perm_append_comm.trans (diff_perm hr hUN hUR))
  have hD := G.cross_ge_of_deg U R 14 (fun x hx => hd x (hUR hx))
  rw [hUL] at hD
  change G.edges2 R≤788 at he
  change G.edges2 U≤180 at heU'
  omega

include hb in
theorem f55_potential {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=55)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    {v : Fin 197} (hv : v∈R) (hm : ∀ x∈R,(colorGraph c hs i).deg R v≤(colorGraph c hs i).deg R x) :
    let G := colorGraph c hs i
    89≤G.pot 14 R 4 ∧ (G.deg R v=13 → 91≤G.pot 14 R 4) := by
  let G := colorGraph c hs i
  change 89 ≤ G.pot 14 R 4 ∧ (G.deg R v=13 → 91 ≤ G.pot 14 R 4)
  change ∀ x∈R, G.deg R v≤G.deg R x at hm
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 197), Q⊆F → Clique G Q → Q.length=14 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  have hmin := degree_ge_alpha4 hs hb i hr hB hK hv
  change R.length≤G.deg R v+42 at hmin
  by_cases hv13 : G.deg R v=13
  · have hCL : C.length=14 := by omega
    have hFL : F.length=41 := by omega
    have hf := f41_potential hs hb i hFN hFL hFB hFK
    change 63≤G.pot 14 F 3 at hf
    have hcut := split_cut_pair G hr hp (by rw [hCL]; exact fun x hx => by have hh := hm x (hCR hx); omega)
      (by omega) (fun h => hK C hCR h hCL) 15 (by
        intro I hIC hI hIL
        let T := G.outside F I
        have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
        have hTF : T ⊆ F := fun _ h => (G.outside_mem.mp h).1
        have hTB := remainder_ind G hp hB hIC hI
        rw [hIL] at hTB
        have ht := noB27_in_large hs hb i hFN (by omega) hTN hTF hFB hTB hFK
        have hh := cross_of_remainder_cap G hr hp hIC ht
        rw [hFL] at hh
        exact hh)
    rw [hCL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    exact ⟨by omega,fun _ => by omega⟩
  · refine ⟨?_,fun h => False.elim (hv13 h)⟩
    by_cases hv14 : G.deg R v=14
    · apply Classical.byContradiction
      intro hlow
      change ¬89 ≤ G.pot 14 R 4 at hlow
      have hpar := G.edges2_even R
      have hE : G.edges2 R≤788 := by
        unfold Graph.pot at hlow
        rw [hRL] at hlow
        omega
      have hD : ∀ x∈R,14≤G.deg R x := fun x hx => Nat.le_trans (by omega) (hm x hx)
      have hno := noB27_in_low55 hs hb i hr hRL hB hK hD hE
      have hCL : C.length=15 := by omega
      have hFL : F.length=40 := by omega
      have hnoF := noB27_mono G hno hFR
      have hcut := alpha4_fifteen_cut hs hb i hr hp hCL
        (fun x hx => hD x (hCR hx)) hB hK 26 (Or.inr ⟨rfl,hnoF⟩)
      change 210+min (4*((F.length : Int)-26)-8) (2*((F.length : Int)-13)-6) ≤
        G.edges2 R-G.edges2 F at hcut
      rw [hFL] at hcut
      have hf := f40_potential_without_b27 hs i hFN hFL hFB hFK hnoF
      change 40≤G.pot 14 F 3 at hf
      unfold Graph.pot at hf
      rw [hFL] at hf
      change 258 ≤ G.edges2 R-G.edges2 F at hcut
      omega
    · have hsum := G.cross_ge_of_deg R R 15 (fun x hx => Nat.le_trans (by omega) (hm x hx))
      change (R.length : Int)*15 ≤ G.edges2 R at hsum
      unfold Graph.pot
      rw [hRL] at hsum ⊢
      omega

include hb in
theorem f56_potential {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=56)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False) :
    112≤(colorGraph c hs i).pot 14 R 4 := by
  let G := colorGraph c hs i
  change 112≤G.pot 14 R 4
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hRL)
  have hmin := degree_ge_alpha4 hs hb i hr hB hK hv
  change R.length≤G.deg R v+42 at hmin
  by_cases hv14 : G.deg R v=14
  · let C := G.closed R v
    let F := G.outside R [v]
    have hp : C++F~R := G.closed_perm R v
    have hCR : C⊆R := (List.filter_sublist ..).subset
    have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
    have hFB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
    have hCL : C.length=15 := by rw [show C=G.closed R v from rfl,G.closed_length hr hv,hv14]
    have hFL : F.length=41 := by have h := hp.length_eq; simp [hCL,hRL] at h; omega
    have hf := f41_potential hs hb i hFN hFL hFB
      (fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL)
    change 63≤G.pot 14 F 3 at hf
    have hcut := alpha4_fifteen_cut hs hb i hr hp hCL
      (fun x hx => by change 14≤G.deg R x; have hh := hm x (hCR hx); omega) hB hK 27 (Or.inl rfl)
    change 210+min (4*((F.length : Int)-27)-8) (2*((F.length : Int)-13)-6) ≤
      G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    change 258 ≤ G.edges2 R-G.edges2 F at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  · have hsum := G.cross_ge_of_deg R R 15 (fun x hx => Nat.le_trans (by omega) (hm x hx))
    change (R.length : Int)*15 ≤ G.edges2 R at hsum
    unfold Graph.pot
    rw [hRL] at hsum ⊢
    omega

end Fifty

#print axioms dense14_remainder
#print axioms f55_potential
#print axioms f56_potential

section Larger
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem f54_potential_without_b27 {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=54)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    (hNo : NoB27 (colorGraph c hs i) R) : 64≤(colorGraph c hs i).pot 14 R 4 := by
  let G := colorGraph c hs i
  change 64≤G.pot 14 R 4
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hRL)
  have hlo := degree_ge_alpha4 hs hb i hr hB hK hv
  change R.length≤G.deg R v+42 at hlo
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 197), Q⊆F → Clique G Q → Q.length=14 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  by_cases hv12 : G.deg R v=12
  · have hFL : F.length=41 := by omega
    have hc := f41_potential hs hb i hFN hFL hFB hFK
    change 63≤G.pot 14 F 3 at hc
    have h := drop_closed G 14 4 R hr hv hm (by decide)
    change G.pot 14 F 3+((G.deg R v : Int)+1-14)*((G.deg R v : Int)+1-14)≤G.pot 14 R 4 at h
    rw [hv12] at h
    omega
  by_cases hv13 : G.deg R v=13
  · have hCL : C.length=14 := by omega
    have hFL : F.length=40 := by omega
    have hNoF := noB27_mono G hNo hFR
    have hf := f40_potential_without_b27 hs i hFN hFL hFB hFK hNoF
    change 40≤G.pot 14 F 3 at hf
    have hcut := split_cut_pair G hr hp (by rw [hCL]; exact fun x hx => by have h := hm x (hCR hx); omega)
      (by omega) (fun h => hK C hCR h hCL) 14 (by
        intro I hIC hI hIL
        let T := G.outside F I
        have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
        have hTF : T ⊆ F := fun _ hx => (G.outside_mem.mp hx).1
        have hTB := remainder_ind G hp hB hIC hI
        rw [hIL] at hTB
        have hT := length_cap G hTN hTB (n := 27)
          (fun Q hn hQT hQL hB => hNoF Q hn (fun _ hx => hTF (hQT hx)) hQL hB)
        have hh := cross_of_remainder_cap G hr hp hIC (show T.length≤26 by omega)
        rw [hFL] at hh
        exact hh)
    rw [hCL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  · have hsum := G.cross_ge_of_deg R R 14 (fun x hx => Nat.le_trans (by omega) (hm x hx))
    change (R.length : Int)*14 ≤ G.edges2 R at hsum
    unfold Graph.pot
    rw [hRL] at hsum ⊢
    omega

include hb in
theorem noB27_in_low69 {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=69)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    (hd : ∀ x∈R,14≤(colorGraph c hs i).deg R x)
    (he : (colorGraph c hs i).edges2 R≤990) : NoB27 (colorGraph c hs i) R := by
  let G := colorGraph c hs i
  intro T hn hTR hTL hTB
  obtain ⟨U,hUN,hUT,hUL,heU,heU'⟩ := b27_dense14 hs hb i hn hTL hTB
    (fun I hIT hI hL => hK I (fun _ hx => hTR (hIT hx)) hI hL)
  have hUR : U⊆R := fun _ hx => hTR (hUT hx)
  let F := diff R U
  have hFN : F.Nodup := diff_nodup hr
  have hFR : F⊆R := diff_sub
  have hFL : F.length=55 := by
    have h := diff_len hr hUN hUR
    change F.length+U.length=R.length at h
    omega
  have hBF := dense14_remainder hs hb i hr hUN hUR hUL heU (b := 5) (by decide) hB
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
  have hpot := (f55_potential hs hb i hFN hFL hBF
    (fun I hIF hI hL => hK I (fun _ hx => hFR (hIF hx)) hI hL) hv hm).1
  change 89≤G.pot 14 F 4 at hpot
  unfold Graph.pot at hpot
  rw [hFL] at hpot
  have hE := G.removed_exact R U F (List.perm_append_comm.trans (diff_perm hr hUN hUR))
  have hD := G.cross_ge_of_deg U R 14 (fun x hx => hd x (hUR hx))
  rw [hUL] at hD
  change G.edges2 R≤990 at he
  change G.edges2 U≤180 at heU'
  omega

include hb in
theorem alpha5_fifteen_cut {R C F : List (Fin 197)} (hr : R.Nodup) (hp : C++F~R)
    (hCL : C.length=15) (hd : ∀ x∈C,14≤(colorGraph c hs i).deg R x)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False) :
    210+min (4*((F.length : Int)-41)-8) (2*((F.length : Int)-27)-6) ≤
      (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F := by
  let G := colorGraph c hs i
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.1
  have hFR : F⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  apply split_cut_fifteen G hr hp hd hCL hK
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    have hT := alpha3_lt42 hs hb i hTN hTR hTB hK
    exact cross_of_remainder_cap G hr hp hIC (show T.length≤41 by omega)
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    have hT := alpha2_lt28 hs hb i hTN hTR hTB hK
    exact cross_of_remainder_cap G hr hp hIC (show T.length≤27 by omega)

include hb in
theorem alpha5_fourteen_cut {R C F : List (Fin 197)} (hr : R.Nodup) (hp : C++F~R)
    (hCL : C.length=14) (hd : ∀ x∈C,13≤(colorGraph c hs i).deg R x)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False) :
    180+2*((F.length : Int)-41) ≤ (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F := by
  let G := colorGraph c hs i
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.1
  have hFR : F⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  have hCR : C⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inl hx))
  have hcut := split_cut_pair G hr hp (by rw [hCL]; exact hd) (by omega)
    (fun h => hK C hCR h hCL) ((F.length : Int)-41) (by
      intro I hIC hI hIL
      let T := G.outside F I
      have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
      have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
      have hTB := remainder_ind G hp hB hIC hI
      rw [hIL] at hTB
      have hT := alpha3_lt42 hs hb i hTN hTR hTB hK
      exact cross_of_remainder_cap G hr hp hIC (show T.length≤41 by omega))
  rw [hCL] at hcut
  change _ ≤ G.edges2 R-G.edges2 F
  omega

end Larger

#print axioms f54_potential_without_b27
#print axioms noB27_in_low69


section Bases
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem f69_potential {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=69)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    {v : Fin 197} (hv : v∈R) (hm : ∀ x∈R,(colorGraph c hs i).deg R v≤(colorGraph c hs i).deg R x)
    (hmin : 12≤(colorGraph c hs i).deg R v) :
    let G := colorGraph c hs i
    109≤G.pot 14 R 5 ∧ (G.deg R v=13 → 115≤G.pot 14 R 5) := by
  let G := colorGraph c hs i
  change 109≤G.pot 14 R 5 ∧ (G.deg R v=13 → 115≤G.pot 14 R 5)
  change 12≤G.deg R v at hmin
  change ∀ x∈R,G.deg R v≤G.deg R x at hm
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 4 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 197), Q⊆F → Clique G Q → Q.length=14 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  by_cases hv13 : G.deg R v=13
  · have hCL : C.length=14 := by omega
    have hFL : F.length=55 := by omega
    obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
    have hf := (f55_potential hs hb i hFN hFL hFB hFK hw hwm).1
    change 89≤G.pot 14 F 4 at hf
    have hcut := alpha5_fourteen_cut hs hb i hr hp hCL
      (fun x hx => by change 13≤G.deg R x; have h := hm x (hCR hx); omega) hB hK
    change 180+2*((F.length : Int)-41) ≤ G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    exact ⟨by omega,fun _ => by omega⟩
  · refine ⟨?_,fun h => False.elim (hv13 h)⟩
    by_cases hv12 : G.deg R v=12
    · have hFL : F.length=56 := by omega
      have hf := f56_potential hs hb i hFN hFL hFB hFK
      change 112≤G.pot 14 F 4 at hf
      have h := drop_closed G 14 5 R hr hv hm (by decide)
      change G.pot 14 F 4+((G.deg R v : Int)+1-14)*((G.deg R v : Int)+1-14)≤G.pot 14 R 5 at h
      rw [hv12] at h
      omega
    · by_cases hv14 : G.deg R v=14
      · apply Classical.byContradiction
        intro hlow
        have hpar := G.edges2_even R
        have hE : G.edges2 R≤990 := by
          unfold Graph.pot at hlow
          rw [hRL] at hlow
          omega
        have hD : ∀ x∈R,14≤G.deg R x := fun x hx => Nat.le_trans (by omega) (hm x hx)
        have hno := noB27_in_low69 hs hb i hr hRL hB hK hD hE
        have hCL : C.length=15 := by omega
        have hFL : F.length=54 := by omega
        have hnoF := noB27_mono G hno hFR
        have hcut := alpha5_fifteen_cut hs hb i hr hp hCL
          (fun x hx => hD x (hCR hx)) hB hK
        change 210+min (4*((F.length : Int)-41)-8) (2*((F.length : Int)-27)-6) ≤
          G.edges2 R-G.edges2 F at hcut
        rw [hFL] at hcut
        change 254 ≤ G.edges2 R-G.edges2 F at hcut
        have hf := f54_potential_without_b27 hs hb i hFN hFL hFB hFK hnoF
        change 64≤G.pot 14 F 4 at hf
        unfold Graph.pot at hf
        rw [hFL] at hf
        omega
      · have hsum := G.cross_ge_of_deg R R 15 (fun x hx => Nat.le_trans (by omega) (hm x hx))
        change (R.length : Int)*15 ≤ G.edges2 R at hsum
        unfold Graph.pot
        rw [hRL] at hsum ⊢
        omega

include hb in
theorem f70_potential {R : List (Fin 197)} (hr : R.Nodup) (hRL : R.length=70)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 197), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=14 → False)
    (hmin : ∀ x∈R,13≤(colorGraph c hs i).deg R x) : 138≤(colorGraph c hs i).pot 14 R 5 := by
  let G := colorGraph c hs i
  change 138≤G.pot 14 R 5
  change ∀ x∈R,13≤G.deg R x at hmin
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hRL)
  have hminv := hmin v hv
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 4 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 197), Q⊆F → Clique G Q → Q.length=14 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  by_cases hv13 : G.deg R v=13
  · have hCL : C.length=14 := by omega
    have hFL : F.length=56 := by omega
    have hf := f56_potential hs hb i hFN hFL hFB hFK
    change 112≤G.pot 14 F 4 at hf
    have hcut := alpha5_fourteen_cut hs hb i hr hp hCL (fun x hx => hmin x (hCR hx)) hB hK
    change 180+2*((F.length : Int)-41) ≤ G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  by_cases hv14 : G.deg R v=14
  · have hCL : C.length=15 := by omega
    have hFL : F.length=55 := by omega
    obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
    have hf := (f55_potential hs hb i hFN hFL hFB hFK hw hwm).1
    change 89≤G.pot 14 F 4 at hf
    have hcut := alpha5_fifteen_cut hs hb i hr hp hCL
      (fun x hx => by change 14≤G.deg R x; have h := hm x (hCR hx); omega) hB hK
    change 210+min (4*((F.length : Int)-41)-8) (2*((F.length : Int)-27)-6) ≤
      G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    change 258 ≤ G.edges2 R-G.edges2 F at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  · have hsum := G.cross_ge_of_deg R R 15 (fun x hx => Nat.le_trans (by omega) (hm x hx))
    change (R.length : Int)*15 ≤ G.edges2 R at hsum
    unfold Graph.pot
    rw [hRL] at hsum ⊢
    omega

end Bases
#print axioms f69_potential
#print axioms f70_potential


section Connect
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

theorem min_degree_in_core_residue {H R : List (Fin 197)} {a b d : Nat}
    (hc : (colorGraph c hs i).MinCore 14 H a) (hn : R.Nodup) (hRH : R⊆H)
    (hB : (colorGraph c hs i).Bound R b) (hL : R.length+d=14*b)
    {x : Fin 197} (hx : x∈R) : 13 ≤ (colorGraph c hs i).deg R x+d := by
  let G := colorGraph c hs i
  have hh := G.min_outside hc hn hRH hB (G.ind_single x) (by simpa using hx) (by simp : x∈[x])
  have hlen := (G.closed_perm R x).length_eq
  simp only [List.length_append,G.closed_length hn hx] at hlen
  change 13≤G.deg R x+d
  change (G.outside R [x]).length≤14*(b-1) at hh
  have hb' : 1≤b := hB [x] (by simpa using hx) (G.ind_single x)
  omega

include hb in
theorem core14_before_close (hBoundary : ∀ H : List (Fin 197),
      (colorGraph c hs i).MinCore 14 H 14 → (colorGraph c hs i).pot 14 H 14≤183 → False)
    {H : List (Fin 197)} {a : Nat} (ha : 4≤a) (har : a≤14)
    (hc : (colorGraph c hs i).MinCore 14 H a) (hP : (colorGraph c hs i).pot 14 H a≤183) :
    (a=5 ∨ a=6) ∧ (∃ v∈H,(colorGraph c hs i).deg H v=15) ∧
      (∀ w∈H,15≤(colorGraph c hs i).deg H w) := by
  let G := colorGraph c hs i
  have han : a≠14 := fun h => hBoundary H (h ▸ hc) (h ▸ hP)
  have no14 : ∀ Q : List (Fin 197), Q⊆H → Clique G Q → Q.length=14 → False :=
    fun Q hQ hK hL => no_core_clique hs hb hc (by omega) (by omega) hK hQ hL
  have base0 : ∀ S : List (Fin 197), S.Nodup → S⊆H → G.Bound S 5 →
      S.length=70 → 136≤G.pot 14 S 5 := by
    intro S hn hSH hB hL
    have h := f70_potential hs hb i hn hL hB (fun Q hQ hK hL => no14 Q (fun _ hx => hSH (hQ hx)) hK hL)
      (fun x hx => by
        have hh := min_degree_in_core_residue hs i (d:=0) hc hn hSH hB (by omega) hx
        simpa using hh)
    exact Int.le_trans (by decide : (136:Int)≤138) h
  have base1 : ∀ S : List (Fin 197), S.Nodup → S⊆H → G.Bound S 5 →
      S.length=69 → 91≤G.pot 14 S 5 := by
    intro S hn hSH hB hL
    obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at hL)
    have hmin := min_degree_in_core_residue hs i (d:=1) hc hn hSH hB (by omega) hv
    have h := (f69_potential hs hb i hn hL hB
      (fun Q hQ hK hL => no14 Q (fun _ hx => hSH (hQ hx)) hK hL)
      hv hm (by omega)).1
    exact Int.le_trans (by decide : (91:Int)≤109) h
  have a4 : a≠4 := by
    intro h
    subst a
    exact no_core_a4_r14 hs hb i hc
  have large : ¬7≤a := fun h => r14_no_large_core G hc h hP no14 base0 base1
  have cases : a=5 ∨ a=6 := by omega
  rcases cases with h|h
  · subst a
    obtain ⟨v,hv,hvD,hd⟩ := core71_min15 hs hb i hc (fun Q hn hQ hB hL =>
      f56_potential hs hb i hn hL hB (fun I hi hK hL => no14 I (fun _ hx => hQ (hi hx)) hK hL))
    exact ⟨Or.inl rfl,⟨v,hv,hvD⟩,hd⟩
  · subst a
    obtain ⟨v,hv,hvD,hd⟩ := core85_min15 hs hb i hc hP base0
    exact ⟨Or.inr rfl,⟨v,hv,hvD⟩,hd⟩

end Connect
#print axioms core14_before_close

end EG617R14F55
