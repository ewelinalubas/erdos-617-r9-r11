import Erdos617_R13_R16_Etap8
namespace EG617Critical
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem edges2_mono {A B : List V} (hn : A.Nodup) (hB : B.Nodup) (hAB : A⊆B) :
    G.edges2 A≤G.edges2 B := by
  have he := edges2_partition G (diff_perm hB hn hAB)
  have hc := G.cross_nonneg (diff B A) A
  have hD := G.cross_nonneg (diff B A) (diff B A)
  change 0≤G.edges2 (diff B A) at hD
  omega

theorem clique_edges2 {A : List V} (hA : Clique G A) :
    G.edges2 A = (A.length : Int)*((A.length : Int)-1) := by
  by_cases hn : A=[]
  · simp [hn,Graph.edges2,Graph.cross]
  · have hpos := List.length_pos_iff.mpr hn
    have hh := G.cross_ge_of_deg A A (A.length-1)
      (fun x hx => by exact Nat.le_of_eq (clique_deg_eq G hA hx).symm)
    have hu := G.cross_self_bound A
    have hc : ((A.length-1 : Nat) : Int) = (A.length : Int)-1 := by omega
    rw [hc] at hh
    change _≤G.edges2 A at hh
    change G.edges2 A≤_ at hu
    omega

omit [DecidableEq V] in
theorem edges2_three_parts (A B D : List V) :
    G.edges2 (A++B++D)=G.edges2 A+G.edges2 B+G.edges2 D+
      2*(G.cross A B+G.cross A D+G.cross B D) := by
  have h := edges2_partition G (List.Perm.refl (A++B++D))
  have h' := edges2_partition G (List.Perm.refl (A++B))
  rw [G.cross_append_left] at h
  omega
end Generic

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

structure Critical51 (G : Graph (Fin 170)) (S : List (Fin 170)) : Prop where
  nodup : S.Nodup
  size : S.length=51
  indep : G.Bound S 4
  noclique : ∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False
  min : ∀ x∈S, 13≤G.deg S x
  budget : G.pot 13 S 4≤71

include hb in
theorem critical_center_constraints {S : List (Fin 170)} (hS : Critical51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    let G := colorGraph c hs i
    let C := G.closed S v
    let F := G.outside S [v]
    C.Nodup ∧ C.length=14 ∧
    (∀ I : List (Fin 170), I.Nodup → I⊆C →
      2*G.cross I F + G.edges2 I - (I.length : Int)*((I.length : Int)-1) ≤ 46) ∧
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
  have hLoss := critical51_center_cost hs hb i hS.nodup hS.size hS.indep hS.noclique hS.budget hv hd
  change G.edges2 S-G.edges2 F≤228 at hLoss
  have hmin : ∀ x∈C, C.length-1≤G.deg S x := fun x hx => by rw [hCL]; exact hS.min x (hCS hx)
  refine ⟨hN.1,hCL,?_,?_⟩
  · intro I hI hIC
    have hh := cut_cost G hp hN.1 hI hIC hmin (by omega)
    rw [hCL] at hh
    change 2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤46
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
#print axioms critical_center_constraints

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)
omit [DecidableEq V] in
theorem pair_cross_of_no_triple {C : List V} {a b p q : V}
    (hn : [a,b,p,q].Nodup) (hC : [a,b,p,q]⊆C)
    (h1 : G.adj a b=false) (h2 : G.adj p q=false)
    (htri : ¬∃ I : List V, I⊆C ∧ I.length=3 ∧ G.Ind I) :
    2≤G.cross [a,b] [p,q] := by
  have hh := no_triangle_red_quad G hn hC h1 htri
  have h1n : a≠b := by simp at hn; exact hn.1.1
  have h2n : p≠q := by simp at hn; grind
  have he := edges2_partition G (List.Perm.refl ([a,b]++[p,q]))
  rw [edges2_ind G (ind_pair G h1n h1),edges2_ind G (ind_pair G h2n h2)] at he
  change 4≤G.edges2 ([a,b]++[p,q]) at hh
  omega

omit [DecidableEq V] in
theorem clique_outside_triangle {C F T : List V}
    (hT : G.Ind T) (hTC : T⊆C) (hTL : T.length=3)
    (hcut : ∀ I : List V, I.Nodup → I⊆C →
      2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤46)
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
end Generic

include hb in
theorem critical_center_no_three_gaps {S : List (Fin 170)} (hS : Critical51 (colorGraph c hs i) S)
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
  obtain ⟨_,_,hcut,hdom⟩ := critical_center_constraints hs hb i hS hv hd
  change (∀ I : List (Fin 170), I.Nodup→I⊆C→
    2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤46) at hcut
  change (∀ I : List (Fin 170), G.Ind I→I⊆C→
    (I.length=2→12≤G.cross I F) ∧ (I.length=3→25≤G.cross I F) ∧
    (I.length=4→37≤G.cross I F)) at hdom
  have hX1 := (hdom A hIA (fun _ hz => hUC (hAU hz))).1 rfl
  have hX2 := (hdom B hIB (fun _ hz => hUC (hBU hz))).1 rfl
  have hX3 := (hdom D hID (fun _ hz => hUC (hDU hz))).1 rfl
  have hcu := hcut U hUn hUC
  rw [hUL] at hcu
  change 2*G.cross (A++B++D) F+G.edges2 U-30≤46 at hcu
  rw [G.cross_append_left,G.cross_append_left] at hcu
  have he : G.edges2 U≤4 := by omega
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
    have hRT : ∀ z∈R, z∉T := by
      intro z hz hzt
      have hh := (List.mem_filter.mp hz).2
      have hJ : z∈J := List.mem_filter.mpr ⟨hRU hz,List.contains_iff_mem.mpr hzt⟩
      simp [hJ] at hh
    have hK : Clique G R := ⟨hRn,fun s hs' t ht' hst =>
      clique_outside_triangle G hT hTC hTL hcut hdom
        (hUC (hRU hs')) (hUC (hRU ht')) hst (hRT s hs') (hRT t ht')⟩
    let Q := R.take 3
    have hQR : Q⊆R := List.take_subset ..
    have hQL : Q.length=3 := by simp [Q,Nat.min_eq_left (show 3≤R.length by omega)]
    have hKQ : Clique G Q := ⟨(List.take_sublist ..).nodup hRn,
      fun u hu w hw => hK.2 u (hQR hu) w (hQR hw)⟩
    have hQE := clique_edges2 G hKQ
    rw [hQL] at hQE
    have hh := edges2_mono G hKQ.1 hUn (fun _ hz => hRU (hQR hz))
    omega
  · have h12 := pair_cross_of_no_triple G hN.1 (fun _ hz => hUC (hAB hz)) h1 h2 hh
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

#print axioms clique_outside_triangle
#print axioms critical_center_no_three_gaps

section Cover
variable {V : Type} [DecidableEq V] (L : Graph V)
def NoThreeGaps (C : List V) : Prop :=
  ∀ a b p q x y : V, [a,b,p,q,x,y].Nodup → [a,b,p,q,x,y]⊆C →
    L.adj a b=true → L.adj p q=true → L.adj x y=true → False

def NoTwoGaps (C : List V) : Prop :=
  ∀ a b p q : V, [a,b,p,q].Nodup → [a,b,p,q]⊆C →
    L.adj a b=true → L.adj p q=true → False

theorem star_of_no_two_gaps {T : List V} (ht : TriangleFreeOn L T)
    (h2 : NoTwoGaps L T) :
    ∃ Q : List V, Q.length≤1 ∧ ∀ x∈T, ∀ y∈T,
      L.adj x y=true → x∈Q ∨ y∈Q := by
  by_cases hh : ∃ a∈T, ∃ b∈T, L.adj a b=true
  · obtain ⟨a,ha,b,hb,hab⟩ := hh
    have han : a≠b := by intro h; subst b; simp [L.loopless] at hab
    by_cases h : ∃ x∈T, x≠a ∧ x≠b ∧ L.adj a x=true
    · obtain ⟨x,hx,hxa,hxb,hax⟩ := h
      have off (z : V) (hz : z∈T) (hza : z≠a) (hzb : z≠b) :
          L.adj b z≠true := by
        intro hbz
        by_cases he : z=x
        · subst z
          exact ht a ha b hb x hx hab hax hbz
        · exact h2 a x b z (by simp [Ne.symm hxa,han,Ne.symm hza,hxb,Ne.symm he,Ne.symm hzb])
            (by simpa using And.intro ha (And.intro hx (And.intro hb hz))) hax hbz
      refine ⟨[a],by simp,?_⟩
      intro u hu w hw hU
      by_cases hua : u=a
      · simp [hua]
      by_cases hwa : w=a
      · simp [hwa]
      exfalso
      by_cases hub : u=b
      · subst u
        exact off w hw hwa (by intro h; subst w; simp [L.loopless] at hU) hU
      by_cases hwb : w=b
      · subst w
        exact off u hu hua hub ((L.symm _ _).trans hU)
      exact h2 a b u w (by
        have hn : u≠w := by intro h; subst w; simp [L.loopless] at hU
        simp [han,Ne.symm hua,Ne.symm hwa,Ne.symm hub,Ne.symm hwb,hn])
        (by simpa using And.intro ha (And.intro hb (And.intro hu hw))) hab hU
    · refine ⟨[b],by simp,?_⟩
      intro u hu w hw hU
      by_cases hub : u=b
      · simp [hub]
      by_cases hwb : w=b
      · simp [hwb]
      exfalso
      have hn : u≠w := by intro he; subst w; simp [L.loopless] at hU
      by_cases hua : u=a
      · subst u
        exact h ⟨w,hw,Ne.symm hn,hwb,hU⟩
      by_cases hwa : w=a
      · subst w
        exact h ⟨u,hu,hn,hub,(L.symm _ _).trans hU⟩
      exact h2 a b u w (by simp [han,Ne.symm hua,Ne.symm hwa,Ne.symm hub,Ne.symm hwb,hn])
        (by simpa using And.intro ha (And.intro hb (And.intro hu hw))) hab hU
  · exact ⟨[],by simp,fun x hx y hy he => False.elim (hh ⟨x,hx,y,hy,he⟩)⟩

theorem cover_two_of_high_degree {C : List V} (hn : C.Nodup) (ht : TriangleFreeOn L C)
    (h3 : NoThreeGaps L C) {v : V} (hv : v∈C) (hd : 5≤L.deg C v) :
    ∃ Q : List V, Q.length≤2 ∧ ∀ x∈C, ∀ y∈C,
      L.adj x y=true → x∈Q ∨ y∈Q := by
  let T := C.erase v
  have hTS : T⊆C := List.erase_sublist.subset
  have hvT : v∉T := hn.not_mem_erase
  have htT : TriangleFreeOn L T :=
    fun a ha b hb p hp => ht a (hTS ha) b (hTS hb) p (hTS hp)
  have h2 : NoTwoGaps L T := by
    intro a b p q hU hUT hab hpq
    let U := [a,b,p,q]
    let N := C.filter (L.adj v)
    have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
    have hNS : N⊆C := (List.filter_sublist ..).subset
    have hn' : ¬ N⊆U := by
      intro he
      have hh := hNn.length_le_of_subset he
      change L.deg C v≤4 at hh
      omega
    obtain ⟨z,hz,hzU⟩ : ∃ z∈N, z∉U := by
      apply Classical.byContradiction
      intro hh
      apply hn'
      intro z hz
      by_cases hzU : z∈U
      · exact hzU
      · exact False.elim (hh ⟨z,hz,hzU⟩)
    have hvU : v∉U := fun h => hvT (hUT h)
    have hvz : v≠z := by
      intro h; subst z
      have hh := (List.mem_filter.mp hz).2
      simp [L.loopless] at hh
    have hN6 : (U++[v,z]).Nodup := by
      refine List.nodup_append.mpr ⟨hU,by simp [hvz],?_⟩
      intro e he f hf h
      subst f
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
      rcases hf with rfl|rfl
      · exact hvU he
      · exact hzU he
    have hS6 : U++[v,z]⊆C := List.append_subset.mpr
      ⟨(fun _ h => hTS (hUT h)),by simpa using And.intro hv (hNS hz)⟩
    exact h3 a b p q v z hN6 hS6 hab hpq (List.mem_filter.mp hz).2
  obtain ⟨Q,hQ,hCov⟩ := star_of_no_two_gaps L htT h2
  refine ⟨v::Q,by simp; omega,?_⟩
  intro x hx y hy he
  by_cases h1 : x=v
  · simp [h1]
  by_cases h2 : y=v
  · simp [h2]
  have h := hCov x (List.mem_erase_of_ne h1 |>.mpr hx) y (List.mem_erase_of_ne h2 |>.mpr hy) he
  exact h.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) (fun h => Or.inr (List.mem_cons_of_mem _ h))
end Cover
#print axioms star_of_no_two_gaps
#print axioms cover_two_of_high_degree

section Degree
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem trianglefree_high_degree_of_gaps {C : List V} (hn : C.Nodup) (ht : TriangleFreeOn L C)
    (h3 : NoThreeGaps L C) (hE : 24≤L.edges2 C)
    {a b p q : V} (hN : [a,b,p,q].Nodup) (hC : [a,b,p,q]⊆C)
    (hab : L.adj a b=true) (hpq : L.adj p q=true) :
    ∃ v∈C, 5≤L.deg C v := by
  apply Classical.byContradiction
  intro hh
  have hdeg : ∀ v∈C, L.deg C v≤4 := fun v hv => by
    by_cases h : L.deg C v≤4
    · exact h
    · exact False.elim (hh ⟨v,hv,by omega⟩)
  let U := [a,b,p,q]
  let W := diff C U
  have hwp := diff_perm hn hN hC
  have hWS : W⊆C := (List.filter_sublist ..).subset
  have hdis : ∀ z∈W, z∉U := fun z hz => by simpa [W,diff] using (List.mem_filter.mp hz).2
  have h4 : a≠b ∧ a≠p ∧ a≠q ∧ b≠p ∧ b≠q ∧ p≠q := by simp at hN; grind
  have hm : a∈C ∧ b∈C ∧ p∈C ∧ q∈C := by simpa using hC
  have hW : L.Ind W := by
    refine ⟨(List.filter_sublist ..).nodup hn,?_⟩
    intro x hx y hy
    cases he : L.adj x y
    · rfl
    · exfalso
      have hxy : x≠y := by intro h; subst y; simp [L.loopless] at he
      have hx' : x≠a ∧ x≠b ∧ x≠p ∧ x≠q := by simpa [U] using hdis x hx
      have hy' : y≠a ∧ y≠b ∧ y≠p ∧ y≠q := by simpa [U] using hdis y hy
      exact h3 a b p q x y (by simp; grind)
        (by simpa using And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.1
          (And.intro hm.2.2.2 (And.intro (hWS hx) (hWS hy)))))) hab hpq he
  have pcross {u w u' w' : V} (hU : [u,w,u',w'].Nodup) (hUP : [u,w,u',w']~U)
      (huw : L.adj u w=true) (huw' : L.adj u' w'=true) :
      L.cross [u,w] W≤3 := by
    have hu : u∈C := hC (hUP.mem_iff.mp (by simp))
    have hw : w∈C := hC (hUP.mem_iff.mp (by simp))
    have hwu : L.adj w u=true := (L.symm _ _).trans huw
    have hsU : [u,w,u',w']⊆C := fun _ h => hC (hUP.mem_iff.mp h)
    have hNe : u≠w ∧ u≠u' ∧ u≠w' ∧ w≠u' ∧ w≠w' ∧ u'≠w' := by simp at hU; grind
    have h0 : L.deg W u=0 ∨ L.deg W w=0 := by
      by_cases hdu : L.deg W u=0
      · exact Or.inl hdu
      by_cases hdw : L.deg W w=0
      · exact Or.inr hdw
      exfalso
      have hU1 : W.filter (L.adj u) ≠ [] := by
        intro h; apply hdu; simp [Graph.deg,h]
      have hU2 : W.filter (L.adj w) ≠ [] := by
        intro h; apply hdw; simp [Graph.deg,h]
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hU1
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hU2
      obtain ⟨hxW,hux⟩ := List.mem_filter.mp hx
      obtain ⟨hyW,hwy⟩ := List.mem_filter.mp hy
      have hxy : x≠y := by
        intro h; subst y
        exact ht u hu w hw x (hWS hxW) huw hux hwy
      have hx' : x≠u ∧ x≠w ∧ x≠u' ∧ x≠w' := by
        have h : x∉[u,w,u',w'] := fun hh => hdis x hxW (hUP.mem_iff.mp hh)
        simpa using h
      have hy' : y≠u ∧ y≠w ∧ y≠u' ∧ y≠w' := by
        have h : y∉[u,w,u',w'] := fun hh => hdis y hyW (hUP.mem_iff.mp hh)
        simpa using h
      exact h3 u x w y u' w' (by simp; grind)
        (by simp; exact ⟨hu,hWS hxW,hw,hWS hyW,hsU (by simp),hsU (by simp)⟩) hux hwy huw'
    have hDU : 1≤L.deg U u := deg_pos L (hUP.mem_iff.mp (by simp)) huw
    have hDW : 1≤L.deg U w := deg_pos L (hUP.mem_iff.mp (by simp)) hwu
    have hu4 := hdeg u hu
    have hw4 := hdeg w hw
    have huSp := deg_split L hwp u
    have hwSp := deg_split L hwp w
    change L.deg C u=L.deg W u+L.deg U u at huSp
    change L.deg C w=L.deg W w+L.deg U w at hwSp
    simp [Graph.cross]
    rcases h0 with h|h <;> omega
  have hA := pcross hN (List.Perm.refl U) hab hpq
  have hSwap : [p,q,a,b]~U := List.perm_append_comm (l₁ := [p,q]) (l₂ := [a,b])
  have hB := pcross (hSwap.nodup_iff.mpr hN) hSwap hpq hab
  have hCross : L.cross U W≤6 := by
    change L.cross ([a,b]++[p,q]) W≤6
    rw [L.cross_append_left]
    omega
  have hG1 := complement_edges L hN
  have hG2 : 4≤(opposite L).edges2 U := by
    have htri : ¬∃ I : List V, I⊆U ∧ I.length=3 ∧ (opposite L).Ind I := by
      rintro ⟨I,hIU,hIL,hI⟩
      have hK := red_clique_of_opposite L hI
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
              have e : I=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hIL; omega)
              exact ⟨x,y,z,by simp [e]⟩
      subst I
      have h9 : x≠y ∧ x≠z ∧ y≠z := by have h := hI.1; simp at h; grind
      exact ht x (hC (hIU (by simp))) y (hC (hIU (by simp))) z (hC (hIU (by simp)))
        (hK.2 x (by simp) y (by simp) h9.1) (hK.2 x (by simp) z (by simp) h9.2.1)
        (hK.2 y (by simp) z (by simp) h9.2.2)
    exact no_triangle_red_quad (opposite L) hN (fun _ hx => hx)
      (by simp [opposite,hab]) htri
  change L.edges2 U+(opposite L).edges2 U=12 at hG1
  have hpart := edges2_partition L hwp
  change L.edges2 C=L.edges2 W+L.edges2 U+2*L.cross W U at hpart
  rw [L.cross_sym W U,edges2_ind L hW] at hpart
  omega

end Degree
#print axioms trianglefree_high_degree_of_gaps

include hb in
theorem critical_center_trianglefree_has_k12 {S : List (Fin 170)}
    (hS : Critical51 (colorGraph c hs i) S) {v : Fin 170} (hv : v∈S)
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
  have h3 : NoThreeGaps L C := by
    intro a b p q x y hn hu h1 h2 h3
    exact critical_center_no_three_gaps hs hb i hS hv hd hn hu
      (opp_split G h1).2 (opp_split G h2).2 (opp_split G h3).2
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
#print axioms critical_center_trianglefree_has_k12

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem cross_complement_rows {C I : List V} (hn : C.Nodup) (hIC : I⊆C) :
    G.cross I C+(opposite G).cross I C=(I.length : Int)*((C.length : Int)-1) := by
  induction I with
  | nil => simp [Graph.cross]
  | cons x I ih =>
    have hx : x∈C := hIC (by simp)
    have hsub : I⊆C := fun _ h => hIC (List.mem_cons_of_mem _ h)
    have hh := complement_degree G hn hx
    have hh' := ih hsub
    rw [G.cross_cons,(opposite G).cross_cons]
    have hPos : 0<C.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
    have hcast : ((x::I).length : Int) = (I.length : Int)+1 := by simp
    rw [hcast,Int.add_mul,Int.one_mul]
    omega
end Generic

theorem critical_center_ext_budget {S : List (Fin 170)} (hS : Critical51 (colorGraph c hs i) S)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13)
    {I : List (Fin 170)} (hN : I.Nodup) (hIC : I⊆(colorGraph c hs i).closed S v) :
    let G := colorGraph c hs i
    G.cross I (G.outside S [v]) ≤ (opposite G).cross I (G.closed S v)+7 := by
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
  have hEd : G.edges2 S≤670 := by
    have hh := hS.budget
    change G.pot 13 S 4≤71 at hh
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
  change G.cross I F≤(opposite G).cross I C+7
  omega
#print axioms critical_center_ext_budget

end EG617Critical
