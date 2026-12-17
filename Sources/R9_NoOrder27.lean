import R9_Core16Bipartite

namespace EG617R9Terminal
open List EG617Core EG617Local EG617R7Light EG617R8Terminal

section Colour
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

include hb in
theorem order27_all_pivots (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (hreg : ∀ y∈S,(colorGraph c hs i).deg S y=10) (x : Fin 82) (hx : x∈S) :
    let L := G
    let W := L.outside S [x]
    let N := S.filter (L.adj x)
    let M := complement L
    N.length=10 ∧ W.length=16 ∧
    112≤M.edges2 W ∧ M.edges2 W≤128 ∧
    (∀ y∈N,L.deg W y=M.deg N y) ∧
    (∀ y∈W,L.deg N y+5=M.deg W y) ∧
    M.edges2 N+80=M.edges2 W ∧
    ∃ A B : List (Fin 82),(A++B)~W ∧ A.length=8 ∧ B.length=8 ∧ M.Ind A ∧ M.Ind B := by
  let L := G
  let M := complement L
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  change N.length=10 ∧ W.length=16 ∧ 112≤M.edges2 W ∧ M.edges2 W≤128 ∧
    (∀ y∈N,L.deg W y=M.deg N y) ∧ (∀ y∈W,L.deg N y+5=M.deg W y) ∧
    M.edges2 N+80=M.edges2 W ∧ _
  have hN10 : N.length=10 := hreg x hx
  have hp := closed_neigh_perm L hn hx
  have hl := hp.length_eq
  change (x::(N++W)).length=S.length at hl
  simp only [List.length_cons,List.length_append,hN10,hS] at hl
  have h16 : W.length=16 := by omega
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hW2 : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have hc := colour_cap9 hs hb i W hWn 1
  rw [h16] at hc
  change L.edges2 W≤128 at hc
  have hc' := compl_edge_sum L hWn h16
  change L.edges2 W+M.edges2 W=240 at hc'
  have he112 : 112≤M.edges2 W := by omega
  have hM8 := complement_bound8_of_no9 L (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  have ht := trianglefree_complement_of_bound_two L hW2
  have hMax : ∀ v∈W,M.deg W v≤8 := fun v hv =>
    hM8 _ (List.filter_sublist ..).subset (triangle_neigh_ind M hWn ht hv)
  have he := M.cross_le_of_deg W W 8 hMax
  change M.edges2 W≤(W.length:Int)*8 at he
  rw [h16] at he
  have h128 : M.edges2 W≤128 := by omega
  have hsplit (u : Fin 82) (hu : u∈S) :
      L.deg [x] u+L.deg N u+L.deg W u=10 := by
    have hD := (hp.filter (L.adj u)).length_eq
    change L.deg (x::(N++W)) u=L.deg S u at hD
    rw [show x::(N++W)=[x]++(N++W) from rfl,L.deg_append,L.deg_append,hreg u hu] at hD
    omega
  have hrow (u : Fin 82) (hu : u∈N) : L.deg W u=M.deg N u := by
    have hh := compl_degree_add L hNn hu
    change L.deg N u+M.deg N u=N.length-1 at hh
    have ha : L.adj u x=true := (L.symm _ _).trans (List.mem_filter.mp hu).2
    have hx1 : L.deg [x] u=1 := by simp [Graph.deg,ha]
    have h := hsplit u (hNS hu)
    rw [hx1] at h
    omega
  have hcol (u : Fin 82) (hu : u∈W) : L.deg N u+5=M.deg W u := by
    have hh := compl_degree_add L hWn hu
    change L.deg W u+M.deg W u=W.length-1 at hh
    have ha : L.adj u x=false := (L.symm _ _).trans ((L.outside_mem.mp hu).2.2 x (by simp))
    have hx0 : L.deg [x] u=0 := by simp [Graph.deg,ha]
    have h := hsplit u (hWS hu)
    rw [hx0] at h
    omega
  have hCrossN : L.cross N W=M.edges2 N := by
    apply Int.le_antisymm
    · exact cross_compare_on_rows M N W N L (fun u hu => Nat.le_of_eq (hrow u hu))
    · exact cross_compare_on_rows L N N W M (fun u hu => Nat.le_of_eq (hrow u hu).symm)
  have hCrossW : L.cross W N+80=M.edges2 W := by
    have hh (T : List (Fin 82)) (hT : T⊆W) :
        L.cross T N+5*(T.length:Int)=M.cross T W := by
      induction T with
      | nil => simp [L.cross_nil_left,M.cross_nil_left]
      | cons a T ih =>
        rw [L.cross_cons,M.cross_cons]
        have h1 := hcol a (hT (by simp))
        have h2 := ih (fun _ h => hT (by simp [h]))
        simp only [List.length_cons] 
        omega
    have hh' := hh W (fun _ h => h)
    rw [h16] at hh'
    exact hh'
  have hLed : M.edges2 N+80=M.edges2 W := by
    rw [L.cross_sym W N,hCrossN] at hCrossW
    exact hCrossW
  refine ⟨hN10,h16,he112,h128,hrow,hcol,hLed,?_⟩
  apply regular_core16_bipartite M hWn h16 ht hM8 he112
  intro u hu v hv huv
  have hD (u : Fin 82) (hu : u∈W) : u∉N := by
    intro h
    have hh := (L.outside_mem.mp hu).2.2 x (by simp)
    rw [(List.mem_filter.mp h).2] at hh
    contradiction
  obtain ⟨hU,h⟩ := nonedge_rows_cover L S W N hWS hNS hD h3 hu hv huv
  let U := L.outside N [u,v]
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hNn
  have hUN : U⊆N := fun _ t => (L.outside_mem.mp t).1
  have hN7 := no_nine_clique_bounds_neigh_complement L hx hNo
  have hMInd : M.Ind U := by
    refine ⟨hUn,?_⟩
    intro a ha b hb'
    cases h : M.adj a b
    · rfl
    · obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp h
      have hh := hU [a,b] (by simpa using And.intro ha hb') (ind_pair L hne hno)
      simp at hh
  have hl := hN7 U hUN hMInd
  change N.length≤U.length+L.deg N u+L.deg N v at h
  have hcu := hcol u hu
  have hcv := hcol v hv
  omega

include hb in
theorem order27_shell_covers (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (hreg : ∀ y∈S,(colorGraph c hs i).deg S y=10) (x : Fin 82) (hx : x∈S) :
    let L := G
    let N := S.filter (L.adj x)
    let W := L.outside S [x]
    let M := complement L
    ∀ y∈W,∃ (J T : List (Fin 82)), J++T~N ∧ J.length=7 ∧ T.length=3 ∧ M.Ind J ∧
       (∀ u∈N,L.adj y u=true → u∈T) := by
  let L := G
  let M := complement L
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  change ∀ y∈W,∃ J T,J++T~N ∧ J.length=7 ∧ T.length=3 ∧ M.Ind J ∧ _
  intro y hy
  have hyS := (L.outside_mem.mp hy).1
  have hxy := (L.outside_mem.mp hy).2
  have hxy' : x∈L.outside S [y] := L.outside_mem.mpr ⟨hx,by
    simp only [List.mem_singleton] at hxy ⊢
    exact Ne.symm hxy.1,by simpa using (L.symm y x).trans (hxy.2 x (by simp))⟩
  obtain ⟨_,_,_,_,_,_,_,A,B,hp,hA,hB,hAi,hBi⟩ := order27_all_pivots hs hb i S hn hS h3 hNo hreg y hyS
  have hsides : ∃ C : List (Fin 82),C⊆L.outside S [y] ∧ C.length=8 ∧ M.Ind C ∧ x∈C := by
    have hh := hp.mem_iff.mpr hxy'
    rcases List.mem_append.mp hh with ha|hb'
    · exact ⟨A,fun _ h => hp.subset (List.mem_append_left _ h),hA,hAi,ha⟩
    · exact ⟨B,fun _ h => hp.subset (List.mem_append_right _ h),hB,hBi,hb'⟩
  obtain ⟨C,hCW,hC,hCi,hxC⟩ := hsides
  let J := C.erase x
  have hpJ : x::J~C := (List.perm_cons_erase hxC).symm
  have hJF : J⊆C := List.erase_sublist.subset
  have hxJ : x∉J := (List.nodup_cons.mp (hpJ.symm.nodup hCi.1)).1
  have hJ7 : J.length=7 := by
    have h := hpJ.length_eq
    simp only [List.length_cons,hC] at h
    omega
  have hJN : J⊆N := by
    intro u hu
    have huC := hJF hu
    have huu := (L.outside_mem.mp (hCW huC)).1
    have hneq : x≠u := fun h => hxJ (h ▸ hu)
    have hxu : L.adj x u=true := (complement_ind_clique L hCi).2 x hxC u huC hneq
    exact List.mem_filter.mpr ⟨huu,hxu⟩
  have hJi : M.Ind J := ⟨(List.erase_sublist ..).nodup hCi.1,fun u hu v hv => hCi.2 u (hJF hu) v (hJF hv)⟩
  let T := N.filter (fun v => !J.contains v)
  have hpT : J++T~N := (List.perm_append_comm).trans
    (Graph.subset_perm N J ((List.filter_sublist ..).nodup hn) hJi.1 hJN)
  have hT3 : T.length=3 := by
    have h := hpT.length_eq
    have hN10 : N.length=10 := hreg x hx
    rw [List.length_append,hJ7,hN10] at h
    omega
  refine ⟨J,T,hpT,hJ7,hT3,hJi,?_⟩
  intro u hu hau
  have hno : u∉J := by
    intro huJ
    have h := (L.outside_mem.mp (hCW (hJF huJ))).2.2 y (by simp)
    rw [hau] at h
    contradiction
  exact List.mem_filter.mpr ⟨hu,by simpa using hno⟩

/-- A dense ten-vertex shell cannot have independence bound seven and
    have every positive-degree vertex supported by a three-vertex cover. -/
theorem no_dense_shell_covers {V : Type} [DecidableEq V] (M : Graph V)
    (N : List V) (hn : N.Nodup) (hN : N.length=10) (he : 32≤M.edges2 N)
    (hi : M.Bound N 7)
    (hcov : ∀ u∈N,0<M.deg N u → ∃ J T : List V,
      J++T~N ∧ J.length=7 ∧ T.length=3 ∧ M.Ind J ∧ u∈T) : False := by
  have hEdge : ∃ a∈N,∃ b∈N,M.adj a b=true := by
    apply Classical.byContradiction
    intro h
    have h0 := M.cross_le_of_deg N N 0 (fun u hu => by
      have hh : N.filter (M.adj u)=[] := List.filter_eq_nil_iff.mpr (fun v hv h' =>
        h ⟨u,hu,v,hv,h'⟩)
      change (N.filter (M.adj u)).length≤0
      simp [hh])
    change M.edges2 N≤(N.length:Int)*0 at h0
    omega
  have pos_of_edge {u v : V} (hv : v∈N) (he : M.adj u v=true) : 0<M.deg N u :=
    List.length_pos_iff_exists_mem.mpr ⟨v,List.mem_filter.mpr ⟨hv,he⟩⟩
  obtain ⟨a,ha,b,hb',hab⟩ := hEdge
  obtain ⟨J,T,hp,_,hT,hJ,_⟩ := hcov a ha (pos_of_edge hb' hab)
  have hbudget : M.edges2 N≤2*M.cross T N := by
    have e1 := M.edges2_perm hp
    rw [cross_split,ind_edges_zero M hJ] at e1
    have e2 := M.cross_perm_left hp T
    rw [M.cross_append_left,M.cross_sym J T,M.cross_sym N T] at e2
    change M.cross T J+M.edges2 T=M.cross T N at e2
    rw [M.cross_sym J T] at e1
    have e3 : 0≤M.edges2 T := M.cross_nonneg T T
    omega
  have hTS : T⊆N := fun _ h => hp.subset (List.mem_append_right _ h)
  have hdeg (u : V) (hu : u∈T) : M.deg N u≤9 := by
    have h := M.deg_lt_size (hTS hu)
    omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, T=[a,b,c] := by
    rcases T with _|⟨a,_|⟨b,_|⟨c,_|⟨d,D⟩⟩⟩⟩ <;> simp_all <;> omega
  have hcSum : 16≤M.deg N a+M.deg N b+M.deg N c := by
    simp only [M.cross_cons,M.cross_nil_left] at hbudget
    omega
  have ha9 := hdeg a (by simp)
  have hb9 := hdeg b (by simp)
  have hc9 := hdeg c (by simp)
  have habc : [a,b,c].Nodup := (List.nodup_append.mp (hp.symm.nodup hn)).2.1
  have hnab : a≠b := fun h => (List.nodup_cons.mp habc).1 (by simp [h])
  have hnac : a≠c := fun h => (List.nodup_cons.mp habc).1 (by simp [h])
  have hnbc : b≠c := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp habc).2).1
  have hHigh : ∃ a∈N,∃ b∈N,a≠b ∧ 4≤M.deg N a ∧ 4≤M.deg N b := by
    by_cases hda : 4≤M.deg N a
    · by_cases hdb : 4≤M.deg N b
      · exact ⟨a,hTS (by simp),b,hTS (by simp),hnab,hda,hdb⟩
      · exact ⟨a,hTS (by simp),c,hTS (by simp),hnac,hda,by omega⟩
    · exact ⟨b,hTS (by simp),c,hTS (by simp),hnbc,by omega,by omega⟩
  clear hbudget hcSum hdeg hTS hp hT hJ habc hnab hnac hnbc ha9 hb9 hc9
  obtain ⟨a,ha,b,hb',hab,hda,hdb⟩ := hHigh
  have hforce {J T : List V} (hp : J++T~N) (hT : T.length=3) (hJ : M.Ind J)
      {u : V} (hu : u∈N) (hd : 4≤M.deg N u) : u∈T := by
    apply Classical.byContradiction
    intro h
    have huJ : u∈J := (List.mem_append.mp (hp.mem_iff.mpr hu)).resolve_right h
    have hsub : N.filter (M.adj u) ⊆ T := by
      intro v hv
      obtain ⟨hvN,hvA⟩ := List.mem_filter.mp hv
      rcases List.mem_append.mp (hp.mem_iff.mpr hvN) with hvJ|hvT
      · rw [hJ.2 u huJ v hvJ] at hvA
        contradiction
      · exact hvT
    have hlen := ((List.filter_sublist ..).nodup hn).length_le_of_subset hsub
    change M.deg N u≤T.length at hlen
    omega
  let R := N.filter (fun v => !([a,b].contains v))
  have hAB : [a,b]⊆N := by simpa using And.intro ha hb'
  have hpR : R++[a,b]~N := Graph.subset_perm N [a,b] hn (by simp [hab]) hAB
  have hR8 : R.length=8 := by
    have h := hpR.length_eq
    simp [hN] at h
    omega
  have hRS : R⊆N := (List.filter_sublist ..).subset
  have hRd (v : V) (hv : v∈R) : v≠a ∧ v≠b := by
    simpa [R] using (List.mem_filter.mp hv).2
  have hRest : ∃ p∈R,∃ q∈R,M.adj p q=true := by
    apply Classical.byContradiction
    intro h
    have hh := hi R hRS ⟨(List.filter_sublist ..).nodup hn,fun p hp q hq => by
      cases he : M.adj p q
      · rfl
      · exact False.elim (h ⟨p,hp,q,hq,he⟩)⟩
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := hRest
  have hActive : N.filter (M.adj a) ⊆ [b,p,q] := by
    intro u hu
    obtain ⟨huN,hau⟩ := List.mem_filter.mp hu
    have hna : u≠a := by
      intro heq
      subst u
      rw [M.loopless] at hau
      contradiction
    apply Classical.byContradiction
    intro hu'
    have hne : u≠b ∧ u≠p ∧ u≠q := by simpa using hu'
    have hdu := pos_of_edge ha ((M.symm u a).trans hau)
    obtain ⟨J,T,hJT,_,hT,hJ,huT⟩ := hcov u huN hdu
    have haT := hforce hJT hT hJ ha hda
    have hbT := hforce hJT hT hJ hb' hdb
    have hpt : p∈T ∨ q∈T := by
      apply Classical.byContradiction
      intro hm
      have jp := (List.mem_append.mp (hJT.mem_iff.mpr (hRS hp))).resolve_right (fun h => hm (Or.inl h))
      have jq := (List.mem_append.mp (hJT.mem_iff.mpr (hRS hq))).resolve_right (fun h => hm (Or.inr h))
      rw [hJ.2 p jp q jq] at hpq
      contradiction
    obtain ⟨z,hzT,hza,hzb,huz⟩ : ∃ z∈T,z≠a ∧ z≠b ∧ u≠z := by
      rcases hpt with hh|hh
      · exact ⟨p,hh,(hRd p hp).1,(hRd p hp).2,hne.2.1⟩
      · exact ⟨q,hh,(hRd q hq).1,(hRd q hq).2,hne.2.2⟩
    have hd : [a,b,z,u].Nodup := by simp [hab,Ne.symm hza,Ne.symm hzb,Ne.symm hna,Ne.symm hne.1,Ne.symm huz]
    have hsub : [a,b,z,u]⊆T := by simpa using And.intro haT (And.intro hbT (And.intro hzT huT))
    have hh := hd.length_le_of_subset hsub
    simp [hT] at hh
  have hlen := ((List.filter_sublist ..).nodup hn).length_le_of_subset hActive
  change M.deg N a≤3 at hlen
  omega

include hb in
theorem no_order27 (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) : False := by
  let L := G
  let M := complement L
  obtain ⟨x,_,_,hx,hreg,_⟩ := order27_bipartite_core hs hb i S hn hS h3 hNo
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  obtain ⟨h10,_,h112,_,hrow,_,hledger,_⟩ := order27_all_pivots hs hb i S hn hS h3 hNo hreg x hx
  have h32 : 32≤M.edges2 N := by
    change 112≤M.edges2 W at h112
    change M.edges2 N+80=M.edges2 W at hledger
    omega
  apply no_dense_shell_covers M N ((List.filter_sublist ..).nodup hn) h10 h32
    (no_nine_clique_bounds_neigh_complement L hx hNo)
  intro u hu hdu
  have hEq : L.deg W u=M.deg N u := hrow u hu
  have hh : 0<(W.filter (L.adj u)).length := by
    change 0<L.deg W u
    omega
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp hh
  obtain ⟨hvW,hvu⟩ := List.mem_filter.mp hv
  obtain ⟨J,T,hp,hJ,hT,hI,hC⟩ := order27_shell_covers hs hb i S hn hS h3 hNo hreg x hx v hvW
  exact ⟨J,T,hp,hJ,hT,hI,hC u hu ((L.symm v u).trans hvu)⟩

include hb in
theorem colour_bound_three_max26 (S : List (Fin 82)) (hn : S.Nodup)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) :
    S.length≤26 := by
  by_cases hh : S.length≤26
  · exact hh
  · let Q := S.take 27
    have sub : Q<+S := List.take_sublist ..
    have hQ : Q.length=27 := by
      simp [Q,List.length_take,Nat.min_eq_left (show 27≤S.length by omega)]
    exact False.elim (no_order27 hs hb i Q (sub.nodup hn) hQ
      ((colorGraph c hs i).bound_mono h3 sub.subset)
      (fun T hT => hNo T (fun _ h => sub.subset (hT h))))

end Colour
#print axioms colour_bound_three_max26
#print axioms no_order27
#print axioms order27_shell_covers
#print axioms order27_all_pivots
end EG617R9Terminal
