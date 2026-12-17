import R8_FirstFloors
/-
  Sharp floor targets and cover strategy: Robert Sneiderman, r7-r8/main.tex,
  Lemma r8-p323 and equation r8-p324. Shell accounting here uses a missing
  pair and does not require classifying the shell as a star.
-/
namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light

section
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem nonedge_rows_cover (S N W : List V) (hNS : N⊆S) (hWS : W⊆S)
    (hWd : ∀ a∈N,a∉W) (h3 : G.Bound S 3)
    {a b : V} (ha : a∈N) (hb : b∈N) (hab : (complement G).adj a b=true) :
    G.Bound (G.outside W [a,b]) 1 ∧
    W.length≤(G.outside W [a,b]).length+G.deg W a+G.deg W b := by
  obtain ⟨hne,hno⟩ := (complement_true_iff G a b).mp hab
  have hp : [a,b]⊆S := by simpa using And.intro (hNS ha) (hNS hb)
  have he : G.outside W [a,b]⊆G.outside S [a,b] := by
    intro x hx
    obtain ⟨hxW,hxI,hxAdj⟩ := G.outside_mem.mp hx
    exact G.outside_mem.mpr ⟨hWS hxW,hxI,hxAdj⟩
  refine ⟨G.bound_mono (G.outside_bound h3 (ind_pair G hne hno) hp) he,?_⟩
  have h := outside_pair_count G W (hWd a ha) (hWd b hb)
  omega

theorem shell_cross_pair_lower (N W : List V) (hN : N.Nodup)
    (hdeg : ∀ y∈N,(complement G).deg N y≤G.deg W y)
    {a b : V} (ha : a∈N) (hb : b∈N) (hab : (complement G).adj a b=true) :
    (complement G).edges2 N+2*((G.deg W a : Int)+G.deg W b)≤2*G.cross N W+2 := by
  let M := complement G
  let P : List V := [a,b]
  let R := N.filter (fun v => !P.contains v)
  have hne := ((complement_true_iff G a b).mp hab).1
  have hPn : P.Nodup := by simp [P,hne]
  have hPS : P⊆N := by simpa [P] using And.intro ha hb
  have hperm : R++P~N := Graph.subset_perm N P hN hPn hPS
  have hRN : R⊆N := (List.filter_sublist ..).subset
  have hMC := M.cross_perm_left hperm N
  rw [M.cross_append_left] at hMC
  change M.cross R N+M.cross P N=M.edges2 N at hMC
  have hPC := M.cross_perm_left hperm P
  rw [M.cross_append_left,M.cross_sym R P,M.cross_sym N P] at hPC
  change M.cross P R+M.edges2 P=M.cross P N at hPC
  have hP : M.edges2 P=2 := by
    have hab' : M.adj a b=true := hab
    have hba' : M.adj b a=true := (M.symm b a).trans hab'
    change M.cross P P=2
    simp [P, M.cross_cons,Graph.deg,M.loopless,M.cross_nil_left,hab',hba']
  have hmr := M.cross_perm_left hperm R
  rw [M.cross_append_left,M.cross_sym N R,M.cross_sym R R] at hmr
  change M.edges2 R+M.cross P R=M.cross R N at hmr
  have hnR : 0≤M.edges2 R := M.cross_nonneg R R
  have hbnd : M.cross R N≤G.cross R W := by
    have aux (T : List V) (hTN : T⊆N) : M.cross T N≤G.cross T W := by
      induction T with
      | nil => simp [M.cross_nil_left,G.cross_nil_left]
      | cons x T ih =>
        rw [M.cross_cons,G.cross_cons]
        have h := hdeg x (hTN (List.mem_cons_self ..))
        change M.deg N x≤G.deg W x at h
        have ht := ih (fun _ hy => hTN (List.mem_cons_of_mem _ hy))
        omega
    exact aux R hRN
  have hg := G.cross_perm_left hperm W
  rw [G.cross_append_left] at hg
  have hgP : G.cross P W=(G.deg W a : Int)+G.deg W b := by
    simp [P,G.cross_cons,G.cross_nil_left]
  rw [hgP] at hg
  change M.edges2 N+2*((G.deg W a : Int)+G.deg W b)≤2*G.cross N W+2
  omega

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_cap10 (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=10) :
    (colorGraph c hs i).edges2 S≤62 := by
  have h := colour_cap8 hs hb i S hn 1
  rw [hS] at h
  omega

include hb in
theorem floor23_boundary (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=23)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False)
    (he : (colorGraph c hs i).edges2 S≤180) :
    ∃ x∈S, let L := G
           let N := S.filter (L.adj x)
           let W := L.outside S [x]
           L.deg S x=7 ∧ W.length=15 ∧ (complement L).edges2 W=100 ∧ L.edges2 S=180 ∧
           ∃ a∈N,∃ b∈N, (complement L).adj a b=true ∧
             L.deg W a+L.deg W b=8 ∧ (L.outside W [a,b]).length=7 ∧
             L.Bound (L.outside W [a,b]) 1 := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg S) S (by intro h; simp [h] at hS)
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have hlo := (L.closed_perm S x).length_eq
  rw [List.length_append,L.closed_length hn hx,hS] at hlo
  change L.deg S x+1+W.length=23 at hlo
  have hd := colour_bound_three_degree hs hb i S hn h3 hNo x hx
  change S.length≤L.deg S x+16 at hd
  rw [hS] at hd
  have hav := L.cross_ge_of_deg S S (L.deg S x) hmin
  change (S.length : Int)*(L.deg S x : Int)≤L.edges2 S at hav
  rw [hS] at hav
  change L.edges2 S≤180 at he
  have h7 : L.deg S x=7 := by omega
  have hNL : N.length=7 := h7
  have hWL : W.length=15 := by omega
  have heW := floor15_bound_two L hWn hWL hWb (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  have hcW := compl_edge_sum L hWn hWL
  change L.edges2 W+M.edges2 W=210 at hcW
  obtain ⟨z,hzd,_⟩ := star7_ledger L S x hn hx h7
      (fun y hy => by have h := hmin y hy; omega)
  change ∀ y∈N,L.deg W y=M.deg N y+z y at hzd
  have hdN : ∀ y∈N,M.deg N y≤L.deg W y := by
    intro y hy
    rw [hzd y hy]; omega
  have hMb := no_eight_clique_bounds_neigh_complement L hx hNo
  change M.Bound N 6 at hMb
  have hnE : ∃ a∈N,∃ b∈N,M.adj a b=true := by
    apply Classical.byContradiction
    intro h
    have hi : M.Ind N := ⟨hNn,fun a ha b hb' => by
      cases hab : M.adj a b
      · rfl
      · exact False.elim (h ⟨a,ha,b,hb',hab⟩)⟩
    have hlen := hMb N (fun _ hv => hv) hi
    omega
  obtain ⟨a,ha,b,hb',hab⟩ := hnE
  have hNW : ∀ y∈N,y∉W := by
    intro y hy hw
    have h := (L.outside_mem.mp hw).2.2 x (by simp)
    rw [(List.mem_filter.mp hy).2] at h
    contradiction
  obtain ⟨hUb,hU⟩ := nonedge_rows_cover L S N W hNS hWS hNW h3 ha hb' hab
  let U := L.outside W [a,b]
  change W.length≤U.length+L.deg W a+L.deg W b at hU
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hWn
  have hUS : U⊆S := fun _ h => hWS (L.outside_mem.mp h).1
  have hUL : U.length≤7 := by
    by_cases h : U.length≤7
    · exact h
    let T := U.take 8
    have ht : T<+U := List.take_sublist ..
    have hl : T.length=8 := by simp [T,List.length_take,Nat.min_eq_left (show 8≤U.length by omega)]
    have hc : Clique L T := by
      refine ⟨ht.nodup hUn,?_⟩
      intro u hu v hv huv
      cases h' : L.adj u v
      · have hbnd := hUb [u,v] (by simpa using And.intro (ht.subset hu) (ht.subset hv))
          (ind_pair L huv h')
        simp at hbnd
      · rfl
    exact False.elim (hNo T (fun _ v => hUS (ht.subset v)) hc hl)
  have hc := shell_cross_pair_lower L N W hNn hdN ha hb' hab
  change M.edges2 N+2*((L.deg W a : Int)+L.deg W b)≤2*L.cross N W+2 at hc
  have hp := closed_neigh_perm L hn hx
  have hLedger := degree_sum_bound_with_split L S (N++W) x hp
  rw [h7,cross_split] at hLedger
  change L.edges2 S=14+(L.edges2 N+L.edges2 W+2*L.cross N W) at hLedger
  change 110≤L.edges2 W at heW
  rw [hWL] at hU
  have hCN := compl_edge_sum L hNn hNL
  change L.edges2 N+M.edges2 N=42 at hCN
  refine ⟨x,hx,h7,hWL,?_,?_,a,ha,b,hb',hab,?_,?_,hUb⟩
  · change M.edges2 W=100
    omega
  · change L.edges2 S=180
    omega
  · change L.deg W a+L.deg W b=8
    omega
  · change U.length=7
    omega

include hb in
theorem floor23_cover_dense
    (W : List (Fin 65)) (hn : W.Nodup) (hW : W.length=15)
    {a b : Fin 65} (ha : a∉W) (hb' : b∉W) (hne : a≠b)
    (hno : (colorGraph c hs i).adj a b=false)
    (hdeg : (colorGraph c hs i).deg W a+(colorGraph c hs i).deg W b=8)
    (hU : ((colorGraph c hs i).outside W [a,b]).length=7) :
    let L := G
    let C := W.filter (fun y => L.adj a y || L.adj b y)
    C.length=8 ∧ 10≤(complement L).edges2 C := by
  let L := G
  let P := fun y => L.adj a y || L.adj b y
  let C := W.filter P
  let U := L.outside W [a,b]
  have hUf : U=W.filter (fun y => !P y) := by
    unfold U Graph.outside
    apply List.filter_congr
    intro u hu
    have hau : a≠u := fun h => ha (h ▸ hu)
    have hbu : b≠u := fun h => hb' (h ▸ hu)
    simp [P,Ne.symm hau,Ne.symm hbu]
  have hp := List.filter_append_perm P W
  change C++W.filter (fun y => !P y)~W at hp
  rw [← hUf] at hp
  have hl := hp.length_eq
  rw [List.length_append,hW] at hl
  change U.length=7 at hU
  have hCL : C.length=8 := by omega
  have hz (x : Fin 65) (hh : x=a ∨ x=b) : L.deg U x=0 := by
    change (U.filter (L.adj x)).length=0
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨hyU,hxy⟩ := List.mem_filter.mp hy
    have h := (L.outside_mem.mp hyU).2.2 x (by rcases hh with rfl|rfl <;> simp)
    rw [h] at hxy
    contradiction
  have hDC (x : Fin 65) (hh : x=a ∨ x=b) : L.deg C x=L.deg W x := by
    have h := (hp.filter (L.adj x)).length_eq
    change L.deg (C++U) x=L.deg W x at h
    rw [L.deg_append,hz x hh,Nat.add_zero] at h
    exact h
  have hCS : C⊆W := (List.filter_sublist ..).subset
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
  have hQn : (a::b::C).Nodup := List.nodup_cons.mpr
    ⟨by simp [hne,show a∉C from fun h => ha (hCS h)],List.nodup_cons.mpr ⟨fun h => hb' (hCS h),hCn⟩⟩
  have hcap := colour_cap10 hs hb i (a::b::C) hQn (by simp [hCL])
  change L.edges2 (a::b::C)≤62 at hcap
  change L.adj a b=false at hno
  have hP : L.edges2 [a,b]=0 := by
    have hba := (L.symm b a).trans hno
    change L.cross [a,b] [a,b]=0
    simp [L.cross_cons,L.cross_nil_left,Graph.deg,L.loopless,hno,hba]
  have he := cross_split L [a,b] C
  have hcr : L.cross [a,b] C=(L.deg W a : Int)+L.deg W b := by
    simp [L.cross_cons,L.cross_nil_left,hDC a (Or.inl rfl),hDC b (Or.inr rfl)]
  have heC := compl_edge_sum L hCn hCL
  change L.edges2 C+(complement L).edges2 C=56 at heC
  change L.deg W a+L.deg W b=8 at hdeg
  change L.edges2 (a::b::C)=L.edges2 [a,b]+L.edges2 C+2*L.cross [a,b] C at he
  change C.length=8 ∧ 10≤(complement L).edges2 C
  exact ⟨hCL,by omega⟩

include hb in
theorem paired_rows_cap_on_eight (T : List (Fin 65)) (hn : T.Nodup)
    (hT : T.length=8) {a b : Fin 65} (ha : a∉T) (hb' : b∉T) :
    (colorGraph c hs i).deg T a+(colorGraph c hs i).deg T b≤
      2+(complement (colorGraph c hs i)).edges2 T := by
  let L := G
  let M := complement L
  have h (x : Fin 65) (hx : x∉T) : 2*(L.deg T x : Int)≤2+M.edges2 T := by
    have hn' := List.nodup_cons.mpr ⟨hx,hn⟩
    have hcap := colour_cap9 hs hb i (x::T) hn' (by simp [hT])
    change L.edges2 (x::T)≤58 at hcap
    have hd : L.deg (x::T) x=L.deg T x := by simp [Graph.deg,L.loopless]
    have he := degree_sum_bound_with_split L (x::T) T x (List.Perm.refl _)
    rw [hd] at he
    have hM := compl_edge_sum L hn hT
    change L.edges2 T+M.edges2 T=56 at hM
    omega
  have h1 := h a ha
  have h2 := h b hb'
  change (L.deg T a : Int)+L.deg T b≤2+M.edges2 T
  omega

include hb in
theorem small_cover_overlap
    (T : List (Fin 65)) (hn : T.Nodup) (hT : T.length=8) {a b : Fin 65}
    (ha : a∉T) (hb' : b∉T) (hE : (complement (colorGraph c hs i)).edges2 T≤4) :
    (T.filter (fun y => (colorGraph c hs i).adj a y || (colorGraph c hs i).adj b y)).length≤6 := by
  let L := G
  have hc := paired_rows_cap_on_eight hs hb i T hn hT ha hb'
  have hu := filter_len_or_le (L.adj a) (L.adj b) T
  change _≤L.deg T a+L.deg T b at hu
  change (L.deg T a : Int)+L.deg T b≤2+(complement L).edges2 T at hc
  change (complement L).edges2 T≤4 at hE
  change (T.filter (fun y => L.adj a y || L.adj b y)).length≤6
  omega

include hb in
theorem floor24_boundary (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=24)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False)
    (he : (colorGraph c hs i).edges2 S≤210) :
    ∃ x∈S, let L := G
           let N := S.filter (L.adj x)
           let W := L.outside S [x]
           let M := complement L
           L.deg S x=8 ∧ W.length=15 ∧ L.Bound W 2 ∧
           86≤M.edges2 W ∧ M.edges2 W≤100 ∧
           14≤M.edges2 N ∧ M.edges2 N≤M.edges2 W-72 ∧
           (∀ y∈N,M.deg N y≤L.deg W y) ∧
           M.edges2 N≤L.cross N W ∧ 2*L.cross N W≤M.edges2 W+M.edges2 N-72 := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg S) S (by intro h; simp [h] at hS)
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have hlo := (L.closed_perm S x).length_eq
  rw [List.length_append,L.closed_length hn hx,hS] at hlo
  change L.deg S x+1+W.length=24 at hlo
  have hd := colour_bound_three_degree hs hb i S hn h3 hNo x hx
  change S.length≤L.deg S x+16 at hd
  rw [hS] at hd
  have hav := L.cross_ge_of_deg S S (L.deg S x) hmin
  change (S.length : Int)*(L.deg S x : Int)≤L.edges2 S at hav
  rw [hS] at hav
  change L.edges2 S≤210 at he
  have h8 : L.deg S x=8 := by omega
  have hNL : N.length=8 := h8
  have hWL : W.length=15 := by omega
  have heW := floor15_bound_two L hWn hWL hWb (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  change 110≤L.edges2 W at heW
  have hcW := compl_edge_sum L hWn hWL
  change L.edges2 W+M.edges2 W=210 at hcW
  have hCN := compl_edge_sum L hNn hNL
  change L.edges2 N+M.edges2 N=56 at hCN
  have hp := closed_neigh_perm L hn hx
  have hLedger := degree_sum_bound_with_split L S (N++W) x hp
  rw [h8,cross_split] at hLedger
  change L.edges2 S=16+(L.edges2 N+L.edges2 W+2*L.cross N W) at hLedger
  have hxN : x∉N := by simp [N,L.loopless]
  have hCap := colour_cap9 hs hb i (x::N) (List.nodup_cons.mpr ⟨hxN,hNn⟩) (by simp [hNL])
  change L.edges2 (x::N)≤58 at hCap
  have hdC : L.deg (x::N) x=8 := by
    have hh : (N.filter (L.adj x)).length=N.length :=
      List.length_filter_eq_length_iff.mpr (fun x hx' => (List.mem_filter.mp hx').2)
    simp [Graph.deg,L.loopless,hh,hNL]
  have hcut := degree_sum_bound_with_split L (x::N) N x (List.Perm.refl _)
  rw [hdC] at hcut
  have hdeg : ∀ y∈N,M.deg N y≤L.deg W y := by
    intro y hy
    obtain ⟨hyS,ha⟩ := List.mem_filter.mp hy
    have hh := hmin y hyS
    have hcomp := compl_degree_add L hNn hy
    change L.deg N y+M.deg N y=N.length-1 at hcomp
    rw [hNL] at hcomp
    have hperm := (hp.filter (L.adj y)).length_eq
    change L.deg (x::(N++W)) y=L.deg S y at hperm
    rw [show x::(N++W)=[x]++(N++W) from rfl,L.deg_append,L.deg_append] at hperm
    have hay : L.adj y x=true := (L.symm _ _).trans ha
    have hsingle : L.deg [x] y=1 := by simp [Graph.deg,hay]
    rw [hsingle] at hperm
    omega
  have hcross : M.edges2 N≤L.cross N W := by
    have aux (T : List (Fin 65)) (hTN : T⊆N) : M.cross T N≤L.cross T W := by
      induction T with
      | nil => simp [M.cross_nil_left,L.cross_nil_left]
      | cons y U ih =>
        rw [M.cross_cons,L.cross_cons]
        have h := hdeg y (hTN (List.mem_cons_self ..))
        have hu := ih (fun _ hy => hTN (List.mem_cons_of_mem _ hy))
        omega
    exact aux N (fun _ h => h)
  refine ⟨x,hx,h8,hWL,hWb,?_,?_,?_,?_,hdeg,hcross,?_⟩
  · change 86≤M.edges2 W
    omega
  · change M.edges2 W≤100
    omega
  · change 14≤M.edges2 N
    omega
  · change M.edges2 N≤M.edges2 W-72
    omega
  · change 2*L.cross N W≤M.edges2 W+M.edges2 N-72
    omega

end Colour
#print axioms floor24_boundary
#print axioms floor23_cover_dense
#print axioms paired_rows_cap_on_eight
#print axioms small_cover_overlap
#print axioms colour_cap10
#print axioms floor23_boundary
end EG617R8Terminal

