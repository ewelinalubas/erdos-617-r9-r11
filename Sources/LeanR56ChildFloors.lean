import LeanR56Min

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617R12Parent
open EG617SmallShared (fd_two_pairs_lower_general fd_two_pairs_saturated_general)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

theorem r56_edge_floor_fd {S : List V} (hn : S.Nodup) {b : Nat} (hB : G.Bound S b)
    (no : NoK11 G S) (tur : Tur G 11 S) :
    38*(S.length:Int)-290*(b:Int)≤G.edges2 S := by
  have H := EG617SmallShared.fd_s4_no_clique G (Or.inr rfl) hn (r56_TurShared G tur) hB no
  have HH : 0≤G.edges2 S-38*(S.length:Int)+290*(b:Int) := by simpa [EG617SmallShared.S4] using H
  omega

theorem r56_alpha3_degree {S : List V} (hn : S.Nodup)
    (hB : G.Bound S 3) (no : NoK11 G S) (tur : Tur G 11 S) {v : V} (hv : v∈S) :
    S.length≤G.deg S v+22 := by
  let F := G.outside S [v]
  have Fsub : F⊆S := (List.filter_sublist ..).subset
  have B : G.Bound F 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have A := capTwo21_of_noK11 G ((List.filter_sublist ..).nodup hn) B
    (noK11_mono G no Fsub) (tur11_mono G tur Fsub)
  change F.length≤21 at A
  have D := (G.closed_perm S v).length_eq
  rw [List.length_append,G.closed_length hn hv] at D
  change G.deg S v+1+F.length=S.length at D
  omega

theorem r56_alpha4_pair_outside {S : List V} (hn : S.Nodup)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) {x y : V}
    (xs : x∈S) (ys : y∈S) (xy : x≠y) (notAdj : G.adj x y=false) :
    (G.outside S [x,y]).length≤21 := by
  let T := G.outside S [x,y]
  have ts : T⊆S := (List.filter_sublist ..).subset
  exact capTwo21_of_noK11 G ((List.filter_sublist ..).nodup hn)
    (G.outside_bound hB (ind_pair G xy notAdj) (by simp [xs,ys]))
    (noK11_mono G no ts) (tur11_mono G tur ts)

theorem r56_some_gap {S : List V} (hn : S.Nodup) (hl : S.length=11)
    (no : NoK11 G S) : ∃ x∈S,∃ y∈S,x≠y ∧ G.adj x y=false := by
  apply Classical.byContradiction
  intro H
  apply no S (fun _ x=>x) ⟨hn,?_⟩ hl
  intro x hx y hy xy
  cases h : G.adj x y
  · exact False.elim (H ⟨x,hx,y,hy,xy,h⟩)
  · rfl

theorem r56_two_gaps {S C : List V} (hn : C.Nodup) (hl : C.length=12) (cs : C⊆S)
    (no : NoK11 G S) (tur : Tur G 11 S) :
    ∃ a b c d : V, [a,b,c,d].Nodup ∧ [a,b,c,d]⊆C ∧ G.adj a b=false ∧ G.adj c d=false := by
  let L := opposite G
  have cap := tur C hn cs 1
  have sum := complement_edges G hn
  rw [hl] at cap sum
  have eL : 6<L.edges2 C := by change 6<(opposite G).edges2 C; omega
  have noI (A : List V) (ac : A⊆C) (ai : L.Ind A) (aL : A.length=C.length-1) : False :=
    no A (fun _ x=>cs (ac x)) (red_clique_of_opposite G ai) (by omega)
  obtain ⟨a,b,c,d,nd,hs,ab,cd⟩ := disjoint_edges_if_no_large_independent L hn (by omega) noI eL
  exact ⟨a,b,c,d,nd,hs,(opp_split G ab).2,(opp_split G cd).2⟩

theorem r56_one_pair_charge {S C F : List V} (hn : S.Nodup) (cf : C++F~S)
    (cl : C.length=11) (min : ∀ x∈C,10≤G.deg S x)
    {x y : V} (xc : x∈C) (yc : y∈C) (xy : x≠y) (non : G.adj x y=false)
    {q : Nat} (outside : (G.outside S [x,y]).length≤q) :
    108+2*((F.length:Int)-q)≤G.edges2 S-G.edges2 F := by
  let U := [x,y]
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr hn)
  have un : U.Nodup := (ind_pair G xy non).1
  have uC : U⊆C := by simp [U,xc,yc]
  have uf : (U++F).Nodup := List.nodup_append.mpr ⟨un,fn,fun x hx y hy=>dis x (uC hx) y hy⟩
  have us : U++F⊆S := fun _ h=>cf.subset ((List.mem_append.mp h).elim
    (fun h=>List.mem_append_left _ (uC h)) (fun h=>List.mem_append_right _ h))
  have dF (z : V) (zf : z∈F) : z∉U := fun h=>dis z (uC h) z zf rfl
  change (G.outside S U).length≤q at outside
  have sh := outside_charge_general G uf us dF outside
  change ((F.length:Int)-q)+(G.outside U U).length≤G.cross U F at sh
  rw [outside_same_empty] at sh
  have cost := cut_cost G cf cn un uC (fun x hx=>by have P:=min x hx; omega) (by omega)
  rw [edges2_ind G (ind_pair G xy non),cl] at cost
  change 2*G.cross U F+0-2≤G.edges2 S-G.edges2 F-110 at cost
  omega

theorem r56_alpha3_floor_32_33 {S : List V} (hn : S.Nodup) (range : S.length=32 ∨ S.length=33)
    (hB : G.Bound S 3) (no : NoK11 G S) (tur : Tur G 11 S) :
    (S.length=32→348≤G.edges2 S) ∧ (S.length=33→386≤G.edges2 S) := by
  obtain ⟨v,hv,mn⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at range)
  let C := G.closed S v
  let F := G.outside S [v]
  have cf : C++F~S := G.closed_perm S v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr hn)
  have fs : F⊆S := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆S := fun _ h=>cf.subset (List.mem_append_left _ h)
  have size := cf.length_eq
  simp only [List.length_append] at size
  have cl : C.length=G.deg S v+1 := G.closed_length hn hv
  have min := r56_alpha3_degree G hn hB no tur hv
  have sum := G.cross_ge_of_deg S S (G.deg S v) mn
  change (S.length:Int)*G.deg S v≤G.edges2 S at sum
  have fB : G.Bound F 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have fE := r56_edge_floor_fd G fn fB (noK11_mono G no fs) (tur11_mono G tur fs)
  have hout (x : V) (xc : x∈C) (y : V) (yc : y∈C) (xy : x≠y) (noe : G.adj x y=false) :
      (G.outside S [x,y]).length≤10 :=
    outside_pair_at_most10 G hn hB no (cs xc) (cs yc) xy noe
  constructor
  · intro order
    apply Classical.byContradiction
    intro H
    rw [order] at min sum size
    have d : G.deg S v=10 := by omega
    have cL : C.length=11 := by omega
    have fL : F.length=21 := by omega
    obtain ⟨x,xc,y,yc,xy,noe⟩ := r56_some_gap G cn cL (noK11_mono G no cs)
    have E := r56_one_pair_charge G hn cf cL (fun x hx=>by have J:=mn x (cs hx); omega)
      xc yc xy noe (hout x xc y yc xy noe)
    rw [fL] at E fE
    omega
  · intro order
    apply Classical.byContradiction
    intro H
    rw [order] at min sum size
    have d : G.deg S v=11 := by omega
    have cL : C.length=12 := by omega
    have fL : F.length=21 := by omega
    obtain ⟨a,b,c,e,un,uc,ab,ce⟩ := r56_two_gaps G cn cL cs no tur
    have E := fd_two_pairs_lower_general G hn cf (by omega) (fun x hx=>by have J:=mn x (cs hx); omega)
      un uc ab ce hout
    rw [fL,cL] at E
    rw [fL] at fE
    omega

/-- The needed FM positivity on 44 points, without invoking zero
classification and without any assumption beyond K11-free TUR. -/
theorem r56_alpha4_floor44 {S : List V} (hn : S.Nodup) (sl : S.length=44)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) : 514≤G.edges2 S := by
  apply Classical.byContradiction
  intro H
  have parity := G.edges2_even S
  obtain ⟨v,hv,mn⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at sl)
  let C := G.closed S v
  let F := G.outside S [v]
  have cf : C++F~S := G.closed_perm S v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr hn)
  have fs : F⊆S := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆S := fun _ h=>cf.subset (List.mem_append_left _ h)
  have size := cf.length_eq
  simp only [List.length_append,sl] at size
  have cl : C.length=G.deg S v+1 := G.closed_length hn hv
  have min := r56_alpha4_degree G hn hB no tur hv
  have sum := G.cross_ge_of_deg S S (G.deg S v) mn
  change (S.length:Int)*G.deg S v≤G.edges2 S at sum
  rw [sl] at min sum
  have fB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hout (x : V) (xc : x∈C) (y : V) (yc : y∈C) (xy : x≠y) (noe : G.adj x y=false) :
      (G.outside S [x,y]).length≤21 :=
    r56_alpha4_pair_outside G hn hB no tur (cs xc) (cs yc) xy noe
  have casesD : G.deg S v=10 ∨ G.deg S v=11 := by omega
  rcases casesD with d|d
  · have cL : C.length=11 := by omega
    have fL : F.length=33 := by omega
    have fE := (r56_alpha3_floor_32_33 G fn (Or.inr fL) fB (noK11_mono G no fs) (tur11_mono G tur fs)).2 fL
    obtain ⟨x,xc,y,yc,xy,noe⟩ := r56_some_gap G cn cL (noK11_mono G no cs)
    have E := r56_one_pair_charge G hn cf cL (fun x hx=>by have J:=mn x (cs hx); omega)
      xc yc xy noe (hout x xc y yc xy noe)
    rw [fL] at E
    omega
  · have cL : C.length=12 := by omega
    have fL : F.length=32 := by omega
    have fE := (r56_alpha3_floor_32_33 G fn (Or.inl fL) fB (noK11_mono G no fs) (tur11_mono G tur fs)).1 fL
    obtain ⟨a,b,c,e,un,uc,ab,ce⟩ := r56_two_gaps G cn cL cs no tur
    have E := fd_two_pairs_lower_general G hn cf (by omega) (fun x hx=>by have J:=mn x (cs hx); omega)
      un uc ab ce hout
    rw [fL,cL] at E
    omega

end EG617R11
#print axioms EG617R11.r56_alpha3_floor_32_33
#print axioms EG617R11.r56_alpha4_floor44

