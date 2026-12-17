import R7_WeightedCover
namespace EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem compl_degree_add {N : List V} (hn : N.Nodup) {y : V} (hy : y∈N) :
    G.deg N y+(complement G).deg N y=N.length-1 := by
  let U := N.erase y
  have hp : y::U~N := (List.perm_cons_erase hy).symm
  have hyU : y∉U := hn.not_mem_erase
  let M := complement G
  have hf : U.filter (M.adj y)=U.filter (fun v => !G.adj y v) := by
    apply List.filter_congr
    intro v hv
    have hne : y≠v := fun h => hyU (h ▸ hv)
    simp [M,complement,hne]
  have h1 := (hp.filter (G.adj y)).length_eq
  have h2 := (hp.filter (M.adj y)).length_eq
  simp only [List.filter_cons,G.loopless,M.loopless,Bool.false_eq_true,ite_false] at h1 h2
  have hsum := (List.filter_append_perm (G.adj y) U).length_eq
  rw [List.length_append,← hf] at hsum
  change _=G.deg N y at h1
  change _=M.deg N y at h2
  rw [h1,h2] at hsum
  exact hsum.trans (List.length_erase_of_mem hy)

omit [DecidableEq V] in
theorem sumOn_const_local (N : List V) (b : Int) :
    sumOn (fun _ : V => b) N=(N.length : Int)*b := by
  induction N with
  | nil => simp [sumOn]
  | cons y N ih =>
    change b+sumOn (fun _ : V => b) N=((N.length+1 : Nat):Int)*b
    rw [ih,Int.natCast_add,Int.add_mul]; simp [Int.add_comm]

theorem compl_edge_sum {N : List V} (hn : N.Nodup) {n : Nat} (hN : N.length=n) :
    G.edges2 N+(complement G).edges2 N=(n : Int)*(n-1) := by
  let M := complement G
  have hh : ∀ y∈N,(G.deg N y : Int)+M.deg N y=(n : Int)-1 := by
    intro y hy
    have hd := compl_degree_add G hn hy
    have hpos : N.length>0 := List.length_pos_iff_exists_mem.mpr ⟨y,hy⟩
    change G.deg N y+M.deg N y=N.length-1 at hd
    omega
  change sumOn (fun y => (G.deg N y : Int)) N+sumOn (fun y => (M.deg N y : Int)) N=_
  rw [← sumOn_add,sumOn_eq_of_mem _ _ N hh,sumOn_const_local,hN]

theorem closed_neigh_perm {F : List V} {x : V} (hn : F.Nodup) (hx : x∈F) :
    x::(F.filter (G.adj x)++G.outside F [x])~F := by
  let N := F.filter (G.adj x)
  have hp : G.closed F x~x::N := by
    apply (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn) ?_).mpr
    · intro v
      simp [N]
      grind
    · exact List.nodup_cons.mpr ⟨by simp [N,G.loopless],(List.filter_sublist ..).nodup hn⟩
  exact (hp.symm.append_right _).trans (G.closed_perm F x)

omit [DecidableEq V] in
theorem cross_split (N W : List V) :
    G.edges2 (N++W)=G.edges2 N+G.edges2 W+2*G.cross N W := by
  change G.cross (N++W) (N++W)=_
  rw [G.cross_append_left, G.cross_append_right, G.cross_append_right, G.cross_sym W N]
  change G.edges2 N+G.cross N W+(G.cross N W+G.edges2 W)=_
  omega


omit [DecidableEq V] in
theorem sumOn_natCast_local (z : V→Nat) (N : List V) :
    sumOn (fun y => (z y : Int)) N=((N.map z).sum : Int) := by
  induction N with
  | nil => rfl
  | cons y N ih => simp [sumOn] at ih ⊢; exact ih

theorem star7_ledger (F : List V) (x : V)
    (hn : F.Nodup) (hx : x∈F) (h7 : G.deg F x=7)
    (hm : ∀ y∈F,7≤G.deg F y) :
    let N := F.filter (G.adj x)
    let W := G.outside F [x]
    let M := complement G
    ∃ z : V→Nat, (∀ y∈N,G.deg W y=M.deg N y+z y) ∧
        G.edges2 F=G.edges2 W+56+M.edges2 N+2*((N.map z).sum : Int) := by
  dsimp only
  let N := F.filter (G.adj x)
  let W := G.outside F [x]
  let M := complement G
  let z := fun y => G.deg W y-M.deg N y
  have hp : x::(N++W)~F := closed_neigh_perm G hn hx
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=7 := h7
  have hDz : ∀ y∈N,G.deg W y=M.deg N y+z y := by
    intro y hy
    have ⟨hyF,ha⟩ := List.mem_filter.mp hy
    have hm' := hm y hyF
    have hd := compl_degree_add G hNn hy
    change G.deg N y+M.deg N y=N.length-1 at hd
    have hdF := (hp.filter (G.adj y)).length_eq
    change G.deg (x::(N++W)) y=G.deg F y at hdF
    rw [show x::(N++W)=[x]++(N++W) from rfl, G.deg_append,G.deg_append] at hdF
    have hay : G.adj y x=true := (G.symm _ _).trans ha
    have hs : G.deg [x] y=1 := by simp [Graph.deg,hay]
    rw [hs] at hdF
    change G.deg W y=M.deg N y+(G.deg W y-M.deg N y)
    omega
  have hcost : G.cross N W = M.edges2 N+((N.map z).sum : Int) := by
    change sumOn (fun y => (G.deg W y : Int)) N=_
    have h' : ∀ y∈N,(G.deg W y : Int)=M.deg N y+z y := by
      intro y hy
      exact_mod_cast hDz y hy
    rw [sumOn_eq_of_mem _ _ N h',sumOn_add,sumOn_natCast_local,sumOn_natCast_local]
    have hm' : M.edges2 N=((N.map (M.deg N)).sum : Int) := sumOn_natCast_local _ _
    rw [hm']
  have he := degree_sum_bound_with_split G F (N++W) x hp
  rw [h7,cross_split,hcost] at he
  have hcomp := compl_edge_sum G hNn hN
  change G.edges2 N+M.edges2 N=(7:Int)*(7-1) at hcomp
  exact ⟨z,hDz,by change G.edges2 F=G.edges2 W+56+M.edges2 N+2*((N.map z).sum : Int); omega⟩


theorem complement_ind_clique {I : List V} (hi : (complement G).Ind I) : Clique G I := by
  refine ⟨hi.1, ?_⟩
  intro u hu v hv hne
  have hh := hi.2 u hu v hv
  simpa [complement,hne] using hh

theorem no_seven_clique_bounds_neigh_complement
    {F : List V} {x : V} (hx : x∈F)
    (hno : ∀ Q : List V, Q⊆F → Clique G Q → Q.length=7 → False) :
    (complement G).Bound (F.filter (G.adj x)) 5 := by
  intro I hI hi
  by_cases hh : I.length≤5
  · exact hh
  let T := I.take 6
  have hs : T<+I := List.take_sublist ..
  have ht : T.length=6 := by simp [T,List.length_take,Nat.min_eq_left (show 6≤I.length by omega)]
  have hM : (complement G).Ind T :=
    ⟨hs.nodup hi.1,fun v hv w hw => hi.2 v (hs.subset hv) w (hs.subset hw)⟩
  have hc := complement_ind_clique G hM
  have hh' (v : V) (hv : v∈T) := List.mem_filter.mp (hI (hs.subset hv))
  have hQ : x::T⊆F := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun h => h ▸ hx) (fun h => (hh' v h).1)
  have hn : x∉T := by
    intro h
    have q := (hh' x h).2
    rw [G.loopless] at q
    contradiction
  have hcQ : Clique G (x::T) := by
    refine ⟨List.nodup_cons.mpr ⟨hn,hc.1⟩, ?_⟩
    intro u hu v hv huv
    rcases List.mem_cons.mp hu with huhead|hut
    · rcases List.mem_cons.mp hv with hvhead|hvt
      · exact False.elim (huv (huhead.trans hvhead.symm))
      · rw [huhead]; exact (hh' _ hvt).2
    · rcases List.mem_cons.mp hv with hvhead|hvt
      · rw [hvhead]; exact (G.symm _ _).trans (hh' _ hut).2
      · exact hc.2 u hut v hvt huv
  exact False.elim (hno (x::T) hQ hcQ (by simp [ht]))


theorem star7_residual (F : List V) (x : V)
    (hn : F.Nodup) (hx : x∈F) (h7 : G.deg F x=7)
    (hmin : ∀ y∈F,7≤G.deg F y)
    (hBnd : G.Bound F 4)
    (hNo : ∀ Q : List V, Q⊆F → Clique G Q → Q.length=7 → False)
    (hCap : ∀ Q : List V, Q⊆F → Q.Nodup → Q.length=8 → G.edges2 Q≤44)
    {B : Nat} (hB : B=8 ∨ B=9)
    (he : G.edges2 F ≤ G.edges2 (G.outside F [x])+56+2*(B : Int)) :
    ∃ U : List V, U<+G.outside F [x] ∧ G.Bound U 2 ∧
      (G.outside F [x]).length≤U.length+(B-2) := by
  let N := F.filter (G.adj x)
  let W := G.outside F [x]
  let M := complement G
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=7 := h7
  have hNF : N⊆F := (List.filter_sublist ..).subset
  have hWF : W⊆F := fun u hu => (G.outside_mem.mp hu).1
  have hBndM : M.Bound N 5 := no_seven_clique_bounds_neigh_complement G hx hNo
  have hnx : x∉N := by simp [N,G.loopless]
  have hQsub : x::N⊆F := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun h => h ▸ hx) (fun h => hNF h)
  have hc := hCap (x::N) hQsub (List.nodup_cons.mpr ⟨hnx,hNn⟩) (by simp [hN])
  have hd : G.deg (x::N) x=7 := by
    have hh : (N.filter (G.adj x)).length=N.length :=
      List.length_filter_eq_length_iff.mpr (fun x hx' => (List.mem_filter.mp hx').2)
    simp [Graph.deg,G.loopless,hh,hN]
  have hcut := G.removed_vertex (x::N) N x (List.Perm.refl _)
  rw [hd] at hcut
  have hcomp := compl_edge_sum G hNn hN
  change G.edges2 N+M.edges2 N=(7:Int)*(7-1) at hcomp
  have hMeven := M.edges2_even N
  let m := (M.edges2 N/2).toNat
  have hm' : M.edges2 N=2*(m:Int) := by
    have hm0 : 0≤M.edges2 N := by omega
    dsimp [m]
    omega
  have hm : 6≤m := by omega
  obtain ⟨z,hzdeg,hzedge⟩ := star7_ledger G F x hn hx h7 hmin
  change G.edges2 F=G.edges2 W+56+M.edges2 N+2*((N.map z).sum : Int) at hzedge
  have hz : (N.map z).sum+m≤B := by
    change G.edges2 F≤G.edges2 W+56+2*(B : Int) at he
    omega
  have hdN : ∀ y∈N,y∉W := by
    intro y hy hw
    have ha := (List.mem_filter.mp hy).2
    have h := (G.outside_mem.mp hw).2.2 x (by simp)
    rw [ha] at h
    contradiction
  exact weighted_pair_cover G F N W z hNF hWF hdN hNn hN hBnd hBndM hB hm hz hm'
    (fun y hy => Nat.le_of_eq (hzdeg y hy))


theorem floor29_of_local_floors (F : List V) (hn : F.Nodup) (hF : F.length=29)
    (hBnd : G.Bound F 4)
    (hNo : ∀ Q : List V, Q⊆F → Clique G Q → Q.length=7 → False)
    (hCap : ∀ Q : List V, Q⊆F → Q.Nodup → Q.length=8 → G.edges2 Q≤44)
    (h3max : ∀ W : List V, W⊆F → W.Nodup → G.Bound W 3 → W.length≤21)
    (h3floor : ∀ W : List V, W⊆F → W.Nodup → G.Bound W 3 → W.length=21 → 150≤G.edges2 W)
    (h2max : ∀ W : List V, W⊆F → W.Nodup → G.Bound W 2 → W.length≤13) :
    226≤G.edges2 F := by
  apply Classical.byContradiction
  intro he
  have heven := G.edges2_even F
  have he' : G.edges2 F≤224 := by omega
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hF)
  let W := G.outside F [x]
  have hWF : W⊆F := fun u hu => (G.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : G.Bound W 3 :=
    G.outside_bound hBnd (G.ind_single x) (by simpa using hx)
  have hlen := (G.closed_perm F x).length_eq
  rw [List.length_append,G.closed_length hn hx,hF] at hlen
  change G.deg F x + 1 + W.length = 29 at hlen
  have hc := G.cross_ge_of_deg F F (G.deg F x) hmin
  change (F.length : Int)*(G.deg F x : Int)≤G.edges2 F at hc
  rw [hF] at hc
  have h3 := h3max W hWF hWn hWb
  have hd : G.deg F x=7 := by omega
  have hWL : W.length=21 := by omega
  have hFloor := h3floor W hWF hWn hWb hWL
  have heq : G.edges2 F≤G.edges2 W+56+2*(9 : Int) := by omega
  obtain ⟨U,hUW,hUb,hUlen⟩ := star7_residual G F x hn hx hd
    (by intro y hy; have hh := hmin y hy; omega) hBnd hNo hCap
    (B:=9) (Or.inr rfl) heq
  have hUF : U⊆F := fun _ h => hWF (hUW.subset h)
  have hUn : U.Nodup := hUW.nodup hWn
  have hu := h2max U hUF hUn hUb
  change W.length≤U.length+7 at hUlen
  omega

end
#print axioms compl_edge_sum
#print axioms star7_ledger
#print axioms no_seven_clique_bounds_neigh_complement
#print axioms star7_residual
#print axioms floor29_of_local_floors
end EG617R7Light
