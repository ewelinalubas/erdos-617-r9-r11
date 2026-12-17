import R7_Floors
namespace EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem incident_pair_lower (S : List V) {v w : V}
    (hv : v∈S) (hw : w∈S) (ha : L.adj v w=true) :
    2*((L.deg S v : Int)+L.deg S w-1)≤L.edges2 S := by
  let T := S.erase v
  have hp : v::T~S := (List.perm_cons_erase hv).symm
  have hne : w≠v := by
    intro h
    subst w
    rw [L.loopless] at ha
    contradiction
  have hwT : w∈T := (List.mem_erase_of_ne hne).mpr hw
  let R := T.erase w
  have hq : w::R~T := (List.perm_cons_erase hwT).symm
  have hvcut := L.removed_vertex S T v hp
  have hwcut := L.removed_vertex T R w hq
  have hd := (hp.filter (L.adj w)).length_eq
  have haw : L.adj w v=true := (L.symm _ _).trans ha
  change L.deg (v::T) w=L.deg S w at hd
  rw [show v::T=[v]++T from rfl,L.deg_append] at hd
  have hs : L.deg [v] w=1 := by simp [Graph.deg,haw]
  rw [hs] at hd
  have h0 := L.cross_nonneg R R
  change 0≤L.edges2 R at h0
  omega

end

section
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem star6_small_budget_residual (F : List V) (x : V)
    (hn : F.Nodup) (hx : x∈F) (h6 : G.deg F x=6)
    (hmin : ∀ y∈F,6≤G.deg F y)
    (hBnd : G.Bound F 4)
    (hNo : ∀ Q : List V,Q⊆F → Clique G Q → Q.length=7 → False)
    (he : G.edges2 F ≤ G.edges2 (G.outside F [x])+48) :
    ∃ U : List V, U<+G.outside F [x] ∧ G.Bound U 2 ∧
        (G.outside F [x]).length≤U.length+4 := by
  let N := F.filter (G.adj x)
  let W := G.outside F [x]
  let M := complement G
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=6 := h6
  have hNF : N⊆F := (List.filter_sublist ..).subset
  have hWF : W⊆F := fun u hu => (G.outside_mem.mp hu).1
  have hBndM : M.Bound N 5 := no_seven_clique_bounds_neigh_complement G hx hNo
  obtain ⟨z,hzdeg,hzedge⟩ := star6_ledger G F x hn hx h6 hmin
  change G.edges2 F=G.edges2 W+42+M.edges2 N+2*((N.map z).sum : Int) at hzedge
  have hsome : ∃ v∈N,∃ w∈N,M.adj v w=true := by
    apply Classical.byContradiction
    intro hnone
    have hi : M.Ind N := by
      refine ⟨hNn,?_⟩
      intro v hv w hw
      cases ha : M.adj v w
      · rfl
      · exact False.elim (hnone ⟨v,hv,w,hw,ha⟩)
    have h := hBndM N (fun _ hx' => hx') hi
    omega
  obtain ⟨v,hv,w,hw,ha⟩ := hsome
  have ⟨hne,hno⟩ := (complement_true_iff G v w).mp ha
  have hdegree := incident_pair_lower M N hv hw ha
  have hweight : z v+z w≤(N.map z).sum := by
    let T := N.erase v
    have hp : v::T~N := (List.perm_cons_erase hv).symm
    have hwT : w∈T := (List.mem_erase_of_ne hne.symm).mpr hw
    have hq : w::T.erase w~T := (List.perm_cons_erase hwT).symm
    have h1 := EG617R12Profiles.sum_preserved (hp.map z)
    have h2 := EG617R12Profiles.sum_preserved (hq.map z)
    simp only [List.map_cons,List.sum_cons] at h1 h2
    omega
  have hvW : v∉W := by
    intro h
    have h1 := (G.outside_mem.mp h).2.2 x (by simp)
    rw [(List.mem_filter.mp hv).2] at h1
    contradiction
  have hwW : w∉W := by
    intro h
    have h1 := (G.outside_mem.mp h).2.2 x (by simp)
    rw [(List.mem_filter.mp hw).2] at h1
    contradiction
  let U := G.outside W [v,w]
  have hsub : U<+W := List.filter_sublist ..
  have hsub' : U⊆G.outside F [v,w] := by
    intro a ha'
    obtain ⟨hW,hI,hAdj⟩ := G.outside_mem.mp ha'
    exact G.outside_mem.mpr ⟨hWF hW,hI,hAdj⟩
  have hpair : [v,w]⊆F := by simpa using And.intro (hNF hv) (hNF hw)
  have hU : G.Bound U 2 := G.bound_mono
    (show G.Bound (G.outside F [v,w]) 2 from
      G.outside_bound hBnd (ind_pair G hne hno) hpair) hsub'
  have hu := outside_pair_count G W hvW hwW
  change W.length≤U.length+(G.deg W v+G.deg W w) at hu
  have hvd := hzdeg v hv
  have hwd := hzdeg w hw
  change G.deg W v=M.deg N v+z v at hvd
  change G.deg W w=M.deg N w+z w at hwd
  change G.edges2 F≤G.edges2 W+48 at he
  change ∃ U : List V,U<+W ∧ G.Bound U 2 ∧ W.length≤U.length+4
  exact ⟨U,hsub,hU,by omega⟩


end

section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_floor4_28 (F : List (Fin 50)) (hn : F.Nodup) (hF : F.length=28)
    (hBnd : (colorGraph c hs i).Bound F 4)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    200≤(colorGraph c hs i).edges2 F := by
  let L := G
  apply Classical.byContradiction
  intro he
  change ¬200≤L.edges2 F at he
  have heven := L.edges2_even F
  have he' : L.edges2 F≤198 := by omega
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 3 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv))
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = 28 at hlen
  have hc := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hc
  rw [hF] at hc
  have h3 := colour_bound_three_max21 hs hb i W hWn hWb hNoW
  have resid_max (U : List (Fin 50)) (hUW : U<+W) (hUb : L.Bound U 2) :
      U.length≤13 :=
    colour_bound_two_max13 hs hb i U (hUW.nodup hWn) hUb
      (fun Q hQ => hNoW Q (fun _ hv => hUW.subset (hQ hv)))
  by_cases h6 : L.deg F x=6
  · have hWL : W.length=21 := by omega
    have hFloor := colour_floor3_20_21 hs hb i W hWn hWL (Or.inr rfl) hWb hNoW
    change 150≤L.edges2 W at hFloor
    have he'' : L.edges2 F≤L.edges2 W+48 := by omega
    obtain ⟨U,hUW,hUb,hUlen⟩ := star6_small_budget_residual L F x hn hx h6
      (by intro y hy; have hh := hmin y hy; omega) hBnd hNo he''
    have hu := resid_max U hUW hUb
    change W.length≤U.length+4 at hUlen
    omega
  · have h7 : L.deg F x=7 := by omega
    have hWL : W.length=20 := by omega
    have hFloor := colour_floor3_20_21 hs hb i W hWn hWL (Or.inl rfl) hWb hNoW
    change 126≤L.edges2 W at hFloor
    have he'' : L.edges2 F≤L.edges2 W+56+2*(8 : Int) := by omega
    obtain ⟨U,hUW,hUb,hUlen⟩ := star7_residual L F x hn hx h7
      (by intro y hy; have hh := hmin y hy; omega) hBnd hNo
      (fun Q _ hQn hQL => colour_cap8 hs hb i Q hQn hQL) (B:=8) (Or.inl rfl) he''
    have hu := resid_max U hUW hUb
    change W.length≤U.length+6 at hUlen
    omega

end Colour
#print axioms star6_small_budget_residual
#print axioms colour_floor4_28
end EG617R7Light
