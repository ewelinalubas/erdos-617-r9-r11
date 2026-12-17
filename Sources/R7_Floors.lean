import R7_Terminal13
namespace EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem star6_ledger (F : List V) (x : V)
    (hn : F.Nodup) (hx : x∈F) (h6 : G.deg F x=6)
    (hm : ∀ y∈F,6≤G.deg F y) :
    let N := F.filter (G.adj x)
    let W := G.outside F [x]
    let M := complement G
    ∃ z : V→Nat, (∀ y∈N,G.deg W y=M.deg N y+z y) ∧
        G.edges2 F=G.edges2 W+42+M.edges2 N+2*((N.map z).sum : Int) := by
  dsimp only
  let N := F.filter (G.adj x)
  let W := G.outside F [x]
  let M := complement G
  let z := fun y => G.deg W y-M.deg N y
  have hp : x::(N++W)~F := closed_neigh_perm G hn hx
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=6 := h6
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
  rw [h6,cross_split,hcost] at he
  have hcomp := compl_edge_sum G hNn hN
  change G.edges2 N+M.edges2 N=(6:Int)*(6-1) at hcomp
  exact ⟨z,hDz,by change G.edges2 F=G.edges2 W+42+M.edges2 N+2*((N.map z).sum : Int); omega⟩



theorem star6_cost_of_no7 (F : List V) (x : V)
    (hn : F.Nodup) (hx : x∈F) (h6 : G.deg F x=6)
    (hm : ∀ y∈F,6≤G.deg F y)
    (hNo : ∀ Q : List V,Q⊆F → Clique G Q → Q.length=7 → False) :
    G.edges2 (G.outside F [x])+44≤G.edges2 F := by
  let N := F.filter (G.adj x)
  let M := complement G
  have hb : M.Bound N 5 := no_seven_clique_bounds_neigh_complement G hx hNo
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=6 := h6
  have he : 2≤M.edges2 N := by
    have hh := EG617Small.score_nonneg M 1 5 N hNn hb
    unfold EG617Small.score at hh
    rw [hN] at hh
    omega
  obtain ⟨z,_,heF⟩ := star6_ledger G F x hn hx h6 hm
  change G.edges2 F=G.edges2 (G.outside F [x])+42+M.edges2 N+2*((N.map z).sum : Int) at heF
  omega

theorem star7_cost_of_cap (F : List V) (x : V)
    (hn : F.Nodup) (hx : x∈F) (h7 : G.deg F x=7)
    (hm : ∀ y∈F,7≤G.deg F y)
    (hCap : ∀ Q : List V,Q⊆F → Q.Nodup → Q.length=8 → G.edges2 Q≤44) :
    G.edges2 (G.outside F [x])+68≤G.edges2 F := by
  let N := F.filter (G.adj x)
  let M := complement G
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=7 := h7
  have hnx : x∉N := by simp [N,G.loopless]
  have hQsub : x::N⊆F := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun h => h ▸ hx) (fun h => (List.mem_filter.mp h).1)
  have hc := hCap (x::N) hQsub (List.nodup_cons.mpr ⟨hnx,hNn⟩) (by simp [hN])
  have hd : G.deg (x::N) x=7 := by
    have hh : (N.filter (G.adj x)).length=N.length :=
      List.length_filter_eq_length_iff.mpr (fun x hx' => (List.mem_filter.mp hx').2)
    simp [Graph.deg,G.loopless,hh,hN]
  have hcut := G.removed_vertex (x::N) N x (List.Perm.refl _)
  rw [hd] at hcut
  have hcomp := compl_edge_sum G hNn hN
  change G.edges2 N+M.edges2 N=(7:Int)*(7-1) at hcomp
  obtain ⟨z,_,hledger⟩ := star7_ledger G F x hn hx h7 hm
  change G.edges2 F=G.edges2 (G.outside F [x])+56+M.edges2 N+2*((N.map z).sum : Int) at hledger
  omega


end

section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_floor3_20_21 (F : List (Fin 50)) (hn : F.Nodup)
    {n : Nat} (hF : F.length=n) (hnn : n=20 ∨ n=21)
    (hBnd : (colorGraph c hs i).Bound F 3)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    (if n=20 then 126 else 150)≤(colorGraph c hs i).edges2 F := by
  let L := G
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF; omega)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 2 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = n at hlen
  have hdeg := colour_bound_three_degree hs hb i F hn hBnd hNo x hx
  change F.length≤L.deg F x+14 at hdeg
  rw [hF] at hdeg
  have hav := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hav
  rw [hF] at hav
  rcases hnn with rfl|rfl
  · rw [ite_eq_left rfl]
    by_cases h6 : L.deg F x=6
    · have hWL : W.length=13 := by omega
      have hW := floor13_bound_two L hWn hWL hWb (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
      have hc := star6_cost_of_no7 L F x hn hx h6
        (fun y hy => by have h := hmin y hy; omega) hNo
      change 126≤L.edges2 F
      change L.edges2 W+44≤L.edges2 F at hc
      omega
    · change 126≤L.edges2 F
      omega
  · rw [ite_eq_right (by decide : ¬21=20)]
    by_cases h7 : L.deg F x=7
    · have hWL : W.length=13 := by omega
      have hW := floor13_bound_two L hWn hWL hWb (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
      have hc := star7_cost_of_cap L F x hn hx h7
        (fun y hy => by have h := hmin y hy; omega)
        (fun Q _ hQn hQL => colour_cap8 hs hb i Q hQn hQL)
      change 150≤L.edges2 F
      change L.edges2 W+68≤L.edges2 F at hc
      omega
    · change 150≤L.edges2 F
      omega

include hb in
theorem colour_floor4_29 (F : List (Fin 50)) (hn : F.Nodup) (hF : F.length=29)
    (hBnd : (colorGraph c hs i).Bound F 4)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    226≤(colorGraph c hs i).edges2 F := by
  apply floor29_of_local_floors G F hn hF hBnd hNo
  · intro Q _ hQn hQL
    exact colour_cap8 hs hb i Q hQn hQL
  · intro W hWF hWn hWb
    exact colour_bound_three_max21 hs hb i W hWn hWb
      (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
  · intro W hWF hWn hWb hWL
    have h := colour_floor3_20_21 hs hb i W hWn hWL (Or.inr rfl) hWb
      (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
    simpa using h
  · intro W hWF hWn hWb
    exact colour_bound_two_max13 hs hb i W hWn hWb
      (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))

end Colour
#print axioms colour_floor3_20_21
#print axioms colour_floor4_29
end EG617R7Light
