import R8_Terminal15
import R7_Propagation
namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light

section
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem no_eight_clique_bounds_neigh_complement
    {F : List V} {x : V} (hx : x∈F)
    (hno : ∀ Q : List V, Q⊆F → Clique G Q → Q.length=8 → False) :
    (complement G).Bound (F.filter (G.adj x)) 6 := by
  intro I hI hi
  by_cases hh : I.length≤6
  · exact hh
  let T := I.take 7
  have hs : T<+I := List.take_sublist ..
  have ht : T.length=7 := by simp [T,List.length_take,Nat.min_eq_left (show 7≤I.length by omega)]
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



theorem star7_cost_of_no8 (S : List V) (x : V)
    (hn : S.Nodup) (hx : x∈S) (h7 : G.deg S x=7)
    (hm : ∀ y∈S,7≤G.deg S y)
    (hNo : ∀ Q : List V,Q⊆S → Clique G Q → Q.length=8 → False) :
    G.edges2 (G.outside S [x])+58≤G.edges2 S := by
  let N := S.filter (G.adj x)
  let M := complement G
  have hb : M.Bound N 6 := no_eight_clique_bounds_neigh_complement G hx hNo
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hN : N.length=7 := h7
  have he : 2≤M.edges2 N := by
    have hh := EG617Small.score_nonneg M 1 6 N hNn hb
    unfold EG617Small.score at hh
    rw [hN] at hh
    omega
  obtain ⟨z,_,heS⟩ := star7_ledger G S x hn hx h7 hm
  change G.edges2 S=G.edges2 (G.outside S [x])+56+M.edges2 N+2*((N.map z).sum : Int) at heS
  omega

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem star8_cost (S : List (Fin 65)) (x : Fin 65) (hn : S.Nodup) (hx : x∈S)
    (h8 : (colorGraph c hs i).deg S x=8)
    (hm : ∀ y∈S,8≤(colorGraph c hs i).deg S y) :
    (colorGraph c hs i).edges2 ((colorGraph c hs i).outside S [x])+86≤(colorGraph c hs i).edges2 S := by
  let L := G
  let C := L.closed S x
  let W := L.outside S [x]
  have hC : C.length=9 := by rw [show C=L.closed S x from rfl,L.closed_length hn hx,h8]
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
  have hCap := EG617R8Terminal.colour_cap9 hs hb i C hCn hC
  change L.edges2 C≤58 at hCap
  have hCross := L.cross_ge_of_deg C S 8 (fun y hy => hm y (List.mem_filter.mp hy).1)
  rw [hC] at hCross
  have hcut := L.removed_exact S C W (L.closed_perm S x)
  change L.edges2 W+86≤L.edges2 S
  omega

include hb in
theorem colour_floor3_22_24 (S : List (Fin 65)) (hn : S.Nodup) {n : Nat}
    (hS : S.length=n) (hRange : n=22 ∨ n=23 ∨ n=24)
    (hBnd : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False) :
    (if n=22 then 152 else if n=23 then 168 else 196)≤(colorGraph c hs i).edges2 S := by
  let L := G
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg S) S (by intro h; simp [h] at hS; omega)
  let W := L.outside S [x]
  have hWS : W⊆S := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 2 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hlo := (L.closed_perm S x).length_eq
  rw [List.length_append,L.closed_length hn hx,hS] at hlo
  change L.deg S x+1+W.length=n at hlo
  have hdeg := EG617R8Terminal.colour_bound_three_degree hs hb i S hn hBnd hNo x hx
  change S.length≤L.deg S x+16 at hdeg
  rw [hS] at hdeg
  have hav := L.cross_ge_of_deg S S (L.deg S x) hmin
  change (S.length : Int)*(L.deg S x : Int)≤L.edges2 S at hav
  rw [hS] at hav
  have H (hW : W.length=15) : 110≤L.edges2 W :=
    floor15_bound_two L hWn hW hWb (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  rcases hRange with rfl|rfl|rfl
  · change 152≤L.edges2 S
    by_cases h6 : L.deg S x=6
    · have hcut := minimum_removal L S x hn hx hmin
      rw [h6] at hcut
      change L.edges2 W+42≤L.edges2 S at hcut
      have hh := H (by omega)
      omega
    · omega
  · change 168≤L.edges2 S
    by_cases h7 : L.deg S x=7
    · have hcut := star7_cost_of_no8 L S x hn hx h7
        (fun y hy => by have h := hmin y hy; omega) hNo
      change L.edges2 W+58≤L.edges2 S at hcut
      have hh := H (by omega)
      omega
    · omega
  · change 196≤L.edges2 S
    by_cases h8 : L.deg S x=8
    · have hcut := star8_cost hs hb i S x hn hx h8
        (fun y hy => by have h := hmin y hy; change L.deg S y≥8; omega)
      change L.edges2 W+86≤L.edges2 S at hcut
      have hh := H (by omega)
      omega
    · omega

end Colour
#print axioms colour_floor3_22_24
end EG617R8Terminal
