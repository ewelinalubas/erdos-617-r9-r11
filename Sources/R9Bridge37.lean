import R9MappedTerminal

namespace EG617R9Work
open List EG617Core EG617Local EG617Small EG617R7Light EG617R9Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

variable {c : Fin 82→Fin 82→Fin 9}
  (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

def Lower26 (c : Fin 82→Fin 82→Fin 9) (hs : ∀ x y, c x y=c y x) (i : Fin 9) (k : Int) : Prop :=
  ∀ W : List (Fin 82), W.Nodup → W.length=26 → (colorGraph c hs i).Bound W 3 →
    (∀ Q : List (Fin 82), Q⊆W → Clique (colorGraph c hs i) Q → Q.length=9 → False) →
    k≤(colorGraph c hs i).edges2 W

include hb in
theorem lower26_atLeast117 : Lower26 c hs i 234 := by
  intro W wN wL a3 no9
  by_cases h : 240≤(colorGraph c hs i).edges2 W
  · omega
  · have H := (order26_defect_pivot hs hb i W wN wL a3 no9 (by omega)).1
    have B := (colorGraph c hs i).cross_ge_of_deg W W 9 H
    change (W.length:Int)*9≤(colorGraph c hs i).edges2 W at B
    rw [wL] at B
    omega

include hb in
theorem lower37_from26 {k : Int} (hk : k≤242)
    (terminal : Lower26 c hs i k) (S : List (Fin 82))
    (nd : S.Nodup) (len : S.length=37) (a4 : (colorGraph c hs i).Bound S 4)
    (no9 : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) :
    k+142≤(colorGraph c hs i).edges2 S := by
  let L := G
  let M := complement L
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg S) S (by intro eq; simp [eq] at len)
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have Ns : N⊆S := (List.filter_sublist ..).subset
  have Ws : W⊆S := (List.filter_sublist ..).subset
  have Nn : N.Nodup := (List.filter_sublist ..).nodup nd
  have Wn : W.Nodup := (List.filter_sublist ..).nodup nd
  have W3 : L.Bound W 3 := L.outside_bound a4 (L.ind_single x) (by simpa using hx)
  have noW (Q : List (Fin 82)) (sub : Q⊆W) : Clique L Q → Q.length=9 → False :=
    no9 Q (fun _ x=>Ws (sub x))
  have wle := colour_bound_three_max26 hs hb i W Wn W3 noW
  have hp := closed_neigh_perm L nd hx
  have sz := hp.length_eq
  change (x::(N++W)).length=S.length at sz
  rw [List.length_cons,List.length_append,len] at sz
  have eN : N.length=L.deg S x := rfl
  change ¬ k+142≤L.edges2 S at bad
  have low := L.cross_ge_of_deg S S (L.deg S x) hmin
  change (S.length:Int)*(L.deg S x:Int)≤L.edges2 S at low
  rw [len] at low
  have d : L.deg S x=10 := by omega
  have n10 : N.length=10 := by omega
  have w26 : W.length=26 := by omega
  have f : k≤L.edges2 W := terminal W Wn w26 W3 noW
  have cap11 := colour_cap11 hs hb i (x::N)
    (List.nodup_cons.mpr ⟨by simp [N,L.loopless],Nn⟩) (by simp [n10])
  change L.edges2 (x::N)≤78 at cap11
  have eStar := degree_sum_bound_with_split L (x::N) N x (List.Perm.refl _)
  have dd : L.deg (x::N) x=10 := by
    change ((x::N).filter (L.adj x)).length=10
    simp only [List.filter_cons,L.loopless,Bool.false_eq_true,ite_false]
    have hh : N.filter (L.adj x)=N := List.filter_eq_self.mpr fun y hy=>(List.mem_filter.mp hy).2
    rw [hh,n10]
  rw [dd] at eStar
  have comp := compl_edge_sum L Nn n10
  change L.edges2 N+M.edges2 N=90 at comp
  have M32 : 32≤M.edges2 N := by omega
  have contact := L.cross_ge_of_deg N S 10 (fun y hy=>by have z := hmin y (Ns hy); omega)
  rw [n10,L.cross_sym N S,←L.cross_perm_left hp] at contact
  rw [show x::(N++W)=[x]++(N++W) from rfl,L.cross_append_left,L.cross_append_left,
    L.cross_cons,L.cross_nil_left] at contact
  change (10:Int)*10≤((L.deg N x:Int)+0)+(L.edges2 N+L.cross W N) at contact
  have dx : L.deg N x=10 := by
    change (N.filter (L.adj x)).length=10
    rw [List.filter_eq_self.mpr (fun y hy=>(List.mem_filter.mp hy).2),n10]
  rw [dx,L.cross_sym W N] at contact
  have ledger := degree_sum_bound_with_split L S (N++W) x hp
  rw [d,cross_split] at ledger
  omega

include hb in
theorem lower37_188 (S : List (Fin 82)) (nd : S.Nodup) (len : S.length=37)
    (a4 : (colorGraph c hs i).Bound S 4)
    (no9 : ∀ Q : List (Fin 82), Q⊆S → Clique G Q → Q.length=9 → False) :
    376≤(colorGraph c hs i).edges2 S :=
  lower37_from26 hs hb i (by omega : (234:Int)≤242)
    (lower26_atLeast117 hs hb i) S nd len a4 no9

include hb in
theorem lower37_192_of_121 (terminal : Lower26 c hs i 242)
    (S : List (Fin 82)) (nd : S.Nodup) (len : S.length=37)
    (a4 : (colorGraph c hs i).Bound S 4)
    (no9 : ∀ Q : List (Fin 82), Q⊆S → Clique G Q → Q.length=9 → False) :
    384≤(colorGraph c hs i).edges2 S :=
  lower37_from26 hs hb i (by omega : (242:Int)≤242) terminal S nd len a4 no9

end EG617R9Work

#print axioms EG617R9Work.lower26_atLeast117
#print axioms EG617R9Work.lower37_188
#print axioms EG617R9Work.lower37_192_of_121
