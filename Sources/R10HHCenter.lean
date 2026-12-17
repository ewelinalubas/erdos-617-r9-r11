import R10Near

namespace EG617R10
open List EG617Core EG617Local EG617Small
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-- Alpha-two bound inherited by every induced subgraph of a candidate
41-point remainder, using the exact GB19 gate and no minimum assumption. -/
theorem hh_inherited18 {G : Graph V} {S : List V} (gate : GB19Gate)
    (hn : S.Nodup) (hl : S.length=41) (h4 : G.Bound S 4)
    (tur : Tur10 G S) (nc : NoClique10 G S) :
    ∀ W : List V,W⊆S→W.Nodup→G.Bound W 2→W.length≤18 := by
  have H := noNear41 hn hl h4 tur nc
  intro W w wn wb
  apply bound_two_max18 gate wn wb (tur10_mono tur w) (noClique10_mono nc w)
  rintro ⟨B,bs,bn,bl,be⟩
  exact H ⟨B,fun _ x=>w (bs x),bn,bl,be⟩

/-- Actual complement of the union of closed neighbourhoods of a
nonedge has at most 18 vertices. Thus q(x,y)≥23 in the parent of order 41. -/
theorem hh_pair_outside {G : Graph V} {S : List V} (hn : S.Nodup) (h4 : G.Bound S 4)
    (two : ∀ W : List V,W⊆S→W.Nodup→G.Bound W 2→W.length≤18)
    {x y : V} (xs : x∈S) (ys : y∈S) (xy : x≠y) (nonedge : G.adj x y=false) :
    (G.outside S [x,y]).length≤18 := by
  let W := G.outside S [x,y]
  have sub : W⊆S := (List.filter_sublist ..).subset
  have B : G.Bound W 2 := G.outside_bound h4 (ind_pair G xy nonedge) (by
    intro z hz
    rcases (by simpa using hz : z=x ∨ z=y) with rfl|rfl <;> assumption)
  exact two W sub ((List.filter_sublist ..).nodup hn) B

theorem hh_minimum_degree {G : Graph V} {S : List V}
    (hn : S.Nodup) (hl : S.length=41) (h4 : G.Bound S 4) (tur : Tur10 G S)
    (nc : NoClique10 G S) (budget : G.edges2 S≤470) :
    ∃ x∈S, (∀ y∈S,G.deg S x≤G.deg S y) ∧ (G.deg S x=10 ∨ G.deg S x=11) := by
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at hl)
  let W := G.outside S [x]
  have sub : W⊆S := (List.filter_sublist ..).subset
  have B : G.Bound W 3 := G.outside_bound h4 (G.ind_single x) (by simpa using hx)
  have size := bound_three_max30 ((List.filter_sublist ..).nodup hn) B
    (tur10_mono tur sub) (noClique10_mono nc sub)
  change W.length≤30 at size
  have part := (G.closed_perm S x).length_eq
  rw [List.length_append,G.closed_length hn hx,hl] at part
  change _+W.length=41 at part
  have E := G.cross_ge_of_deg S S (G.deg S x) hmin
  change (S.length:Int)*(G.deg S x:Int)≤G.edges2 S at E
  rw [hl] at E
  exact ⟨x,hx,hmin,by omega⟩

/-- The non-random ordinary-move cost of HH at r=10. A2 is twice A:
the number of ordered nonedges in C plus twice its degree surplus.
At delta=10, A≤15; at delta=11, A≤24. These are the sharper HH5 bounds
from the actual smaller child's minimum degree, not FM. -/
theorem hh_center_cost {G : Graph V} {S : List V}
    (hn : S.Nodup) (hl : S.length=41) (h4 : G.Bound S 4)
    (budget : G.edges2 S≤470)
    (two : ∀ W : List V,W⊆S→W.Nodup→G.Bound W 2→W.length≤18)
    {x : V} (xs : x∈S) :
    let C := G.closed S x
    let Z := G.outside S [x]
    let m : Int := C.length
    let delta : Int := G.deg S x
    let a2 := m*(m-1)-G.edges2 C+2*(G.cross C S-m*delta)
    (G.deg S x=10 → C.length=11 ∧ Z.length=30 ∧ 330≤G.edges2 Z ∧ a2≤30) ∧
    (G.deg S x=11 → C.length=12 ∧ Z.length=29 ∧ 290≤G.edges2 Z ∧ a2≤48) := by
  let C := G.closed S x
  let Z := G.outside S [x]
  let m : Int := C.length
  let delta : Int := G.deg S x
  let a2 := m*(m-1)-G.edges2 C+2*(G.cross C S-m*delta)
  have perm : C++Z~S := G.closed_perm S x
  have cz : C.length+Z.length=41 := by
    have H := perm.length_eq
    rwa [List.length_append,hl] at H
  have zs : Z⊆S := fun _ h=>perm.subset (List.mem_append_right _ h)
  have zn := (List.nodup_append.mp (perm.symm.nodup hn)).2.1
  have cl : C.length=G.deg S x+1 := G.closed_length hn xs
  have ZB : G.Bound Z 3 := G.outside_bound h4 (G.ind_single x) (by simpa using xs)
  have deg := min_degree_if_two_outside zn ZB (fun W w wn wb=>two W (fun _ z=>zs (w z)) wn wb)
  have edge : G.edges2 S=G.edges2 Z+2*G.cross C S-G.edges2 C := by
    have A := G.edges2_perm perm
    rw [edges2_join G C Z] at A
    have B := G.cross_perm_left perm C
    rw [G.cross_append_left,G.cross_sym Z C,G.cross_sym S C] at B
    change G.edges2 C+G.cross C Z=G.cross C S at B
    omega
  change (G.deg S x=10 → C.length=11 ∧ Z.length=30 ∧ 330≤G.edges2 Z ∧ a2≤30) ∧
    (G.deg S x=11 → C.length=12 ∧ Z.length=29 ∧ 290≤G.edges2 Z ∧ a2≤48)
  constructor
  · intro hd
    have m11 : C.length=11 := by omega
    have z30 : Z.length=30 := by omega
    have E := G.cross_ge_of_deg Z Z 11 (fun z hz=>by have H := deg z hz; omega)
    change (Z.length:Int)*11≤G.edges2 Z at E
    rw [z30] at E
    refine ⟨m11,z30,by omega,?_⟩
    unfold a2 m delta
    rw [m11,hd]
    omega
  · intro hd
    have m12 : C.length=12 := by omega
    have z29 : Z.length=29 := by omega
    have E := G.cross_ge_of_deg Z Z 10 (fun z hz=>by have H := deg z hz; omega)
    change (Z.length:Int)*10≤G.edges2 Z at E
    rw [z29] at E
    refine ⟨m12,z29,by omega,?_⟩
    unfold a2 m delta
    rw [m12,hd]
    omega

end EG617R10
#print axioms EG617R10.hh_inherited18
#print axioms EG617R10.hh_pair_outside
#print axioms EG617R10.hh_minimum_degree
#print axioms EG617R10.hh_center_cost
