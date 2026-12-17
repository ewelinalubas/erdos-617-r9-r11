import Erdos617_R13_R16_Etap19

namespace EG617R10
open List EG617Core EG617Local EG617Small
set_option autoImplicit false
set_option linter.unusedSectionVars false

set_option maxHeartbeats 1500000

variable {V : Type} [DecidableEq V]

/-- Linear supporting forms of hereditary TUR; choosing k=floor(n/10)
recovers the exact cap. Only the original balanced-colour input introduces this. -/
def Tur10 (G : Graph V) (S : List V) : Prop :=
  ∀ W : List V, W ⊆ S → W.Nodup → ∀ k : Nat,
    G.edges2 W ≤ (W.length : Int)*((W.length : Int)-1) -
      9*(2*(k : Int)*W.length-(k : Int)*(k+1)*10)

def NoClique10 (G : Graph V) (S : List V) : Prop :=
  ∀ W : List V, W ⊆ S → Clique G W → W.length=10 → False

def Near10 (G : Graph V) (S : List V) : Prop :=
  ∃ W : List V, W ⊆ S ∧ W.Nodup ∧ W.length=10 ∧ 86≤G.edges2 W

theorem tur10_mono {G : Graph V} {S T : List V} (h : Tur10 G S) (ht : T ⊆ S) :
    Tur10 G T := fun W ws wn k=>h W (fun _ x=>ht (ws x)) wn k

theorem noClique10_mono {G : Graph V} {S T : List V} (h : NoClique10 G S) (ht : T ⊆ S) :
    NoClique10 G T := fun W ws wc wl=>h W (fun _ x=>ht (ws x)) wc wl

/-- All terminal work is applied to an actual rare colour. No abstract
TUR, budget or alpha premise is left in the final statement here. -/
theorem erdos617_r10_of_rare
    (rareImpossible : ∀ (G : Graph (Fin 101)),
      let S := List.finRange 101
      G.Bound S 10 → Tur10 G S → G.edges2 S≤1010 → False) :
    EG617.P 10 := by
  apply (EG617.iff_no_balanced 10).mpr
  intro c hs hb
  obtain ⟨i,he⟩ := rare_color (r:=10) (by decide) c hs
  have B := balanced_bounds hs hb i (List.finRange 101)
  apply rareImpossible (colorGraph c hs i) B _ (by exact he)
  intro W _ wn k
  exact EG617Higher.color_tur_cap_general hs hb i wn k

theorem opposite_no_clique_bound {G : Graph V} {S : List V} (nc : NoClique10 G S) :
    (opposite G).Bound S 9 := by
  intro I hI hi
  by_cases H : I.length≤9
  · exact H
  let T := I.take 10
  have sub : T<+I := List.take_sublist ..
  have len : T.length=10 := by simp [T,List.length_take,Nat.min_eq_left (show 10≤I.length by omega)]
  have cl : Clique G T := by
    refine ⟨sub.nodup hi.1, ?_⟩
    intro x hx y hy hxy
    have H := hi.2 x (sub.subset hx) y (sub.subset hy)
    simpa [opposite,hxy] using H
  exact False.elim (nc T (fun _ x=>hI (sub.subset x)) cl len)

theorem opposite_tri_of_two {G : Graph V} {S : List V} (hB : G.Bound S 2) :
    TriangleFreeOn (opposite G) S := by
  intro x hx y hy z hz hxy hxz hyz
  let L := opposite G
  have split (p q : V) (h : L.adj p q=true) : p≠q ∧ G.adj p q=false := by
    simpa [L,opposite] using h
  obtain ⟨hxyn,hxy0⟩ := split x y hxy
  obtain ⟨hxzn,hxz0⟩ := split x z hxz
  obtain ⟨hyzn,hyz0⟩ := split y z hyz
  have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
  have h := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
  simp at h

/-- GB §1 for alpha two at r=10, without a new use of FD. On twenty
vertices the complementary graph would be triangle-free and 9-regular. -/
theorem bound_two_max19 {G : Graph V} {S : List V} (hn : S.Nodup) (hB : G.Bound S 2)
    (tur : Tur10 G S) (nc : NoClique10 G S) : S.length≤19 := by
  by_cases Z : S.length≤19
  · exact Z
  let W := S.take 20
  have sub : W<+S := List.take_sublist ..
  have wl : W.length=20 := by simp [W,List.length_take,Nat.min_eq_left (show 20≤S.length by omega)]
  have wn := sub.nodup hn
  let L := opposite G
  have tri : TriangleFreeOn L W := opposite_tri_of_two (G.bound_mono hB sub.subset)
  have noI : L.Bound W 9 := opposite_no_clique_bound (noClique10_mono nc sub.subset)
  have upper : ∀ z∈W,L.deg W z≤9 := fun z hz=>
    noI _ (List.filter_sublist ..).subset (trianglefree_neighbor_ind L wn tri hz)
  have cur := tur W sub.subset wn 1
  rw [wl] at cur
  have sum := complement_edges G wn
  rw [wl] at sum
  have low : 180≤L.edges2 W := by change 180≤(opposite G).edges2 W; omega
  have reg : ∀ x∈W,L.deg W x=9 := by
    intro x hx
    let T := W.erase x
    have len : T.length=19 := by
      exact (List.length_erase_of_mem hx).trans (by rw [wl])
    have rest := L.cross_le_of_deg T W 9 (fun y hy=>upper y (List.erase_sublist.subset hy))
    rw [len] at rest
    have sep := L.cross_perm_left (List.perm_cons_erase hx) W
    rw [L.cross_cons] at sep
    change L.edges2 W=(L.deg W x:Int)+L.cross T W at sep
    have P := upper x hx
    omega
  obtain ⟨I,subI,ii,il⟩ := EG617Higher.trianglefree_regular_plus_two 9 (by decide) L wn
    (by simpa only using wl) tri reg
  have impossible := noI I subI ii
  omega

/-- Deleting a closed neighbourhood consumes one independence slot.
The max-19 bound for its complement is enough for the r=10 alpha-three terminal. -/
theorem min_degree_if_two_outside {G : Graph V} {S : List V} (hn : S.Nodup) (hb : G.Bound S 3)
    {K : Nat} (two : ∀ W : List V,W⊆S→W.Nodup→G.Bound W 2→W.length≤K) :
    ∀ x∈S,S.length≤G.deg S x+1+K := by
  intro x hx
  let W := G.outside S [x]
  have sub : W⊆S := (List.filter_sublist ..).subset
  have N : W.Nodup := (List.filter_sublist ..).nodup hn
  have B : G.Bound W 2 := G.outside_bound hb (G.ind_single x) (by simpa using hx)
  have P := two W sub N B
  have D := (G.closed_perm S x).length_eq
  rw [List.length_append,G.closed_length hn hx] at D
  change _+W.length=S.length at D
  omega

theorem bound_three_max30 {G : Graph V} {S : List V} (hn : S.Nodup) (hB : G.Bound S 3)
    (tur : Tur10 G S) (nc : NoClique10 G S) : S.length≤30 := by
  by_cases Z : S.length≤30
  · exact Z
  let W := S.take 31
  have sub : W<+S := List.take_sublist ..
  have wl : W.length=31 := by simp [W,List.length_take,Nat.min_eq_left (show 31≤S.length by omega)]
  have wn := sub.nodup hn
  have tw := tur10_mono tur sub.subset
  have nw := noClique10_mono nc sub.subset
  have Q (x : V) (hx : x∈W) : 11≤G.deg W x := by
    have D := min_degree_if_two_outside wn (G.bound_mono hB sub.subset)
      (fun A a an b=>bound_two_max19 an b (tur10_mono tw a) (noClique10_mono nw a)) x hx
    omega
  have D := G.cross_ge_of_deg W W 11 Q
  change (W.length:Int)*11≤G.edges2 W at D
  have T := tur W sub.subset wn 3
  rw [wl] at D T
  omega

end EG617R10
#print axioms EG617R10.erdos617_r10_of_rare
#print axioms EG617R10.bound_two_max19
#print axioms EG617R10.bound_three_max30
