import Erdos617_R13_R16_Etap5

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (L : Graph V)

def NoInd13 (S : List V) : Prop :=
  ∀ I : List V, I ⊆ S → L.Ind I → I.length = 13 → False

omit [DecidableEq V] in
theorem noInd13_bound {S : List V} (h : NoInd13 L S) : L.Bound S 12 := by
  intro I hsub hi
  by_cases hh : I.length ≤ 12
  · exact hh
  · let J := I.take 13
    have hJI : J ⊆ I := (List.take_sublist ..).subset
    have hj : L.Ind J := ind_restrict L hi ((List.take_sublist ..).nodup hi.1) hJI
    have hL : J.length = 13 := by
      simp [J,List.length_take,Nat.min_eq_left (show 13 ≤ I.length by omega)]
    exact False.elim (h J (fun _ hx => hsub (hJI hx)) hj hL)

omit [DecidableEq V] in
theorem deg_at_most12 {S : List V} (hn : S.Nodup) (ht : TriangleFreeOn L S)
    (h : NoInd13 L S) {x : V} (hx : x ∈ S) : L.deg S x ≤ 12 :=
  noInd13_bound L h _ ((List.filter_sublist ..).subset) (trianglefree_neighbor_ind L hn ht hx)

omit [DecidableEq V] in
/-- Ordered-edge count when a graph is split into two induced parts. -/
theorem edges2_partition {S A B : List V} (h : A++B ~ S) :
    L.edges2 S = L.edges2 A+L.edges2 B+2*L.cross A B := by
  rw [← L.edges2_perm h]
  unfold Graph.edges2
  simp only [Graph.cross_append_left,Graph.cross_append_right]
  rw [L.cross_sym B A]
  omega

omit [DecidableEq V] in
theorem cross_le_size (A B : List V) :
    L.cross A B ≤ (A.length : Int)*B.length :=
  L.cross_le_of_deg A B B.length (fun _ _ => List.length_filter_le _ _)

omit [DecidableEq V] in
theorem cross_zero_of_no_edges {A B : List V}
    (h : ∀ x ∈ A, ∀ y ∈ B, L.adj x y = false) : L.cross A B = 0 := by
  have hh : ∀ x ∈ A, L.deg B x ≤ 0 := by
    intro x hx
    unfold Graph.deg
    apply Nat.le_of_eq
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro y hy
    simp [h x hx y hy]
  have h1 := L.cross_le_of_deg A B 0 hh
  have h2 := L.cross_nonneg A B
  omega

omit [DecidableEq V] in
theorem two_degree12 {S : List V} (hn : S.Nodup) (hL : S.length = 25)
    (ht : TriangleFreeOn L S) (hI : NoInd13 L S)
    (he : 288 ≤ L.edges2 S) :
    ∃ x ∈ S, ∃ y ∈ S, L.adj x y = true ∧ L.deg S x = 12 ∧ L.deg S y = 12 := by
  let A := S.filter fun x => decide (L.deg S x = 12)
  let B := S.filter fun x => !decide (L.deg S x = 12)
  have hp : A++B ~ S := List.filter_append_perm _ _
  have hsum := hp.length_eq
  simp only [List.length_append] at hsum
  rw [hL] at hsum
  have hDA : ∀ x ∈ A, L.deg S x ≤ 12 := fun x hx =>
    deg_at_most12 L hn ht hI (List.mem_filter.mp hx).1
  have hDB : ∀ x ∈ B, L.deg S x ≤ 11 := by
    intro x hx
    have hu := deg_at_most12 L hn ht hI (List.mem_filter.mp hx).1
    have hne : L.deg S x ≠ 12 := by simpa using (List.mem_filter.mp hx).2
    omega
  have h1 := L.cross_le_of_deg A S 12 hDA
  have h2 := L.cross_le_of_deg B S 11 hDB
  have hs := L.cross_perm_left hp S
  rw [L.cross_append_left] at hs
  change _ = L.edges2 S at hs
  have hAl : 13 ≤ A.length := by omega
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hsub : A ⊆ S := (List.filter_sublist ..).subset
  have hn₁ : ¬ L.Ind A := fun h =>
    (by omega : ¬ A.length ≤ 12) (noInd13_bound L hI A hsub h)
  have hxy : ∃ x ∈ A, ∃ y ∈ A, L.adj x y = true := by
    apply Classical.byContradiction
    intro hno
    apply hn₁
    refine ⟨hnA,?_⟩
    intro x hx y hy
    cases hh : L.adj x y
    · rfl
    · exact False.elim (hno ⟨x,hx,y,hy,hh⟩)
  obtain ⟨x,hx,y,hy,hxy⟩ := hxy
  exact ⟨x,hsub hx,y,hsub hy,hxy,by simpa using (List.mem_filter.mp hx).2,
    by simpa using (List.mem_filter.mp hy).2⟩

/-- Two 12-vertex independent neighborhoods of adjacent vertices, plus one
    remaining vertex. Both sets of its neighbors are nonempty. -/
structure Shores25 (S : List V) where
  A : List V
  B : List V
  z : V
  hA : L.Ind A
  hB : L.Ind B
  hAL : A.length = 12
  hBL : B.length = 12
  split : (A++B)++[z] ~ S
  h1 : 1 ≤ L.deg A z
  h2 : 1 ≤ L.deg B z

theorem shores25 {S : List V} (hn : S.Nodup) (hL : S.length = 25)
    (ht : TriangleFreeOn L S) (hI : NoInd13 L S)
    (he : 288 ≤ L.edges2 S) : Nonempty (Shores25 L S) := by
  obtain ⟨x,hx,y,hy,hxy,hxd,hyd⟩ := two_degree12 L hn hL ht hI he
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have hA := trianglefree_neighbor_ind L hn ht hx
  have hB := trianglefree_neighbor_ind L hn ht hy
  have hnAB : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,by
    intro z hz w hw h
    subst w
    exact ht x hx y hy z (List.mem_filter.mp hz).1 hxy
      (List.mem_filter.mp hz).2 (List.mem_filter.mp hw).2⟩
  have hAB : A++B ⊆ S := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
  let T := diff S (A++B)
  have hp : T++(A++B) ~ S := diff_perm hn hnAB hAB
  have hf := diff_len hn hnAB hAB
  simp only [List.length_append] at hf
  have hAL : A.length = 12 := hxd
  have hBL : B.length = 12 := hyd
  have hTL : T.length = 1 := by
    change T.length+(A.length+B.length)=S.length at hf
    omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hTL
  have hzT : z ∈ T := by simp [hz]
  have ⟨hzS,hzAB⟩ := mem_diff.mp hzT
  have h₁ : 1 ≤ L.deg A z := by
    by_cases h : L.deg A z = 0
    · exfalso
      have hh := L.ind_cons hA (fun h => hzAB (List.mem_append.mpr (Or.inl h)))
        (fun _ hw => deg_zero L h hw)
      have hs : z::A ⊆ S := fun _ h => (List.mem_cons.mp h).elim
        (fun h => h ▸ hzS) (fun h => hAB (List.mem_append.mpr (Or.inl h)))
      exact hI _ hs hh (by simp [hAL])
    · omega
  have h₂ : 1 ≤ L.deg B z := by
    by_cases h : L.deg B z = 0
    · exfalso
      have hh := L.ind_cons hB (fun h => hzAB (List.mem_append.mpr (Or.inr h)))
        (fun _ hw => deg_zero L h hw)
      have hs : z::B ⊆ S := fun _ h => (List.mem_cons.mp h).elim
        (fun h => h ▸ hzS) (fun h => hAB (List.mem_append.mpr (Or.inr h)))
      exact hI _ hs hh (by simp [hBL])
    · omega
  rw [hz] at hp
  exact ⟨⟨A,B,z,hA,hB,hAL,hBL,(List.perm_append_comm).trans hp,h₁,h₂⟩⟩

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
/-- The missing rectangle between the two neighbor sets of z forces
    the exact edge budget used near B25. -/
theorem shore_cross_budget {S : List V} (D : Shores25 L S)
    (ht : TriangleFreeOn L S) :
    L.cross D.A D.B + (L.deg D.A D.z : Int)*(L.deg D.B D.z : Int) ≤ 144 := by
  let A := D.A.filter (L.adj D.z)
  let A' := D.A.filter (fun x => !L.adj D.z x)
  let B := D.B.filter (L.adj D.z)
  let B' := D.B.filter (fun x => !L.adj D.z x)
  have hpa : A++A' ~ D.A := List.filter_append_perm _ _
  have hpb : B++B' ~ D.B := List.filter_append_perm _ _
  have hz : D.z ∈ S := D.split.mem_iff.mp (by simp)
  have hzero := cross_zero_of_no_edges L (A := A) (B := B) (by
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hxa := (List.mem_filter.mp hx).1
      have hyb := (List.mem_filter.mp hy).1
      exact False.elim (ht D.z hz x (D.split.mem_iff.mp (by simp [hxa])) y
        (D.split.mem_iff.mp (by simp [hyb])) (List.mem_filter.mp hx).2
        (List.mem_filter.mp hy).2 hxy))
  have h1 := cross_le_size L A B'
  have h2 := cross_le_size L A' B
  have h3 := cross_le_size L A' B'
  have h4 : L.cross D.A D.B =
      L.cross A B + L.cross A B' + L.cross A' B + L.cross A' B' := by
    rw [← L.cross_perm_left hpa D.B,L.cross_append_left]
    have right (T : List V) : L.cross T D.B = L.cross T B + L.cross T B' := by
      rw [L.cross_sym T D.B,← L.cross_perm_left hpb T,L.cross_sym (B++B') T,
        L.cross_append_right]
    rw [right A,right A']
    omega
  have hAL := hpa.length_eq
  have hBL := hpb.length_eq
  simp only [List.length_append,D.hAL,D.hBL] at hAL hBL
  have hprod : (A.length : Int)*B.length+(A.length : Int)*B'.length+
      (A'.length : Int)*B.length+(A'.length : Int)*B'.length=144 := by
    have ha : (A.length : Int)+A'.length=12 := by omega
    have hb : (B.length : Int)+B'.length=12 := by omega
    calc _ = ((A.length : Int)+A'.length)*((B.length : Int)+B'.length) := by grind
      _ = 144 := by rw [ha,hb]; decide
  change L.cross D.A D.B + (A.length : Int)*B.length ≤ 144
  omega

omit [DecidableEq V] in
theorem shore_total_edges {S : List V} (D : Shores25 L S) :
    L.edges2 S = 2*(L.cross D.A D.B + L.deg D.A D.z + L.deg D.B D.z) := by
  have he := edges2_partition L D.split
  have hab := edges2_partition L (List.Perm.refl (D.A++D.B))
  rw [edges2_ind L D.hA, edges2_ind L D.hB] at hab
  rw [L.deg_self_single, hab, L.deg_singleton, L.deg_append] at he
  omega

omit [DecidableEq V] in
theorem shore_missing_at_most_one_extra {S : List V} (D : Shores25 L S)
    (ht : TriangleFreeOn L S) (he : 288 ≤ L.edges2 S) :
    0 ≤ (144-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ∧
    (144-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ≤ 1 := by
  have h := shore_cross_budget L D ht
  have hsum := shore_total_edges L D
  have hp := Int.mul_nonneg (a := (L.deg D.A D.z : Int)-1)
    (b := (L.deg D.B D.z : Int)-1)
    (show 0 ≤ (L.deg D.A D.z : Int)-1 from by have := D.h1; omega)
    (show 0 ≤ (L.deg D.B D.z : Int)-1 from by have := D.h2; omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hp
  omega

theorem trianglefree25_bound {S : List V} (hn : S.Nodup) (hL : S.length = 25)
    (ht : TriangleFreeOn L S) (hI : NoInd13 L S) :
    L.edges2 S ≤ 290 := by
  by_cases hh : L.edges2 S ≤ 290
  · exact hh
  · obtain ⟨D⟩ := shores25 L hn hL ht hI (by omega)
    have h := shore_cross_budget L D ht
    have hsum := shore_total_edges L D
    have hp := Int.mul_nonneg (a := (L.deg D.A D.z : Int)-1)
      (b := (L.deg D.B D.z : Int)-1)
      (show 0 ≤ (L.deg D.A D.z : Int)-1 from by have := D.h1; omega)
      (show 0 ≤ (L.deg D.B D.z : Int)-1 from by have := D.h2; omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hp
    omega

section Balanced

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem b25_structure {S : List (Fin 170)} (hn : S.Nodup) (hS : S.length=25)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 13 → False) :
    let G := colorGraph c hs i
    let L := opposite G
    TriangleFreeOn L S ∧ NoInd13 L S ∧ 288 ≤ L.edges2 S ∧ G.pot 13 S 2 ≥ 23 := by
  let G := colorGraph c hs i
  let L := opposite G
  have ht : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have split (p q : Fin 170) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxy1,hxy0⟩ := split x y hxy
    obtain ⟨hxz1,hxz0⟩ := split x z hxz
    obtain ⟨hyz1,hyz0⟩ := split y z hyz
    have hI := ind_triple G hxy1 hxz1 hyz1 hxy0 hxz0 hyz0
    have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hI
    simp at hh
  have hI : NoInd13 L S := by
    intro I hsub hi hL
    refine hK I hsub ⟨hi.1,?_⟩ hL
    intro x hx y hy hxy
    have h := hi.2 x hx y hy
    simpa [L,opposite,hxy] using h
  have he := color_tur_cap hs hb i hn 1
  change G.edges2 S ≤ _ at he
  rw [hS] at he
  have hcomp := complement_edges G hn
  change G.edges2 S + L.edges2 S = _ at hcomp
  rw [hS] at hcomp
  have hh := trianglefree25_bound L hn hS ht hI
  change TriangleFreeOn L S ∧ NoInd13 L S ∧ 288 ≤ L.edges2 S ∧ 23 ≤ G.pot 13 S 2
  refine ⟨ht,hI,by omega,?_⟩
  unfold Graph.pot
  rw [hS]
  omega

include hb in
theorem residue37_lower {S : List (Fin 170)} (hn : S.Nodup) (hS : S.length=37)
    (hB : (colorGraph c hs i).Bound S 3)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 13 → False) :
    24 ≤ (colorGraph c hs i).pot 13 S 3 := by
  let G := colorGraph c hs i
  have hne : S ≠ [] := by intro hf; simp [hf] at hS
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S hne
  have hmin := deg_lower_without_no26 hs hb i hn hB hK hv
  change S.length ≤ G.deg S v+26 at hmin
  by_cases hd : G.deg S v = 11
  · let F := G.outside S [v]
    have hLF := (G.closed_perm S v).length_eq
    simp only [List.length_append,G.closed_length hn hv,hd,hS] at hLF
    have hLF' : F.length = 25 := by change 12+F.length=37 at hLF; omega
    have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
    have hBF : G.Bound F 2 :=
      G.outside_bound hB (G.ind_single v) (by simpa using hv)
    have hsub : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
    have h0 := (b25_structure hs hb i hFn hLF' hBF
      (fun I hi hK' hIL => hK I (fun _ hx => hsub (hi hx)) hK' hIL)).2.2.2
    have hdrop := drop_closed G 13 3 S hn hv hm (by decide)
    dsimp at hdrop
    rw [hd] at hdrop
    change G.pot 13 F 2 + 1 ≤ G.pot 13 S 3 at hdrop
    change 23 ≤ G.pot 13 F 2 at h0
    change 24 ≤ G.pot 13 S 3
    omega
  · have hh : ∀ x ∈ S, 12 ≤ G.deg S x := fun x hx => by
      have h := hm x hx
      omega
    have he := G.cross_ge_of_deg S S 12 hh
    change (S.length : Int)*12 ≤ G.edges2 S at he
    change 24 ≤ G.pot 13 S 3
    unfold Graph.pot
    rw [hS] at he ⊢
    omega

#print axioms trianglefree25_bound
#print axioms b25_structure
#print axioms residue37_lower
end Balanced
end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (L : Graph V)

def Shores25.swap {S : List V} (D : Shores25 L S) : Shores25 L S :=
  ⟨D.B,D.A,D.z,D.hB,D.hA,D.hBL,D.hAL,
    (List.Perm.append_right [D.z] List.perm_append_comm).trans D.split,D.h2,D.h1⟩

omit [DecidableEq V] in
theorem shores_small_first {S : List V} (D : Shores25 L S) (ht : TriangleFreeOn L S)
    (he : 288 ≤ L.edges2 S) : ∃ T : Shores25 L S, L.deg T.A T.z ≤ 2 := by
  by_cases h : L.deg D.A D.z ≤ 2
  · exact ⟨D,h⟩
  · refine ⟨D.swap,?_⟩
    change L.deg D.B D.z ≤ 2
    by_cases h' : L.deg D.B D.z ≤ 2
    · exact h'
    · have h₁ : 2 ≤ (L.deg D.A D.z : Int)-1 := by omega
      have h₂ : 2 ≤ (L.deg D.B D.z : Int)-1 := by omega
      have hprod := Int.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (L.deg D.B D.z : Int)-1 by omega)
      have hprod' := Int.mul_le_mul_of_nonneg_left h₂ (show (0:Int) ≤ 2 by decide)
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hprod hprod'
      have hcross := shore_cross_budget L D ht
      have htotal := shore_total_edges L D
      omega

def touch (X A : List V) : List V := A.filter (fun y => X.any (fun x => L.adj x y))

omit [DecidableEq V] in
theorem touch_sub {X A : List V} : touch L X A ⊆ A := (List.filter_sublist ..).subset

theorem clique_deg_eq {K : List V} (hK : Clique L K) {x : V} (hx : x ∈ K) :
    L.deg K x = K.length-1 := by
  unfold Graph.deg
  have hp : K.filter (L.adj x) ~ K.erase x := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hK.1)
      (List.erase_sublist.nodup hK.1)).mpr ?_
    intro z
    by_cases h : z=x
    · subst z; simp [L.loopless,hK.1.not_mem_erase]
    · have he : z ∈ K → L.adj x z = true := fun hz => hK.2 x hx z hz (Ne.symm h)
      simp [List.mem_erase_of_ne h]
      exact he
  exact hp.length_eq.trans (List.length_erase_of_mem hx)

theorem clique_edges12 {K : List V} (hK : Clique L K) (hL : K.length=12) :
    L.edges2 K = 132 := by
  have hg : ∀ x ∈ K, L.deg K x = 11 := fun x hx => by rw [clique_deg_eq L hK hx,hL]
  have h1 := L.cross_ge_of_deg K K 11 (fun x hx => Nat.le_of_eq (hg x hx).symm)
  have h2 := L.cross_le_of_deg K K 11 (fun x hx => Nat.le_of_eq (hg x hx))
  rw [hL] at h1 h2
  unfold Graph.edges2
  omega

theorem red_clique_of_opposite {K : List V} (h : (opposite L).Ind K) : Clique L K := by
  refine ⟨h.1,?_⟩
  intro x hx y hy hxy
  have hh := h.2 x hx y hy
  simpa [opposite,hxy] using hh

theorem hit_lower_on_fifteen {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {P : List (Fin 170)} (hP : Clique (colorGraph c hs i) P) (hPL : P.length=12)
    {x y u : Fin 170} (hN : (P++[u,x,y]).Nodup) :
    ((colorGraph c hs i).deg P u : Int) +
      (touch (colorGraph c hs i) [x,y] P).length ≤ 15 := by
  let G := colorGraph c hs i
  have hu := color_tur_cap hs hb i hN 1
  have hlen : (P++[u,x,y]).length=15 := by simp [hPL]
  rw [hlen] at hu
  have hdec := edges2_partition G (List.Perm.refl (P++[u,x,y]))
  change G.edges2 (P++[u,x,y]) = _ at hdec
  rw [clique_edges12 G hP hPL,G.cross_sym P [u,x,y],G.cross_cons] at hdec
  have hDom := count_dominated_le_cross G P [x,y]
  have hE := G.cross_nonneg [u,x,y] [u,x,y]
  change 0 ≤ G.edges2 [u,x,y] at hE
  change G.edges2 (P++[u,x,y]) ≤ _ at hu
  change (G.deg P u : Int) + (touch G [x,y] P).length ≤ 15
  change (touch G [x,y] P).length ≤ G.cross [x,y] P at hDom
  omega

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem two_members {Q : List V} (hn : Q.Nodup) (hL : 2 ≤ Q.length) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y := by
  cases Q with
  | nil => simp at hL
  | cons x Q =>
    cases Q with
    | nil => simp at hL
    | cons y Q =>
      exact ⟨x,by simp,y,by simp,fun h => (List.nodup_cons.mp hn).1 (by simp [h])⟩

omit [DecidableEq V] in
theorem deg_missing_two {A : List V} {u v b : V}
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v)
    (hu0 : L.adj b u = false) (hv0 : L.adj b v = false) :
    L.deg A b + 2 ≤ A.length := by
  let Q := A.filter (fun x => !L.adj b x)
  have hsub : [u,v] ⊆ Q := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact List.mem_filter.mpr ⟨hu,by simp [hu0]⟩
    · exact List.mem_filter.mpr ⟨hv,by simp [hv0]⟩
  have hn : ([u,v] : List V).Nodup := by simp [hne]
  have h := hn.length_le_of_subset hsub
  have he := (List.filter_append_perm (L.adj b) A).length_eq
  simp only [List.length_append] at he
  change L.deg A b+Q.length=A.length at he
  simp at h
  omega

/-- Two further missing entries in any column, outside the rectangle
    forced by triangle-freeness, contradict the 144-edge floor. -/
theorem shore_no_two_extra {S : List V} (D : Shores25 L S)
    (ht : TriangleFreeOn L S) (he : 288 ≤ L.edges2 S)
    {u v b : V} (hu : u ∈ D.A) (hv : v ∈ D.A) (hb : b ∈ D.B) (hne : u ≠ v)
    (huz : L.adj D.z u = false) (hvz : L.adj D.z v = false)
    (hub : L.adj b u = false) (hvb : L.adj b v = false) : False := by
  let A := D.A.filter (L.adj D.z)
  let A' := D.A.filter (fun x => !L.adj D.z x)
  let B := D.B.filter (L.adj D.z)
  let B' := D.B.filter (fun x => !L.adj D.z x)
  let R := D.B.erase b
  have hpa : A++A' ~ D.A := List.filter_append_perm _ _
  have hpb : B++B' ~ D.B := List.filter_append_perm _ _
  have hz : D.z ∈ S := D.split.mem_iff.mp (by simp)
  have hzero := cross_zero_of_no_edges L (A := A) (B := B) (by
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hxa := (List.mem_filter.mp hx).1
      have hyb := (List.mem_filter.mp hy).1
      exact False.elim (ht D.z hz x (D.split.mem_iff.mp (by simp [hxa])) y
        (D.split.mem_iff.mp (by simp [hyb])) (List.mem_filter.mp hx).2
        (List.mem_filter.mp hy).2 hxy))
  have h1 := cross_le_size L A B'
  have hu' : u ∈ A' := List.mem_filter.mpr ⟨hu,by simp [huz]⟩
  have hv' : v ∈ A' := List.mem_filter.mpr ⟨hv,by simp [hvz]⟩
  have hd := deg_missing_two L hu' hv' hne hub hvb
  have hR : R.length=11 := by rw [show R=D.B.erase b by rfl,List.length_erase_of_mem hb,D.hBL]
  have h2 := cross_le_size L R A'
  rw [hR] at h2
  have hcol : L.cross A' D.B = (L.deg A' b : Int)+L.cross R A' := by
    rw [L.cross_sym A' D.B, L.cross_perm_left (List.perm_cons_erase hb) A',L.cross_cons]
  have hcol' : L.cross A' D.B ≤ 12*(A'.length : Int)-2 := by omega
  have h4 : L.cross D.A D.B = L.cross A B + L.cross A B' + L.cross A' D.B := by
    rw [← L.cross_perm_left hpa D.B,L.cross_append_left]
    have right : L.cross A D.B = L.cross A B + L.cross A B' := by
      rw [L.cross_sym A D.B,← L.cross_perm_left hpb A,L.cross_sym (B++B') A,
        L.cross_append_right]
    rw [right]
  have hAL := hpa.length_eq
  have hBL := hpb.length_eq
  simp only [List.length_append,D.hAL,D.hBL] at hAL hBL
  have hprod : (A.length : Int)*B.length+(A.length : Int)*B'.length+
      12*(A'.length : Int)=144 := by
    have ha : (A.length : Int)+A'.length=12 := by omega
    have hb' : (B.length : Int)+B'.length=12 := by omega
    calc _ = (A.length : Int)*((B.length : Int)+B'.length)+12*(A'.length : Int) := by grind
      _ = 12*((A.length : Int)+A'.length) := by rw [hb']; grind
      _ = 144 := by rw [ha]; decide
  have hQ := shore_missing_at_most_one_extra L D ht he
  change _ ∧ (144-L.cross D.A D.B) - (A.length : Int)*(B.length : Int) ≤ 1 at hQ
  omega

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem deg_external_complement {A : List V} {z : V} (hz : z ∉ A) :
    G.deg A z + (opposite G).deg A z = A.length := by
  have he := (List.filter_append_perm (G.adj z) A).length_eq
  have heq : A.filter ((opposite G).adj z) = A.filter (fun x => !G.adj z x) := by
    apply List.filter_congr
    intro x hx
    have hh : z ≠ x := fun h => hz (h ▸ hx)
    simp [opposite,hh]
  unfold Graph.deg
  rw [heq]
  simpa only [List.length_append] using he

theorem cover_for_pair {R S : List V} (hB : G.Bound R 3) (hSR : S ⊆ R)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxs : x ∉ S) (hys : y ∉ S)
    (hxy : x ≠ y) (hgap : G.adj x y = false)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hu' : u ∉ touch G [x,y] S) (hv' : v ∉ touch G [x,y] S) :
    (opposite G).adj v u = false := by
  have hno (w : V) (hw : w ∈ S) (hh : w ∉ touch G [x,y] S) :
      G.adj x w = false ∧ G.adj y w = false := by
    have h : ¬ ([x,y] : List V).any (fun u => G.adj u w) := fun h =>
      hh (List.mem_filter.mpr ⟨hw,h⟩)
    simpa using h
  have hnu := hno u hu hu'
  have hnv := hno v hv hv'
  cases ho : (opposite G).adj v u
  · rfl
  · exfalso
    have h : v ≠ u ∧ G.adj v u = false := by simpa [opposite] using ho
    have hi := G.ind_append (ind_pair G hxy hgap) (ind_pair G h.1 h.2)
      (fun z hz hw0 => by
        simp at hz hw0
        rcases hz with hz|hz <;> rcases hw0 with hw0|hw0
        · exact hxs ((hz.symm.trans hw0) ▸ hv)
        · exact hxs ((hz.symm.trans hw0) ▸ hu)
        · exact hys ((hz.symm.trans hw0) ▸ hv)
        · exact hys ((hz.symm.trans hw0) ▸ hu))
      (fun z hz w hw => by
        simp at hz hw
        rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
        · exact hnv.1
        · exact hnu.1
        · exact hnv.2
        · exact hnu.2)
    have hsub : [x,y]++[v,u] ⊆ R := by
      simpa using And.intro hx (And.intro hy (And.intro (hSR hv) (hSR hu)))
    have hh := hB _ hsub hi
    simp at hh

omit [DecidableEq V] in
theorem touch_restrict {S A : List V} {x y u : V} (_hAS : A ⊆ S)
    (h : u ∈ A) (hn : u ∉ touch G [x,y] A) : u ∉ touch G [x,y] S :=
  fun hu => hn (List.mem_filter.mpr ⟨h,(List.mem_filter.mp hu).2⟩)

theorem ac2a_short {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {R S : List (Fin 170)} (hr : R.Nodup) (hS : S.Nodup) (hSL : S.length=25)
    (hSR : S ⊆ R) (hB : (colorGraph c hs i).Bound R 3)
    (hSb : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 170), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 13 → False) :
    Clique (colorGraph c hs i) (diff R S) := by
  let G := colorGraph c hs i
  let L := opposite G
  let T := diff R S
  have hTN : T.Nodup := diff_nodup hr
  by_cases hh : Clique G T
  · exact hh
  · exfalso
    obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hh hTN
    have hxI := mem_diff.mp hx
    have hyI := mem_diff.mp hy
    obtain ⟨ht,hI,he,_⟩ := b25_structure hs hb i hS hSL hSb
      (fun I hh hC hL => hK I (fun _ hx => hSR (hh hx)) hC hL)
    change TriangleFreeOn L S at ht
    change NoInd13 L S at hI
    change 288 ≤ L.edges2 S at he
    obtain ⟨D⟩ := shores25 L hS hSL ht hI he
    obtain ⟨E,hsmall⟩ := shores_small_first L D ht he
    have hEA : E.A ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
    have hEB : E.B ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
    have hzS : E.z ∈ S := E.split.mem_iff.mp (by simp)
    have hN := List.nodup_append.mp (E.split.nodup_iff.mpr hS)
    have hzA : E.z ∉ E.A := fun hh => hN.2.2 E.z (List.mem_append.mpr (Or.inl hh)) E.z (by simp) rfl
    have hzB : E.z ∉ E.B := fun hh => hN.2.2 E.z (List.mem_append.mpr (Or.inr hh)) E.z (by simp) rfl
    have hab : ∀ x ∈ E.A, x ∉ E.B := fun x hx hy =>
      (List.nodup_append.mp hN.1).2.2 _ hx _ hy rfl
    have mkN (P : List (Fin 170)) (hP : P.Nodup) (hPS : P ⊆ S)
        (u : Fin 170) (huS : u ∈ S) (hu : u ∉ P) : (P++[u,x,y]).Nodup := by
      refine List.nodup_append.mpr ⟨hP,by
        have hux : u ≠ x := fun h => hxI.2 (h ▸ huS)
        have huy : u ≠ y := fun h => hyI.2 (h ▸ huS)
        simp [hux,huy,hxy],?_⟩
      intro q hq v hv he
      subst v
      simp at hv
      rcases hv with rfl|rfl|rfl
      · exact hu hq
      · exact hxI.2 (hPS hq)
      · exact hyI.2 (hPS hq)
    have hcover {u v : Fin 170} (hu : u ∈ S) (hv : v ∈ S)
        (hU : u ∉ touch G [x,y] S) (hV : v ∉ touch G [x,y] S) :
        L.adj v u = false :=
      cover_for_pair G hB hSR hxI.1 hyI.1 hxI.2 hyI.2 hxy hgap hu hv hU hV
    by_cases hA : 6 ≤ (touch G [x,y] E.A).length
    · have h := hit_lower_on_fifteen hs hb i (red_clique_of_opposite G E.hA) E.hAL
        (mkN E.A E.hA.1 hEA E.z hzS hzA)
      have hd := deg_external_complement G hzA
      change G.deg E.A E.z + L.deg E.A E.z = E.A.length at hd
      change (G.deg E.A E.z : Int)+(touch G [x,y] E.A).length ≤ 15 at h
      rw [E.hAL] at hd
      omega
    · have hfull : (touch G [x,y] E.B).length = 12 := by
        have hmem : ∀ b ∈ E.B, b ∈ touch G [x,y] E.B := by
          intro b hb'
          by_cases h : b ∈ touch G [x,y] E.B
          · exact h
          · exfalso
            let A' := E.A.filter (fun x => !L.adj E.z x)
            let T := diff A' (touch G [x,y] E.A)
            have hn' : A'.Nodup := (List.filter_sublist ..).nodup E.hA.1
            have hd := (List.filter_append_perm (L.adj E.z) E.A).length_eq
            simp only [List.length_append] at hd
            change L.deg E.A E.z+A'.length=E.A.length at hd
            rw [E.hAL] at hd
            have hU : 2 ≤ T.length := by
              let W := A'.filter (fun z => (touch G [x,y] E.A).contains z)
              have hh := (List.filter_append_perm (fun z => (touch G [x,y] E.A).contains z) A').length_eq
              simp only [List.length_append] at hh
              change W.length+T.length=A'.length at hh
              have hnW : W.Nodup := (List.filter_sublist ..).nodup hn'
              have hsW : W ⊆ touch G [x,y] E.A :=
                fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
              have hu := hnW.length_le_of_subset hsW
              omega
            obtain ⟨u,hu,v,hv,huv⟩ := two_members (diff_nodup hn') hU
            obtain ⟨huA',hu0⟩ := mem_diff.mp hu
            obtain ⟨hvA',hv0⟩ := mem_diff.mp hv
            obtain ⟨huA,huZ⟩ := List.mem_filter.mp huA'
            obtain ⟨hvA,hvZ⟩ := List.mem_filter.mp hvA'
            have h1 := hcover (hEA huA) (hEB hb') (touch_restrict G hEA huA hu0)
              (touch_restrict G hEB hb' h)
            have h2 := hcover (hEA hvA) (hEB hb') (touch_restrict G hEA hvA hv0)
              (touch_restrict G hEB hb' h)
            exact shore_no_two_extra L E ht he huA hvA hb' huv
              (by simpa using huZ) (by simpa using hvZ) h1 h2
        have hnB := E.hB.1.length_le_of_subset hmem
        have hup := (List.filter_sublist (p := fun z => [x,y].any (fun w => G.adj w z))
          (l := E.B)).length_le
        change (touch G [x,y] E.B).length ≤ E.B.length at hup
        rw [E.hBL] at hnB hup
        omega
      by_cases hq : L.deg E.B E.z ≤ 8
      · have h := hit_lower_on_fifteen hs hb i (red_clique_of_opposite G E.hB) E.hBL
          (mkN E.B E.hB.1 hEB E.z hzS hzB)
        have hd := deg_external_complement G hzB
        change G.deg E.B E.z + L.deg E.B E.z = E.B.length at hd
        change (G.deg E.B E.z : Int)+(touch G [x,y] E.B).length ≤ 15 at h
        rw [E.hBL] at hd
        omega
      · obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp
          (show 0 < (E.A.filter (L.adj E.z)).length from E.h1)
        obtain ⟨hwA,hzw⟩ := List.mem_filter.mp hw
        have hW : (E.B.filter (L.adj E.z)) ⊆ E.B.filter (G.adj w) := by
          intro v hv
          obtain ⟨hvB,hzv⟩ := List.mem_filter.mp hv
          have hne : w ≠ v := fun h => hab w hwA (h ▸ hvB)
          have hh : L.adj w v = false := by
            cases he' : L.adj w v
            · rfl
            · exact False.elim (ht E.z hzS w (hEA hwA) v (hEB hvB) hzw hzv he')
          exact List.mem_filter.mpr ⟨hvB,by simpa [L,opposite,hne] using hh⟩
        have hD := ((List.filter_sublist ..).nodup E.hB.1).length_le_of_subset hW
        change L.deg E.B E.z ≤ G.deg E.B w at hD
        have h := hit_lower_on_fifteen hs hb i (red_clique_of_opposite G E.hB) E.hBL
          (mkN E.B E.hB.1 hEB w (hEA hwA) (hab w hwA))
        change (G.deg E.B w : Int)+(touch G [x,y] E.B).length ≤ 15 at h
        omega

#print axioms ac2a_short

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular

section Balanced

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem noB25_in_large {R T : List (Fin 170)} (hr : R.Nodup) (hlarge : 38 ≤ R.length)
    (ht : T.Nodup) (hTR : T ⊆ R)
    (hB : (colorGraph c hs i).Bound R 3) (hTb : (colorGraph c hs i).Bound T 2)
    (hK : ∀ I : List (Fin 170), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 13 → False) : T.length ≤ 24 := by
  by_cases hh : T.length ≤ 24
  · exact hh
  · exfalso
    let S := T.take 25
    have hST : S ⊆ T := (List.take_sublist ..).subset
    have hSR : S ⊆ R := fun _ h => hTR (hST h)
    have hSN : S.Nodup := (List.take_sublist ..).nodup ht
    have hSL : S.length=25 := by simp [S,List.length_take,Nat.min_eq_left (show 25 ≤ T.length by omega)]
    let U := diff R S
    have hU := ac2a_short hs hb i hr hSN hSL hSR hB
      ((colorGraph c hs i).bound_mono hTb hST) hK
    have hDL := diff_len hr hSN hSR
    change U.length+S.length=R.length at hDL
    let I := U.take 13
    have hIS : I ⊆ U := (List.take_sublist ..).subset
    have hIL : I.length=13 := by simp [I,List.length_take,Nat.min_eq_left (show 13 ≤ U.length by omega)]
    exact hK I (fun _ hx => (mem_diff.mp (hIS hx)).1)
      ⟨(List.take_sublist ..).nodup hU.1,fun x hx y hy => hU.2 x (hIS hx) y (hIS hy)⟩ hIL

include hb in
theorem residue38_39_degree {R : List (Fin 170)} (hr : R.Nodup) (hlarge : 38 ≤ R.length)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ I : List (Fin 170), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 13 → False) {v : Fin 170} (hv : v ∈ R) :
    R.length ≤ (colorGraph c hs i).deg R v+25 := by
  let G := colorGraph c hs i
  let F := G.outside R [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFR : F ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hc := noB25_in_large hs hb i hr hlarge hFN hFR hB hBF hK
  have hL := (G.closed_perm R v).length_eq
  simp only [List.length_append,G.closed_length hr hv] at hL
  change G.deg R v+1+F.length=R.length at hL
  change R.length ≤ G.deg R v+25
  omega

include hb in
theorem residue38_39_basic {R : List (Fin 170)} (hr : R.Nodup) (hL : R.length=38 ∨ R.length=39)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ I : List (Fin 170), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 13 → False) :
    (if R.length=38 then 51 else 78) ≤ (colorGraph c hs i).pot 13 R 3 := by
  let G := colorGraph c hs i
  have hlarge : 38 ≤ R.length := by omega
  have hmin : ∀ x ∈ R, R.length-25 ≤ G.deg R x := fun x hx => by
    have h := residue38_39_degree hs hb i hr hlarge hB hK hx
    change R.length ≤ G.deg R x+25 at h
    omega
  have he := G.cross_ge_of_deg R R (R.length-25) hmin
  change _ ≤ G.edges2 R at he
  change _ ≤ G.pot 13 R 3
  unfold Graph.pot
  rcases hL with h|h <;> rw [h] at he ⊢ <;> simp at he ⊢ <;> omega

include hb in
theorem degree51_52 {S : List (Fin 170)} (hB : (colorGraph c hs i).Bound S 4)
    {v : Fin 170} (hv : v ∈ S) (hn : S.Nodup) :
    S.length ≤ (colorGraph c hs i).deg S v+40 := by
  let G := colorGraph c hs i
  let F := G.outside S [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have he := global_small_thresholds hs hb i hFN (b := 3) (by decide) hBF
  have hh := (G.closed_perm S v).length_eq
  simp only [List.length_append,G.closed_length hn hv] at hh
  change _+F.length=S.length at hh
  change S.length ≤ G.deg S v+40
  omega

include hb in
theorem cost12_for_51_52 {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51 ∨ S.length=52)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 13 → False)
    {v : Fin 170} (hv : v ∈ S) (hm : ∀ x ∈ S, 12 ≤ (colorGraph c hs i).deg S x)
    (hd : (colorGraph c hs i).deg S v=12) :
    (if S.length=51 then 77 else 106) ≤ (colorGraph c hs i).pot 13 S 4 := by
  classical
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F ~ S := G.closed_perm S v
  have hCl : C.length=13 := (G.closed_length hn hv).trans (by rw [hd])
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFL := hp.length_eq
  simp only [List.length_append] at hFL
  have hFsize : F.length=38 ∨ F.length=39 := by omega
  have hFK : ∀ I : List (Fin 170), I ⊆ F → Clique G I → I.length=13 → False :=
    fun I hi hK' hIL => hK I (fun _ hx => hFS (hi hx)) hK' hIL
  have hFpot := residue38_39_basic hs hb i hFn hFsize hBF hFK
  change _ ≤ G.pot 13 F 3 at hFpot
  obtain ⟨x,hx,y,hy,hxy,h0⟩ := has_gap G (fun h => hK C hCS h hCl) hCn
  let I := [x,y]
  have hI : G.Ind I := ind_pair G hxy h0
  have hIC : I ⊆ C := by simpa [I] using And.intro hx hy
  have hIS : I ⊆ S := fun _ hz => hCS (hIC hz)
  let U := F.filter (fun z => !(I.any fun w => G.adj w z))
  have hU : U ⊆ F := (List.filter_sublist ..).subset
  have hU' : U ⊆ G.outside S I := by
    intro z hz
    obtain ⟨hzF,hz0⟩ := List.mem_filter.mp hz
    have hNo : z ∉ C := fun hh =>
      (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 z hh z hzF rfl
    refine G.outside_mem.mpr ⟨hFS hzF,fun hh => hNo (hIC hh),?_⟩
    intro w hw
    cases h : G.adj w z
    · rfl
    · exact False.elim (by
        have hh : I.any (fun w => G.adj w z) := List.any_eq_true.mpr ⟨w,hw,h⟩
        simp [hh] at hz0)
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hFn
  have hUB : G.Bound U 2 := G.bound_mono (G.outside_bound hB hI hIS) hU'
  have huL := noB25_in_large hs hb i hFn (by omega) hUn hU hBF hUB hFK
  have hsplit := (List.filter_append_perm (fun z => I.any fun w => G.adj w z) F).length_eq
  simp only [List.length_append] at hsplit
  change (F.filter (fun z => I.any fun w => G.adj w z)).length+U.length=F.length at hsplit
  have hdom := count_dominated_le_cross G F I
  have hmin : ∀ x ∈ C, C.length-1 ≤ G.deg S x :=
    fun x hx => by rw [hCl]; exact hm x (hCS hx)
  have hcut := cut_cost G hp hCn hI.1 hIC hmin (by omega)
  rw [hCl,edges2_ind G hI] at hcut
  change 2*G.cross I F + 0 - 2*1 ≤ _ at hcut
  change _ ≤ G.pot 13 S 4
  unfold Graph.pot at hFpot ⊢
  rcases hL with hs51|hs52
  · have hf : F.length=38 := by omega
    rw [hf] at hFpot hsplit
    rw [hs51]
    simp at hFpot
    omega
  · have hf : F.length=39 := by omega
    rw [hf] at hFpot hsplit
    rw [hs52]
    simp at hFpot
    omega

#print axioms noB25_in_large
#print axioms residue38_39_basic
#print axioms degree51_52
#print axioms cost12_for_51_52
end Balanced
end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem rectangle_bound {S A B : List V} {z : V}
    (hp : (A++B)++[z] ~ S) (ht : TriangleFreeOn L S) :
    L.cross A B+(L.deg A z : Int)*(L.deg B z : Int) ≤
      (A.length : Int)*B.length := by
  let P := A.filter (L.adj z)
  let P' := A.filter (fun x => !L.adj z x)
  let Q := B.filter (L.adj z)
  let Q' := B.filter (fun x => !L.adj z x)
  have hpa : P++P' ~ A := List.filter_append_perm _ _
  have hpb : Q++Q' ~ B := List.filter_append_perm _ _
  have hz : z ∈ S := hp.mem_iff.mp (by simp)
  have hzero := cross_zero_of_no_edges L (A := P) (B := Q) (by
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hxa := (List.mem_filter.mp hx).1
      have hyb := (List.mem_filter.mp hy).1
      exact False.elim (ht z hz x (hp.mem_iff.mp (by simp [hxa])) y
        (hp.mem_iff.mp (by simp [hyb])) (List.mem_filter.mp hx).2
        (List.mem_filter.mp hy).2 hxy))
  have h1 := cross_le_size L P Q'
  have h2 := cross_le_size L P' Q
  have h3 := cross_le_size L P' Q'
  have h4 : L.cross A B = L.cross P Q + L.cross P Q' + L.cross P' Q + L.cross P' Q' := by
    rw [← L.cross_perm_left hpa B,L.cross_append_left]
    have right (T : List V) : L.cross T B = L.cross T Q + L.cross T Q' := by
      rw [L.cross_sym T B,← L.cross_perm_left hpb T,L.cross_sym (Q++Q') T,
        L.cross_append_right]
    rw [right P,right P']
    omega
  have hAL := hpa.length_eq
  have hBL := hpb.length_eq
  simp only [List.length_append] at hAL hBL
  have hprod : (P.length : Int)*Q.length+(P.length : Int)*Q'.length+
      (P'.length : Int)*Q.length+(P'.length : Int)*Q'.length=(A.length : Int)*B.length := by
    have ha : (A.length : Int) = (P.length : Int)+P'.length := by omega
    have hb : (B.length : Int) = (Q.length : Int)+Q'.length := by omega
    rw [ha,hb]
    grind
  change _+(P.length : Int)*Q.length ≤ _
  omega

/-- B24 splits into two independent 12-sets. The proof uses a degree
    12--11 edge and a one-vertex remainder instead of shortest odd cycles. -/
theorem trianglefree24_two_shores {S : List V} (hn : S.Nodup) (hL : S.length=24)
    (ht : TriangleFreeOn L S) (hI : NoInd13 L S) (he : 268 ≤ L.edges2 S) :
    ∃ A B : List V, L.Ind A ∧ L.Ind B ∧ A.length=12 ∧ B.length=12 ∧ A++B ~ S := by
  have hx : ∃ x ∈ S, L.deg S x=12 := by
    apply Classical.byContradiction
    intro hno
    have hD : ∀ x ∈ S, L.deg S x ≤ 11 := fun x hx => by
      have hu := deg_at_most12 L hn ht hI hx
      have hh : L.deg S x ≠ 12 := fun h => hno ⟨x,hx,h⟩
      omega
    have h := L.cross_le_of_deg S S 11 hD
    change L.edges2 S ≤ (S.length : Int)*11 at h
    rw [hL] at h
    omega
  obtain ⟨x,hx,hxd⟩ := hx
  let A := S.filter (L.adj x)
  let C := diff S A
  have hA := trianglefree_neighbor_ind L hn ht hx
  have hAN : A.Nodup := hA.1
  have hAL : A.length=12 := hxd
  have hAS : A ⊆ S := (List.filter_sublist ..).subset
  have hC : C++A ~ S := diff_perm hn hAN hAS
  have hCL : C.length=12 := by
    have h := diff_len hn hAN hAS
    change C.length+A.length=S.length at h
    omega
  have hy : ∃ y ∈ A, 11 ≤ L.deg S y := by
    apply Classical.byContradiction
    intro hno
    have hDA : ∀ y ∈ A, L.deg S y ≤ 10 := fun y hy => by
      have h : ¬ 11 ≤ L.deg S y := fun h => hno ⟨y,hy,h⟩
      omega
    have hDC : ∀ y ∈ C, L.deg S y ≤ 12 := fun y hy => deg_at_most12 L hn ht hI
      (mem_diff.mp hy).1
    have ha := L.cross_le_of_deg A S 10 hDA
    have hc := L.cross_le_of_deg C S 12 hDC
    have hh := L.cross_perm_left hC S
    rw [L.cross_append_left] at hh
    change _ = L.edges2 S at hh
    rw [hAL] at ha
    rw [hCL] at hc
    omega
  obtain ⟨y,hyA,hyD⟩ := hy
  obtain ⟨hy,hxy⟩ := List.mem_filter.mp hyA
  let B := S.filter (L.adj y)
  have hB := trianglefree_neighbor_ind L hn ht hy
  have hBS : B ⊆ S := (List.filter_sublist ..).subset
  have hBA : ∀ z ∈ B, z ∉ A := by
    intro z hz hza
    exact ht x hx y hy z (hBS hz) hxy (List.mem_filter.mp hza).2 (List.mem_filter.mp hz).2
  have habN : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun x hx y hy h => hBA y hy (h ▸ hx)⟩
  have hsub : A++B ⊆ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => hAS h) (fun h => hBS h)
  have hBd : B.length=11 ∨ B.length=12 := by
    have hh := deg_at_most12 L hn ht hI hy
    change 11 ≤ B.length at hyD
    change B.length ≤ 12 at hh
    omega
  rcases hBd with hBL|hBL
  · let T := diff S (A++B)
    have hT : T++(A++B) ~ S := diff_perm hn habN hsub
    have hTL : T.length=1 := by
      have hh := diff_len hn habN hsub
      simp only [List.length_append,hAL,hBL,hL] at hh
      change T.length+23=24 at hh
      omega
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hTL
    have hzT : z ∈ T := by simp [hz]
    have ⟨hzS,hzAB⟩ := mem_diff.mp hzT
    have hzA : z ∉ A := fun h => hzAB (List.mem_append.mpr (Or.inl h))
    have hzB : z ∉ B := fun h => hzAB (List.mem_append.mpr (Or.inr h))
    rw [hz] at hT
    have hp : (A++B)++[z] ~ S := List.perm_append_comm.trans hT
    have hza : 1 ≤ L.deg A z := by
      by_cases h : L.deg A z=0
      · have hi := L.ind_cons hA hzA (fun _ hx => deg_zero L h hx)
        have hs : z::A ⊆ S := fun _ h => (List.mem_cons.mp h).elim
          (fun h => h ▸ hzS) (fun h => hAS h)
        exact False.elim (hI _ hs hi (by simp [hAL]))
      · omega
    have hzb : L.deg B z=0 := by
      by_cases h : L.deg B z=0
      · exact h
      · exfalso
        have hR := rectangle_bound L hp ht
        rw [hAL,hBL] at hR
        have h1 := edges2_partition L hp
        have h2 := edges2_partition L (List.Perm.refl (A++B))
        rw [edges2_ind L hA,edges2_ind L hB] at h2
        rw [L.deg_self_single,h2,L.deg_singleton,L.deg_append] at h1
        have hh := Int.mul_nonneg (a := (L.deg A z : Int)-1)
          (b := (L.deg B z : Int)-1) (by omega) (by omega)
        simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at hh
        omega
    refine ⟨A,z::B,hA,L.ind_cons hB hzB (fun _ hv => deg_zero L hzb hv),
      hAL,by simp [hBL],?_⟩
    have hr : A++(z::B) ~ (z::A)++B := by
      simp
    exact hr.trans (by simp at hT ⊢; exact hT)
  · refine ⟨A,B,hA,hB,hAL,hBL,?_⟩
    apply (List.perm_ext_iff_of_nodup habN hn).mpr
    have hh : S ⊆ A++B := subset_of_equal_size habN hn hsub (by simp [hAL,hBL,hL])
    exact fun _ => ⟨fun h => hsub h,fun h => hh h⟩

#print axioms trianglefree24_two_shores

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem disjoint_edges_14 {C : List V} (hn : C.Nodup) (hL : C.length=14)
    (hI : NoInd13 L C) (he : 6 < L.edges2 C) :
    ∃ a b c d : V, [a,b,c,d].Nodup ∧ [a,b,c,d] ⊆ C ∧
      L.adj a b = true ∧ L.adj c d = true := by
  classical
  have off (x : V) (hx : x ∈ C) :
      ∃ u ∈ C, ∃ v ∈ C, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ L.adj u v = true := by
    let T := C.erase x
    have hT : T.Nodup := List.erase_sublist.nodup hn
    have hTC : T ⊆ C := List.erase_sublist.subset
    have hTL : T.length=13 := by rw [show T=C.erase x by rfl,List.length_erase_of_mem hx,hL]
    apply Classical.byContradiction
    intro ht
    apply hI T hTC ⟨hT,?_⟩ hTL
    intro u hu v hv
    by_cases h : u=v
    · subst v; exact L.loopless u
    · cases h' : L.adj u v
      · rfl
      · exact False.elim (ht ⟨u,hTC hu,v,hTC hv,
          fun h => hn.not_mem_erase (h ▸ hu),
          fun h => hn.not_mem_erase (h ▸ hv),h,h'⟩)
  have hc : ∃ a, a ∈ C := List.length_pos_iff_exists_mem.mp (by omega)
  obtain ⟨a,ha⟩ := hc
  obtain ⟨x,hx,y,hy,_,_,hxy,hXY⟩ := off a ha
  apply Classical.byContradiction
  intro hno
  have meet {a b c d : V} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
      (hab : a ≠ b) (hcd : c ≠ d) (he1 : L.adj a b = true) (he2 : L.adj c d = true) :
      c=a ∨ c=b ∨ d=a ∨ d=b := by
    apply Classical.byContradiction
    intro h
    apply hno
    refine ⟨a,b,c,d,?_,by simpa using And.intro ha (And.intro hb (And.intro hc hd)),he1,he2⟩
    simp at h
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    grind
  have incident {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
      (he : L.adj x y = true) :
      ∃ z ∈ C, z ≠ x ∧ z ≠ y ∧ L.adj y z = true := by
    obtain ⟨u,hu,v,hv,hux,hvx,huv,hed⟩ := off x hx
    have hh := meet hx hy hu hv hxy huv he hed
    rcases hh with h|h|h|h
    · exact False.elim (hux h)
    · exact ⟨v,hv,hvx,fun hh => huv (h.trans hh.symm),h ▸ hed⟩
    · exact False.elim (hvx h)
    · exact ⟨u,hu,hux,fun hh => huv (hh.trans h.symm),(L.symm _ _).trans (h ▸ hed)⟩
  obtain ⟨z,hz,hzx,hzy,hYZ⟩ := incident hx hy hxy hXY
  obtain ⟨w,hw,hwy,hwx,hXW⟩ := incident hy hx (Ne.symm hxy) ((L.symm _ _).trans hXY)
  have hwz := meet hy hz hx hw (Ne.symm hzy) (Ne.symm hwx) hYZ hXW
  have hwz' : w=z := by grind
  have hXZ : L.adj x z = true := hwz' ▸ hXW
  let Q := [x,y,z]
  have hQN : Q.Nodup := by simp [Q,hxy,Ne.symm hzx,Ne.symm hzy]
  have hQC : Q ⊆ C := by simpa [Q] using And.intro hx (And.intro hy hz)
  let T := diff C Q
  have hp := diff_perm hn hQN hQC
  have hsub : ∀ a ∈ T, ∀ b ∈ C, L.adj a b = false := by
    intro a ha b hb
    obtain ⟨haC,haQ⟩ := mem_diff.mp ha
    have hax : a≠x := fun h => haQ (by simp [Q,h])
    have hay : a≠y := fun h => haQ (by simp [Q,h])
    have haz : a≠z := fun h => haQ (by simp [Q,h])
    cases h : L.adj a b
    · rfl
    · have hne : a ≠ b := fun he => by subst b; rw [L.loopless] at h; contradiction
      have h1 := meet hx hy haC hb hxy hne hXY h
      have h2 := meet hy hz haC hb (Ne.symm hzy) hne hYZ h
      have h3 := meet hx hz haC hb (Ne.symm hzx) hne hXZ h
      exfalso
      grind
  have hT := cross_zero_of_no_edges L hsub
  have heq := L.cross_perm_left hp C
  rw [L.cross_append_left,hT] at heq
  change _ = L.edges2 C at heq
  have hq : ∀ a ∈ Q, L.deg C a ≤ 2 := by
    intro a ha
    have haC := hQC ha
    have hA := deg_split L hp a
    have hT : L.deg T a=0 := by
      unfold Graph.deg
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro b hb
      simp [(L.symm a b).trans (hsub b hb a haC)]
    change L.deg (diff C Q) a=0 at hT
    change L.deg C a = L.deg (diff C Q) a+L.deg Q a at hA
    have hh := L.deg_lt_size ha
    change L.deg Q a < 3 at hh
    omega
  have hb := L.cross_le_of_deg Q C 2 hq
  change L.cross Q C ≤ (3:Int)*2 at hb
  omega

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem opp_split {x y : V} (h : (opposite G).adj x y = true) :
    x ≠ y ∧ G.adj x y = false := by simpa [opposite] using h

theorem trianglefree_of_bound2 {S : List V} (hB : G.Bound S 2) :
    TriangleFreeOn (opposite G) S := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨hn1,he1⟩ := opp_split G hxy
  obtain ⟨hn2,he2⟩ := opp_split G hxz
  obtain ⟨hn3,he3⟩ := opp_split G hyz
  have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz))
    (ind_triple G hn1 hn2 hn3 he1 he2 he3)
  simp at hh

theorem noInd13_of_noClique {R S : List V} (hSR : S ⊆ R)
    (hK : ∀ I : List V, I ⊆ R → Clique G I → I.length=13 → False) :
    NoInd13 (opposite G) S :=
  fun I hIS hI hL => hK I (fun _ hx => hSR (hIS hx)) (red_clique_of_opposite G hI) hL

theorem dominated_pair_38 {R B I : List V} (hn : B.Nodup) (hBR : B ⊆ R)
    (hIR : I ⊆ R) (hdis : ∀ x ∈ B, x ∉ I) (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=13 → False)
    (hi : G.Ind I) (hI : I.length=2) (hBL : B.length=24) : 12 ≤ G.cross I B := by
  let T := G.outside B I
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hTB : T ⊆ B := fun _ h => (G.outside_mem.mp h).1
  have hsub : T ⊆ G.outside R I := fun _ h => by
    obtain ⟨h1,h2,h3⟩ := G.outside_mem.mp h
    exact G.outside_mem.mpr ⟨hBR h1,h2,h3⟩
  have hB' := G.outside_bound hB hi hIR
  rw [hI] at hB'
  have hBb : G.Bound T 1 := G.bound_mono hB' hsub
  have hT : T.length≤12 := by
    by_cases h : T.length≤12
    · exact h
    · let Q := T.take 13
      have hQT : Q ⊆ T := (List.take_sublist ..).subset
      have hQL : Q.length=13 := by simp [Q,List.length_take,Nat.min_eq_left (show 13≤T.length by omega)]
      exact False.elim (hK Q (fun _ hx => hBR (hTB (hQT hx)))
        (bound_one_clique G ((List.take_sublist ..).nodup hTN) (G.bound_mono hBb hQT)) hQL)
  have heq : T = B.filter (fun x => !(I.any fun y => G.adj y x)) := by
    unfold T Graph.outside
    apply List.filter_congr
    intro x hx
    simp [hdis x hx]
  have hsplit := (List.filter_append_perm (fun x => I.any fun y => G.adj y x) B).length_eq
  simp only [List.length_append] at hsplit
  rw [← heq,hBL] at hsplit
  have h := count_dominated_le_cross G B I
  omega

theorem residue38_low_two_cliques {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {R : List (Fin 170)} (hn : R.Nodup) (hRL : R.length=38)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 170), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=13 → False)
    (hpot : (colorGraph c hs i).pot 13 R 3 ≤ 59) :
    ∃ (v a b p d : Fin 170) (A B : List (Fin 170)),
      let G := colorGraph c hs i
      v ∈ R ∧ G.deg R v=13 ∧
      [a,b,p,d].Nodup ∧ [a,b,p,d] ⊆ G.closed R v ∧
      G.adj a b=false ∧ G.adj p d=false ∧
      Clique G A ∧ Clique G B ∧ A.length=12 ∧ B.length=12 ∧
      A++B ~ G.outside R [v] := by
  let G := colorGraph c hs i
  have hE : G.edges2 R ≤ 502 := by
    change G.pot 13 R 3≤59 at hpot
    unfold Graph.pot at hpot
    rw [hRL] at hpot
    omega
  have hne : R ≠ [] := by intro hf; simp [hf] at hRL
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R hne
  have hmin : ∀ x ∈ R, 13 ≤ G.deg R x := fun x hx => by
    have hh := residue38_39_degree hs hb i hn (by omega) hB hK hx
    change R.length ≤ G.deg R x+25 at hh
    omega
  have h13 : G.deg R v=13 := by
    by_cases h : G.deg R v=13
    · exact h
    · have hD : ∀ x ∈ R, 14 ≤ G.deg R x := fun x hx => by
        have h1 := hmin v hv
        have h2 := hm x hx
        omega
      have he := G.cross_ge_of_deg R R 14 hD
      change ((R.length : Int)*14) ≤ G.edges2 R at he
      rw [hRL] at he
      omega
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F ~ R := G.closed_perm R v
  have hpp := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hCL : C.length=14 := (G.closed_length hn hv).trans (by rw [h13])
  have hFL : F.length=24 := by
    have he := hp.length_eq
    simp only [List.length_append] at he
    omega
  have hCR : C ⊆ R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inl hx))
  have hFR : F ⊆ R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  have hTC := color_tur_cap hs hb i hpp.1 1
  change G.edges2 C ≤ _ at hTC
  rw [hCL] at hTC
  have hL : 6 < (opposite G).edges2 C := by
    have h := complement_edges G hpp.1
    rw [hCL] at h
    omega
  obtain ⟨a,b,p,d,hU,hsU,hab,hcd⟩ :=
    disjoint_edges_14 (opposite G) hpp.1 hCL (noInd13_of_noClique G hCR hK) hL
  have h1 := opp_split G hab
  have h2 := opp_split G hcd
  have hAB : [a,b] ⊆ C := fun _ h => hsU
    (List.mem_append.mpr (Or.inl h))
  have hCD : [p,d] ⊆ C := fun z h => by
    have hh : z ∈ [a,b]++[p,d] := List.mem_append.mpr (Or.inr h)
    exact hsU hh
  have hdis : ∀ x ∈ F, x ∉ C := fun x hx hxC => hpp.2.2 x hxC x hx rfl
  have hd1 := dominated_pair_38 G hpp.2.1 hFR (fun _ h => hCR (hAB h))
    (fun x hx hh => hdis x hx (hAB hh)) hB hK
    (ind_pair G h1.1 h1.2) (rfl : [a,b].length=2) hFL
  have hd2 := dominated_pair_38 G hpp.2.1 hFR (fun _ h => hCR (hCD h))
    (fun x hx hh => hdis x hx (hCD hh)) hB hK
    (ind_pair G h2.1 h2.2) (rfl : [p,d].length=2) hFL
  have hsum : G.cross [a,b,p,d] F=G.cross [a,b] F+G.cross [p,d] F :=
    G.cross_append_left [a,b] [p,d] F
  have hcut := cut_cost G hp hpp.1 hU hsU
    (fun x hx => by rw [hCL]; exact hmin x (hCR hx)) (by omega)
  rw [hCL,hsum] at hcut
  have hnon := G.cross_nonneg [a,b,p,d] [a,b,p,d]
  change 0 ≤ G.edges2 [a,b,p,d] at hnon
  have hFedge : G.edges2 F ≤ 284 := by
    change 2*(G.cross [a,b] F+G.cross [p,d] F)+G.edges2 [a,b,p,d]-12 ≤
      G.edges2 R-G.edges2 F-182 at hcut
    omega
  have hBF : G.Bound F 2 :=
    G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hco := complement_edges G hpp.2.1
  rw [hFL] at hco
  obtain ⟨A,B,hA,hB,hAL,hBL,hABF⟩ := trianglefree24_two_shores (opposite G)
    hpp.2.1 hFL (trianglefree_of_bound2 G hBF) (noInd13_of_noClique G hFR hK)
    (by omega)
  exact ⟨v,a,b,p,d,A,B,hv,h13,hU,hsU,h1.2,h2.2,
    red_clique_of_opposite G hA,red_clique_of_opposite G hB,hAL,hBL,hABF⟩

#print axioms disjoint_edges_14
#print axioms residue38_low_two_cliques
end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
theorem clique_len_le12 {R C : List V} (hC : Clique G C) (hCR : C ⊆ R)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=13 → False) : C.length≤12 := by
  by_cases h : C.length≤12
  · exact h
  · let Q := C.take 13
    have hQC : Q ⊆ C := (List.take_sublist ..).subset
    exact False.elim (hK Q (fun _ hx => hCR (hQC hx))
      ⟨(List.take_sublist ..).nodup hC.1,fun x hx y hy => hC.2 x (hQC hx) y (hQC hy)⟩
      (by simp [Q,List.length_take,Nat.min_eq_left (show 13≤C.length by omega)]))

theorem spend38 {R T : List V} (hn : R.Nodup) (hL : R.length=38)
    (he : G.edges2 R≤502) (hd : ∀ x ∈ R, 13≤G.deg R x)
    (ht : T.Nodup) (hTR : T ⊆ R) :
    G.cross T R ≤ 13*(T.length : Int)+8 := by
  let U := diff R T
  have hp : U++T ~ R := diff_perm hn ht hTR
  have hL' := diff_len hn ht hTR
  change U.length+T.length=R.length at hL'
  have eh := G.cross_perm_left hp R
  rw [G.cross_append_left] at eh
  change _ = G.edges2 R at eh
  have hh := G.cross_ge_of_deg U R 13 (fun x hx => hd x (mem_diff.mp hx).1)
  omega

omit [DecidableEq V] in
theorem filter_or_and (S : List V) (f g : V → Bool) :
    (S.filter f).length+(S.filter g).length =
      (S.filter (fun x => f x || g x)).length+(S.filter (fun x => f x && g x)).length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    cases h1 : f x <;> cases h2 : g x <;> simp [h1,h2] <;> omega

theorem common_bound38 {R : List V} (hn : R.Nodup) (hL : R.length=38)
    (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=13 → False)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxy : x≠y) (h0 : G.adj x y=false) :
    ((R.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg R x : Int)+G.deg R y-24 := by
  let I := [x,y]
  let T := G.outside R I
  let N := R.filter (fun z => !(G.adj x z || G.adj y z))
  have hi := ind_pair G hxy h0
  have hIR : I ⊆ R := by simpa [I] using And.intro hx hy
  have hTR : T ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hBT : G.Bound T 1 := G.outside_bound hB hi hIR
  have hTL := clique_len_le12 G (bound_one_clique G hTN hBT) hTR hK
  have hIN : I ⊆ N := by
    intro w hw
    simp [I] at hw
    rcases hw with rfl|rfl
    · exact List.mem_filter.mpr ⟨hx,by simp [G.loopless,(G.symm _ _).trans h0]⟩
    · exact List.mem_filter.mpr ⟨hy,by simp [G.loopless,h0]⟩
  have hEq : T = diff N I := by
    unfold T Graph.outside diff N
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    simp [I]
  have hcount := diff_len ((List.filter_sublist ..).nodup hn) hi.1 hIN
  rw [← hEq] at hcount
  change T.length+2=N.length at hcount
  have hsplit := (List.filter_append_perm (fun z => G.adj x z || G.adj y z) R).length_eq
  simp only [List.length_append] at hsplit
  change (R.filter (fun z => G.adj x z || G.adj y z)).length+N.length=R.length at hsplit
  have h := filter_or_and R (G.adj x) (G.adj y)
  change G.deg R x+G.deg R y = _ at h
  omega

theorem ext_clique12_bound38 {R K : List V} (hn : R.Nodup) (hL : R.length=38)
    (he : G.edges2 R≤502) (hD : ∀ x ∈ R, 13≤G.deg R x)
    (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=13 → False)
    (hcl : Clique G K) (hKR : K ⊆ R) (hkL : K.length=12)
    {x : V} (hx : x ∈ R) (hxK : x ∉ K) :
    (G.deg K x : Int) ≤ (G.deg R x : Int)-11 := by
  let T := K.filter (fun z => !G.adj x z)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hcl.1
  have hTK : T ⊆ K := (List.filter_sublist ..).subset
  have hTR : T ⊆ R := fun _ h => hKR (hTK h)
  let k := G.deg K x
  let a : Int := (G.deg R x : Int)-13
  have hsplit := (List.filter_append_perm (G.adj x) K).length_eq
  simp only [List.length_append] at hsplit
  change k+T.length=K.length at hsplit
  rw [hkL] at hsplit
  have hnT : 0 < T.length := by
    by_cases h0 : T.length=0
    · exfalso
      have hAll : ∀ y ∈ K, G.adj x y=true := by
        intro y hy
        cases hh : G.adj x y
        · have hz : y ∈ T := List.mem_filter.mpr ⟨hy,by simp [hh]⟩
          have h := List.length_pos_of_mem hz
          omega
        · rfl
      have hClique : Clique G (x::K) := by
        refine ⟨List.nodup_cons.mpr ⟨hxK,hcl.1⟩,?_⟩
        intro u hu v hv hne
        rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
        · exact False.elim (hne (hu.trans hv.symm))
        · rw [hu]; exact hAll _ hv
        · rw [hv]; exact (G.symm _ _).trans (hAll _ hu)
        · exact hcl.2 _ hu _ hv hne
      exact hK _ (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx)
        (fun h => hKR h)) hClique (by simp [hkL])
    · omega
  by_cases h : (k : Int) ≤ a+2
  · change (k : Int) ≤ (G.deg R x : Int)-11
    dsimp [a] at h
    omega
  · exfalso
    have hdx : ∀ y ∈ T, (k : Int)+24 ≤ (G.deg R x : Int)+G.deg R y := by
      intro y hy
      have hyK := hTK hy
      have hxy : x≠y := fun h => hxK (h ▸ hyK)
      have hxy0 : G.adj x y=false := by simpa using (List.mem_filter.mp hy).2
      have hh := common_bound38 G hn hL hB hK hx (hKR hyK) hxy hxy0
      have hsub : K.filter (G.adj x) ⊆ R.filter (fun z => G.adj x z && G.adj y z) := by
        intro w hw
        obtain ⟨hwK,hxw⟩ := List.mem_filter.mp hw
        have hne : y≠w := fun he => by subst w; simp_all
        exact List.mem_filter.mpr ⟨hKR hwK,by simp [hxw,hcl.2 _ hyK _ hwK hne]⟩
      have hh' := ((List.filter_sublist ..).nodup hcl.1).length_le_of_subset hsub
      change k ≤ _ at hh'
      omega
    let m := k+24-G.deg R x
    have hdy : ∀ y ∈ T, m ≤ G.deg R y := fun y hy => by have h := hdx y hy; dsimp [m]; omega
    have hcross := G.cross_ge_of_deg T R m hdy
    have hSp := spend38 G hn hL he hD (List.nodup_cons.mpr
      ⟨fun h => hxK (hTK h),hTn⟩)
      (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (fun h => hTR h))
    rw [G.cross_cons,List.length_cons] at hSp
    have hmc : (m : Int) = (k : Int)+11-a := by
      have hh := hD x hx
      dsimp [m,a]
      omega
    have htc : (T.length : Int)=12-k := by omega
    simp only [Int.natCast_add,Int.cast_ofNat_Int] at hSp
    have hp := Int.mul_nonneg (a := 11-(k : Int)) (b := (k : Int)-3-a) (by omega) (by omega)
    have hlinear : 9-a ≤ (12-(k : Int))*((k : Int)-2-a) := by
      calc 9-a ≤ 9-a+(11-(k : Int))*((k : Int)-3-a) := by omega
        _ = _ := by grind
    have hprod :
        (12-(k : Int))*((k : Int)+11-a) =
          13*(12-(k : Int))+(12-(k : Int))*((k : Int)-2-a) := by grind
    have hcross' : 13*(T.length : Int)+9-a ≤ G.cross T R := calc
      _ ≤ 13*(T.length : Int)+(12-(k : Int))*((k : Int)-2-a) := by omega
      _ = (T.length : Int)*(m : Int) := by rw [htc,hmc,hprod]
      _ ≤ _ := hcross
    have hSp' : G.cross T R ≤ 13*(T.length : Int)+8-a := by
      dsimp [a]
      omega
    omega

#print axioms common_bound38
#print axioms ext_clique12_bound38

end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem candidates38 {R K : List V} (hn : R.Nodup) (hL : R.length=38)
    (he : G.edges2 R≤502) (hd : ∀ x ∈ R, 13≤G.deg R x)
    (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=13 → False)
    (hcl : Clique G K) (hKR : K ⊆ R) (hkL : K.length=12)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxK : x ∉ K) (hyK : y ∉ K) :
    34-(G.deg R x : Int)-G.deg R y ≤ (G.outside K [x,y]).length := by
  have h1 := ext_clique12_bound38 G hn hL he hd hB hK hcl hKR hkL hx hxK
  have h2 := ext_clique12_bound38 G hn hL he hd hB hK hcl hKR hkL hy hyK
  have hdom := count_dominated_le_cross G K [x,y]
  rw [G.cross_cons,G.cross_cons,G.cross_nil_left] at hdom
  have hEq : G.outside K [x,y] = K.filter (fun z => !([x,y] : List V).any (fun w => G.adj w z)) := by
    unfold Graph.outside
    apply List.filter_congr
    intro z hz
    have hz' : z ∉ [x,y] := by
      intro h
      simp at h
      rcases h with h|h
      · exact hxK (h ▸ hz)
      · exact hyK (h ▸ hz)
    simp [hz']
  have hL := (List.filter_append_perm (fun z => ([x,y] : List V).any (fun w => G.adj w z)) K).length_eq
  simp only [List.length_append] at hL
  rw [← hEq,hkL] at hL
  omega

theorem independent_four_from_cliques38 {R A B : List V}
    (hn : R.Nodup) (hL : R.length=38) (he : G.edges2 R≤502)
    (hd : ∀ x ∈ R, 13≤G.deg R x) (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=13 → False)
    (hA : Clique G A) (hB' : Clique G B) (hAR : A ⊆ R) (hBR : B ⊆ R)
    (hAL : A.length=12) (hBL : B.length=12) (hdis : ∀ x ∈ A, x ∉ B)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (hxy : x≠y) (h0 : G.adj x y=false)
    (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hsmall : (G.deg R x : Int)+G.deg R y≤30) : False := by
  let A' := G.outside A [x,y]
  let B' := G.outside B [x,y]
  have h1 := candidates38 G hn hL he hd hB hK hA hAR hAL hx hy hxA hyA
  have h2 := candidates38 G hn hL he hd hB hK hB' hBR hBL hx hy hxB hyB
  change _ ≤ (A'.length : Int) at h1
  change _ ≤ (B'.length : Int) at h2
  have hAN : A'.Nodup := (List.filter_sublist ..).nodup hA.1
  have hBN : B'.Nodup := (List.filter_sublist ..).nodup hB'.1
  have hz : ∃ z ∈ A', G.deg R z≤14 := by
    apply Classical.byContradiction
    intro hno
    have hdeg : ∀ z ∈ A', 15≤G.deg R z := fun z hz => by
      have hh : ¬G.deg R z≤14 := fun h => hno ⟨z,hz,h⟩
      omega
    have he := G.cross_ge_of_deg A' R 15 hdeg
    have hn' : ([x,y]++A').Nodup := List.nodup_append.mpr ⟨by simp [hxy],hAN,by
      intro u hu v hv e
      subst v
      exact (G.outside_mem.mp hv).2.1 hu⟩
    have hs : [x,y]++A' ⊆ R := fun z hz => (List.mem_append.mp hz).elim
      (fun hh => by
        simp at hh
        rcases hh with h|h
        · exact h ▸ hx
        · exact h ▸ hy)
      (fun hh => hAR (G.outside_mem.mp hh).1)
    have hSpend := spend38 G hn hL (by assumption) hd hn' hs
    rw [G.cross_append_left,G.cross_cons,G.cross_cons,G.cross_nil_left] at hSpend
    simp only [List.length_append,List.length_cons,List.length_nil] at hSpend
    omega
  obtain ⟨z,hz,hzd⟩ := hz
  have ⟨hzA,hzxy,hz0⟩ := G.outside_mem.mp hz
  have hD := deg_split G (diff_perm hn hA.1 hAR) z
  have hDA := clique_deg_eq G hA hzA
  rw [hAL] at hDA
  have hBR' : B' ⊆ diff R A := by
    intro w hw
    have hh := (G.outside_mem.mp hw).1
    exact mem_diff.mpr ⟨hBR hh,fun h => hdis w h hh⟩
  have hDX := deg_mono G hBN hBR' (x := z)
  have hw : ∃ w ∈ B', G.adj z w=false := by
    apply Classical.byContradiction
    intro hno
    have hAll : ∀ w ∈ B', G.adj z w=true := by
      intro w hw
      cases h : G.adj z w
      · exact False.elim (hno ⟨w,hw,h⟩)
      · rfl
    have hh := List.length_filter_eq_length_iff.mpr hAll
    change G.deg B' z=B'.length at hh
    omega
  obtain ⟨w,hw,hzw⟩ := hw
  have ⟨hwB,hwxy,hw0⟩ := G.outside_mem.mp hw
  have hzwne : z≠w := fun h => hdis z hzA (h ▸ hwB)
  have hi := G.ind_append (ind_pair G hxy h0) (ind_pair G hzwne hzw)
    (fun u hu hu' => by
      simp at hu'
      rcases hu' with h|h
      · exact hzxy (h ▸ hu)
      · exact hwxy (h ▸ hu))
    (fun u hu z' hz' => by
      simp at hz'
      rcases hz' with rfl|rfl
      · exact hz0 u hu
      · exact hw0 u hu)
  have hs : [x,y]++[z,w] ⊆ R := by simpa using And.intro hx (And.intro hy
    (And.intro (hAR hzA) (hBR hwB)))
  have hh := hB _ hs hi
  simp at hh

theorem residue38_lower {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {R : List (Fin 170)} (hn : R.Nodup) (hL : R.length=38)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 170), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=13 → False) : 61 ≤ (colorGraph c hs i).pot 13 R 3 := by
  let G := colorGraph c hs i
  change 61≤G.pot 13 R 3
  by_cases hh : 61≤G.pot 13 R 3
  · exact hh
  · exfalso
    have parity := pot_r13_parity G (b := 3) (d := 1) (S := R) (by simp [hL])
    have hP : G.pot 13 R 3≤59 := by omega
    have he : G.edges2 R≤502 := by
      unfold Graph.pot at hP
      rw [hL] at hP
      omega
    have hd : ∀ x ∈ R, 13≤G.deg R x := fun x hx => by
      have hh := residue38_39_degree hs hb i hn (by omega) hB hK hx
      change R.length≤G.deg R x+25 at hh
      omega
    obtain ⟨v,a,b,p,q,A,B,hv,_,hN,hsub,hab,hpq,hA,hBc,hAL,hBL,hAB⟩ :=
      residue38_low_two_cliques hs hb i hn hL hB hK hP
    have hCL : G.closed R v ⊆ R := (List.filter_sublist ..).subset
    have hOut : G.outside R [v] ⊆ R := fun _ hx => (G.outside_mem.mp hx).1
    have hAR : A ⊆ R := fun _ hx => hOut (hAB.mem_iff.mp (List.mem_append.mpr (Or.inl hx)))
    have hBR : B ⊆ R := fun _ hx => hOut (hAB.mem_iff.mp (List.mem_append.mpr (Or.inr hx)))
    have hND := List.nodup_append.mp (hAB.nodup_iff.mpr
      ((List.filter_sublist ..).nodup hn))
    have hdis : ∀ x ∈ A, x ∉ B := fun x ha hb => hND.2.2 x ha x hb rfl
    have hp := G.closed_perm R v
    have hU := List.nodup_append.mp (hp.nodup_iff.mpr hn)
    have hout : ∀ x ∈ G.closed R v, x ∉ A ∧ x ∉ B := fun x hx =>
      ⟨fun h => hU.2.2 x hx x (hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))) rfl,
       fun h => hU.2.2 x hx x (hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))) rfl⟩
    have hSubR : [a,b,p,q] ⊆ R := fun _ hx => hCL (hsub hx)
    have hD := spend38 G hn hL he hd hN hSubR
    simp only [Graph.cross_cons,Graph.cross_nil_left,List.length_cons,List.length_nil] at hD
    have habne : a≠b := fun h => (List.nodup_cons.mp hN).1 (by simp [h])
    have hpqne : p≠q := by
      have hn' : ([p,q] : List (Fin 170)).Nodup := ((List.nodup_cons.mp
        (List.nodup_cons.mp hN).2).2)
      intro h
      exact (List.nodup_cons.mp hn').1 (by simp [h])
    have ha := hsub (show a∈[a,b,p,q] by simp)
    have hb' := hsub (show b∈[a,b,p,q] by simp)
    have hp' := hsub (show p∈[a,b,p,q] by simp)
    have hq := hsub (show q∈[a,b,p,q] by simp)
    by_cases h : (G.deg R a : Int)+G.deg R b≤30
    · exact independent_four_from_cliques38 G hn hL he hd hB hK hA hBc hAR hBR hAL hBL hdis
        (hCL ha) (hCL hb') habne hab (hout a ha).1 (hout b hb').1 (hout a ha).2 (hout b hb').2 h
    · have h' : (G.deg R p : Int)+G.deg R q≤30 := by omega
      exact independent_four_from_cliques38 G hn hL he hd hB hK hA hBc hAR hBR hAL hBL hdis
        (hCL hp') (hCL hq) hpqne hpq (hout p hp').1 (hout q hq).1 (hout p hp').2 (hout q hq).2 h'

#print axioms residue38_lower
end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem cut_domination_simple {F I : List V} (hdis : ∀ x ∈ F, x ∉ I)
    {k : Nat} (hU : (G.outside F I).length≤k) :
    (F.length : Int)-k ≤ G.cross I F := by
  have heq : G.outside F I = F.filter (fun x => !(I.any fun y => G.adj y x)) := by
    unfold Graph.outside
    apply List.filter_congr
    intro x hx
    simp [hdis x hx]
  have h := (List.filter_append_perm (fun x => I.any fun y => G.adj y x) F).length_eq
  simp only [List.length_append] at h
  rw [← heq] at h
  have hh := count_dominated_le_cross G F I
  omega

omit [DecidableEq V] in
theorem no_triangle_red_quad {C : List V} {a b p q : V}
    (hN : [a,b,p,q].Nodup) (hsub : [a,b,p,q] ⊆ C) (hab : G.adj a b=false)
    (htri : ¬∃ I : List V, I⊆C ∧ I.length=3 ∧ G.Ind I) :
    4 ≤ G.edges2 [a,b,p,q] := by
  have hne : a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q := by
    simp at hN
    grind
  have hC : a ∈ C ∧ b ∈ C ∧ p ∈ C ∧ q ∈ C := by simpa using hsub
  have hit (x : V) (hx : x∈C) (hax : a≠x) (hbx : b≠x) :
      1 ≤ G.deg [a,b] x := by
    by_cases h : G.adj x a = true
    · exact deg_pos G (by simp) h
    · by_cases h' : G.adj x b = true
      · exact deg_pos G (by simp) h'
      · exfalso
        have h1 : G.adj x a=false := by cases he : G.adj x a <;> simp_all
        have h2 : G.adj x b=false := by cases he : G.adj x b <;> simp_all
        apply htri
        exact ⟨[a,b,x],by simpa using And.intro hC.1 (And.intro hC.2.1 hx),rfl,
          ind_triple G hne.1 hax hbx hab ((G.symm _ _).trans h1) ((G.symm _ _).trans h2)⟩
  have h := G.cross_ge_of_deg [p,q] [a,b] 1 (by
    intro x hx
    simp at hx
    rcases hx with h|h
    · rw [h]; exact hit p hC.2.2.1 hne.2.1 hne.2.2.2.1
    · rw [h]; exact hit q hC.2.2.2 hne.2.2.1 hne.2.2.2.2.1)
  have he := edges2_partition G (List.Perm.refl ([a,b]++[p,q]))
  rw [G.cross_sym [a,b] [p,q]] at he
  have h1 := G.cross_nonneg [a,b] [a,b]
  have h2 := G.cross_nonneg [p,q] [p,q]
  change 0 ≤ G.edges2 [a,b] at h1
  change 0 ≤ G.edges2 [p,q] at h2
  change 4 ≤ G.edges2 ([a,b]++[p,q])
  simp at h
  omega

section Balanced

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem residue52_degree13 {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=52)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length=13 → False) {v : Fin 170} (hv : v ∈ S)
    (hd : (colorGraph c hs i).deg S v=13)
    (hm : ∀ x ∈ S, 13≤(colorGraph c hs i).deg S x) :
    106 ≤ (colorGraph c hs i).pot 13 S 4 := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F ~ S := G.closed_perm S v
  have hpp := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hCL : C.length=14 := (G.closed_length hn hv).trans (by rw [hd])
  have hFL : F.length=38 := by
    have h := hp.length_eq
    simp only [List.length_append] at h
    omega
  have hCS : C ⊆ S := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hFS : F ⊆ S := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hdis : ∀ x ∈ F, x ∉ C := fun x hx hxC => hpp.2.2 x hxC x hx rfl
  have hFn : F.Nodup := hpp.2.1
  have hCn : C.Nodup := hpp.1
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ I : List (Fin 170), I ⊆ F → Clique G I → I.length=13 → False :=
    fun I hi hK' hIL => hK I (fun _ hx => hFS (hi hx)) hK' hIL
  have hF := residue38_lower hs hb i hFn hFL hBF hFK
  change 61≤G.pot 13 F 3 at hF
  have hUbound (I : List (Fin 170)) (hi : G.Ind I) (hIC : I ⊆ C) :
      G.Bound (G.outside F I) (4-I.length) := by
    have hsub : G.outside F I ⊆ G.outside S I := fun _ h => by
      obtain ⟨h1,h2,h3⟩ := G.outside_mem.mp h
      exact G.outside_mem.mpr ⟨hFS h1,h2,h3⟩
    exact G.bound_mono (G.outside_bound hB hi (fun _ h => hCS (hIC h))) hsub
  have hcross2 (I : List (Fin 170)) (hi : G.Ind I) (hIC : I⊆C) (hI : I.length=2) :
      13 ≤ G.cross I F := by
    let T := G.outside F I
    have hTn : T.Nodup := (List.filter_sublist ..).nodup hFn
    have hTR : T⊆S := fun _ h => hFS (G.outside_mem.mp h).1
    have hTB := hUbound I hi hIC
    rw [hI] at hTB
    have hTL : T.length≤25 := by
      by_cases h : T.length≤25
      · exact h
      · let Q := T.take 26
        have hQT : Q⊆T := (List.take_sublist ..).subset
        have hQn : Q.Nodup := (List.take_sublist ..).nodup hTn
        have hQL : Q.length=26 := by simp [Q,List.length_take,Nat.min_eq_left (show 26≤T.length by omega)]
        exact False.elim (no26_of_balanced hs hb i hQn hQL (G.bound_mono hTB hQT)
          (fun I hi hK' hIL => hK I (fun _ hx => hTR (hQT (hi hx))) hK' hIL))
    have hh := cut_domination_simple G (F := F) (I := I)
      (fun x hx hh => hdis x hx (hIC hh)) hTL
    rw [hFL] at hh
    omega
  have hcross3 (I : List (Fin 170)) (hi : G.Ind I) (hIC : I⊆C) (hI : I.length=3) :
      26 ≤ G.cross I F := by
    let T := G.outside F I
    have hTn : T.Nodup := (List.filter_sublist ..).nodup hFn
    have hTR : T⊆S := fun _ h => hFS (G.outside_mem.mp h).1
    have hTB := hUbound I hi hIC
    rw [hI] at hTB
    have hTL := clique_len_le12 G (bound_one_clique G hTn hTB) hTR hK
    have hh := cut_domination_simple G (F := F) (I := I)
      (fun x hx hh => hdis x hx (hIC hh)) hTL
    rw [hFL] at hh
    omega
  have hM : ∀ x ∈ C, C.length-1≤G.deg S x := fun x hx => by
    rw [hCL]; exact hm x (hCS hx)
  have hLoss : 226 ≤ G.edges2 S-G.edges2 F := by
    by_cases htri : ∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I
    · obtain ⟨I,hIC,hIL,hInd⟩ := htri
      have hh := hcross3 I hInd hIC hIL
      have h := cut_cost G hp hCn hInd.1 hIC hM (by omega)
      rw [hIL,hCL,edges2_ind G hInd] at h
      omega
    · have hTC := color_tur_cap hs hb i hCn 1
      change G.edges2 C≤_ at hTC
      rw [hCL] at hTC
      have hOpp : 6 < (opposite G).edges2 C := by
        have h := complement_edges G hCn
        rw [hCL] at h
        omega
      obtain ⟨a,b,p,q,hnU,hsU,hab,hpq⟩ :=
        disjoint_edges_14 (opposite G) hCn hCL (noInd13_of_noClique G hCS hK) hOpp
      obtain ⟨h1,h1'⟩ := opp_split G hab
      obtain ⟨h2,h2'⟩ := opp_split G hpq
      have hAB : [a,b]⊆C := fun _ h => hsU (List.mem_append.mpr (Or.inl h))
      have hCD : [p,q]⊆C := fun z h => by
        have hh : z ∈ [a,b]++[p,q] := List.mem_append.mpr (Or.inr h)
        exact hsU hh
      have hh1 := hcross2 [a,b] (ind_pair G h1 h1') hAB (by rfl)
      have hh2 := hcross2 [p,q] (ind_pair G h2 h2') hCD (by rfl)
      have hU := no_triangle_red_quad G hnU hsU h1' htri
      have h := cut_cost G hp hCn hnU hsU hM (by omega)
      have ht : G.cross [a,b,p,q] F = G.cross [a,b] F+G.cross [p,q] F :=
        G.cross_append_left [a,b] [p,q] F
      rw [ht,hCL] at h
      change 2*(G.cross [a,b] F+G.cross [p,q] F)+G.edges2 [a,b,p,q]-12 ≤
        G.edges2 S-G.edges2 F-182 at h
      omega
  unfold Graph.pot at hF ⊢
  change 106≤G.pot 13 S 4
  unfold Graph.pot
  rw [hFL] at hF
  rw [hL]
  omega

include hb in
theorem residue52_lower {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=52)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length=13 → False) :
    104 ≤ (colorGraph c hs i).pot 13 S 4 ∧
      ((colorGraph c hs i).pot 13 S 4 = 104 →
        ∀ x ∈ S, (colorGraph c hs i).deg S x=14) := by
  let G := colorGraph c hs i
  have hne : S≠[] := by intro hf; simp [hf] at hL
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S hne
  have hmin : ∀ x ∈ S, 12≤G.deg S x := fun x hx => by
    have h := degree51_52 hs hb i hB hx hn
    change S.length≤G.deg S x+40 at h
    omega
  by_cases h12 : G.deg S v=12
  · have hh := cost12_for_51_52 hs hb i hn (Or.inr hL) hB hK hv hmin h12
    rw [hL] at hh
    simp at hh
    change 106≤G.pot 13 S 4 at hh
    change 104≤G.pot 13 S 4 ∧ (_ → _)
    exact ⟨by omega,fun he => False.elim (by change G.pot 13 S 4 = 104 at he; omega)⟩
  by_cases h13 : G.deg S v=13
  · have hm' : ∀ x ∈ S, 13≤G.deg S x := fun x hx => by
      have h := hm x hx
      omega
    have hh := residue52_degree13 hs hb i hn hL hB hK hv h13 hm'
    change 106≤G.pot 13 S 4 at hh
    change 104≤G.pot 13 S 4 ∧ (_ → _)
    exact ⟨by omega,fun he => False.elim (by change G.pot 13 S 4 = 104 at he; omega)⟩
  have hd : ∀ x ∈ S, 14≤G.deg S x := fun x hx => by
    have h := hm x hx
    have hv' := hmin v hv
    omega
  have hl := G.cross_ge_of_deg S S 14 hd
  change _≤G.edges2 S at hl
  rw [hL] at hl
  change 104 ≤ G.pot 13 S 4 ∧ (G.pot 13 S 4=104 → ∀ x ∈ S, G.deg S x=14)
  have hl' : 104≤G.pot 13 S 4 := by unfold Graph.pot; rw [hL]; omega
  refine ⟨hl',?_⟩
  intro he x hx
  have heE : G.edges2 S=728 := by unfold Graph.pot at he; rw [hL] at he; omega
  let T := S.erase x
  have hTL : T.length=51 := by rw [show T=S.erase x by rfl,List.length_erase_of_mem hx,hL]
  have hT := G.cross_ge_of_deg T S 14 (fun y hy => hd y (List.erase_sublist.subset hy))
  rw [hTL] at hT
  have hh := G.cross_perm_left (List.perm_cons_erase hx) S
  rw [G.cross_cons] at hh
  change G.edges2 S=(G.deg S x : Int)+G.cross T S at hh
  have hlx := hd x hx
  omega

#print axioms residue52_degree13
#print axioms residue52_lower
end Balanced
end EG617Residues

namespace EG617Residues
open List EG617Core EG617Local EG617Small EG617Regular
section Balanced
variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
include hb in
theorem cost12_for_51_strong {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51 ∨ S.length=52)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 13 → False)
    {v : Fin 170} (hv : v ∈ S) (hm : ∀ x ∈ S, 12 ≤ (colorGraph c hs i).deg S x)
    (hd : (colorGraph c hs i).deg S v=12) :
    (if S.length=51 then 87 else 106) ≤ (colorGraph c hs i).pot 13 S 4 := by
  classical
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F ~ S := G.closed_perm S v
  have hCl : C.length=13 := (G.closed_length hn hv).trans (by rw [hd])
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFL := hp.length_eq
  simp only [List.length_append] at hFL
  have hFsize : F.length=38 ∨ F.length=39 := by omega
  have hFK : ∀ I : List (Fin 170), I ⊆ F → Clique G I → I.length=13 → False :=
    fun I hi hK' hIL => hK I (fun _ hx => hFS (hi hx)) hK' hIL
  have hFpot : (if F.length=38 then 61 else 78) ≤ G.pot 13 F 3 := by
    rcases hFsize with h | h
    · simpa [h] using residue38_lower hs hb i hFn h hBF hFK
    · simpa [h] using residue38_39_basic hs hb i hFn (Or.inr h) hBF hFK
  obtain ⟨x,hx,y,hy,hxy,h0⟩ := has_gap G (fun h => hK C hCS h hCl) hCn
  let I := [x,y]
  have hI : G.Ind I := ind_pair G hxy h0
  have hIC : I ⊆ C := by simpa [I] using And.intro hx hy
  have hIS : I ⊆ S := fun _ hz => hCS (hIC hz)
  let U := F.filter (fun z => !(I.any fun w => G.adj w z))
  have hU : U ⊆ F := (List.filter_sublist ..).subset
  have hU' : U ⊆ G.outside S I := by
    intro z hz
    obtain ⟨hzF,hz0⟩ := List.mem_filter.mp hz
    have hNo : z ∉ C := fun hh =>
      (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 z hh z hzF rfl
    refine G.outside_mem.mpr ⟨hFS hzF,fun hh => hNo (hIC hh),?_⟩
    intro w hw
    cases h : G.adj w z
    · rfl
    · exact False.elim (by
        have hh : I.any (fun w => G.adj w z) := List.any_eq_true.mpr ⟨w,hw,h⟩
        simp [hh] at hz0)
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hFn
  have hUB : G.Bound U 2 := G.bound_mono (G.outside_bound hB hI hIS) hU'
  have huL := noB25_in_large hs hb i hFn (by omega) hUn hU hBF hUB hFK
  have hsplit := (List.filter_append_perm (fun z => I.any fun w => G.adj w z) F).length_eq
  simp only [List.length_append] at hsplit
  change (F.filter (fun z => I.any fun w => G.adj w z)).length+U.length=F.length at hsplit
  have hdom := count_dominated_le_cross G F I
  have hmin : ∀ x ∈ C, C.length-1 ≤ G.deg S x :=
    fun x hx => by rw [hCl]; exact hm x (hCS hx)
  have hcut := cut_cost G hp hCn hI.1 hIC hmin (by omega)
  rw [hCl,edges2_ind G hI] at hcut
  change 2*G.cross I F + 0 - 2*1 ≤ _ at hcut
  change _ ≤ G.pot 13 S 4
  unfold Graph.pot at hFpot ⊢
  rcases hL with hs51|hs52
  · have hf : F.length=38 := by omega
    rw [hf] at hFpot hsplit
    rw [hs51]
    simp at hFpot
    omega
  · have hf : F.length=39 := by omega
    rw [hf] at hFpot hsplit
    rw [hs52]
    simp at hFpot
    omega


include hb in
theorem residue51_degree11 {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length=13 → False) {v : Fin 170} (hv : v ∈ S)
    (hd : (colorGraph c hs i).deg S v=11) (hm : ∀ x ∈ S,
      (colorGraph c hs i).deg S v≤(colorGraph c hs i).deg S x) :
    79 ≤ (colorGraph c hs i).pot 13 S 4 := by
  let G := colorGraph c hs i
  let F := G.outside S [v]
  have hlen := (G.closed_perm S v).length_eq
  simp only [List.length_append,G.closed_length hn hv,hL] at hlen
  change G.deg S v=11 at hd
  rw [hd] at hlen
  have hFlen : F.length=39 := by change 12+F.length=51 at hlen; omega
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFs : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have he := residue38_39_basic hs hb i hFn (Or.inr hFlen) hBF
    (fun I hi hQ hIL => hK I (fun _ hx => hFs (hi hx)) hQ hIL)
  rw [hFlen] at he
  simp at he
  have hh := drop_closed G 13 4 S hn hv hm (by decide)
  dsimp at hh
  rw [hd] at hh
  change G.pot 13 F 3 + 1 ≤ G.pot 13 S 4 at hh
  change 78 ≤ G.pot 13 F 3 at he
  change 79 ≤ G.pot 13 S 4
  omega

include hb in
theorem residue51_lower_except13 {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length=13 → False) {v : Fin 170} (hv : v ∈ S)
    (hne : (colorGraph c hs i).deg S v≠13) (hm : ∀ x ∈ S,
      (colorGraph c hs i).deg S v≤(colorGraph c hs i).deg S x) :
    79 ≤ (colorGraph c hs i).pot 13 S 4 := by
  let G := colorGraph c hs i
  have hlo := degree51_52 hs hb i hB hv hn
  change S.length≤G.deg S v+40 at hlo
  by_cases h11 : G.deg S v=11
  · exact residue51_degree11 hs hb i hn hL hB hK hv h11 hm
  by_cases h12 : G.deg S v=12
  · have hmin : ∀ x ∈ S, 12≤G.deg S x := fun x hx => by
      have hh : G.deg S v≤G.deg S x := hm x hx
      omega
    have hh := cost12_for_51_strong hs hb i hn (Or.inl hL) hB hK hv hmin h12
    rw [hL] at hh
    simp at hh
    omega
  · have hmin : ∀ x ∈ S, 14≤G.deg S x := fun x hx => by
      have hh : G.deg S v≤G.deg S x := hm x hx
      change G.deg S v≠13 at hne
      omega
    have hh := G.cross_ge_of_deg S S 14 hmin
    change _≤G.edges2 S at hh
    change 79≤G.pot 13 S 4
    unfold Graph.pot
    rw [hL] at hh ⊢
    omega

#print axioms cost12_for_51_strong
#print axioms residue51_lower_except13
end Balanced
end EG617Residues
