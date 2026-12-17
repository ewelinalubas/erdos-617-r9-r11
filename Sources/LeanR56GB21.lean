import LeanR56K1
import Erdos617_R13_R16_Etap21

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 0

section GB
variable {V : Type} [DecidableEq V] (L : Graph V)

/- Alternative to the shortest odd cycle proof of GB §2. We specialize
the existing Etap21 two-shore argument: the degree sum forces at least
eleven degree-ten vertices, hence two such adjacent vertices. -/
def r56gb_NoInd11 (S : List V) : Prop :=
  ∀ I : List V, I ⊆ S → L.Ind I → I.length = 11 → False

omit [DecidableEq V] in
theorem r56gb_noInd11_bound {S : List V} (h : r56gb_NoInd11 L S) : L.Bound S 10 := by
  intro I hsub hi
  by_cases hh : I.length ≤ 10
  · exact hh
  · let J := I.take 11
    have hJI : J ⊆ I := (List.take_sublist ..).subset
    have hj : L.Ind J := ind_restrict L hi ((List.take_sublist ..).nodup hi.1) hJI
    have hL : J.length = 11 := by
      simp [J,List.length_take,Nat.min_eq_left (show 11 ≤ I.length by omega)]
    exact False.elim (h J (fun _ hx => hsub (hJI hx)) hj hL)

omit [DecidableEq V] in
theorem r56gb_deg_at_most10 {S : List V} (hn : S.Nodup) (ht : TriangleFreeOn L S)
    (h : r56gb_NoInd11 L S) {x : V} (hx : x ∈ S) : L.deg S x ≤ 10 :=
  r56gb_noInd11_bound L h _ ((List.filter_sublist ..).subset) (trianglefree_neighbor_ind L hn ht hx)

omit [DecidableEq V] in
theorem r56gb_two_degree10 {S : List V} (hn : S.Nodup) (hL : S.length = 21)
    (ht : TriangleFreeOn L S) (hI : r56gb_NoInd11 L S)
    (he : 202 ≤ L.edges2 S) :
    ∃ x ∈ S, ∃ y ∈ S, L.adj x y = true ∧ L.deg S x = 10 ∧ L.deg S y = 10 := by
  let A := S.filter fun x => decide (L.deg S x = 10)
  let B := S.filter fun x => !decide (L.deg S x = 10)
  have hp : A++B ~ S := List.filter_append_perm _ _
  have hsum := hp.length_eq
  simp only [List.length_append] at hsum
  rw [hL] at hsum
  have hDA : ∀ x ∈ A, L.deg S x ≤ 10 := fun x hx =>
    r56gb_deg_at_most10 L hn ht hI (List.mem_filter.mp hx).1
  have hDB : ∀ x ∈ B, L.deg S x ≤ 9 := by
    intro x hx
    have hu := r56gb_deg_at_most10 L hn ht hI (List.mem_filter.mp hx).1
    have hne : L.deg S x ≠ 10 := by simpa using (List.mem_filter.mp hx).2
    omega
  have h1 := L.cross_le_of_deg A S 10 hDA
  have h2 := L.cross_le_of_deg B S 9 hDB
  have hs := L.cross_perm_left hp S
  rw [L.cross_append_left] at hs
  change _ = L.edges2 S at hs
  have hAl : 11 ≤ A.length := by omega
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hsub : A ⊆ S := (List.filter_sublist ..).subset
  have hn₁ : ¬ L.Ind A := fun h =>
    (by omega : ¬ A.length ≤ 10) (r56gb_noInd11_bound L hI A hsub h)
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

/-- Two 10-vertex independent neighborhoods of adjacent vertices, plus one
    remaining vertex. Both sets of its neighbors are nonempty. -/
structure r56gb_Shores21 (S : List V) where
  A : List V
  B : List V
  z : V
  hA : L.Ind A
  hB : L.Ind B
  hAL : A.length = 10
  hBL : B.length = 10
  split : (A++B)++[z] ~ S
  h1 : 1 ≤ L.deg A z
  h2 : 1 ≤ L.deg B z

theorem r56gb_shores21 {S : List V} (hn : S.Nodup) (hL : S.length = 21)
    (ht : TriangleFreeOn L S) (hI : r56gb_NoInd11 L S)
    (he : 202 ≤ L.edges2 S) : Nonempty (r56gb_Shores21 L S) := by
  obtain ⟨x,hx,y,hy,hxy,hxd,hyd⟩ := r56gb_two_degree10 L hn hL ht hI he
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
  have hAL : A.length = 10 := hxd
  have hBL : B.length = 10 := hyd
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

omit [DecidableEq V] in
/-- The missing rectangle between the two neighbor sets of z forces
    the exact edge budget used near B25. -/
theorem r56gb_shore_cross_budget {S : List V} (D : r56gb_Shores21 L S)
    (ht : TriangleFreeOn L S) :
    L.cross D.A D.B + (L.deg D.A D.z : Int)*(L.deg D.B D.z : Int) ≤ 100 := by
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
      (A'.length : Int)*B.length+(A'.length : Int)*B'.length=100 := by
    have ha : (A.length : Int)+A'.length=10 := by omega
    have hb : (B.length : Int)+B'.length=10 := by omega
    calc _ = ((A.length : Int)+A'.length)*((B.length : Int)+B'.length) := by grind
      _ = 100 := by rw [ha,hb]; decide
  change L.cross D.A D.B + (A.length : Int)*B.length ≤ 100
  omega

omit [DecidableEq V] in
theorem r56gb_shore_total_edges {S : List V} (D : r56gb_Shores21 L S) :
    L.edges2 S = 2*(L.cross D.A D.B + L.deg D.A D.z + L.deg D.B D.z) := by
  have he := edges2_partition L D.split
  have hab := edges2_partition L (List.Perm.refl (D.A++D.B))
  rw [edges2_ind L D.hA, edges2_ind L D.hB] at hab
  rw [L.deg_self_single, hab, L.deg_singleton, L.deg_append] at he
  omega

def r56gb_Shores21.swap {S : List V} (D : r56gb_Shores21 L S) : r56gb_Shores21 L S :=
  ⟨D.B,D.A,D.z,D.hB,D.hA,D.hBL,D.hAL,
    (List.Perm.append_right [D.z] List.perm_append_comm).trans D.split,D.h2,D.h1⟩

omit [DecidableEq V] in
theorem r56gb_shores_small_first {S : List V} (D : r56gb_Shores21 L S) (ht : TriangleFreeOn L S)
    (he : 202 ≤ L.edges2 S) : ∃ T : r56gb_Shores21 L S, L.deg T.A T.z ≤ 1 := by
  by_cases h : L.deg D.A D.z ≤ 1
  · exact ⟨D,h⟩
  · refine ⟨D.swap,?_⟩
    change L.deg D.B D.z ≤ 1
    by_cases h' : L.deg D.B D.z ≤ 1
    · exact h'
    · have h₁ : 1 ≤ (L.deg D.A D.z : Int)-1 := by omega
      have h₂ : 1 ≤ (L.deg D.B D.z : Int)-1 := by omega
      have hprod := Int.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (L.deg D.B D.z : Int)-1 by omega)
      have hprod' := Int.mul_le_mul_of_nonneg_left h₂ (show (0:Int) ≤ 1 by decide)
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hprod hprod'
      have hcross := r56gb_shore_cross_budget L D ht
      have htotal := r56gb_shore_total_edges L D
      omega

/-- Strengthened two-cap floor on 21 points from a genuinely inherited K1 bound. -/
theorem r56_alpha2_K1_floor21 {S : List V} (hn : S.Nodup) (sL : S.length=21)
    (hB : L.Bound S 2) (k1 : K1_11 L S) : 220≤L.edges2 S := by
  apply Classical.byContradiction
  intro small
  have even := L.edges2_even S
  let G := opposite L
  have comp := complement_edges L hn
  rw [sL] at comp
  have big : 202≤G.edges2 S := by change 202≤(opposite L).edges2 S; omega
  have tf : TriangleFreeOn G S := by
    intro x xs y ys z zs xy xz yz
    have H := hB [x,y,z] (by simp [xs,ys,zs])
      (ind_triple L (opp_split L xy).1 (opp_split L xz).1 (opp_split L yz).1
        (opp_split L xy).2 (opp_split L xz).2 (opp_split L yz).2)
    simp at H
  have H : r56gb_NoInd11 G S := by
    intro T ts ti tl
    exact noK11_of_k1_11 L k1 T ts (red_clique_of_opposite L ti) tl
  obtain ⟨D⟩ := r56gb_shores21 G hn sL tf H big
  obtain ⟨T,tl⟩ := r56gb_shores_small_first G D tf big
  have zn : T.z∉T.A := by
    have P := T.split.nodup_iff.mpr hn
    obtain ⟨_,_,dis⟩ := List.nodup_append.mp P
    exact fun h => dis T.z (List.mem_append_left _ h) T.z (by simp) rfl
  have nA : (T.z::T.A).Nodup := List.nodup_cons.mpr ⟨zn,T.hA.1⟩
  have subA : T.z::T.A⊆S := by
    intro a ha
    apply T.split.subset
    rcases List.mem_cons.mp ha with rfl|ha
    · simp
    · exact List.mem_append_left _ (List.mem_append_left _ ha)
  have size : (T.z::T.A).length=11 := by simp [T.hAL]
  have target := k1 (T.z::T.A) nA subA size
  have eq := complement_edges L nA
  rw [size] at eq
  have rem := G.removed_vertex (T.z::T.A) T.A T.z (List.Perm.refl _)
  have d : G.deg (T.z::T.A) T.z=G.deg T.A T.z := by simp [Graph.deg,G.loopless]
  rw [d,edges2_ind G T.hA] at rem
  change L.edges2 (T.z::T.A)+G.edges2 (T.z::T.A)=110 at eq
  omega

end GB
end EG617R11
#print axioms EG617R11.r56_alpha2_K1_floor21

