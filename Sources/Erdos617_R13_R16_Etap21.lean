import Erdos617_R13_R16_Etap20
namespace EG617R14F27
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

def NoInd14 (S : List V) : Prop :=
  ∀ I : List V, I ⊆ S → L.Ind I → I.length = 14 → False

omit [DecidableEq V] in
theorem noInd14_bound {S : List V} (h : NoInd14 L S) : L.Bound S 13 := by
  intro I hsub hi
  by_cases hh : I.length ≤ 13
  · exact hh
  · let J := I.take 14
    have hJI : J ⊆ I := (List.take_sublist ..).subset
    have hj : L.Ind J := ind_restrict L hi ((List.take_sublist ..).nodup hi.1) hJI
    have hL : J.length = 14 := by
      simp [J,List.length_take,Nat.min_eq_left (show 14 ≤ I.length by omega)]
    exact False.elim (h J (fun _ hx => hsub (hJI hx)) hj hL)

omit [DecidableEq V] in
theorem deg_at_most13 {S : List V} (hn : S.Nodup) (ht : TriangleFreeOn L S)
    (h : NoInd14 L S) {x : V} (hx : x ∈ S) : L.deg S x ≤ 13 :=
  noInd14_bound L h _ ((List.filter_sublist ..).subset) (trianglefree_neighbor_ind L hn ht hx)

omit [DecidableEq V] in
theorem two_degree13 {S : List V} (hn : S.Nodup) (hL : S.length = 27)
    (ht : TriangleFreeOn L S) (hI : NoInd14 L S)
    (he : 338 ≤ L.edges2 S) :
    ∃ x ∈ S, ∃ y ∈ S, L.adj x y = true ∧ L.deg S x = 13 ∧ L.deg S y = 13 := by
  let A := S.filter fun x => decide (L.deg S x = 13)
  let B := S.filter fun x => !decide (L.deg S x = 13)
  have hp : A++B ~ S := List.filter_append_perm _ _
  have hsum := hp.length_eq
  simp only [List.length_append] at hsum
  rw [hL] at hsum
  have hDA : ∀ x ∈ A, L.deg S x ≤ 13 := fun x hx =>
    deg_at_most13 L hn ht hI (List.mem_filter.mp hx).1
  have hDB : ∀ x ∈ B, L.deg S x ≤ 12 := by
    intro x hx
    have hu := deg_at_most13 L hn ht hI (List.mem_filter.mp hx).1
    have hne : L.deg S x ≠ 13 := by simpa using (List.mem_filter.mp hx).2
    omega
  have h1 := L.cross_le_of_deg A S 13 hDA
  have h2 := L.cross_le_of_deg B S 12 hDB
  have hs := L.cross_perm_left hp S
  rw [L.cross_append_left] at hs
  change _ = L.edges2 S at hs
  have hAl : 14 ≤ A.length := by omega
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hsub : A ⊆ S := (List.filter_sublist ..).subset
  have hn₁ : ¬ L.Ind A := fun h =>
    (by omega : ¬ A.length ≤ 13) (noInd14_bound L hI A hsub h)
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

/-- Two 13-vertex independent neighborhoods of adjacent vertices, plus one
    remaining vertex. Both sets of its neighbors are nonempty. -/
structure Shores27 (S : List V) where
  A : List V
  B : List V
  z : V
  hA : L.Ind A
  hB : L.Ind B
  hAL : A.length = 13
  hBL : B.length = 13
  split : (A++B)++[z] ~ S
  h1 : 1 ≤ L.deg A z
  h2 : 1 ≤ L.deg B z

theorem shores27 {S : List V} (hn : S.Nodup) (hL : S.length = 27)
    (ht : TriangleFreeOn L S) (hI : NoInd14 L S)
    (he : 338 ≤ L.edges2 S) : Nonempty (Shores27 L S) := by
  obtain ⟨x,hx,y,hy,hxy,hxd,hyd⟩ := two_degree13 L hn hL ht hI he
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
  have hAL : A.length = 13 := hxd
  have hBL : B.length = 13 := hyd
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
theorem shore_cross_budget {S : List V} (D : Shores27 L S)
    (ht : TriangleFreeOn L S) :
    L.cross D.A D.B + (L.deg D.A D.z : Int)*(L.deg D.B D.z : Int) ≤ 169 := by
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
      (A'.length : Int)*B.length+(A'.length : Int)*B'.length=169 := by
    have ha : (A.length : Int)+A'.length=13 := by omega
    have hb : (B.length : Int)+B'.length=13 := by omega
    calc _ = ((A.length : Int)+A'.length)*((B.length : Int)+B'.length) := by grind
      _ = 169 := by rw [ha,hb]; decide
  change L.cross D.A D.B + (A.length : Int)*B.length ≤ 169
  omega

omit [DecidableEq V] in
theorem shore_total_edges {S : List V} (D : Shores27 L S) :
    L.edges2 S = 2*(L.cross D.A D.B + L.deg D.A D.z + L.deg D.B D.z) := by
  have he := edges2_partition L D.split
  have hab := edges2_partition L (List.Perm.refl (D.A++D.B))
  rw [edges2_ind L D.hA, edges2_ind L D.hB] at hab
  rw [L.deg_self_single, hab, L.deg_singleton, L.deg_append] at he
  omega

omit [DecidableEq V] in
theorem shore_missing_at_most_one_extra {S : List V} (D : Shores27 L S)
    (ht : TriangleFreeOn L S) (he : 338 ≤ L.edges2 S) :
    0 ≤ (169-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ∧
    (169-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ≤ 1 := by
  have h := shore_cross_budget L D ht
  have hsum := shore_total_edges L D
  have hp := Int.mul_nonneg (a := (L.deg D.A D.z : Int)-1)
    (b := (L.deg D.B D.z : Int)-1)
    (show 0 ≤ (L.deg D.A D.z : Int)-1 from by have := D.h1; omega)
    (show 0 ≤ (L.deg D.B D.z : Int)-1 from by have := D.h2; omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hp
  omega

def Shores27.swap {S : List V} (D : Shores27 L S) : Shores27 L S :=
  ⟨D.B,D.A,D.z,D.hB,D.hA,D.hBL,D.hAL,
    (List.Perm.append_right [D.z] List.perm_append_comm).trans D.split,D.h2,D.h1⟩

omit [DecidableEq V] in
theorem shores_small_first {S : List V} (D : Shores27 L S) (ht : TriangleFreeOn L S)
    (he : 338 ≤ L.edges2 S) : ∃ T : Shores27 L S, L.deg T.A T.z ≤ 2 := by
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

theorem shore_no_two_extra {S : List V} (D : Shores27 L S)
    (ht : TriangleFreeOn L S) (he : 338 ≤ L.edges2 S)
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
  have hR : R.length=12 := by rw [show R=D.B.erase b by rfl,List.length_erase_of_mem hb,D.hBL]
  have h2 := cross_le_size L R A'
  rw [hR] at h2
  have hcol : L.cross A' D.B = (L.deg A' b : Int)+L.cross R A' := by
    rw [L.cross_sym A' D.B, L.cross_perm_left (List.perm_cons_erase hb) A',L.cross_cons]
  have hcol' : L.cross A' D.B ≤ 13*(A'.length : Int)-2 := by omega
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
      13*(A'.length : Int)=169 := by
    have ha : (A.length : Int)+A'.length=13 := by omega
    have hb' : (B.length : Int)+B'.length=13 := by omega
    calc _ = (A.length : Int)*((B.length : Int)+B'.length)+13*(A'.length : Int) := by grind
      _ = 13*((A.length : Int)+A'.length) := by rw [hb']; grind
      _ = 169 := by rw [ha]; decide
  have hQ := shore_missing_at_most_one_extra L D ht he
  change _ ∧ (169-L.cross D.A D.B) - (A.length : Int)*(B.length : Int) ≤ 1 at hQ
  omega

end Generic


section Colours

variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem b27_structure {S : List (Fin 197)} (hn : S.Nodup) (hS : S.length=27)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 197), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 14 → False) :
    let G := colorGraph c hs i
    let L := opposite G
    TriangleFreeOn L S ∧ NoInd14 L S ∧ 338 ≤ L.edges2 S := by
  let G := colorGraph c hs i
  let L := opposite G
  have ht : TriangleFreeOn L S := trianglefree_of_bound2 G hB
  have hI : NoInd14 L S := by
    intro I hsub hi hL
    exact hK I hsub (red_clique_of_opposite G hi) hL
  have he := color_tur_cap_general hs hb i hn 1
  change G.edges2 S ≤ _ at he
  rw [hS] at he
  have hcomp := complement_edges G hn
  change G.edges2 S + L.edges2 S = _ at hcomp
  rw [hS] at hcomp
  change TriangleFreeOn L S ∧ NoInd14 L S ∧ 338 ≤ L.edges2 S
  exact ⟨ht,hI,by omega⟩

theorem clique_edges13 (G : Graph (Fin 197)) {P : List (Fin 197)}
    (hP : Clique G P) (hPL : P.length=13) : G.edges2 P = 156 := by
  have hg : ∀ x ∈ P, G.deg P x = 12 := fun x hx => by rw [clique_deg_eq G hP hx,hPL]
  have h1 := G.cross_ge_of_deg P P 12 (fun x hx => Nat.le_of_eq (hg x hx).symm)
  have h2 := G.cross_le_of_deg P P 12 (fun x hx => Nat.le_of_eq (hg x hx))
  rw [hPL] at h1 h2
  unfold Graph.edges2
  omega

include hb in
theorem hit_bound_on_sixteen {P : List (Fin 197)} (hP : Clique (colorGraph c hs i) P)
    (hPL : P.length=13) {x y u : Fin 197} (hN : (P++[u,x,y]).Nodup) :
    ((colorGraph c hs i).deg P u : Int) +
      (touch (colorGraph c hs i) [x,y] P).length ≤ 16 := by
  let G := colorGraph c hs i
  have hu := color_tur_cap_general hs hb i hN 1
  have hlen : (P++[u,x,y]).length=16 := by simp [hPL]
  rw [hlen] at hu
  have hdec := edges2_partition G (List.Perm.refl (P++[u,x,y]))
  change G.edges2 (P++[u,x,y]) = _ at hdec
  rw [clique_edges13 G hP hPL,G.cross_sym P [u,x,y],G.cross_cons] at hdec
  have hDom := count_dominated_le_cross G P [x,y]
  have hE := G.cross_nonneg [u,x,y] [u,x,y]
  change 0 ≤ G.edges2 [u,x,y] at hE
  change G.edges2 (P++[u,x,y]) ≤ _ at hu
  change (G.deg P u : Int) + (touch G [x,y] P).length ≤ 16
  change (touch G [x,y] P).length ≤ G.cross [x,y] P at hDom
  omega

include hb in
/-- A 27-point set with red independence number at most two includes 14
vertices inducing 89 or 90 red edges. Uses two adjacent maximum-degree
vertices in the complement, not a shortest odd cycle. -/
theorem b27_dense14 {S : List (Fin 197)} (hn : S.Nodup) (hS : S.length=27)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 197), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 14 → False) :
    ∃ U : List (Fin 197), U.Nodup ∧ U ⊆ S ∧ U.length=14 ∧
      178 ≤ (colorGraph c hs i).edges2 U ∧ (colorGraph c hs i).edges2 U ≤ 180 := by
  let G := colorGraph c hs i
  let L := opposite G
  obtain ⟨ht,hI,he⟩ := b27_structure hs hb i hn hS hB hK
  change TriangleFreeOn L S at ht
  change NoInd14 L S at hI
  change 338 ≤ L.edges2 S at he
  obtain ⟨D⟩ := shores27 L hn hS ht hI he
  obtain ⟨E,hsmall⟩ := shores_small_first L D ht he
  have Hz : E.z ∈ S := E.split.mem_iff.mp (by simp)
  have hAS : E.A ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
  have hN := List.nodup_append.mp (E.split.nodup_iff.mpr hn)
  have hnz : E.z ∉ E.A := fun hh =>
    hN.2.2 E.z (List.mem_append.mpr (Or.inl hh)) E.z (by simp) rfl
  have hcl := red_clique_of_opposite G E.hA
  have hcomp := deg_external_complement G hnz
  change G.deg E.A E.z + L.deg E.A E.z = E.A.length at hcomp
  have hpos := E.h1
  have hc := clique_edges13 G hcl E.hAL
  have hdec := edges2_partition G (List.Perm.refl (E.A++[E.z]))
  rw [G.deg_self_single,G.deg_singleton,hc] at hdec
  refine ⟨E.A++[E.z], List.nodup_append.mpr ⟨E.hA.1, by simp, ?_⟩,
    ?_,by simp [E.hAL],?_⟩
  · intro x hx y hy hxy
    have heq : x = E.z := hxy.trans (List.mem_singleton.mp hy)
    exact hnz (heq ▸ hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hAS hx
    · simpa only [List.mem_singleton.mp hx] using Hz
  · change 178 ≤ G.edges2 (E.A++[E.z]) ∧ G.edges2 (E.A++[E.z]) ≤ 180
    rw [E.hAL] at hcomp
    omega

end Colours

theorem ac2a_r14 {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)
    {R S : List (Fin 197)} (hr : R.Nodup) (hS : S.Nodup) (hSL : S.length=27)
    (hSR : S ⊆ R) (hB : (colorGraph c hs i).Bound R 3)
    (hSb : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 197), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 14 → False) :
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
    obtain ⟨ht,hI,he⟩ := b27_structure hs hb i hS hSL hSb
      (fun I hh hC hL => hK I (fun _ hx => hSR (hh hx)) hC hL)
    change TriangleFreeOn L S at ht
    change NoInd14 L S at hI
    change 338 ≤ L.edges2 S at he
    obtain ⟨D⟩ := shores27 L hS hSL ht hI he
    obtain ⟨E,hsmall⟩ := shores_small_first L D ht he
    have hEA : E.A ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
    have hEB : E.B ⊆ S := fun _ h => E.split.mem_iff.mp (by simp [h])
    have hzS : E.z ∈ S := E.split.mem_iff.mp (by simp)
    have hN := List.nodup_append.mp (E.split.nodup_iff.mpr hS)
    have hzA : E.z ∉ E.A := fun hh => hN.2.2 E.z (List.mem_append.mpr (Or.inl hh)) E.z (by simp) rfl
    have hzB : E.z ∉ E.B := fun hh => hN.2.2 E.z (List.mem_append.mpr (Or.inr hh)) E.z (by simp) rfl
    have hab : ∀ x ∈ E.A, x ∉ E.B := fun x hx hy =>
      (List.nodup_append.mp hN.1).2.2 _ hx _ hy rfl
    have mkN (P : List (Fin 197)) (hP : P.Nodup) (hPS : P ⊆ S)
        (u : Fin 197) (huS : u ∈ S) (hu : u ∉ P) : (P++[u,x,y]).Nodup := by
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
    have hcover {u v : Fin 197} (hu : u ∈ S) (hv : v ∈ S)
        (hU : u ∉ touch G [x,y] S) (hV : v ∉ touch G [x,y] S) :
        L.adj v u = false :=
      cover_for_pair G hB hSR hxI.1 hyI.1 hxI.2 hyI.2 hxy hgap hu hv hU hV
    by_cases hA : 6 ≤ (touch G [x,y] E.A).length
    · have h := hit_bound_on_sixteen hs hb i (red_clique_of_opposite G E.hA) E.hAL
        (mkN E.A E.hA.1 hEA E.z hzS hzA)
      have hd := deg_external_complement G hzA
      change G.deg E.A E.z + L.deg E.A E.z = E.A.length at hd
      change (G.deg E.A E.z : Int)+(touch G [x,y] E.A).length ≤ 16 at h
      rw [E.hAL] at hd
      omega
    · have hfull : (touch G [x,y] E.B).length = 13 := by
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
      by_cases hq : L.deg E.B E.z ≤ 9
      · have h := hit_bound_on_sixteen hs hb i (red_clique_of_opposite G E.hB) E.hBL
          (mkN E.B E.hB.1 hEB E.z hzS hzB)
        have hd := deg_external_complement G hzB
        change G.deg E.B E.z + L.deg E.B E.z = E.B.length at hd
        change (G.deg E.B E.z : Int)+(touch G [x,y] E.B).length ≤ 16 at h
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
        have h := hit_bound_on_sixteen hs hb i (red_clique_of_opposite G E.hB) E.hBL
          (mkN E.B E.hB.1 hEB w (hEA hwA) (hab w hwA))
        change (G.deg E.B w : Int)+(touch G [x,y] E.B).length ≤ 16 at h
        omega

#print axioms b27_dense14
#print axioms ac2a_r14

section Split26
variable {V : Type} [DecidableEq V] (L : Graph V)

/-- A dense triangle-free 26-vertex complement with no independent
14-set splits into 13+13 when the degree sums on its edges are ≥23. -/
theorem trianglefree26_edge_sums {S : List V} (hn : S.Nodup) (hL : S.length=26)
    (ht : TriangleFreeOn L S) (hI : NoInd14 L S) (he : 312 ≤ L.edges2 S)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, L.adj x y = true → 23 ≤ L.deg S x + L.deg S y) :
    ∃ A B : List V, L.Ind A ∧ L.Ind B ∧ A.length=13 ∧ B.length=13 ∧ A++B ~ S := by
  have up : ∀ x ∈ S, L.deg S x ≤ 13 := fun x hx => deg_at_most13 L hn ht hI hx
  have split (A : List V) (hA : L.Ind A) (hAL : A.length=13) (hAS : A ⊆ S)
      (deg : Nat) (het : L.edges2 S ≤ 26*(deg : Int))
      (hda : ∀ x ∈ A, deg ≤ L.deg S x) :
      ∃ B : List V, L.Ind B ∧ B.length=13 ∧ A++B ~ S := by
    let B := diff S A
    have hb := diff_perm hn hA.1 hAS
    have hBL : B.length=13 := by
      have h := diff_len hn hA.1 hAS
      change B.length+A.length=S.length at h
      omega
    have hcross := L.cross_ge_of_deg A S deg hda
    rw [hAL] at hcross
    have hh := edges2_partition L hb
    change L.edges2 S = L.edges2 B+L.edges2 A+2*L.cross B A at hh
    rw [edges2_ind L hA,L.cross_sym B A] at hh
    have hca : L.cross A S = L.cross A B := by
      rw [L.cross_sym A S, ← L.cross_perm_left hb A, L.cross_append_left,
        L.cross_sym B A]
      have h0 := edges2_ind L hA
      change L.cross A A = 0 at h0
      omega
    rw [hca] at hcross
    have hB0 : L.edges2 B = 0 := by
      have hh0 := L.cross_nonneg B B
      change 0 ≤ L.edges2 B at hh0
      omega
    have hB : L.Ind B := by
      refine ⟨diff_nodup hn,?_⟩
      intro x hx y hy
      cases hxy : L.adj x y
      · rfl
      · exfalso
        have h1 := deg_pos L hy hxy
        have hc := L.cross_perm_left (List.perm_cons_erase hx) B
        rw [L.cross_cons] at hc
        change L.edges2 B = _ at hc
        have hg := L.cross_nonneg (B.erase x) B
        omega
    exact ⟨B,hB,hBL,List.perm_append_comm.trans hb⟩
  by_cases ex13 : ∃ x ∈ S, L.deg S x=13
  · obtain ⟨x,hx,hxD⟩ := ex13
    let A := S.filter (L.adj x)
    let C := diff S A
    have hA := trianglefree_neighbor_ind L hn ht hx
    have hAL : A.length=13 := hxD
    have hAS : A ⊆ S := (List.filter_sublist ..).subset
    have hC := diff_perm hn hA.1 hAS
    have hCL : C.length=13 := by
      have h := diff_len hn hA.1 hAS
      change C.length+A.length=S.length at h
      omega
    have hCS : C ⊆ S := diff_sub
    by_cases ey : ∃ y ∈ A, 12 ≤ L.deg S y
    · obtain ⟨y,hyA,hyD⟩ := ey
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
      have hBd : B.length=12 ∨ B.length=13 := by
        have hh := up y hy
        change 12 ≤ B.length at hyD
        change B.length ≤ 13 at hh
        omega
      rcases hBd with hBL|hBL
      · let T := diff S (A++B)
        have hT := diff_perm hn habN hsub
        have hTL : T.length=1 := by
          have hh := diff_len hn habN hsub
          simp only [List.length_append,hAL,hBL,hL] at hh
          change T.length+25=26 at hh
          omega
        obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hTL
        have hzT : z ∈ T := by simp [hz]
        have ⟨hzS,hzAB⟩ := mem_diff.mp hzT
        have hzA : z ∉ A := fun h => hzAB (List.mem_append.mpr (Or.inl h))
        have hzB : z ∉ B := fun h => hzAB (List.mem_append.mpr (Or.inr h))
        rw [show diff S (A++B) = [z] from hz] at hT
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
            obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp
              (show 0 < (A.filter (L.adj z)).length from hza)
            obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp
              (show 0 < (B.filter (L.adj z)).length from Nat.pos_of_ne_zero h)
            obtain ⟨huA,hzu⟩ := List.mem_filter.mp hu
            obtain ⟨hwB,hzw⟩ := List.mem_filter.mp hw
            have hh (P : List V) (hPS : P ⊆ S) (hPN : P.Nodup) {v : V}
                (hv : v ∈ S) (hzv : L.adj z v=true) := trianglefree_disjoint_degrees L hPN ht hPS hzS hv hzv
            have huB := hh B hBS hB.1 (hAS huA) hzu
            have hwA := hh A hAS hA.1 (hBS hwB) hzw
            have hzD := deg_split L hp z
            have huD := deg_split L hp u
            have hwD := deg_split L hp w
            rw [L.deg_append] at hzD huD hwD
            have hzero (P : List V) (hP : L.Ind P) {v : V} (hv : v ∈ P) : L.deg P v=0 := by
              unfold Graph.deg
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro x hx
              simp [hP.2 v hv x hx]
            have h0 := hzero A hA huA
            have h1 := hzero B hB hwB
            have hdz : L.deg [z] z=0 := by simp [Graph.deg,L.loopless]
            have hd1 := List.length_filter_le (L.adj u) [z]
            have hd2 := List.length_filter_le (L.adj w) [z]
            change L.deg [z] u ≤ 1 at hd1
            change L.deg [z] w ≤ 1 at hd2
            have hzup := up z hzS
            have hpu := hpair z hzS u (hAS huA) hzu
            have hpw := hpair z hzS w (hBS hwB) hzw
            omega
        refine ⟨A,z::B,hA,L.ind_cons hB hzB (fun _ hv => deg_zero L hzb hv),
          hAL,by simp [hBL],?_⟩
        have hr : A++(z::B) ~ (z::A)++B := by simp
        exact hr.trans (by simp at hT ⊢; exact hT)
      · refine ⟨A,B,hA,hB,hAL,hBL,?_⟩
        apply (List.perm_ext_iff_of_nodup habN hn).mpr
        have hh : S ⊆ A++B := subset_of_equal_size habN hn hsub (by simp [hAL,hBL,hL])
        exact fun _ => ⟨fun h => hsub h,fun h => hh h⟩
    · have hDA : ∀ y ∈ A, L.deg S y ≤ 11 := fun y hy => by
        have hy' : ¬ 12 ≤ L.deg S y := fun h => ey ⟨y,hy,h⟩
        omega
      have hca := L.cross_perm_left hC S
      rw [L.cross_append_left] at hca
      change L.cross C S+L.cross A S=L.edges2 S at hca
      have hsa := L.cross_le_of_deg A S 11 hDA
      rw [hAL] at hsa
      have hReg : ∀ y ∈ C, L.deg S y=13 := by
        intro y hy
        let R := C.erase y
        have hRn : R ⊆ C := List.erase_sublist.subset
        have hRL : R.length=12 := by rw [show R=C.erase y from rfl,List.length_erase_of_mem hy,hCL]
        have hCr := L.cross_perm_left (List.perm_cons_erase hy) S
        rw [L.cross_cons] at hCr
        change L.cross C S = (L.deg S y : Int)+L.cross R S at hCr
        have hsr := L.cross_le_of_deg R S 13 (fun z hz => up z (hCS (hRn hz)))
        rw [hRL] at hsr
        have huy := up y (hCS hy)
        omega
      have hCi : L.Ind C := by
        refine ⟨diff_nodup hn,?_⟩
        intro y hy z hz
        cases hh : L.adj y z
        · rfl
        · exfalso
          let Y := S.filter (L.adj y)
          let Z := S.filter (L.adj z)
          have hyI := trianglefree_neighbor_ind L hn ht (hCS hy)
          have hzI := trianglefree_neighbor_ind L hn ht (hCS hz)
          have hYZ : (Y++Z).Nodup := List.nodup_append.mpr ⟨hyI.1,hzI.1,by
            intro u hu v hv heq
            subst v
            exact ht y (hCS hy) z (hCS hz) u (List.mem_filter.mp hu).1 hh
              (List.mem_filter.mp hu).2 (List.mem_filter.mp hv).2⟩
          have hSub : Y++Z ⊆ S := fun u hu => (List.mem_append.mp hu).elim
            (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
          have hLEN : (Y++Z).length=S.length := by
            simp only [List.length_append]
            change L.deg S y+L.deg S z=S.length
            rw [hReg y hy,hReg z hz,hL]
          have hAll := subset_of_equal_size hYZ hn hSub hLEN
          rcases List.mem_append.mp (hAll hx) with hxY|hxZ
          · exact (mem_diff.mp hy).2 (List.mem_filter.mpr ⟨hCS hy,
              (L.symm x y).trans (List.mem_filter.mp hxY).2⟩)
          · exact (mem_diff.mp hz).2 (List.mem_filter.mpr ⟨hCS hz,
              (L.symm x z).trans (List.mem_filter.mp hxZ).2⟩)
      exact ⟨A,C,hA,hCi,hAL,hCL,List.perm_append_comm.trans hC⟩
  · have hD : ∀ x ∈ S, L.deg S x ≤ 12 := fun x hx => by
      have hh := up x hx
      have hne : L.deg S x ≠ 13 := fun h => ex13 ⟨x,hx,h⟩
      omega
    have hTot := L.cross_le_of_deg S S 12 hD
    change L.edges2 S ≤ (S.length : Int)*12 at hTot
    rw [hL] at hTot
    have hReg : ∀ y ∈ S, L.deg S y=12 := by
      intro y hy
      let R := S.erase y
      have hRL : R.length=25 := by rw [show R=S.erase y from rfl,List.length_erase_of_mem hy,hL]
      have hE := L.cross_le_of_deg R S 12 (fun x hx => hD x (List.erase_sublist.subset hx))
      rw [hRL] at hE
      have hs := L.cross_perm_left (List.perm_cons_erase hy) S
      rw [L.cross_cons] at hs
      change L.edges2 S=(L.deg S y : Int)+L.cross R S at hs
      have h := hD y hy
      omega
    obtain ⟨A,hAS,hA,hAL⟩ := trianglefree_regular_plus_two 12 (by decide) L hn hL ht hReg
    obtain ⟨B,hB,hBL,hp⟩ := split A hA hAL hAS 12 (by omega)
      (fun x hx => Nat.le_of_eq (hReg x (hAS hx)).symm)
    exact ⟨A,B,hA,hB,hAL,hBL,hp⟩

#print axioms trianglefree26_edge_sums
end Split26

section GenericClique
variable {V : Type} [DecidableEq V] (G : Graph V)
omit [DecidableEq V] in
theorem clique_len_le13 {R C : List V} (hC : Clique G C) (hCR : C ⊆ R)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=14 → False) : C.length≤13 := by
  by_cases h : C.length≤13
  · exact h
  · let Q := C.take 14
    have hQC : Q ⊆ C := (List.take_sublist ..).subset
    exact False.elim (hK Q (fun _ hx => hCR (hQC hx))
      ⟨(List.take_sublist ..).nodup hC.1,fun x hx y hy => hC.2 x (hQC hx) y (hQC hy)⟩
      (by simp [Q,List.length_take,Nat.min_eq_left (show 14≤C.length by omega)]))
end GenericClique

section Threshold42
open EG617R13Finish
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem noB27_in_large {R T : List (Fin 197)} (hr : R.Nodup) (hlarge : 41 ≤ R.length)
    (ht : T.Nodup) (hTR : T ⊆ R)
    (hB : (colorGraph c hs i).Bound R 3) (hTb : (colorGraph c hs i).Bound T 2)
    (hK : ∀ I : List (Fin 197), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 14 → False) : T.length ≤ 26 := by
  by_cases hh : T.length ≤ 26
  · exact hh
  · exfalso
    let S := T.take 27
    have hST : S ⊆ T := (List.take_sublist ..).subset
    have hSR : S ⊆ R := fun _ h => hTR (hST h)
    have hSN : S.Nodup := (List.take_sublist ..).nodup ht
    have hSL : S.length=27 := by simp [S,List.length_take,Nat.min_eq_left (show 27 ≤ T.length by omega)]
    let U := diff R S
    have hU := ac2a_r14 hs hb i hr hSN hSL hSR hB
      ((colorGraph c hs i).bound_mono hTb hST) hK
    have hDL := diff_len hr hSN hSR
    change U.length+S.length=R.length at hDL
    let I := U.take 14
    have hIS : I ⊆ U := (List.take_sublist ..).subset
    have hIL : I.length=14 := by simp [I,List.length_take,Nat.min_eq_left (show 14 ≤ U.length by omega)]
    exact hK I (fun _ hx => (mem_diff.mp (hIS hx)).1)
      ⟨(List.take_sublist ..).nodup hU.1,fun x hx y hy => hU.2 x (hIS hx) y (hIS hy)⟩ hIL

include hb in
theorem residue_r14_degree {R : List (Fin 197)} (hr : R.Nodup) (hlarge : 41 ≤ R.length)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ I : List (Fin 197), I ⊆ R → Clique (colorGraph c hs i) I →
      I.length = 14 → False) {v : Fin 197} (hv : v ∈ R) :
    R.length ≤ (colorGraph c hs i).deg R v+27 := by
  let G := colorGraph c hs i
  let F := G.outside R [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFR : F ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hc := noB27_in_large hs hb i hr hlarge hFN hFR hB hBF hK
  have hL := (G.closed_perm R v).length_eq
  simp only [List.length_append,G.closed_length hr hv] at hL
  change G.deg R v+1+F.length=R.length at hL
  change R.length ≤ G.deg R v+27
  omega

include hb in
theorem no42_r14 {R : List (Fin 197)} (hn : R.Nodup) (hL : R.length=42)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 197), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=14 → False) : False := by
  let G := colorGraph c hs i
  have hd : ∀ x ∈ R, 15 ≤ G.deg R x := by
    intro x hx
    have h := residue_r14_degree hs hb i hn (by omega) hB hK hx
    change R.length ≤ G.deg R x + 27 at h
    omega
  have he := color_tur_cap_general hs hb i hn 3
  change G.edges2 R ≤ _ at he
  rw [hL] at he
  have hreg : ∀ x ∈ R, G.deg R x=15 := by
    intro x hx
    let T := R.erase x
    have hTL : T.length=41 := by rw [show T=R.erase x from rfl,List.length_erase_of_mem hx,hL]
    have hT := G.cross_ge_of_deg T R 15 (fun y hy => hd y (List.erase_sublist.subset hy))
    rw [hTL] at hT
    have hsum := G.cross_perm_left (List.perm_cons_erase hx) R
    rw [G.cross_cons] at hsum
    change G.edges2 R = (G.deg R x : Int)+G.cross T R at hsum
    have hl := hd x hx
    omega
  have common {x y : Fin 197} (hx : x∈R) (hy : y∈R) (hxy : x≠y)
      (h0 : G.adj x y=false) : (R.filter (fun z => G.adj x z && G.adj y z)).length ≤ 3 := by
    let Q := G.outside R [x,y]
    have ht : Q.Nodup := (List.filter_sublist ..).nodup hn
    have hQR : Q ⊆ R := fun _ h => (G.outside_mem.mp h).1
    have hbQ : G.Bound Q 1 := G.outside_bound hB (ind_pair G hxy h0) (by simpa using And.intro hx hy)
    have hq := clique_len_le13 G (bound_one_clique G ht hbQ) hQR hK
    have h := outside_pair_common G hn hx hy hxy h0
    change Q.length+2+G.deg R x+G.deg R y = _ at h
    rw [hreg x hx,hreg y hy,hL] at h
    omega
  have non : R ≠ [] := by intro hf; simp [hf] at hL
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < R.length)
  let C := G.closed R v
  let Z := G.outside R [v]
  let L := opposite G
  have hp : C++Z~R := G.closed_perm R v
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hCR : C ⊆ R := (List.filter_sublist ..).subset
  have hZR : Z ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hCL : C.length=16 := by rw [show C=G.closed R v from rfl,G.closed_length hn hv,hreg v hv]
  have hZL : Z.length=26 := by
    have h := hp.length_eq
    simp only [List.length_append,hCL,hL] at h
    omega
  have hZB : G.Bound Z 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have heC := color_tur_cap_general hs hb i hCN 1
  change G.edges2 C ≤ _ at heC
  rw [hCL] at heC
  have hxC := G.cross_ge_of_deg C R 15 (fun x hx => hd x (hCR hx))
  rw [hCL] at hxC
  have hecut := G.removed_exact R C Z hp
  have hze : G.edges2 Z ≤ 338 := by omega
  have hle : 312 ≤ L.edges2 Z := by
    have he := complement_edges G hZN
    change G.edges2 Z+L.edges2 Z=_ at he
    rw [hZL] at he
    omega
  have hInd : NoInd14 L Z := by
    intro I hsub hi hL
    exact hK I (fun _ hx => hZR (hsub hx)) (red_clique_of_opposite G hi) hL
  have hpair : ∀ x ∈ Z, ∀ y ∈ Z, L.adj x y=true → 23 ≤ L.deg Z x+L.deg Z y := by
    intro x hx y hy hxy
    have hh : x≠y ∧ G.adj x y=false := by simpa [L,opposite] using hxy
    have hC := common (hZR hx) (hZR hy) hh.1 hh.2
    have hsub : Z.filter (fun z => G.adj x z && G.adj y z) ⊆
        R.filter (fun z => G.adj x z && G.adj y z) := by
      intro z hz
      obtain ⟨hzZ,hzc⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨hZR hzZ,hzc⟩
    have hcl := ((List.filter_sublist ..).nodup hZN).length_le_of_subset hsub
    have hcount := filter_or_and Z (L.adj x) (L.adj y)
    have hZero : (Z.filter (fun z => L.adj x z && L.adj y z)).length=0 := by
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro z hz
      cases h1 : L.adj x z <;> cases h2 : L.adj y z <;> simp
      exact trianglefree_of_bound2 G hZB x hx y hy z hz hxy h1 h2
    have hComplement : (Z.filter (fun z => !(L.adj x z || L.adj y z))) =
        (Z.filter (fun z => G.adj x z && G.adj y z)) := by
      apply List.filter_congr
      intro z hz
      by_cases hzx : x=z
      · subst z; simp [G.loopless,L,opposite,Ne.symm hh.1, (G.symm y x).trans hh.2]
      · by_cases hzy : y=z
        · subst z; simp [G.loopless,L,opposite,hh.1,hh.2]
        · simp [L,opposite,hzx,hzy]
    have hf := (List.filter_append_perm (fun z => L.adj x z || L.adj y z) Z).length_eq
    simp only [List.length_append,hComplement,hZL] at hf
    change L.deg Z x+L.deg Z y = _ at hcount
    omega
  obtain ⟨A,B,hA,hBB,hAL,hBL,hAB⟩ := trianglefree26_edge_sums L hZN hZL
    (trianglefree_of_bound2 G hZB) hInd hle hpair
  have hAZ : A ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hBZ : B ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hAR : A ⊆ R := fun _ hx => hZR (hAZ hx)
  have hBR : B ⊆ R := fun _ hx => hZR (hBZ hx)
  have hdis : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    (List.nodup_append.mp (hAB.nodup_iff.mpr hZN)).2.2 _ ha _ hb rfl
  have hAk := red_clique_of_opposite G hA
  have hBk := red_clique_of_opposite G hBB
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G
    (fun hc => hK (C.take 14) (fun _ hx => hCR ((List.take_sublist ..).subset hx))
      ⟨(List.take_sublist ..).nodup hCN,
        fun u hu w hw hn => hc.2 u ((List.take_sublist ..).subset hu)
          w ((List.take_sublist ..).subset hw) hn⟩ (by simp [List.length_take,hCL])) hCN
  have hxR := hCR hx
  have hyR := hCR hy
  have hCZ : ∀ z ∈ C, z ∉ Z := fun z hz hz' =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ hz _ hz' rfl
  have ext (P : List (Fin 197)) (hP : Clique G P) (hPR : P ⊆ R) (hPL : P.length=13)
      {u : Fin 197} (huR : u ∈ R) (huP : u ∉ P) : G.deg P u ≤ 3 := by
    have hg : ∃ w ∈ P, G.adj u w=false := by
      apply Classical.byContradiction
      intro hh
      have ha : ∀ w ∈ P, G.adj u w=true := by
        intro w hw
        cases h0 : G.adj u w
        · exact False.elim (hh ⟨w,hw,h0⟩)
        · rfl
      have hk : Clique G (u::P) := by
        refine ⟨List.nodup_cons.mpr ⟨huP,hP.1⟩,?_⟩
        intro p hp q hq hn
        rcases List.mem_cons.mp hp with hpu|hp
        · rcases List.mem_cons.mp hq with hqu|hq
          · exact False.elim (hn (hpu.trans hqu.symm))
          · rw [hpu]; exact ha _ hq
        · rcases List.mem_cons.mp hq with hqu|hq
          · rw [hqu]; exact (G.symm _ _).trans (ha _ hp)
          · exact hP.2 _ hp _ hq hn
      exact hK _ (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ huR) (fun h => hPR h))
        hk (by simp [hPL])
    obtain ⟨w,hw,hw0⟩ := hg
    have hne : u≠w := fun h => huP (h ▸ hw)
    have ht := common huR (hPR hw) hne hw0
    have hsub : P.filter (G.adj u) ⊆ R.filter (fun z => G.adj u z && G.adj w z) := by
      intro z hz
      obtain ⟨hzP,huz⟩ := List.mem_filter.mp hz
      have hh : w≠z := by intro he; subst z; simp [hw0] at huz
      exact List.mem_filter.mpr ⟨hPR hzP,by simp [huz,hP.2 _ hw _ hzP hh]⟩
    have ht' := ((List.filter_sublist ..).nodup hP.1).length_le_of_subset hsub
    change G.deg P u ≤ _ at ht'
    omega
  have candidates (P : List (Fin 197)) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=13)
      (hxP : x∉P) (hyP : y∉P) : 7 ≤ (G.outside P [x,y]).length := by
    have ha := ext P hP hPR hPL hxR hxP
    have hb := ext P hP hPR hPL hyR hyP
    have h := count_dominated_le_cross G P [x,y]
    have ht := (List.filter_append_perm (fun z => [x,y].any (fun u => G.adj u z)) P).length_eq
    simp only [List.length_append] at ht
    have hF : G.outside P [x,y] = P.filter (fun z => !([x,y].any (fun u => G.adj u z))) := by
      unfold Graph.outside
      apply List.filter_congr
      intro z hz
      have hxz : z≠x := fun hh => hxP (hh ▸ hz)
      have hyz : z≠y := fun hh => hyP (hh ▸ hz)
      simp [hxz,hyz]
    rw [← hF,hPL] at ht
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h
    omega
  let A' := G.outside A [x,y]
  let B' := G.outside B [x,y]
  have hA' : 7 ≤ A'.length := candidates A hAk hAR hAL
    (fun h => hCZ x hx (hAZ h)) (fun h => hCZ y hy (hAZ h))
  have hB' : 7 ≤ B'.length := candidates B hBk hBR hBL
    (fun h => hCZ x hx (hBZ h)) (fun h => hCZ y hy (hBZ h))
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A'.length)
  have huA := (G.outside_mem.mp hu).1
  have hDs := deg_split G (diff_perm hn hAk.1 hAR) u
  have h12 := clique_deg_eq G hAk huA
  rw [hAL] at h12
  have hBsub : B' ⊆ diff R A := by
    intro z hz
    have hzB := (G.outside_mem.mp hz).1
    exact mem_diff.mpr ⟨hBR hzB,fun hh => hdis z hh hzB⟩
  have hdeg := deg_mono G ((List.filter_sublist ..).nodup hBk.1) hBsub (x := u)
  have hru := hreg u (hAR huA)
  have hw : ∃ w ∈ B', G.adj u w=false := by
    apply Classical.byContradiction
    intro hno
    have hh : ∀ z ∈ B', G.adj u z=true := by
      intro z hz
      cases h0 : G.adj u z
      · exact False.elim (hno ⟨z,hz,h0⟩)
      · rfl
    have hf : B'.filter (G.adj u) = B' := List.filter_eq_self.mpr hh
    change (B'.filter (G.adj u)).length ≤ _ at hdeg
    rw [hf] at hdeg
    omega
  obtain ⟨w,hw,huw⟩ := hw
  have hwB := (G.outside_mem.mp hw).1
  have hnuw : u≠w := fun hh => hdis u huA (hh ▸ hwB)
  have hind := G.ind_append (ind_pair G hxy hgap) (ind_pair G hnuw huw)
    (by
      intro a ha hb
      simp at hb
      rcases hb with h | h
      · exact (G.outside_mem.mp hu).2.1 (h ▸ ha)
      · exact (G.outside_mem.mp hw).2.1 (h ▸ ha))
    (by intro a ha b hb; simp at hb; rcases hb with rfl|rfl
        · exact (G.outside_mem.mp hu).2.2 a ha
        · exact (G.outside_mem.mp hw).2.2 a ha)
  have hs : [x,y]++[u,w] ⊆ R := by
    simpa using And.intro hxR (And.intro hyR (And.intro (hAR huA) (hBR hwB)))
  have hh := hB _ hs hind
  simp at hh


include hb in
theorem no_core_a4_r14 {H : List (Fin 197)} (hc : (colorGraph c hs i).MinCore 14 H 4) :
    False := by
  apply EG617Higher.r14_no_core_a4 hs hb i hc
  intro S hn hSH hB hL
  exact no42_r14 hs hb i hn hL hB (fun Q hQS hK hQL =>
    no_core_clique hs hb hc (by decide) (by decide) hK (fun _ hx => hSH (hQS hx)) hQL)

#print axioms no_core_a4_r14

#print axioms noB27_in_large
#print axioms no42_r14
end Threshold42

end EG617R14F27
