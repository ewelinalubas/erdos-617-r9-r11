import Erdos617_R13_R16_Etap35
namespace EG617R12Local
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R14F41 EG617R14F55 EG617R14F27 EG617R15 EG617SmallCases
section Clique11
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem clique11_edges {A : List V} (hA : Clique L A) (hAL : A.length=11) :
    L.edges2 A=110 := by
  have hg : ∀ x∈A,L.deg A x=10 := fun x hx => by rw [clique_deg_eq L hA hx,hAL]
  have h1 := L.cross_ge_of_deg A A 10 (fun x hx => Nat.le_of_eq (hg x hx).symm)
  have h2 := L.cross_le_of_deg A A 10 (fun x hx => Nat.le_of_eq (hg x hx))
  rw [hAL] at h1 h2
  unfold Graph.edges2
  omega
end Clique11
section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

def NoInd12 (S : List V) : Prop :=
  ∀ I : List V, I ⊆ S → L.Ind I → I.length = 12 → False

omit [DecidableEq V] in
theorem noInd12_bound {S : List V} (h : NoInd12 L S) : L.Bound S 11 := by
  intro I hsub hi
  by_cases hh : I.length ≤ 11
  · exact hh
  · let J := I.take 12
    have hJI : J ⊆ I := (List.take_sublist ..).subset
    have hj : L.Ind J := ind_restrict L hi ((List.take_sublist ..).nodup hi.1) hJI
    have hL : J.length = 12 := by
      simp [J,List.length_take,Nat.min_eq_left (show 12 ≤ I.length by omega)]
    exact False.elim (h J (fun _ hx => hsub (hJI hx)) hj hL)

omit [DecidableEq V] in
theorem deg_at_most11 {S : List V} (hn : S.Nodup) (ht : TriangleFreeOn L S)
    (h : NoInd12 L S) {x : V} (hx : x ∈ S) : L.deg S x ≤ 11 :=
  noInd12_bound L h _ ((List.filter_sublist ..).subset) (trianglefree_neighbor_ind L hn ht hx)

omit [DecidableEq V] in
theorem two_degree11 {S : List V} (hn : S.Nodup) (hL : S.length = 23)
    (ht : TriangleFreeOn L S) (hI : NoInd12 L S)
    (he : 242 ≤ L.edges2 S) :
    ∃ x ∈ S, ∃ y ∈ S, L.adj x y = true ∧ L.deg S x = 11 ∧ L.deg S y = 11 := by
  let A := S.filter fun x => decide (L.deg S x = 11)
  let B := S.filter fun x => !decide (L.deg S x = 11)
  have hp : A++B ~ S := List.filter_append_perm _ _
  have hsum := hp.length_eq
  simp only [List.length_append] at hsum
  rw [hL] at hsum
  have hDA : ∀ x ∈ A, L.deg S x ≤ 11 := fun x hx =>
    deg_at_most11 L hn ht hI (List.mem_filter.mp hx).1
  have hDB : ∀ x ∈ B, L.deg S x ≤ 10 := by
    intro x hx
    have hu := deg_at_most11 L hn ht hI (List.mem_filter.mp hx).1
    have hne : L.deg S x ≠ 11 := by simpa using (List.mem_filter.mp hx).2
    omega
  have h1 := L.cross_le_of_deg A S 11 hDA
  have h2 := L.cross_le_of_deg B S 10 hDB
  have hs := L.cross_perm_left hp S
  rw [L.cross_append_left] at hs
  change _ = L.edges2 S at hs
  have hAl : 12 ≤ A.length := by omega
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hsub : A ⊆ S := (List.filter_sublist ..).subset
  have hn₁ : ¬ L.Ind A := fun h =>
    (by omega : ¬ A.length ≤ 11) (noInd12_bound L hI A hsub h)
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

/-- Two 11-vertex independent neighborhoods of adjacent vertices, plus one
    remaining vertex. Both sets of its neighbors are nonempty. -/
structure Shores23 (S : List V) where
  A : List V
  B : List V
  z : V
  hA : L.Ind A
  hB : L.Ind B
  hAL : A.length = 11
  hBL : B.length = 11
  split : (A++B)++[z] ~ S
  h1 : 1 ≤ L.deg A z
  h2 : 1 ≤ L.deg B z

theorem shores23 {S : List V} (hn : S.Nodup) (hL : S.length = 23)
    (ht : TriangleFreeOn L S) (hI : NoInd12 L S)
    (he : 242 ≤ L.edges2 S) : Nonempty (Shores23 L S) := by
  obtain ⟨x,hx,y,hy,hxy,hxd,hyd⟩ := two_degree11 L hn hL ht hI he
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
  have hAL : A.length = 11 := hxd
  have hBL : B.length = 11 := hyd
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
    the exact edge budget for the 23-vertex case. -/
theorem shore_cross_budget {S : List V} (D : Shores23 L S)
    (ht : TriangleFreeOn L S) :
    L.cross D.A D.B + (L.deg D.A D.z : Int)*(L.deg D.B D.z : Int) ≤ 121 := by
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
      (A'.length : Int)*B.length+(A'.length : Int)*B'.length=121 := by
    have ha : (A.length : Int)+A'.length=11 := by omega
    have hb : (B.length : Int)+B'.length=11 := by omega
    calc _ = ((A.length : Int)+A'.length)*((B.length : Int)+B'.length) := by grind
      _ = 121 := by rw [ha,hb]; decide
  change L.cross D.A D.B + (A.length : Int)*B.length ≤ 121
  omega

omit [DecidableEq V] in
theorem shore_total_edges {S : List V} (D : Shores23 L S) :
    L.edges2 S = 2*(L.cross D.A D.B + L.deg D.A D.z + L.deg D.B D.z) := by
  have he := edges2_partition L D.split
  have hab := edges2_partition L (List.Perm.refl (D.A++D.B))
  rw [edges2_ind L D.hA, edges2_ind L D.hB] at hab
  rw [L.deg_self_single, hab, L.deg_singleton, L.deg_append] at he
  omega

omit [DecidableEq V] in
theorem shore_missing_at_most_one_extra {S : List V} (D : Shores23 L S)
    (ht : TriangleFreeOn L S) (he : 242 ≤ L.edges2 S) :
    0 ≤ (121-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ∧
    (121-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ≤ 1 := by
  have h := shore_cross_budget L D ht
  have hsum := shore_total_edges L D
  have hp := Int.mul_nonneg (a := (L.deg D.A D.z : Int)-1)
    (b := (L.deg D.B D.z : Int)-1)
    (show 0 ≤ (L.deg D.A D.z : Int)-1 from by have := D.h1; omega)
    (show 0 ≤ (L.deg D.B D.z : Int)-1 from by have := D.h2; omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hp
  omega

def Shores23.swap {S : List V} (D : Shores23 L S) : Shores23 L S :=
  ⟨D.B,D.A,D.z,D.hB,D.hA,D.hBL,D.hAL,
    (List.Perm.append_right [D.z] List.perm_append_comm).trans D.split,D.h2,D.h1⟩

omit [DecidableEq V] in
theorem shores_small_first {S : List V} (D : Shores23 L S) (ht : TriangleFreeOn L S)
    (he : 242 ≤ L.edges2 S) : ∃ T : Shores23 L S, L.deg T.A T.z ≤ 2 := by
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

theorem shore_no_two_extra {S : List V} (D : Shores23 L S)
    (ht : TriangleFreeOn L S) (he : 242 ≤ L.edges2 S)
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
  have hR : R.length=10 := by rw [show R=D.B.erase b by rfl,List.length_erase_of_mem hb,D.hBL]
  have h2 := cross_le_size L R A'
  rw [hR] at h2
  have hcol : L.cross A' D.B = (L.deg A' b : Int)+L.cross R A' := by
    rw [L.cross_sym A' D.B, L.cross_perm_left (List.perm_cons_erase hb) A',L.cross_cons]
  have hcol' : L.cross A' D.B ≤ 11*(A'.length : Int)-2 := by omega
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
      11*(A'.length : Int)=121 := by
    have ha : (A.length : Int)+A'.length=11 := by omega
    have hb' : (B.length : Int)+B'.length=11 := by omega
    calc _ = (A.length : Int)*((B.length : Int)+B'.length)+11*(A'.length : Int) := by grind
      _ = 11*((A.length : Int)+A'.length) := by rw [hb']; grind
      _ = 121 := by rw [ha]; decide
  have hQ := shore_missing_at_most_one_extra L D ht he
  change _ ∧ (121-L.cross D.A D.B) - (A.length : Int)*(B.length : Int) ≤ 1 at hQ
  omega

end Generic



section Colours
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)

include hb in
theorem b23_structure {S : List (Fin 145)} (hn : S.Nodup) (hS : S.length=23)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 145), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 12 → False) :
    let G := colorGraph c hs i
    let L := opposite G
    TriangleFreeOn L S ∧ NoInd12 L S ∧ 242 ≤ L.edges2 S := by
  let G := colorGraph c hs i
  let L := opposite G
  have ht : TriangleFreeOn L S := trianglefree_of_bound2 G hB
  have hI : NoInd12 L S := by
    intro I hsub hi hL
    exact hK I hsub (red_clique_of_opposite G hi) hL
  have he := color_tur_cap_general hs hb i hn 1
  change G.edges2 S ≤ _ at he
  rw [hS] at he
  have hcomp := complement_edges G hn
  change G.edges2 S + L.edges2 S = _ at hcomp
  rw [hS] at hcomp
  change TriangleFreeOn L S ∧ NoInd12 L S ∧ 242 ≤ L.edges2 S
  exact ⟨ht,hI,by omega⟩


include hb in
/-- A 23-point set with red independence number at most two includes 12
vertices inducing 64 or 65 red edges. Uses two adjacent maximum-degree
vertices in the complement, not a shortest odd cycle. -/
theorem b23_dense12 {S : List (Fin 145)} (hn : S.Nodup) (hS : S.length=23)
    (hB : (colorGraph c hs i).Bound S 2)
    (hK : ∀ I : List (Fin 145), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 12 → False) :
    ∃ U : List (Fin 145), U.Nodup ∧ U ⊆ S ∧ U.length=12 ∧
      128 ≤ (colorGraph c hs i).edges2 U ∧ (colorGraph c hs i).edges2 U ≤ 130 := by
  let G := colorGraph c hs i
  let L := opposite G
  obtain ⟨ht,hI,he⟩ := b23_structure hs hb i hn hS hB hK
  change TriangleFreeOn L S at ht
  change NoInd12 L S at hI
  change 242 ≤ L.edges2 S at he
  obtain ⟨D⟩ := shores23 L hn hS ht hI he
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
  have hc := clique11_edges G hcl E.hAL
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
  · change 128 ≤ G.edges2 (E.A++[E.z]) ∧ G.edges2 (E.A++[E.z]) ≤ 130
    rw [E.hAL] at hcomp
    omega

end Colours
def K2 (G : Graph (Fin 145)) (S : List (Fin 145)) : Prop :=
  ∀ U : List (Fin 145), U.Nodup → U⊆S → U.length=12 → G.edges2 U≤126

theorem k2_mono {G : Graph (Fin 145)} {S T : List (Fin 145)}
    (hK : K2 G S) (hTS : T⊆S) : K2 G T :=
  fun U hn hUT hL => hK U hn (fun _ hz => hTS (hUT hz)) hL

theorem no_clique12_of_K2 {G : Graph (Fin 145)} {S U : List (Fin 145)}
    (hK : K2 G S) (hUS : U⊆S) (hU : Clique G U) (hUL : U.length=12) : False := by
  have hh := hK U hU.1 hUS hUL
  have h1 := G.cross_ge_of_deg U U 11 (fun z hz => by rw [clique_deg_eq G hU hz,hUL]; decide)
  change (U.length : Int)*11≤G.edges2 U at h1
  rw [hUL] at h1
  omega

section Colour
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem k2_bound_two {S : List (Fin 145)} (hn : S.Nodup)
    (hK : K2 G S) (hB : (colorGraph c hs i).Bound S 2) : S.length≤22 := by
  apply Classical.byContradiction
  intro h
  let T := S.take 23
  have hTS : T⊆S := (List.take_sublist ..).subset
  have hTn : T.Nodup := (List.take_sublist ..).nodup hn
  have hTL : T.length=23 := by simp [T,List.length_take,Nat.min_eq_left (show 23≤S.length by omega)]
  obtain ⟨U,hUn,hUT,hUL,he,_⟩ := b23_dense12 hs hb i hTn hTL ((colorGraph c hs i).bound_mono hB hTS)
    (fun I hi hI hl => no_clique12_of_K2 hK (fun _ hz => hTS (hi hz)) hI hl)
  have hh := hK U hUn (fun _ hz => hTS (hUT hz)) hUL
  omega

include hb in
theorem k2_bound_three_min_degree {S : List (Fin 145)} (hn : S.Nodup)
    (hK : K2 G S) (hB : (colorGraph c hs i).Bound S 3) {v : Fin 145} (hv : v∈S) :
    S.length≤(colorGraph c hs i).deg S v+23 := by
  let L := G
  let U := L.outside S [v]
  have hsU : U⊆S := fun _ hz => (L.outside_mem.mp hz).1
  have hUb : L.Bound U 2 := L.outside_bound hB (L.ind_single v) (by simpa using hv)
  have hUl := k2_bound_two hs hb i ((List.filter_sublist ..).nodup hn) (k2_mono hK hsU) hUb
  have hp := (L.closed_perm S v).length_eq
  simp only [List.length_append,L.closed_length hn hv] at hp
  change (L.deg S v+1)+U.length=S.length at hp
  change U.length≤22 at hUl
  change S.length≤L.deg S v+23
  omega

end Colour
#print axioms k2_bound_two
#print axioms k2_bound_three_min_degree
open EG617R14Boundary EG617R14End EG617R14Terminal EG617Regular6
section PrivateClique
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem leafBlock_exact_length {H I : List V} (hn : H.Nodup) {x : V}
    (hd : G.deg H x = 13) :
    (leafBlock G H I x).length + G.deg (shared G H I) x = 14 := by
  let N := H.filter (G.adj x)
  let D := shared G H I
  let A := N.filter (fun z => D.contains z)
  let B := diff N D
  have hnN : N.Nodup := (List.filter_sublist ..).nodup hn
  have hnD : D.Nodup := (List.filter_sublist ..).nodup (diff_nodup hn)
  have heq : A ~ D.filter (G.adj x) := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hnN)
      ((List.filter_sublist ..).nodup hnD)).mpr ?_
    intro z
    constructor
    · intro hz
      have ⟨hzN,hzD⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hzD,(List.mem_filter.mp hzN).2⟩
    · intro hz
      have ⟨hzD,hzA⟩ := List.mem_filter.mp hz
      have hzH := ((mem_shared G).mp hzD).1
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hzH,hzA⟩,
        List.contains_iff_mem.mpr hzD⟩
  have hA := heq.length_eq
  change A.length = G.deg D x at hA
  have hAB := (List.filter_append_perm (fun z => D.contains z) N).length_eq
  simp only [List.length_append] at hAB
  change A.length+B.length=G.deg H x at hAB
  change B.length+1+G.deg D x=14
  omega

theorem leafBlock_properties3 {H I : List V} (hn : H.Nodup)
    (hi : G.Ind I) (hIS : I ⊆ H) (hB : G.Bound H 3) (hL : I.length = 3)
    {x : V} (hx : x ∈ I) :
    Clique G (leafBlock G H I x) ∧ leafBlock G H I x ⊆ H ∧
      ∀ z ∈ leafBlock G H I x, ∀ y ∈ I, y ≠ x → G.adj y z = false := by
  let N := diff (H.filter (G.adj x)) (shared G H I)
  have hNH : N ⊆ H := fun _ hz => (List.mem_filter.mp (mem_diff.mp hz).1).1
  have hxN : x ∉ N := fun hxN => by
    have hh := (List.mem_filter.mp (mem_diff.mp hxN).1).2
    simp [G.loopless] at hh
  have hNN : N.Nodup := diff_nodup ((List.filter_sublist ..).nodup hn)
  have hnoj : ∀ z ∈ N, z ∉ I := by
    intro z hz hzi
    have ht := (List.mem_filter.mp (mem_diff.mp hz).1).2
    have hf := hi.2 x hx z hzi
    simp_all
  have hfalse : ∀ z ∈ N, ∀ y ∈ I, y ≠ x → G.adj y z = false := by
    intro z hz y hy hne
    exact unique_degree G H I hi hx (hNH hz) (List.mem_filter.mp (mem_diff.mp hz).1).2
      (mem_diff.mp hz).2 hy hne
  have hKN : ∀ u ∈ N, ∀ w ∈ N, u ≠ w → G.adj u w = true := by
    intro u hu w hw hne
    cases hed : G.adj u w
    · exfalso
      let J := I.erase x
      have hIJ : G.Ind J := ind_erase G hi x
      have hpair := ind_pair G hne hed
      have hin : G.Ind ([u,w]++J) := G.ind_append hpair hIJ
        (fun z hz hza => by
          have hs : z ∉ I := by
            simp at hz
            rcases hz with h|h
            · exact h ▸ hnoj u hu
            · exact h ▸ hnoj w hw
          exact hs (List.erase_sublist.subset hza))
        (fun z hz y hy => by
          have hyI : y ∈ I := List.erase_sublist.subset hy
          have hyx : y ≠ x := fun he => hi.1.not_mem_erase (he ▸ hy)
          simp at hz
          rcases hz with h|h
          · rw [h]; exact (G.symm _ _).trans (hfalse u hu y hyI hyx)
          · rw [h]; exact (G.symm _ _).trans (hfalse w hw y hyI hyx))
      have hsub : [u,w]++J ⊆ H := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · simp at hz
          rcases hz with h|h
          · exact h ▸ hNH hu
          · exact h ▸ hNH hw
        · exact hIS (List.erase_sublist.subset hz)
      have hh := hB _ hsub hin
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      change 2 + (I.erase x).length ≤ 3 at hh
      rw [List.length_erase_of_mem hx,hL] at hh
      omega
    · rfl
  change Clique G (x::N) ∧ (x::N) ⊆ H ∧ _
  refine ⟨⟨List.nodup_cons.mpr ⟨hxN,hNN⟩,?_⟩,?_,?_⟩
  · intro u hu w hw hne
    rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hw with hw | hw
    · exact False.elim (hne (hu.trans hw.symm))
    · rw [hu]; exact (List.mem_filter.mp (mem_diff.mp hw).1).2
    · rw [hw]; exact (G.symm _ _).trans (List.mem_filter.mp (mem_diff.mp hu).1).2
    · exact hKN u hu w hw hne
  · intro u hu
    exact (List.mem_cons.mp hu).elim (fun h => h ▸ hIS hx) (fun h => hNH h)
  · intro z hz y hy hne
    change z ∈ x::N at hz
    rcases List.mem_cons.mp hz with h|h
    · rw [h]; exact hi.2 y hy x hx
    · exact hfalse z h y hy hne

end PrivateClique
section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem private_clique36 {H I : List V} (hn : H.Nodup) (hHL : H.length=36)
    (hb : G.Bound H 3) (hi : G.Ind I) (hIS : I ⊆ H) (hL : I.length = 3)
    (hd : ∀ x ∈ H, G.deg H x = 13) :
    ∃ B : List V, B⊆H ∧ Clique G B ∧ 10≤B.length := by
  let U := diff H I
  let D := shared G H I
  let V' := diff U D
  have hU : U.length = 33 := by
    have h := diff_len hn hi.1 hIS
    change U.length+I.length=H.length at h
    omega
  have hun : U.Nodup := diff_nodup hn
  have hdn : D.Nodup := (List.filter_sublist ..).nodup hun
  have hdU : D ⊆ U := (List.filter_sublist ..).subset
  have hhp : V'++D ~ U := diff_perm hun hdn hdU
  have hlen := hhp.length_eq
  simp only [List.length_append] at hlen
  have hpos : ∀ z ∈ U, 1 ≤ G.deg I z := by
    intro z hz
    by_cases hz' : G.deg I z = 0
    · have hInfo := mem_diff.mp hz
      have hi' := G.ind_cons hi hInfo.2 (fun _ hx => deg_zero G hz' hx)
      have hs : z::I ⊆ H := by
        intro w hw
        exact (List.mem_cons.mp hw).elim (fun h => h ▸ hInfo.1) (fun h => hIS h)
      have h := hb _ hs hi'
      simp only [List.length_cons] at h
      omega
    · omega
  have heI : G.edges2 I = 0 := edges2_ind G hi
  have eIH : G.cross I H = 39 := by
    have hlo := G.cross_ge_of_deg I H 13 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    have hup := G.cross_le_of_deg I H 13 (fun z hz => by rw [hd z (hIS hz)]; exact Nat.le_refl _)
    rw [hL] at hlo hup
    omega
  have eUI : G.cross U I = 39 := by
    have hp : U++I ~ H := diff_perm hn hi.1 hIS
    rw [G.cross_sym I H, ← G.cross_perm_left hp I, G.cross_append_left] at eIH
    change G.cross U I + G.edges2 I = 39 at eIH
    omega
  have eU : G.cross V' I + G.cross D I = 39 := by
    rw [← G.cross_append_left, G.cross_perm_left hhp I, eUI]
  have hA := G.cross_ge_of_deg V' I 1 (fun z hz => hpos z (mem_diff.mp hz).1)
  have hB := G.cross_ge_of_deg D I 2 (fun z hz => ((mem_shared G).mp hz).2.2)
  have hD : G.cross I D ≤ 12 := by
    rw [G.cross_sym I D]
    omega
  have hx : ∃ x∈I,G.deg D x≤4 := by
    apply Classical.byContradiction
    intro hno
    have hh := G.cross_ge_of_deg I D 5 (fun x hx => by
      have hh : ¬G.deg D x≤4 := fun h => hno ⟨x,hx,h⟩
      omega)
    rw [hL] at hh
    omega
  obtain ⟨x,hx,hxd⟩ := hx
  obtain ⟨hC,hCH,_⟩ := leafBlock_properties3 G hn hi hIS hb hL hx
  have hh := leafBlock_exact_length G hn (I:=I) (hd x (hIS hx))
  change (leafBlock G H I x).length+G.deg D x=14 at hh
  exact ⟨_,hCH,hC,by omega⟩
end Generic
section
variable {V : Type} [DecidableEq V] (L : Graph V)
omit [DecidableEq V] in
theorem clique_neighbour_common {S R : List V} (hR : Clique L R) (hRS : R⊆S)
    {x y : V} (hy : y∈R) (hxy : L.adj x y=false) :
    L.deg R x ≤ (S.filter (fun z => L.adj x z && L.adj y z)).length := by
  have hsub : R.filter (L.adj x)⊆S.filter (fun z => L.adj x z && L.adj y z) := by
    intro z hz
    obtain ⟨hzR,hxz⟩ := List.mem_filter.mp hz
    have hne : y≠z := by intro e; subst z; rw [hxy] at hxz; contradiction
    exact List.mem_filter.mpr ⟨hRS hzR,by simp [hxz,hR.2 _ hy _ hzR hne]⟩
  exact ((List.filter_sublist ..).nodup hR.1).length_le_of_subset hsub
end
section End
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem clique_len_le11_k2 {S B : List (Fin 145)} (hK : K2 G S)
    (hB : Clique G B) (hBS : B⊆S) : B.length≤11 := by
  by_cases h : B.length≤11
  · exact h
  · let Q := B.take 12
    have hQB : Q⊆B := (List.take_sublist ..).subset
    exact False.elim (no_clique12_of_K2 hK (fun _ hz => hBS (hQB hz))
      ⟨(List.take_sublist ..).nodup hB.1,fun x hx y hy => hB.2 x (hQB hx) y (hQB hy)⟩
      (by simp [Q,List.length_take,Nat.min_eq_left (show 12≤B.length by omega)]))

include hb in
theorem k2_bound_three {S : List (Fin 145)} (hn : S.Nodup)
    (hK : K2 G S) (hB : (colorGraph c hs i).Bound S 3) : S.length≤35 := by
  let L := G
  apply Classical.byContradiction
  intro hbig
  let T := S.take 36
  have hTS : T⊆S := (List.take_sublist ..).subset
  have ht := (List.take_sublist (i:=36) (l:=S)).nodup hn
  change T.Nodup at ht
  have hTL : T.length=36 := by simp [T,List.length_take,Nat.min_eq_left (show 36≤S.length by omega)]
  have hKT := k2_mono hK hTS
  have hBT := L.bound_mono hB hTS
  have hmin : ∀ z∈T,13≤L.deg T z := by
    intro z hz
    have hh := k2_bound_three_min_degree hs hb i ht hKT hBT hz
    change T.length≤L.deg T z+23 at hh
    omega
  have hcap := color_tur_cap_general hs hb i ht 3
  change L.edges2 T≤_ at hcap
  rw [hTL] at hcap
  have hdeg : ∀ z∈T,L.deg T z=13 := by
    intro z hz
    have h1 := hmin z hz
    have h2 := L.cross_ge_of_deg (T.erase z) T 13 (fun w hw => hmin w (List.erase_sublist.subset hw))
    rw [List.length_erase_of_mem hz,hTL] at h2
    have h3 := L.cross_perm_left (List.perm_cons_erase hz) T
    rw [Graph.cross_cons] at h3
    change L.edges2 T = _ at h3
    omega
  have hI : ¬L.Bound T (3-1) := fun h => by
    have hh := k2_bound_two hs hb i ht hKT h
    omega
  obtain ⟨I,hIT,hi,hIL⟩ := exact_ind L hI (by decide)
  obtain ⟨A,hAT,hA,hAL⟩ := private_clique36 L ht hTL hBT hi hIT hIL hdeg
  have hmax : ∃ B : List (Fin 145), B⊆T ∧ Clique L B ∧ 10≤B.length ∧
        ∀ Q : List (Fin 145), Q⊆T → Clique L Q → Q.length≤B.length := by
    by_cases h : ∃ B : List (Fin 145), B⊆T ∧ Clique L B ∧ B.length=11
    · obtain ⟨B,hBT',hB',hBL⟩ := h
      exact ⟨B,hBT',hB',by omega,fun Q hQT hQ => by
        have h1 := clique_len_le11_k2 hs i hKT hQ hQT
        omega⟩
    · refine ⟨A,hAT,hA,hAL,fun Q hQT hQ => ?_⟩
      have hh := clique_len_le11_k2 hs i hKT hQ hQT
      have hh' : Q.length≠11 := fun e => h ⟨Q,hQT,hQ,e⟩
      omega
  obtain ⟨B,hBT',hB',hBL,hmax⟩ := hmax
  have hBhi := clique_len_le11_k2 hs i hKT hB' hBT'
  let R := diff T B
  have hRn : R.Nodup := diff_nodup ht
  have hRT : R⊆T := diff_sub
  have hRL := diff_len ht hB'.1 hBT'
  change R.length+B.length=T.length at hRL
  have hJ : ¬L.Bound R (3-1) := fun h => by
    have hh := k2_bound_two hs hb i hRn (k2_mono hKT hRT) h
    omega
  obtain ⟨J,hJR,hj,hJL⟩ := exact_ind L hJ (by decide)
  have contact : ∀ x∈R,L.deg B x≤3 := by
    intro x hx
    obtain ⟨hxT,hxB⟩ := mem_diff.mp hx
    have ext : ∃ y∈B,L.adj x y=false := by
      apply Classical.byContradiction
      intro hno
      have ha : ∀ y∈B,L.adj x y=true := by
        intro y hy
        cases hh : L.adj x y
        · exact False.elim (hno ⟨y,hy,hh⟩)
        · rfl
      have hcl : Clique L (x::B) := by
        refine ⟨List.nodup_cons.mpr ⟨hxB,hB'.1⟩,?_⟩
        intro u hu v hv hne
        rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
        · exact False.elim (hne (hu.trans hv.symm))
        · rw [hu]; exact ha _ hv
        · rw [hv]; exact (L.symm _ _).trans (ha _ hu)
        · exact hB'.2 _ hu _ hv hne
      have h := hmax _ (show x::B⊆T from fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hxT)
        (fun h => hBT' h)) hcl
      simp at h
      omega
    obtain ⟨y,hy,hy0⟩ := ext
    have hne : x≠y := fun e => hxB (e ▸ hy)
    let W := L.outside T [x,y]
    have hWT : W⊆T := fun _ hz => (L.outside_mem.mp hz).1
    have hbW := L.outside_bound hBT (ind_pair L hne hy0) (by simpa using And.intro hxT (hBT' hy))
    have hcW := bound_one_clique L ((List.filter_sublist ..).nodup ht) hbW
    have hlW := clique_len_le11_k2 hs i hKT hcW hWT
    have hcount := EG617R13Finish.outside_pair_common L ht hxT (hBT' hy) hne hy0
    change W.length+2+L.deg T x+L.deg T y=T.length+(T.filter (fun z => L.adj x z && L.adj y z)).length at hcount
    have hcnt := EG617R12Local.clique_neighbour_common L hB' hBT' hy hy0
    have hdx := hdeg x hxT
    have hdy := hdeg y (hBT' hy)
    rw [hTL,hdx,hdy] at hcount
    change W.length≤11 at hlW
    omega
  have hcut := L.cross_le_of_deg J B 3 (fun x hx => contact x (hJR hx))
  rw [hJL] at hcut
  have hdis : ∀ x∈B,x∉J := fun x hx h => (mem_diff.mp (hJR h)).2 hx
  have hh := outside_shore_lower L hdis
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(L.outside B J).length)
  obtain ⟨hvB,hvJ,hAdj⟩ := L.outside_mem.mp hv
  have h := hBT (v::J) (fun _ hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hBT' hvB) (fun e => hRT (hJR e)))
    (L.ind_cons hj hvJ (fun x hx => (L.symm _ _).trans (hAdj x hx)))
  simp [hJL] at h

end End
#print axioms k2_bound_three
section Parents
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

def NoRed12 (L : Graph (Fin 145)) (R : List (Fin 145)) : Prop :=
  ∀ C : List (Fin 145), C⊆R → Clique L C → C.length=12 → False

include hb in
theorem no_red37 {R : List (Fin 145)} (hn : R.Nodup) (hL : R.length=37)
    (hB : (colorGraph c hs i).Bound R 3) (hK : NoRed12 G R) : False := by
  let L := G
  have hd : ∀ z∈R,13≤L.deg R z := by
    intro z hz
    have hh := deg_lower_r12 hs hb i hn hB hK hz
    change R.length≤L.deg R z+24 at hh
    omega
  have h1 := L.cross_ge_of_deg R R 13 hd
  change (R.length : Int)*13≤L.edges2 R at h1
  have h2 := color_tur_cap_general hs hb i hn 3
  change L.edges2 R≤_ at h2
  rw [hL] at h1 h2
  omega

include hb in
theorem r49_k2 {R : List (Fin 145)} (hn : R.Nodup) (hL : R.length=49)
    (hB : (colorGraph c hs i).Bound R 4) (hK : NoRed12 G R) : K2 G R := by
  let L := G
  intro U hu hUR hUL
  have hE := L.edges2_even U
  apply Classical.byContradiction
  intro hlow
  have he : 128≤L.edges2 U := by change ¬L.edges2 U≤126 at hlow; omega
  have hD := dense12_remainder hs hb i hu hUR hUL he (show 4≤5 by decide) hB
  have hl := diff_len hn hu hUR
  have hL' : (diff R U).length=37 := by omega
  exact no_red37 hs hb i (diff_nodup hn) hL' hD (fun J hj hcl hJL => hK J (fun _ hz => (mem_diff.mp (hj hz)).1) hcl hJL)

include hb in
theorem r49_reduce_centres {R : List (Fin 145)} (hn : R.Nodup) (hL : R.length=49)
    (hB : (colorGraph c hs i).Bound R 4) (hK : NoRed12 G R) :
    K2 G R ∧ (∀ z∈R,13≤(colorGraph c hs i).deg R z) ∧ (∃ z∈R,(colorGraph c hs i).deg R z=13) ∧
      ∀ x∈R,∀ y∈R,x≠y → (colorGraph c hs i).adj x y=false → ((colorGraph c hs i).outside R [x,y]).length≤22 := by
  let L := G
  have hK2 := r49_k2 hs hb i hn hL hB hK
  have h1 : ∀ z∈R,13≤L.deg R z := by
    intro z hz
    let T := L.outside R [z]
    have hTS : T⊆R := fun _ h => (L.outside_mem.mp h).1
    have ht : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTb : L.Bound T 3 := L.outside_bound hB (L.ind_single z) (by simpa using hz)
    have hl := k2_bound_three hs hb i (show T.Nodup from ht) (k2_mono hK2 hTS) hTb
    have hp := (L.closed_perm R z).length_eq
    simp only [List.length_append,L.closed_length hn hz] at hp
    change L.deg R z+1+T.length=R.length at hp
    omega
  have h2 : ∃ z∈R,L.deg R z=13 := by
    apply Classical.byContradiction
    intro h
    have hsum := L.cross_ge_of_deg R R 14 (fun z hz => by
      have hh := h1 z hz
      have hh' : L.deg R z≠13 := fun e => h ⟨z,hz,e⟩
      omega)
    change (R.length : Int)*14≤L.edges2 R at hsum
    have hcap := color_tur_cap_general hs hb i hn 4
    change L.edges2 R≤_ at hcap
    rw [hL] at hsum hcap
    omega
  refine ⟨hK2,h1,h2,?_⟩
  intro x hx y hy hne h0
  let T := L.outside R [x,y]
  have hTS : T⊆R := fun _ h => (L.outside_mem.mp h).1
  have ht : T.Nodup := (List.filter_sublist ..).nodup hn
  have hTb : L.Bound T 2 := L.outside_bound hB (ind_pair L hne h0) (by simpa using And.intro hx hy)
  exact k2_bound_two hs hb i (show T.Nodup from ht) (k2_mono hK2 hTS) hTb

end Parents
#print axioms r49_reduce_centres
end EG617R12Local
