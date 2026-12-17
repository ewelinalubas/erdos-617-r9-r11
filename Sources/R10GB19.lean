import R10Near
import Erdos617_R13_R16_Etap21

namespace EG617R10
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
set_option autoImplicit false
set_option maxHeartbeats 0

section GB
variable {V : Type} [DecidableEq V] (L : Graph V)

/- Alternative to the shortest odd cycle proof of GB §2. We specialize
the existing Etap21 two-shore argument: the degree sum forces at least
ten degree-nine vertices, hence two such adjacent vertices. -/
def gb_NoInd10 (S : List V) : Prop :=
  ∀ I : List V, I ⊆ S → L.Ind I → I.length = 10 → False

omit [DecidableEq V] in
theorem gb_noInd10_bound {S : List V} (h : gb_NoInd10 L S) : L.Bound S 9 := by
  intro I hsub hi
  by_cases hh : I.length ≤ 9
  · exact hh
  · let J := I.take 10
    have hJI : J ⊆ I := (List.take_sublist ..).subset
    have hj : L.Ind J := ind_restrict L hi ((List.take_sublist ..).nodup hi.1) hJI
    have hL : J.length = 10 := by
      simp [J,List.length_take,Nat.min_eq_left (show 10 ≤ I.length by omega)]
    exact False.elim (h J (fun _ hx => hsub (hJI hx)) hj hL)

omit [DecidableEq V] in
theorem gb_deg_at_most9 {S : List V} (hn : S.Nodup) (ht : TriangleFreeOn L S)
    (h : gb_NoInd10 L S) {x : V} (hx : x ∈ S) : L.deg S x ≤ 9 :=
  gb_noInd10_bound L h _ ((List.filter_sublist ..).subset) (trianglefree_neighbor_ind L hn ht hx)

omit [DecidableEq V] in
theorem gb_two_degree9 {S : List V} (hn : S.Nodup) (hL : S.length = 19)
    (ht : TriangleFreeOn L S) (hI : gb_NoInd10 L S)
    (he : 162 ≤ L.edges2 S) :
    ∃ x ∈ S, ∃ y ∈ S, L.adj x y = true ∧ L.deg S x = 9 ∧ L.deg S y = 9 := by
  let A := S.filter fun x => decide (L.deg S x = 9)
  let B := S.filter fun x => !decide (L.deg S x = 9)
  have hp : A++B ~ S := List.filter_append_perm _ _
  have hsum := hp.length_eq
  simp only [List.length_append] at hsum
  rw [hL] at hsum
  have hDA : ∀ x ∈ A, L.deg S x ≤ 9 := fun x hx =>
    gb_deg_at_most9 L hn ht hI (List.mem_filter.mp hx).1
  have hDB : ∀ x ∈ B, L.deg S x ≤ 8 := by
    intro x hx
    have hu := gb_deg_at_most9 L hn ht hI (List.mem_filter.mp hx).1
    have hne : L.deg S x ≠ 9 := by simpa using (List.mem_filter.mp hx).2
    omega
  have h1 := L.cross_le_of_deg A S 9 hDA
  have h2 := L.cross_le_of_deg B S 8 hDB
  have hs := L.cross_perm_left hp S
  rw [L.cross_append_left] at hs
  change _ = L.edges2 S at hs
  have hAl : 10 ≤ A.length := by omega
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hsub : A ⊆ S := (List.filter_sublist ..).subset
  have hn₁ : ¬ L.Ind A := fun h =>
    (by omega : ¬ A.length ≤ 9) (gb_noInd10_bound L hI A hsub h)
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

/-- Two 9-vertex independent neighborhoods of adjacent vertices, plus one
    remaining vertex. Both sets of its neighbors are nonempty. -/
structure gb_Shores19 (S : List V) where
  A : List V
  B : List V
  z : V
  hA : L.Ind A
  hB : L.Ind B
  hAL : A.length = 9
  hBL : B.length = 9
  split : (A++B)++[z] ~ S
  h1 : 1 ≤ L.deg A z
  h2 : 1 ≤ L.deg B z

theorem gb_shores19 {S : List V} (hn : S.Nodup) (hL : S.length = 19)
    (ht : TriangleFreeOn L S) (hI : gb_NoInd10 L S)
    (he : 162 ≤ L.edges2 S) : Nonempty (gb_Shores19 L S) := by
  obtain ⟨x,hx,y,hy,hxy,hxd,hyd⟩ := gb_two_degree9 L hn hL ht hI he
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
  have hAL : A.length = 9 := hxd
  have hBL : B.length = 9 := hyd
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
theorem gb_shore_cross_budget {S : List V} (D : gb_Shores19 L S)
    (ht : TriangleFreeOn L S) :
    L.cross D.A D.B + (L.deg D.A D.z : Int)*(L.deg D.B D.z : Int) ≤ 81 := by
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
      (A'.length : Int)*B.length+(A'.length : Int)*B'.length=81 := by
    have ha : (A.length : Int)+A'.length=9 := by omega
    have hb : (B.length : Int)+B'.length=9 := by omega
    calc _ = ((A.length : Int)+A'.length)*((B.length : Int)+B'.length) := by grind
      _ = 81 := by rw [ha,hb]; decide
  change L.cross D.A D.B + (A.length : Int)*B.length ≤ 81
  omega

omit [DecidableEq V] in
theorem gb_shore_total_edges {S : List V} (D : gb_Shores19 L S) :
    L.edges2 S = 2*(L.cross D.A D.B + L.deg D.A D.z + L.deg D.B D.z) := by
  have he := edges2_partition L D.split
  have hab := edges2_partition L (List.Perm.refl (D.A++D.B))
  rw [edges2_ind L D.hA, edges2_ind L D.hB] at hab
  rw [L.deg_self_single, hab, L.deg_singleton, L.deg_append] at he
  omega

omit [DecidableEq V] in
theorem gb_shore_missing_at_most_one_extra {S : List V} (D : gb_Shores19 L S)
    (ht : TriangleFreeOn L S) (he : 162 ≤ L.edges2 S) :
    0 ≤ (81-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ∧
    (81-L.cross D.A D.B) - (L.deg D.A D.z : Int)*(L.deg D.B D.z) ≤ 1 := by
  have h := gb_shore_cross_budget L D ht
  have hsum := gb_shore_total_edges L D
  have hp := Int.mul_nonneg (a := (L.deg D.A D.z : Int)-1)
    (b := (L.deg D.B D.z : Int)-1)
    (show 0 ≤ (L.deg D.A D.z : Int)-1 from by have := D.h1; omega)
    (show 0 ≤ (L.deg D.B D.z : Int)-1 from by have := D.h2; omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hp
  omega

def gb_Shores19.swap {S : List V} (D : gb_Shores19 L S) : gb_Shores19 L S :=
  ⟨D.B,D.A,D.z,D.hB,D.hA,D.hBL,D.hAL,
    (List.Perm.append_right [D.z] List.perm_append_comm).trans D.split,D.h2,D.h1⟩

omit [DecidableEq V] in
theorem gb_shores_small_first {S : List V} (D : gb_Shores19 L S) (ht : TriangleFreeOn L S)
    (he : 162 ≤ L.edges2 S) : ∃ T : gb_Shores19 L S, L.deg T.A T.z ≤ 2 := by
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
      have hcross := gb_shore_cross_budget L D ht
      have htotal := gb_shore_total_edges L D
      omega

theorem shore_no_two_extra {S : List V} (D : gb_Shores19 L S)
    (ht : TriangleFreeOn L S) (he : 162 ≤ L.edges2 S)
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
  have hR : R.length=8 := by rw [show R=D.B.erase b by rfl,List.length_erase_of_mem hb,D.hBL]
  have h2 := cross_le_size L R A'
  rw [hR] at h2
  have hcol : L.cross A' D.B = (L.deg A' b : Int)+L.cross R A' := by
    rw [L.cross_sym A' D.B, L.cross_perm_left (List.perm_cons_erase hb) A',L.cross_cons]
  have hcol' : L.cross A' D.B ≤ 9*(A'.length : Int)-2 := by omega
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
      9*(A'.length : Int)=81 := by
    have ha : (A.length : Int)+A'.length=9 := by omega
    have hb' : (B.length : Int)+B'.length=9 := by omega
    calc _ = (A.length : Int)*((B.length : Int)+B'.length)+9*(A'.length : Int) := by grind
      _ = 9*((A.length : Int)+A'.length) := by rw [hb']; grind
      _ = 81 := by rw [ha]; decide
  have hQ := gb_shore_missing_at_most_one_extra L D ht he
  change _ ∧ (81-L.cross D.A D.B) - (A.length : Int)*(B.length : Int) ≤ 1 at hQ
  omega
end GB

theorem gb19 : GB19Gate := by
  intro V _ L S hn hl ht hb he
  have noInd : gb_NoInd10 L S := fun I sub hi len => by
    have H := hb I sub hi
    omega
  obtain ⟨D⟩ := gb_shores19 L hn hl ht noInd he
  obtain ⟨E,cap⟩ := gb_shores_small_first L D ht he
  let B := E.A++[E.z]
  have Nod := E.split.nodup_iff.mpr hn
  have nz : E.z∉E.A := by
    intro hz
    exact (List.nodup_append.mp Nod).2.2 E.z (List.mem_append_left _ hz) E.z (by simp) rfl
  have bn : B.Nodup := List.nodup_append.mpr ⟨E.hA.1,by simp,fun x hx y hy xy=>nz ((xy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  have bs : B⊆S := by
    intro x h
    apply E.split.subset
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  have bl : B.length=10 := by simp [B,E.hAL]
  have ed := edges2_partition L (List.Perm.refl (E.A++[E.z]))
  rw [edges2_ind L E.hA,L.deg_self_single,L.deg_singleton] at ed
  exact ⟨B,bs,bn,bl,by change L.edges2 (E.A++[E.z])≤4; omega⟩

end EG617R10
#print axioms EG617R10.gb19
