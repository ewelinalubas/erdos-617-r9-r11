import R7_Star
namespace EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (L : Graph V)

def TriangleFreeOn (S : List V) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ z∈S, L.adj x y=true → L.adj x z=true → L.adj y z=false

omit [DecidableEq V] in
theorem triangle_neigh_ind {S : List V} (hn : S.Nodup) (htri : TriangleFreeOn L S)
    {x : V} (hx : x∈S) : L.Ind (S.filter (L.adj x)) := by
  refine ⟨(List.filter_sublist ..).nodup hn, ?_⟩
  intro u hu v hv
  obtain ⟨huS,hxu⟩ := List.mem_filter.mp hu
  obtain ⟨hvS,hxv⟩ := List.mem_filter.mp hv
  exact htri x hx u huS v hvS hxu hxv

omit [DecidableEq V] in
theorem nonneigh_count {S A : List V} {x : V} (hn : A.Nodup)
    (hAS : A⊆S) (hA : ∀ y∈A,L.adj x y=false) :
    A.length+L.deg S x≤S.length := by
  have hh : A⊆S.filter (fun y => !L.adj x y) :=
    fun y hy => List.mem_filter.mpr ⟨hAS hy,by simp [hA y hy]⟩
  have he := hn.length_le_of_subset hh
  have h := (List.filter_append_perm (L.adj x) S).length_eq
  simp only [List.length_append] at h
  change L.deg S x+(S.filter _).length=S.length at h
  omega

omit [DecidableEq V] in
theorem no_independent_extension_hits {S A : List V} {z : V}
    (hBnd : L.Bound S 6) (hz : z∈S) (hzA : z∉A) (hAS : A⊆S)
    (hi : L.Ind A) (hl : A.length=6) : ∃ v∈A,L.adj z v=true := by
  apply Classical.byContradiction
  intro h
  have hn : ∀ v∈A,L.adj z v=false := by
    intro v hv
    cases he : L.adj z v
    · rfl
    · exact False.elim (h ⟨v,hv,he⟩)
  have hs : z::A⊆S := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun h => h ▸ hz) (fun h => hAS h)
  have he := hBnd (z::A) hs (L.ind_cons hi hzA hn)
  simp only [List.length_cons,hl] at he
  omega

omit [DecidableEq V] in
theorem degree_to_second_le_two {S A B : List V} {z : V}
    (hS : S.length=14) (hz : z∈S)
    (hA : L.Ind A) (hBn : B.Nodup) (hAS : A⊆S) (hBS : B⊆S)
    (hab : ∀ a∈A,∀ b∈B,a≠b)
    (htri : TriangleFreeOn L S)
    (hAL : A.length=6)
    (hreg : ∀ x∈S,L.deg S x=6)
    (hza : ∃ v∈A,L.adj z v=true) : L.deg B z≤2 := by
  obtain ⟨v,hv,hzv⟩ := hza
  let T := B.filter (L.adj z)
  have hTb : T⊆B := (List.filter_sublist ..).subset
  have hTab : A++T⊆S := by
    intro u hu
    exact (List.mem_append.mp hu).elim (fun h => hAS h) (fun h => hBS (hTb h))
  have hTn : (A++T).Nodup := List.nodup_append.mpr
    ⟨hA.1,(List.filter_sublist ..).nodup hBn,fun a ha b hb => hab a ha b (hTb hb)⟩
  have hNo : ∀ u∈A++T,L.adj v u=false := by
    intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · exact hA.2 v hv u hu
    · exact htri z hz v (hAS hv) u (hBS (hTb hu)) hzv (List.mem_filter.mp hu).2
  have hlen := nonneigh_count L hTn hTab hNo
  rw [List.length_append,hAL,hreg v (hAS hv),hS] at hlen
  change 6+L.deg B z+6≤14 at hlen
  omega

theorem no_triangle_regular14 {S : List V}
    (hn : S.Nodup) (hS : S.length=14) (htri : TriangleFreeOn L S)
    (hb : L.Bound S 6) (hreg : ∀ x∈S,L.deg S x=6) : False := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<S.length)
  let A := S.filter (L.adj x)
  have hAl : A.length=6 := hreg x hx
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<A.length)
  have ⟨hyS,hxy⟩ := List.mem_filter.mp hy
  let B := S.filter (L.adj y)
  have hBl : B.length=6 := hreg y hyS
  have hAi := triangle_neigh_ind L hn htri hx
  have hBi := triangle_neigh_ind L hn htri hyS
  have hAS : A⊆S := (List.filter_sublist ..).subset
  have hBS : B⊆S := (List.filter_sublist ..).subset
  have hab : ∀ a∈A,∀ b∈B,a≠b := by
    intro a ha b hb' he
    subst b
    have q := htri x hx y hyS a (hAS ha) hxy (List.mem_filter.mp ha).2
    rw [(List.mem_filter.mp hb').2] at q
    contradiction
  have hAB : A++B⊆S := by
    intro u hu
    exact (List.mem_append.mp hu).elim (fun h => hAS h) (fun h => hBS h)
  obtain ⟨hDn,hDS,hDl,hDdis⟩ :=
    split_subset hn (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  let D := S.filter (fun x => !(A++B).contains x)
  change D.Nodup at hDn
  change D⊆S at hDS
  change D.length+(A++B).length=S.length at hDl
  rw [List.length_append,hAl,hBl,hS] at hDl
  have hD2 : D.length=2 := by omega
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<D.length)
  have hzdis : z∉A++B := hDdis z hz
  have hzA : z∉A := fun h => hzdis (List.mem_append_left _ h)
  have hzB : z∉B := fun h => hzdis (List.mem_append_right _ h)
  have hza := no_independent_extension_hits L hb (hDS hz) hzA hAS hAi hAl
  have hzb := no_independent_extension_hits L hb (hDS hz) hzB hBS hBi hBl
  have hdB := degree_to_second_le_two L hS (hDS hz) hAi hBi.1 hAS hBS hab htri hAl hreg hza
  have hdA := degree_to_second_le_two L hS (hDS hz) hBi hAi.1 hBS hAS
    (fun b hb a ha => Ne.symm (hab a ha b hb)) htri hBl hreg hzb
  change L.deg B z≤2 at hdB
  change L.deg A z≤2 at hdA
  have hdD := L.deg_lt_size hz
  have hp : D++(A++B)~S := Graph.subset_perm S (A++B) hn
    (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  have he := (hp.filter (L.adj z)).length_eq
  change L.deg (D++(A++B)) z=L.deg S z at he
  rw [L.deg_append,L.deg_append,hreg z (hDS hz)] at he
  omega


theorem complement_true_iff (G : Graph V) (x y : V) :
    (complement G).adj x y=true ↔ x≠y ∧ G.adj x y=false := by
  simp [complement]

theorem trianglefree_complement_of_bound_two (G : Graph V) {S : List V}
    (hb : G.Bound S 2) : TriangleFreeOn (complement G) S := by
  intro x hx y hy z hz hxy hxz
  cases hyz : (complement G).adj y z
  · rfl
  · have ⟨hnxy,ha⟩ := (complement_true_iff G x y).mp hxy
    have ⟨hnxz,hb'⟩ := (complement_true_iff G x z).mp hxz
    have ⟨hnyz,hc⟩ := (complement_true_iff G y z).mp hyz
    have h := hb [x,y,z] (by simpa using And.intro hx (And.intro hy hz))
      (ind_triple G hnxy hnxz hnyz ha hb' hc)
    simp at h

theorem complement_bound6_of_no7 (G : Graph V) {S : List V}
    (hNo : ∀ Q : List V, Q⊆S → Clique G Q → Q.length=7 → False) :
    (complement G).Bound S 6 := by
  intro I hI hi
  by_cases hh : I.length≤6
  · exact hh
  let T := I.take 7
  have hsub : T<+I := List.take_sublist ..
  have hT : T.length=7 := by simp [T,List.length_take,Nat.min_eq_left (show 7≤I.length by omega)]
  have hi' : (complement G).Ind T :=
    ⟨hsub.nodup hi.1,fun v hv w hw => hi.2 v (hsub.subset hv) w (hsub.subset hw)⟩
  exact False.elim (hNo T (fun _ h => hI (hsub.subset h)) (complement_ind_clique G hi') hT)

theorem no14_of_cap (G : Graph V) {S : List V}
    (hn : S.Nodup) (hS : S.length=14) (hb : G.Bound S 2)
    (hNo : ∀ Q : List V, Q⊆S → Clique G Q → Q.length=7 → False)
    (he : G.edges2 S≤98) : False := by
  let M := complement G
  have htri := trianglefree_complement_of_bound_two G hb
  have hM := complement_bound6_of_no7 G hNo
  have hmax : ∀ v∈S,M.deg S v≤6 := fun v hv =>
    hM _ (List.filter_sublist ..).subset (triangle_neigh_ind M hn htri hv)
  have hec := compl_edge_sum G hn hS
  have hMe : 84≤M.edges2 S := by
    change G.edges2 S+M.edges2 S=(14:Int)*(14-1) at hec
    omega
  have hreg : ∀ v∈S,M.deg S v=6 := by
    intro v hv
    let T := S.erase v
    have hs : T⊆S := List.erase_sublist.subset
    have hLen : T.length=13 := by
      exact (List.length_erase_of_mem hv).trans (by rw [hS])
    have hrest := M.cross_le_of_deg T S 6 (fun y hy => hmax y (hs hy))
    rw [hLen] at hrest
    have hp : v::T~S := (List.perm_cons_erase hv).symm
    have hsplit := M.cross_perm_left hp S
    rw [M.cross_cons] at hsplit
    change (M.deg S v : Int)+M.cross T S=M.edges2 S at hsplit
    have h1 := hmax v hv
    omega
  exact no_triangle_regular14 M hn hS htri hM hreg


end

section Colour
open EG617Small
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_cap7 (S : List (Fin 50)) (hn : S.Nodup) (k : Nat) :
    (colorGraph c hs i).edges2 S≤(S.length : Int)*((S.length : Int)-1)-
      6*(2*(k : Int)*S.length-(k : Int)*(k+1)*7) := by
  apply red_edge_cap hs i hn
  intro j _
  have h := score_nonneg (colorGraph c hs j) k 7 S hn (balanced_bounds hs hb j S)
  unfold EG617Small.score at h
  omega

include hb in
theorem colour_bound_two_max13 (S : List (Fin 50)) (hn : S.Nodup)
    (h2 : (colorGraph c hs i).Bound S 2)
    (hNo : ∀ Q : List (Fin 50), Q⊆S → Clique G Q → Q.length=7 → False) :
    S.length≤13 := by
  by_cases hh : S.length≤13
  · exact hh
  let T := S.take 14
  have hT : T<+S := List.take_sublist ..
  have hTl : T.length=14 := by simp [T,List.length_take,Nat.min_eq_left (show 14≤S.length by omega)]
  have he := colour_cap7 hs hb i T (hT.nodup hn) 1
  rw [hTl] at he
  exact False.elim (no14_of_cap G (hT.nodup hn) hTl (Graph.bound_mono G h2 hT.subset)
    (fun Q hQ => hNo Q (fun _ hx => hT.subset (hQ hx))) (by omega))

include hb in
theorem colour_bound_three_degree (S : List (Fin 50)) (hn : S.Nodup)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 50), Q⊆S → Clique G Q → Q.length=7 → False) :
    ∀ x∈S,S.length≤(colorGraph c hs i).deg S x+14 := by
  intro x hx
  let M := complement G
  let N := S.filter (M.adj x)
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hNout : N⊆(colorGraph c hs i).outside S [x] := by
    intro v hv
    have ⟨hvS,hxv⟩ := List.mem_filter.mp hv
    obtain ⟨hne,hno⟩ := (complement_true_iff G x v).mp hxv
    exact (colorGraph c hs i).outside_mem.mpr ⟨hvS,by simp [Ne.symm hne],by simpa using hno⟩
  have hB : (colorGraph c hs i).Bound N 2 := Graph.bound_mono G (show (colorGraph c hs i).Bound ((colorGraph c hs i).outside S [x]) 2 from
    Graph.outside_bound G h3 ((colorGraph c hs i).ind_single x) (by simpa using hx)) hNout
  have hSize := colour_bound_two_max13 hs hb i N hNn hB (fun Q hQ => hNo Q (fun _ v => hNS (hQ v)))
  change M.deg S x≤13 at hSize
  have hsum := compl_degree_add G hn hx
  change (colorGraph c hs i).deg S x+M.deg S x=S.length-1 at hsum
  omega

include hb in
theorem colour_bound_three_max21 (S : List (Fin 50)) (hn : S.Nodup)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 50), Q⊆S → Clique G Q → Q.length=7 → False) :
    S.length≤21 := by
  by_cases hh : S.length≤21
  · exact hh
  let T := S.take 22
  have hT : T<+S := List.take_sublist ..
  have hTl : T.length=22 := by simp [T,List.length_take,Nat.min_eq_left (show 22≤S.length by omega)]
  have hd := colour_bound_three_degree hs hb i T (hT.nodup hn)
    (Graph.bound_mono G h3 hT.subset) (fun Q hQ => hNo Q (fun _ v => hT.subset (hQ v)))
  have he := colour_cap7 hs hb i T (hT.nodup hn) 3
  have hlow := Graph.cross_ge_of_deg G T T 8 (fun x hx => by have h := hd x hx; omega)
  change (T.length : Int)*8≤(colorGraph c hs i).edges2 T at hlow
  rw [hTl] at hlow he
  omega

include hb in
theorem colour_cap8 (S : List (Fin 50)) (hn : S.Nodup) (hS : S.length=8) :
    (colorGraph c hs i).edges2 S≤44 := by
  have h := colour_cap7 hs hb i S hn 1
  rw [hS] at h
  omega

end Colour
#print axioms no_triangle_regular14
#print axioms no14_of_cap
#print axioms colour_bound_two_max13
#print axioms colour_bound_three_max21
end EG617R7Light
