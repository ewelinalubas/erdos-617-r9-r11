import R8_Complete
/- First local reductions for nine colours. Prior fixed-case proof: Robert Sneiderman, r9/main.tex. -/
namespace EG617R9Terminal
open EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem no_independent_extension_hits {S A : List V} {z : V}
    (hBnd : L.Bound S 8) (hz : z∈S) (hzA : z∉A) (hAS : A⊆S)
    (hi : L.Ind A) (hl : A.length=8) : ∃ v∈A,L.adj z v=true := by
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
    (hS : S.length=18) (hz : z∈S)
    (hA : L.Ind A) (hBn : B.Nodup) (hAS : A⊆S) (hBS : B⊆S)
    (hab : ∀ a∈A,∀ b∈B,a≠b)
    (htri : EG617R7Light.TriangleFreeOn L S)
    (hAL : A.length=8)
    (hreg : ∀ x∈S,L.deg S x=8)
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
  change 8+L.deg B z+8≤18 at hlen
  omega

theorem no_triangle_regular18 {S : List V}
    (hn : S.Nodup) (hS : S.length=18) (htri : EG617R7Light.TriangleFreeOn L S)
    (hb : L.Bound S 8) (hreg : ∀ x∈S,L.deg S x=8) : False := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<S.length)
  let A := S.filter (L.adj x)
  have hAl : A.length=8 := hreg x hx
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<A.length)
  have ⟨hyS,hxy⟩ := List.mem_filter.mp hy
  let B := S.filter (L.adj y)
  have hBl : B.length=8 := hreg y hyS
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


theorem complement_bound8_of_no9 (G : Graph V) {S : List V}
    (hNo : ∀ Q : List V, Q⊆S → Clique G Q → Q.length=9 → False) :
    (complement G).Bound S 8 := by
  intro I hI hi
  by_cases hh : I.length≤8
  · exact hh
  let T := I.take 9
  have hsub : T<+I := List.take_sublist ..
  have hT : T.length=9 := by simp [T,List.length_take,Nat.min_eq_left (show 9≤I.length by omega)]
  have hi' : (complement G).Ind T :=
    ⟨hsub.nodup hi.1,fun v hv w hw => hi.2 v (hsub.subset hv) w (hsub.subset hw)⟩
  exact False.elim (hNo T (fun _ h => hI (hsub.subset h)) (complement_ind_clique G hi') hT)

theorem no18_of_cap (G : Graph V) {S : List V}
    (hn : S.Nodup) (hS : S.length=18) (hb : G.Bound S 2)
    (hNo : ∀ Q : List V, Q⊆S → Clique G Q → Q.length=9 → False)
    (he : G.edges2 S≤162) : False := by
  let M := complement G
  have htri := trianglefree_complement_of_bound_two G hb
  have hM := complement_bound8_of_no9 G hNo
  have hmax : ∀ v∈S,M.deg S v≤8 := fun v hv =>
    hM _ (List.filter_sublist ..).subset (triangle_neigh_ind M hn htri hv)
  have hec := compl_edge_sum G hn hS
  have hMe : 144≤M.edges2 S := by
    change G.edges2 S+M.edges2 S=(18:Int)*(18-1) at hec
    omega
  have hreg : ∀ v∈S,M.deg S v=8 := by
    intro v hv
    let T := S.erase v
    have hs : T⊆S := List.erase_sublist.subset
    have hLen : T.length=17 := by
      exact (List.length_erase_of_mem hv).trans (by rw [hS])
    have hrest := M.cross_le_of_deg T S 8 (fun y hy => hmax y (hs hy))
    rw [hLen] at hrest
    have hp : v::T~S := (List.perm_cons_erase hv).symm
    have hsplit := M.cross_perm_left hp S
    rw [M.cross_cons] at hsplit
    change (M.deg S v : Int)+M.cross T S=M.edges2 S at hsplit
    have h1 := hmax v hv
    omega
  exact no_triangle_regular18 M hn hS htri hM hreg


end

section Colour
open EG617Small
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_cap9 (S : List (Fin 82)) (hn : S.Nodup) (k : Nat) :
    (colorGraph c hs i).edges2 S≤(S.length : Int)*((S.length : Int)-1)-
      8*(2*(k : Int)*S.length-(k : Int)*(k+1)*9) := by
  apply red_edge_cap hs i hn
  intro j _
  have h := score_nonneg (colorGraph c hs j) k 9 S hn (balanced_bounds hs hb j S)
  unfold EG617Small.score at h
  omega

include hb in
theorem colour_bound_two_max17 (S : List (Fin 82)) (hn : S.Nodup)
    (h2 : (colorGraph c hs i).Bound S 2)
    (hNo : ∀ Q : List (Fin 82), Q⊆S → Clique G Q → Q.length=9 → False) :
    S.length≤17 := by
  by_cases hh : S.length≤17
  · exact hh
  let T := S.take 18
  have hT : T<+S := List.take_sublist ..
  have hTl : T.length=18 := by simp [T,List.length_take,Nat.min_eq_left (show 18≤S.length by omega)]
  have he := colour_cap9 hs hb i T (hT.nodup hn) 1
  rw [hTl] at he
  exact False.elim (no18_of_cap G (hT.nodup hn) hTl (Graph.bound_mono G h2 hT.subset)
    (fun Q hQ => hNo Q (fun _ hx => hT.subset (hQ hx))) (by omega))

include hb in
theorem colour_bound_three_degree (S : List (Fin 82)) (hn : S.Nodup)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82), Q⊆S → Clique G Q → Q.length=9 → False) :
    ∀ x∈S,S.length≤(colorGraph c hs i).deg S x+18 := by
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
  have hSize := colour_bound_two_max17 hs hb i N hNn hB (fun Q hQ => hNo Q (fun _ v => hNS (hQ v)))
  change M.deg S x≤17 at hSize
  have hsum := compl_degree_add G hn hx
  change (colorGraph c hs i).deg S x+M.deg S x=S.length-1 at hsum
  omega

include hb in
theorem colour_bound_three_max27 (S : List (Fin 82)) (hn : S.Nodup)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82), Q⊆S → Clique G Q → Q.length=9 → False) :
    S.length≤27 := by
  by_cases hh : S.length≤27
  · exact hh
  let T := S.take 28
  have hT : T<+S := List.take_sublist ..
  have hTl : T.length=28 := by simp [T,List.length_take,Nat.min_eq_left (show 28≤S.length by omega)]
  have hd := colour_bound_three_degree hs hb i T (hT.nodup hn)
    (Graph.bound_mono G h3 hT.subset) (fun Q hQ => hNo Q (fun _ v => hT.subset (hQ v)))
  have he := colour_cap9 hs hb i T (hT.nodup hn) 3
  have hlow := Graph.cross_ge_of_deg G T T 10 (fun x hx => by have h := hd x hx; omega)
  change (T.length : Int)*10≤(colorGraph c hs i).edges2 T at hlow
  rw [hTl] at hlow he
  omega

include hb in
theorem colour_cap10 (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=10) :
    (colorGraph c hs i).edges2 S≤74 := by
  have h := colour_cap9 hs hb i S hn 1
  rw [hS] at h
  omega

include hb in
theorem colour_cap11 (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=11) :
    (colorGraph c hs i).edges2 S≤78 := by
  have h := colour_cap9 hs hb i S hn 1
  rw [hS] at h
  omega

include hb in
theorem colour_cap27 (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=27) :
    (colorGraph c hs i).edges2 S≤270 := by
  have h := colour_cap9 hs hb i S hn 2
  rw [hS] at h
  omega

include hb in
theorem order26_27_minimum_pivot (S : List (Fin 82)) (hn : S.Nodup)
    {n : Nat} (hS : S.length=n)
    (hRange : n=26 ∨ n=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (he : (colorGraph c hs i).edges2 S≤if n=26 then 240 else 270) :
    ∃ x∈S, let L := G
           let W := L.outside S [x]
           let M := complement L
           (∀ y∈S,L.deg S x≤L.deg S y) ∧ L.Bound W 2 ∧
           ((W.length=17 ∧ L.deg S x=n-18 ∧ 128≤M.edges2 W) ∨
            (W.length=16 ∧ L.deg S x=n-17 ∧ 112≤M.edges2 W ∧
              (n=27 → ∀ y∈S,L.deg S y=10))) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg S) S (by intro h; simp [h] at hS; omega)
  let W := L.outside S [x]
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have hlo := (L.closed_perm S x).length_eq
  rw [List.length_append,L.closed_length hn hx,hS] at hlo
  change L.deg S x+1+W.length=n at hlo
  have hd := colour_bound_three_degree hs hb i S hn h3 hNo x hx
  change S.length≤L.deg S x+18 at hd
  rw [hS] at hd
  have hav := L.cross_ge_of_deg S S (L.deg S x) hmin
  change (S.length : Int)*(L.deg S x : Int)≤L.edges2 S at hav
  rw [hS] at hav
  change L.edges2 S≤if n=26 then 240 else 270 at he
  have hd' : L.deg S x≤n-17 := by
    rcases hRange with rfl|rfl <;> simp at he <;> omega
  refine ⟨x,hx,hmin,hWb,?_⟩
  by_cases hh : W.length=17
  · have hc := colour_cap9 hs hb i W hWn 1
    rw [hh] at hc
    change L.edges2 W≤144 at hc
    have hc' := compl_edge_sum L hWn hh
    change L.edges2 W+M.edges2 W=272 at hc'
    exact Or.inl ⟨hh,by change L.deg S x=n-18; omega,by change 128≤M.edges2 W; omega⟩
  · have h16 : W.length=16 := by omega
    have hc := colour_cap9 hs hb i W hWn 1
    rw [h16] at hc
    change L.edges2 W≤128 at hc
    have hc' := compl_edge_sum L hWn h16
    change L.edges2 W+M.edges2 W=240 at hc'
    refine Or.inr ⟨h16,by change L.deg S x=n-17; omega,by change 112≤M.edges2 W; omega,?_⟩
    intro hn27 y hy
    have h10 : L.deg S x=10 := by omega
    let T := S.erase y
    have hp : y::T~S := (List.perm_cons_erase hy).symm
    have ht : T.length=26 := by
      have hh := List.length_erase_of_mem hy
      change T.length=S.length-1 at hh
      omega
    have hbnd := L.cross_ge_of_deg T S 10 (fun z hz => by
      have h := hmin z (List.erase_sublist.subset hz)
      omega)
    rw [ht] at hbnd
    have hh := L.cross_perm_left hp S
    rw [L.cross_cons] at hh
    change (L.deg S y : Int)+L.cross T S=L.edges2 S at hh
    rw [hn27] at he
    have hlow := hmin y hy
    change L.deg S y=10
    omega

end Colour
#print axioms order26_27_minimum_pivot
#print axioms no_triangle_regular18
#print axioms no18_of_cap
#print axioms colour_bound_two_max17
#print axioms colour_bound_three_max27
end EG617R9Terminal

