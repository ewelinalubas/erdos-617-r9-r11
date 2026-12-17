import R8_Terminal
namespace EG617R8Terminal
open EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem degree_bound_at_cover15 {S A B : List V} {z : V}
    (hS : S.length=15) (hz : z∈S)
    (hA : L.Ind A) (hBn : B.Nodup) (hAS : A⊆S) (hBS : B⊆S)
    (hab : ∀ a∈A,∀ b∈B,a≠b)
    (htri : EG617R7Light.TriangleFreeOn L S)
    (hAL : A.length=7) :
    ∀ v∈A.filter (L.adj z),L.deg S v≤8-L.deg B z := by
  intro v hv
  obtain ⟨hvA,hzv⟩ := List.mem_filter.mp hv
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
    · exact hA.2 v hvA u hu
    · exact htri z hz v (hAS hvA) u (hBS (hTb hu)) hzv (List.mem_filter.mp hu).2
  have hlen := nonneigh_count L hTn hTab hNo
  rw [List.length_append,hAL,hS] at hlen
  change 7+L.deg B z+L.deg S v≤15 at hlen
  omega

theorem edges15_of_deg7_pair {S : List V}
    (hn : S.Nodup) (hS : S.length=15) (htri : EG617R7Light.TriangleFreeOn L S)
    (hb : L.Bound S 7) (hmax : ∀ x∈S,L.deg S x≤7)
    {x y : V} (hx : x∈S) (hy : y∈S) (ha : L.adj x y=true)
    (hx6 : L.deg S x=7) (hy6 : L.deg S y=7) : L.edges2 S≤100 := by
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have hAl : A.length=7 := hx6
  have hBl : B.length=7 := hy6
  have hAi := triangle_neigh_ind L hn htri hx
  have hBi := triangle_neigh_ind L hn htri hy
  have hAS : A⊆S := (List.filter_sublist ..).subset
  have hBS : B⊆S := (List.filter_sublist ..).subset
  have hab : ∀ a∈A,∀ b∈B,a≠b := by
    intro a haA b hbB he
    subst b
    have q := htri x hx y hy a (hAS haA) ha (List.mem_filter.mp haA).2
    rw [(List.mem_filter.mp hbB).2] at q
    contradiction
  have hAB : A++B⊆S := by
    intro u hu
    exact (List.mem_append.mp hu).elim (fun h => hAS h) (fun h => hBS h)
  let D := S.filter (fun x => !(A++B).contains x)
  obtain ⟨_,hDS,hDl,hDdis⟩ :=
    split_subset hn (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  change D⊆S at hDS
  change D.length+(A++B).length=S.length at hDl
  rw [List.length_append,hAl,hBl,hS] at hDl
  have hD1 : D.length=1 := by omega
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<D.length)
  have hzdis : z∉A++B := hDdis z hz
  have hzA : z∉A := fun h => hzdis (List.mem_append_left _ h)
  have hzB : z∉B := fun h => hzdis (List.mem_append_right _ h)
  have hzS := hDS hz
  have hza := no_independent_extension_hits L hb hzS hzA hAS hAi hAl
  have hzb := no_independent_extension_hits L hb hzS hzB hBS hBi hBl
  let P := A.filter (L.adj z)
  let Q := B.filter (L.adj z)
  let p := P.length
  let q := Q.length
  have hp0 : 1≤p := by
    obtain ⟨a,haA,hza⟩ := hza
    exact List.length_pos_iff_exists_mem.mpr ⟨a,List.mem_filter.mpr ⟨haA,hza⟩⟩
  have hq0 : 1≤q := by
    obtain ⟨b,hbB,hzb⟩ := hzb
    exact List.length_pos_iff_exists_mem.mpr ⟨b,List.mem_filter.mpr ⟨hbB,hzb⟩⟩
  have hp6 : p≤7 := by have h := List.length_filter_le (L.adj z) A; change p≤A.length at h; omega
  have hq6 : q≤7 := by have h := List.length_filter_le (L.adj z) B; change q≤B.length at h; omega
  have hpD := L.deg_lt_size hz
  have hDz : L.deg D z=0 := by omega
  have hpS : D++(A++B)~S := Graph.subset_perm S (A++B) hn
    (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  have hdeg := (hpS.filter (L.adj z)).length_eq
  change L.deg (D++(A++B)) z=L.deg S z at hdeg
  rw [L.deg_append,L.deg_append,hDz] at hdeg
  change 0+(p+q)=L.deg S z at hdeg
  have hpQ : ∀ v∈P,∀ w∈Q,v≠w := fun v hv w hw =>
    hab v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1
  have hPQn : (P++Q).Nodup := List.nodup_append.mpr
    ⟨(List.filter_sublist ..).nodup hAi.1,(List.filter_sublist ..).nodup hBi.1,hpQ⟩
  have hzPQ : z∉P++Q := by
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hzA (List.mem_filter.mp h).1
    · exact hzB (List.mem_filter.mp h).1
  let C := z::(P++Q)
  have hCn : C.Nodup := List.nodup_cons.mpr ⟨hzPQ,hPQn⟩
  have hCS : C⊆S := by
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · exact h ▸ hzS
    · rcases List.mem_append.mp h with h|h
      · exact hAS (List.mem_filter.mp h).1
      · exact hBS (List.mem_filter.mp h).1
  let R := S.filter (fun v => !C.contains v)
  have hRS : R⊆S := (List.filter_sublist ..).subset
  have hRR : R++C~S := Graph.subset_perm S C hn hCn hCS
  have hRl := hRR.length_eq
  simp only [List.length_append,C,List.length_cons,hS] at hRl
  change R.length+(p+q+1)=15 at hRl
  have hCP := L.cross_le_of_deg P S (8-q) (degree_bound_at_cover15 L hS hzS
      hAi hBi.1 hAS hBS hab htri hAl)
  have hCQ := L.cross_le_of_deg Q S (8-p) (degree_bound_at_cover15 L hS hzS
      hBi hAi.1 hBS hAS (fun b hb' a ha' => Ne.symm (hab a ha' b hb')) htri hBl)
  have hCR := L.cross_le_of_deg R S 7 (fun v hv => hmax v (hRS hv))
  have he := L.cross_perm_left hRR S
  rw [L.cross_append_left] at he
  change L.cross R S+ L.cross (z::(P++Q)) S=L.edges2 S at he
  rw [L.cross_cons,L.cross_append_left,← hdeg] at he
  change L.cross P S≤(p:Int)*((8-q : Nat):Int) at hCP
  change L.cross Q S≤(q:Int)*((8-p : Nat):Int) at hCQ
  rw [Int.ofNat_sub (by omega : q≤8),Int.mul_sub] at hCP
  rw [Int.ofNat_sub (by omega : p≤8),Int.mul_sub] at hCQ
  have hprod := Int.mul_nonneg (show 0≤(p:Int)-1 by omega) (show 0≤(q:Int)-1 by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at hprod
  rw [Int.mul_comm (q:Int) (p:Int)] at hCQ
  omega


theorem trianglefree15_edges_le100 {S : List V} (hn : S.Nodup) (hS : S.length=15)
    (htri : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 7) : L.edges2 S≤100 := by
  apply Classical.byContradiction
  intro he
  have heven := L.edges2_even S
  have hlarge : 102≤L.edges2 S := by omega
  have hmax : ∀ v∈S,L.deg S v≤7 := fun v hv =>
    hBnd _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn htri hv)
  let H := S.filter (fun v => decide (L.deg S v=7))
  let R := S.filter (fun v => !decide (L.deg S v=7))
  have hHS : H⊆S := (List.filter_sublist ..).subset
  have hRS : R⊆S := (List.filter_sublist ..).subset
  have hf : H++R~S := List.filter_append_perm _ S
  have hRl := hf.length_eq
  rw [List.length_append,hS] at hRl
  have hdH : ∀ v∈H,L.deg S v=7 := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hdR : ∀ v∈R,L.deg S v≤6 := by
    intro v hv
    have hh := (List.mem_filter.mp hv).2
    have hh' : L.deg S v≠7 := by simpa using hh
    have hd := hmax v (hRS hv)
    omega
  have hH := L.cross_le_of_deg H S 7 (fun v hv => Nat.le_of_eq (hdH v hv))
  have hR := L.cross_le_of_deg R S 6 hdR
  have hsum := L.cross_perm_left hf S
  rw [L.cross_append_left] at hsum
  change L.cross H S+L.cross R S=L.edges2 S at hsum
  have hs : ∃ x∈H,∃ y∈H,L.adj x y=true := by
    apply Classical.byContradiction
    intro hno
    have hi : L.Ind H := by
      refine ⟨(List.filter_sublist ..).nodup hn, ?_⟩
      intro x hx y hy
      cases h : L.adj x y
      · rfl
      · exact False.elim (hno ⟨x,hx,y,hy,h⟩)
    have hlen := hBnd H hHS hi
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := hs
  have hh := edges15_of_deg7_pair L hn hS htri hBnd hmax (hHS hx) (hHS hy) hxy
    (hdH x hx) (hdH y hy)
  omega

theorem floor15_bound_two (G : Graph V) {S : List V}
    (hn : S.Nodup) (hS : S.length=15) (h2 : G.Bound S 2)
    (hNo : ∀ Q : List V,Q⊆S → Clique G Q → Q.length=8 → False) :
    110≤G.edges2 S := by
  have hu := trianglefree15_edges_le100 (complement G) hn hS
    (trianglefree_complement_of_bound_two G h2) (complement_bound7_of_no8 G hNo)
  have he := compl_edge_sum G hn hS
  omega

end
#print axioms edges15_of_deg7_pair
#print axioms floor15_bound_two
end EG617R8Terminal
