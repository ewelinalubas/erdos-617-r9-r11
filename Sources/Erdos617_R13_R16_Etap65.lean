import Erdos617_R13_R16_Etap64
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R15Sharp EG617R14F41 EG617Residues
set_option maxHeartbeats 0

section R34Selection
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem low_vertex_external_degree {R Q D : List V} (hn : R.Nodup) (hQ : Clique L Q)
    (hQR : Q⊆R) (hQL : Q.length=11) (hDn : D.Nodup) (hDR : D⊆R)
    (hDQ : ∀ t∈D,t∉Q) {x : V} (hx : x∈Q) (hxD : L.deg R x=11) :
    L.deg D x≤1 := by
  have hDsub : D⊆diff R Q := fun t ht => mem_diff.mpr ⟨hDR ht,hDQ t ht⟩
  have hm := EG617Regular.deg_mono L hDn hDsub (x:=x)
  have he := EG617Regular.deg_split L (diff_perm hn hQ.1 hQR) x
  have hq := clique_deg_eq L hQ hx
  omega

theorem two_blocks_choose_nonadjacent {R A B P Q : List V}
    (hn : R.Nodup) (hA : Clique L A) (hAR : A⊆R) (hAL : A.length=11) (hBR : B⊆R)
    (hP : P⊆A) (hQ : Q⊆B) (hQn : Q.Nodup)
    (hQd : ∀ y∈Q,y∉A) (hPL : 1≤P.length) (hQL : 2≤Q.length)
    (hp : ∀ x∈P,L.deg R x=11) :
    ∃ x∈P, ∃ y∈Q, L.adj x y=false := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (l:=P) (by intro h; simp [h] at hPL)
  have hd := low_vertex_external_degree L hn hA hAR hAL hQn (fun _ hz => hBR (hQ hz)) hQd (hP hx) (hp x hx)
  by_cases he : ∃ y∈Q,L.adj x y=false
  · obtain ⟨y,hy,hy'⟩ := he
    exact ⟨x,hx,y,hy,hy'⟩
  · have hh : Q⊆Q.filter (L.adj x) := by
      intro y hy
      apply List.mem_filter.mpr
      refine ⟨hy,?_⟩
      cases h : L.adj x y
      · exact False.elim (he ⟨y,hy,h⟩)
      · rfl
    have hh' := hQn.length_le_of_subset hh
    change Q.length≤L.deg Q x at hh'
    omega

theorem r34_choose_last_vertex {R A B T : List V}
    (hn : R.Nodup) (hA : Clique L A) (hB : Clique L B) (hAR : A⊆R) (hBR : B⊆R)
    (hAL : A.length=11) (hBL : B.length=11)
    (hTn : T.Nodup) (hTR : T⊆R) (hTL : 3≤T.length)
    (hTA : ∀ t∈T,t∉A) (hTB : ∀ t∈T,t∉B)
    {x y : V} (hx : x∈A) (hy : y∈B)
    (hxD : L.deg R x=11) (hyD : L.deg R y=11) :
    ∃ t∈T,L.adj x t=false ∧ L.adj y t=false := by
  have hd1 := low_vertex_external_degree L hn hA hAR hAL hTn hTR hTA hx hxD
  have hd2 := low_vertex_external_degree L hn hB hBR hBL hTn hTR hTB hy hyD
  apply Classical.byContradiction
  intro hn'
  let X := T.filter (L.adj x)
  let Y := T.filter (L.adj y)
  have hsub : T⊆X++Y := by
    intro t ht
    cases ex : L.adj x t
    · cases ey : L.adj y t
      · exact False.elim (hn' ⟨t,ht,ex,ey⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ht,ey⟩)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨ht,ex⟩)
  have hh := hTn.length_le_of_subset hsub
  change T.length≤(X++Y).length at hh
  rw [List.length_append] at hh
  change T.length≤L.deg T x+L.deg T y at hh
  omega

theorem r34_four_from_tripartite {R A B P Q T : List V} (hn : R.Nodup)
    (hBnd : L.Bound R 3)
    (hA : Clique L A) (hB : Clique L B) (hAR : A⊆R) (hBR : B⊆R)
    (hAL : A.length=11) (hBL : B.length=11) (hP : P⊆A) (hQ : Q⊆B)
    (hQn : Q.Nodup) (hQd : ∀ y∈Q,y∉A) (hPL : 1≤P.length) (hQL : 2≤Q.length)
    (hp : ∀ x∈P,L.deg R x=11) (hq : ∀ x∈Q,L.deg R x=11)
    (hTn : T.Nodup) (hTR : T⊆R) (hTL : 3≤T.length)
    (hTA : ∀ t∈T,t∉A) (hTB : ∀ t∈T,t∉B)
    {z : V} (hz : z∈R) (hzA : z∉A) (hzB : z∉B) (hzT : z∉T)
    (hzP : ∀ x∈P,L.adj z x=false) (hzQ : ∀ y∈Q,L.adj z y=false)
    (hzU : ∀ t∈T,L.adj z t=false) : False := by
  obtain ⟨x,hx,y,hy,hxy⟩ := two_blocks_choose_nonadjacent L hn hA hAR hAL hBR hP hQ hQn hQd hPL hQL hp
  obtain ⟨t,ht,hxt,hyt⟩ := r34_choose_last_vertex L hn hA hB hAR hBR hAL hBL hTn hTR hTL
    hTA hTB (hP hx) (hQ hy) (hp x hx) (hq y hy)
  have hne : x≠y := fun e => hQd y hy (e ▸ hP hx)
  have hnet : x≠t := fun e => hTA t ht (e ▸ hP hx)
  have hnyt : y≠t := fun e => hTB t ht (e ▸ hQ hy)
  have h3 := ind_triple L hne hnet hnyt hxy hxt hyt
  have h4 : L.Ind [z,x,y,t] := by
    apply L.ind_cons h3
    · simp [show z≠x from fun e => hzA (e ▸ hP hx),show z≠y from fun e => hzB (e ▸ hQ hy),
        show z≠t from fun e => hzT (e ▸ ht)]
    · intro w hw
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · exact hzP _ hx
      · exact hzQ _ hy
      · exact hzU _ ht
  have hh := hBnd [z,x,y,t] (by simp [hz,hAR (hP hx),hBR (hQ hy),hTR ht]) h4
  simp at hh

end R34Selection

section R34Gaps
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem r34_clique_gap_count {Q : List V} (hQ : Clique L Q) (hQL : Q.length=11)
    {z : V} (hcap : L.edges2 (z::Q)≤126) :
    3≤(Q.filter fun w => !L.adj z w).length := by
  have hq := clique_edge_formula L hQ
  rw [hQL] at hq
  have h := edges2_partition L (List.Perm.refl ([z]++Q))
  change L.edges2 (z::Q)=L.edges2 [z]+L.edges2 Q+2*L.cross [z] Q at h
  rw [edges2_ind L (L.ind_single z),hq] at h
  have hlen := (List.filter_append_perm (L.adj z) Q).length_eq
  simp only [List.length_append,hQL] at hlen
  change L.deg Q z+(Q.filter fun w => !L.adj z w).length=11 at hlen
  simp only [Graph.cross,Graph.deg,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at h
  change L.edges2 (z::Q)=0+110+2*(L.deg Q z : Int) at h
  omega

end R34Gaps
#print axioms r34_four_from_tripartite
#print axioms r34_clique_gap_count
end EG617R12Parent
