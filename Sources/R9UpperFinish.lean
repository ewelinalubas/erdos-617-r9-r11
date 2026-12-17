import R9UpperHub

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

theorem two_heavy (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (piv : Pivots G S)
    (no9 : ∀ Q : List V,Q⊆S → Clique G Q → Q.length=9 → False)
    {h : V} (hH : h∈H) :
    ∃ i j : Fin 3,i≠j ∧ 6≤G.deg (K i) h ∧ 6≤G.deg (K j) h := by
  obtain ⟨i,hi⟩ := missing_hub_heavy G T piv hH
  apply Classical.byContradiction
  intro err
  have uniq (j : Fin 3) (hj : 6≤G.deg (K j) h) : j=i := by
    apply Classical.byContradiction
    intro ne
    exact err ⟨i,j,Ne.symm ne,hi,hj⟩
  exact no_unique_heavy G T piv no9 hH hi uniq

theorem two_heavy_excess (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) {h : V} {i j : Fin 3} (ij : i≠j)
    (hi : 6≤G.deg (K i) h) (hj : 6≤G.deg (K j) h) : 3≤weight G S h := by
  have K := degree_mono G (pair_nodup G T ij) (pair_sub G T i j) h
  rw [G.deg_append] at K
  unfold weight
  omega

theorem third_index_is_remaining : ∀ i j k l : Fin 3,i≠j → k≠i → k≠j → l≠k → l=i ∨ l=j := by
  decide +kernel

theorem upper_frame_false (G : Graph V) {S : List V} {K : Fin 3 → List V} {h h' : V}
    (T : ThreeFrame G S K [h,h']) (ne : h≠h')
    (piv : Pivots G S) (no9 : ∀ Q : List V,Q⊆S → Clique G Q → Q.length=9 → False) : False := by
  have hh : h∈[h,h'] := by simp
  have hh' : h'∈[h,h'] := by simp
  obtain ⟨i,j,ij,hi,hj⟩ := two_heavy G T piv no9 hh
  obtain ⟨u,v,uv,hu,hv⟩ := two_heavy G T piv no9 hh'
  have eh := two_heavy_excess G T ij hi hj
  have eh' := two_heavy_excess G T uv hu hv
  have hhs : h∈S := T.hs hh
  have hhs' : h'∈S := T.hs hh'
  have hs : [h,h']⊆S := by simpa using And.intro hhs hhs'
  have bud := T.budget
  have hc := charge_le (w:=weight G S) (U:=[h,h']) (by simp [ne]) T.sn hs
  change weight G S h+(weight G S h'+0)≤charge (weight G S) S at hc
  have three_h : weight G S h=3 := by omega
  have regular (l : Fin 3) (x : V) (xl : x∈K l) : weight G S x=0 := by
    have xh : x≠h := fun d=>T.hubDis h hh l (d ▸ xl)
    have xh' : x≠h' := fun d=>T.hubDis h' hh' l (d ▸ xl)
    have xn : [h,h',x].Nodup := by simp [ne,Ne.symm xh,Ne.symm xh']
    have xs : [h,h',x]⊆S := by simpa using And.intro hhs (And.intro hhs' (T.ks l xl))
    have bc := charge_le (w:=weight G S) xn T.sn xs
    change weight G S h+(weight G S h'+(weight G S x+0))≤charge (weight G S) S at bc
    omega
  obtain ⟨k,ki,kj⟩ := third_index_all i j ij
  have dis (x : V) (xk : x∈K k) : x∉K i++K j := fun r => (List.mem_append.mp r).elim
    (T.groupDis k i ki x xk) (T.groupDis k j kj x xk)
  have pd := disjoint_degrees G (pair_nodup G T ij) (T.cl k).1 (pair_sub G T i j) (T.ks k) dis h
  rw [G.deg_append] at pd
  have dh : G.deg S h≤12 := by unfold weight at three_h; omega
  have di : G.deg (K i) h=6 := by omega
  have dj : G.deg (K j) h=6 := by omega
  have dk : G.deg (K k) h=0 := by omega
  let Z (l : Fin 3) := (K l).filter (fun x=>!G.adj h x)
  let U := Z i++Z j
  have zKin (l : Fin 3) {x : V} (hx : x∈Z l) : x∈K l :=
    (List.mem_filter.mp hx).1
  have zMiss (l : Fin 3) {x : V} (hx : x∈Z l) : G.adj h x=false := by
    simpa using (List.mem_filter.mp hx).2
  have zi : (Z i).length=2 := by
    have e := clique_misses_length G h (T.sizeK i)
    change (Z i).length+G.deg (K i) h=8 at e
    omega
  have zj : (Z j).length=2 := by
    have e := clique_misses_length G h (T.sizeK j)
    change (Z j).length+G.deg (K j) h=8 at e
    omega
  have zN (l : Fin 3) : (Z l).Nodup := (List.filter_sublist ..).nodup (T.cl l).1
  have U4 : U.length=4 := by simp [U,zi,zj]
  have low (y : V) (yk : y∈K k) : 2≤G.deg U y := by
    have hy : G.adj y h=false := by
      cases d : G.adj y h
      · rfl
      · have d' : G.adj h y=true := (G.symm _ _).trans d
        have pos : 0<G.deg (K k) h := List.length_pos_iff_exists_mem.mpr ⟨y,List.mem_filter.mpr ⟨yk,d'⟩⟩
        omega
    obtain ⟨l,m,L,R,lk,mk,A,hL⟩ := pivot_pack_facing G T piv yk (regular k y yk) hhs
      (fun e=>T.hubDis h hh k (e.symm ▸ yk)) hy
    have Ll : l=i ∨ l=j := third_index_is_remaining i j k l ij ki kj lk
    have sub : Z l ⊆ U.filter (G.adj y) := by
      intro w wz
      have wu : w∈U := Ll.elim (fun d=>List.mem_append_left _ (d ▸ wz))
        (fun d=>List.mem_append_right _ (d ▸ wz))
      have wl := zKin l wz
      have wh : w≠h := fun e=>T.hubDis h hh l (e ▸ wl)
      have yw : G.adj y w=true := by
        rcases move_or_hit G T A yk lk hL wl (zMiss l wz) wh with good|⟨_,bad,_⟩
        · exact good
        · have e := regular l w wl
          omega
      exact List.mem_filter.mpr ⟨wu,yw⟩
    have D := (zN l).length_le_of_subset sub
    change (Z l).length≤G.deg U y at D
    rcases Ll with rfl|rfl <;> omega
  have eL := G.cross_ge_of_deg (K k) U 2 low
  rw [T.sizeK k] at eL
  have up (w : V) (wu : w∈U) : G.deg (K k) w≤2 := by
    have E (l : Fin 3) (kl : k≠l) (wl : w∈K l) : G.deg (K k) w≤2 := by
      have z := exterior_capacity G (T.ks l) (T.ks k) (T.cl k).1 (T.cl l) (T.sizeK l)
        (T.groupDis k l kl) wl
      rw [regular l w wl] at z
      exact z
    rcases List.mem_append.mp wu with p|p
    · exact E i ki (zKin i p)
    · exact E j kj (zKin j p)
  have eR := G.cross_le_of_deg U (K k) 2 up
  rw [U4,G.cross_sym] at eR
  omega

end EG617R9Upper
#print axioms EG617R9Upper.upper_frame_false

