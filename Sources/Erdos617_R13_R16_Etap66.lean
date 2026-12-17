import Erdos617_R13_R16_Etap65
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R15Sharp EG617R14F41 EG617Residues
set_option maxHeartbeats 0

section R34Disjoint
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem r34_k2_gaps {R Q : List (Fin 145)} (hK : K2 G R)
    (hQ : Clique G Q) (hQL : Q.length=11) (hQR : Q⊆R) {z : Fin 145} (hzR : z∈R)
    (hzQ : z∉Q) : 3≤(Q.filter fun w => !(colorGraph c hs i).adj z w).length := by
  apply r34_clique_gap_count G hQ hQL
  exact hK _ (List.nodup_cons.mpr ⟨hzQ,hQ.1⟩)
    (by intro x hx; exact (List.mem_cons.mp hx).elim (fun h => h ▸ hzR) (fun h => hQR h)) (by simp [hQL])

include hb in
theorem r34_disjoint_three_impossible {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=34)
    (hBnd : (colorGraph c hs i).Bound R 3) (hK : K2 G R)
    (hE : (colorGraph c hs i).edges2 R≤384)
    (Q : Fin 3 → List (Fin 145))
    (hQR : ∀ j,Q j⊆R) (hQL : ∀ j,(Q j).length=11) (hQc : ∀ j,Clique G (Q j))
    (hdis : ∀ j k,j≠k → ∀ x∈Q j,x∉Q k) : False := by
  let L := G
  let D := Q 0++Q 1++Q 2
  have hDn : D.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨(hQc 0).1,(hQc 1).1,?_⟩,(hQc 2).1,?_⟩
    · intro a ha b hb' he
      subst b
      exact hdis 0 1 (by decide) a ha hb'
    · intro a ha b hb' he
      subst b
      rcases List.mem_append.mp ha with ha|ha
      · exact hdis 0 2 (by decide) a ha hb'
      · exact hdis 1 2 (by decide) a ha hb'
  have hDR : D⊆R := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (List.mem_append.mp hx).elim (fun h=>hQR 0 h) (fun h=>hQR 1 h)
    · exact hQR 2 hx
  have hDL : D.length=33 := by simp [D,hQL]
  obtain ⟨z,hz,hzD⟩ : ∃ z∈R,z∉D := by
    apply Classical.byContradiction
    intro h
    have hh : R⊆D := fun x hx => Classical.byContradiction (fun hh=>h ⟨x,hx,hh⟩)
    have hlen := hn.length_le_of_subset hh
    omega
  have hDq : ∀ j : Fin 3,Q j⊆D := by
    intro j
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hj with rfl|rfl|rfl <;> simp [D]
  have hzq (j : Fin 3) : z∉Q j := fun h=>hzD (hDq j h)
  have hp : D++[z]~R := by
    have hN : (D++[z]).Nodup := List.nodup_append.mpr ⟨hDn,by simp,fun x hx y hy he => hzD ((List.mem_singleton.mp hy) ▸ (he ▸ hx))⟩
    have hsub : D++[z]⊆R := by intro x hx; exact (List.mem_append.mp hx).elim (fun h => hDR h) (fun h => (List.mem_singleton.mp h).symm ▸ hz)
    have he := subset_of_equal_size hN hn hsub (by simp [hDL,hR])
    exact (List.perm_ext_iff_of_nodup hN hn).mpr (fun x => ⟨fun h=>hsub h,fun h=>he h⟩)
  let A (j : Fin 3) := (Q j).filter fun w => !L.adj z w
  let P (j : Fin 3) := (A j).filter fun w => decide (L.deg R w=11)
  let H := D.filter fun w => !decide (L.deg R w=11)
  let M := D.filter fun w => decide (L.deg R w=11)
  have hmin := (r34_many_min_centres hs hb i hn hR hBnd hK hE).1
  have hM := L.cross_ge_of_deg M R 11 (fun x hx=>hmin x (hDR (List.mem_filter.mp hx).1))
  have hH := L.cross_ge_of_deg H R 12 (fun x hx=>by
    obtain ⟨hxD,hne⟩:=List.mem_filter.mp hx
    have hm : 11≤L.deg R x := hmin x (hDR hxD)
    have he : L.deg R x≠11 := by simpa using hne
    omega)
  have hHM := List.filter_append_perm (fun w => decide (L.deg R w=11)) D
  have hML := hHM.length_eq
  simp only [List.length_append] at hML
  change M.length+H.length=D.length at hML
  have hsum := L.cross_perm_left hp R
  rw [L.cross_append_left] at hsum
  change L.cross D R+L.cross [z] R=L.edges2 R at hsum
  have hsum' := L.cross_perm_left hHM R
  rw [L.cross_append_left] at hsum'
  change L.cross M R+L.cross H R=L.cross D R at hsum'
  have hzC : L.cross [z] R=(L.deg R z : Int) := by simp [Graph.cross]
  have hHup : (H.length : Int)+L.deg R z≤21 := by
    change L.edges2 R≤384 at hE
    omega
  have hzd := EG617Regular.deg_split L hp z
  have hza (j : Fin 3) : (A j).length+L.deg (Q j) z=11 := by
    have he := (List.filter_append_perm (L.adj z) (Q j)).length_eq
    rw [List.length_append] at he
    change L.deg (Q j) z+(A j).length=(Q j).length at he
    rw [hQL] at he
    omega
  have hzsum : L.deg R z=L.deg (Q 0) z+(L.deg (Q 1) z+L.deg (Q 2) z) := by
    simpa [D,Graph.deg,List.filter_append,L.loopless] using hzd
  let J := (A 0++A 1++A 2).filter fun w => !decide (L.deg R w=11)
  have hAnh : (A 0++A 1++A 2).Nodup := by
    exact ((List.filter_sublist.append List.filter_sublist).append List.filter_sublist).nodup hDn
  have hJn : J.Nodup := (List.filter_sublist ..).nodup hAnh
  have hJH : J⊆H := by
    intro x hx
    obtain ⟨hx',he⟩:=List.mem_filter.mp hx
    have hAS : A 0++A 1++A 2⊆D :=
      ((List.filter_sublist.append List.filter_sublist).append List.filter_sublist).subset
    exact List.mem_filter.mpr ⟨hAS hx',he⟩
  have hJu := hJn.length_le_of_subset hJH
  have hJlen := (List.filter_append_perm (fun w => decide (L.deg R w=11)) (A 0++A 1++A 2)).length_eq
  rw [List.length_append] at hJlen
  change ((A 0++A 1++A 2).filter fun w => decide (L.deg R w=11)).length+J.length=(A 0++A 1++A 2).length at hJlen
  simp only [List.filter_append,List.length_append] at hJlen
  change (P 0).length+(P 1).length+(P 2).length+J.length=(A 0).length+(A 1).length+(A 2).length at hJlen
  have hlower : 12≤(P 0).length+(P 1).length+(P 2).length := by
    have h0 := hza 0
    have h1 := hza 1
    have h2 := hza 2
    omega
  have hPQ (j : Fin 3) : P j⊆Q j := fun _ hx => (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  have hAl (j : Fin 3) : 3≤(A j).length := r34_k2_gaps hs i hK (hQc j) (hQL j) (hQR j) hz (hzq j)
  have hPl (j : Fin 3) : (P j).length≤11 := by
    have h := ((List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup (hQc j).1) : (P j).Nodup).length_le_of_subset (hPQ j)
    rwa [hQL] at h
  have pick : ∃ a b d : Fin 3, a≠b ∧ a≠d ∧ b≠d ∧ 1≤(P a).length ∧ 2≤(P b).length := by
    have h0 := hPl 0
    have h1 := hPl 1
    have h2 := hPl 2
    have he : (1≤(P 0).length ∧ 2≤(P 1).length) ∨ (1≤(P 1).length ∧ 2≤(P 0).length) ∨
      (1≤(P 0).length ∧ 2≤(P 2).length) ∨ (1≤(P 2).length ∧ 2≤(P 0).length) ∨
      (1≤(P 1).length ∧ 2≤(P 2).length) ∨ (1≤(P 2).length ∧ 2≤(P 1).length) := by omega
    rcases he with h|h|h|h|h|h
    · exact ⟨0,1,2,by decide,by decide,by decide,h⟩
    · exact ⟨1,0,2,by decide,by decide,by decide,h⟩
    · exact ⟨0,2,1,by decide,by decide,by decide,h⟩
    · exact ⟨2,0,1,by decide,by decide,by decide,h⟩
    · exact ⟨1,2,0,by decide,by decide,by decide,h⟩
    · exact ⟨2,1,0,by decide,by decide,by decide,h⟩
  obtain ⟨a,b,d,hab,had,hbd,hPa,hPb⟩ := pick
  have hAn (j : Fin 3) : (A j).Nodup := (List.filter_sublist ..).nodup (hQc j).1
  have hPS (j : Fin 3) : P j⊆A j := (List.filter_sublist ..).subset
  have hAS (j : Fin 3) : A j⊆Q j := (List.filter_sublist ..).subset
  have hPd (j : Fin 3) (x) (hx : x∈P j) : L.deg R x=11 := of_decide_eq_true (List.mem_filter.mp hx).2
  have hzAdj (j : Fin 3) (x) (hx : x∈A j) : L.adj z x=false := by
    simpa using (List.mem_filter.mp hx).2
  exact r34_four_from_tripartite L hn hBnd (hQc a) (hQc b) (hQR a) (hQR b) (hQL a) (hQL b)
    (hPQ a) (hPQ b) ((List.filter_sublist ..).nodup (hAn b))
    (fun x hx=>hdis b a (Ne.symm hab) x (hPQ b hx)) hPa hPb (hPd a) (hPd b)
    (hAn d) (fun _ hx=>hQR d (hAS d hx)) (hAl d)
    (fun x hx=>hdis d a (Ne.symm had) x (hAS d hx))
    (fun x hx=>hdis d b (Ne.symm hbd) x (hAS d hx)) hz (hzq a) (hzq b)
    (fun hz'=>hzq d (hAS d hz')) (fun x hx=>hzAdj a x (hPS a hx))
    (fun x hx=>hzAdj b x (hPS b hx)) (hzAdj d)

end R34Disjoint
#print axioms r34_disjoint_three_impossible
end EG617R12Parent
