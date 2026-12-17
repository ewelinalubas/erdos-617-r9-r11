import Erdos617_R13_R16_Etap72
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section Visibility
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem clique12_external_at_most_one {Q : List (Fin 145)} (hQ : Clique G Q)
    (hQL : Q.length=12) {x : Fin 145} (hx : x∉Q) :
    (colorGraph c hs i).deg Q x≤1 := by
  let L := G
  have hn : (x::Q).Nodup := List.nodup_cons.mpr ⟨hx,hQ.1⟩
  have hh := color_tur_cap_general hs hb i hn 1
  change L.edges2 (x::Q)≤_ at hh
  simp only [List.length_cons,hQL] at hh
  have he := edges2_partition L (List.Perm.refl ([x]++Q))
  rw [edges2_ind L (L.ind_single x),clique_edge_formula L hQ,hQL] at he
  rw [L.cross_cons,L.cross_nil_left] at he
  change L.edges2 (x::Q)=0+132+2*((L.deg Q x : Int)+0) at he
  change L.deg Q x≤1
  omega

end Visibility

section Greedy
variable {V : Type} (L : Graph V)

/-- Selecting a representative removes at most one element of each remaining
list if the cross edges are matchings. The designated last list needs one
more element than the other lists. -/
theorem greedy_lists_last {Q : List (List V)} {E : List V}
    (hn : (Q.flatten++E).Nodup)
    (hcross : ∀ A∈Q++[E],∀ B∈Q++[E], A≠B → ∀ x∈A,L.deg B x≤1)
    (hE : Q.length+1≤E.length) (hQ : ∀ A∈Q,Q.length≤A.length) :
    ∃ I : List V, L.Ind I ∧ I⊆Q.flatten++E ∧ I.length=Q.length+1 := by
  cases Q with
  | nil =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E (by intro h; simp [h] at hE)
    exact ⟨[x],L.ind_single x,by simpa using hx,by simp⟩
  | cons A Q =>
    let x := Classical.choose (List.exists_mem_of_ne_nil A (by
        have h := hQ A (by simp)
        intro e
        simp [e] at h))
    have hx : x∈A := Classical.choose_spec (List.exists_mem_of_ne_nil A (by
        have h := hQ A (by simp)
        intro e
        simp [e] at h))
    let F (B : List V) := B.filter fun y=> !L.adj x y
    change (A++Q.flatten++E).Nodup at hn
    have hApart : ∀ B∈Q++[E], x∉B := by
      intro B hB hb
      rcases List.mem_append.mp hB with hB|hB
      · exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 x hx x
          (List.mem_flatten_of_mem hB hb) rfl
      · have hb' : x∈E := (List.mem_singleton.mp hB) ▸ hb
        exact (List.nodup_append.mp hn).2.2 x (List.mem_append_left _ hx) x hb' rfl
    have hFS (B : List V) : F B⊆B := (List.filter_sublist ..).subset
    have hFedge (B : List V) (y : V) (hy : y∈F B) : L.adj x y=false := by
      simpa using (List.mem_filter.mp hy).2
    have hFL (B : List V) (hB : B∈Q++[E]) : B.length≤(F B).length+1 := by
      have h := (List.filter_append_perm (L.adj x) B).length_eq
      rw [List.length_append] at h
      change L.deg B x+(F B).length=B.length at h
      have he := hcross A (by simp) B (by simpa only [List.cons_append,List.mem_cons] using Or.inr hB)
        (fun e=>hApart B hB (e ▸ hx)) x hx
      omega
    let Q' := Q.map F
    have hsub {y : V} (hy : y∈Q'.flatten++F E) : y∈Q.flatten++E ∧ L.adj x y=false := by
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨B,hB,hy⟩ := List.mem_flatten.mp hy
        obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hB
        exact ⟨List.mem_append_left _ (List.mem_flatten_of_mem hT (hFS T hy)),hFedge T y hy⟩
      · exact ⟨List.mem_append_right _ (hFS E hy),hFedge E y hy⟩
    have hflat (T : List (List V)) : (T.map F).flatten<+T.flatten := by
      induction T with
      | nil => simp
      | cons B T ih =>
        simp only [List.map_cons,List.flatten_cons]
        exact List.filter_sublist.append ih
    have htN : (Q'.flatten++F E).Nodup :=
      ((hflat Q).append List.filter_sublist).nodup
        ((List.nodup_append.mp (by simpa only [←List.append_assoc] using hn : (A++(Q.flatten++E)).Nodup)).2.1)
    have hcr' : ∀ X∈Q'++[F E],∀ Y∈Q'++[F E],X≠Y → ∀ y∈X,L.deg Y y≤1 := by
      have lift {B : List V} (hB : B∈Q'++[F E]) : ∃ T∈Q++[E], F T=B := by
        have h := List.mem_map.mp (by simpa [Q',List.map_append] using hB : B∈(Q++[E]).map F)
        exact h
      intro X hX Y hY hnXY y hy
      obtain ⟨B,hB,rfl⟩:=lift hX
      obtain ⟨D,hD,rfl⟩:=lift hY
      have hnBD : B≠D := fun h=>hnXY (congrArg F h)
      have hd := hcross B (by simpa only [List.cons_append,List.mem_cons] using Or.inr hB)
        D (by simpa only [List.cons_append,List.mem_cons] using Or.inr hD) hnBD y (hFS B hy)
      have hDn : (F D).Nodup := by
        have hm : F D∈Q'++[F E] := by
          simpa [Q',List.map_append] using (List.mem_map_of_mem hD : F D∈(Q++[E]).map F)
        rcases List.mem_append.mp hm with hm|hm
        · exact (List.sublist_flatten_of_mem hm).nodup ((List.nodup_append.mp htN).1)
        · rw [List.mem_singleton.mp hm]
          exact (List.nodup_append.mp htN).2.1
      exact Nat.le_trans (EG617Regular.deg_mono L hDn (hFS D)) hd
    have he : Q'.length+1≤(F E).length := by
      have hh := hFL E (by simp)
      simp only [Q',List.length_map,List.length_cons] at *
      omega
    have hq' : ∀ B∈Q',Q'.length≤B.length := by
      intro B hB
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hB
      have hh := hFL D (List.mem_append_left _ hD)
      have hh' := hQ D (List.mem_cons_of_mem _ hD)
      simp only [Q',List.length_map,List.length_cons] at *
      omega
    obtain ⟨I,hI,hIS,hIL⟩ := greedy_lists_last htN hcr' he hq'
    have hxn : x∉I := by
      intro hxI
      have hh := (hsub (hIS hxI)).1
      rcases List.mem_append.mp hh with hh|hh
      · obtain ⟨B,hB,hxB⟩ := List.mem_flatten.mp hh
        exact hApart B (List.mem_append_left _ hB) hxB
      · exact hApart E (by simp) hh
    refine ⟨x::I,L.ind_cons hI hxn (fun _ hy=>(hsub (hIS hy)).2),?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · simpa only [List.flatten_cons,List.append_assoc] using (List.mem_append_right A (hsub (hIS hy)).1)
    · simp [Q',hIL]
termination_by Q.length
decreasing_by simp_all

end Greedy
#print axioms clique12_external_at_most_one
#print axioms greedy_lists_last
end EG617R12Parent
