import Erdos617_R13_R16_Etap67
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617R12Local EG617R12G35 EG617Higher
set_option maxHeartbeats 0

section R61Reduction
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r61_minimal_using_g35 {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=61)
    (hBnd : (colorGraph c hs i).Bound R 5) (hK : NoRed12 G R)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) :
    (colorGraph c hs i).MinCore 12 R 5 := by
  let L := G
  have ha : L.Alpha R 5 := by
    obtain ⟨a,hal,ha⟩ := L.alpha_exists_of_bound R 5 hBnd
    by_cases h : a=5
    · simpa [h] using ha
    · exfalso
      let S := R.take 49
      have hSR : S⊆R := (List.take_sublist ..).subset
      exact r49_excluded_using_g35 hs hb i ((List.take_sublist ..).nodup hn)
        (by simp [hR]) (fun I hi hI=>Nat.le_trans (ha.1 I (fun _ hx=>hSR (hi hx)) hI) (by omega))
        (fun I hi=>hK I (fun _ hx=>hSR (hi hx))) g35
  refine ⟨hn,ha,by omega,?_⟩
  intro T hTn hTS hTL hex
  obtain ⟨a,ha,haEx⟩ := hex
  have hcase : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl
  · have hne : T≠[] := by intro h; simp [h] at haEx
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil T hne
    have hh := ha.1 [v] (by simpa using hv) (L.ind_single v)
    simp at hh
  · let Q := T.take 12
    have hQT : Q⊆T := (List.take_sublist ..).subset
    exact hK Q (fun _ hx=>hTS (hQT hx))
      (bound_one_clique L ((List.take_sublist ..).nodup hTn) (L.bound_mono ha.1 hQT))
      (by simp [Q,List.length_take,Nat.min_eq_left (show 12≤T.length by omega)])
  · let Q := T.take 24
    have hQT : Q⊆T := (List.take_sublist ..).subset
    exact no24_of_balanced hs hb i ((List.take_sublist ..).nodup hTn)
      (by simp [List.length_take,Nat.min_eq_left (show 24≤T.length by omega)])
      (L.bound_mono ha.1 hQT) (fun I hi=>hK I (fun _ hx=>hTS (hQT (hi hx))))
  · let Q := T.take 37
    have hQT : Q⊆T := (List.take_sublist ..).subset
    exact no_red37 hs hb i ((List.take_sublist ..).nodup hTn)
      (by simp [List.length_take,Nat.min_eq_left (show 37≤T.length by omega)])
      (L.bound_mono ha.1 hQT) (fun I hi=>hK I (fun _ hx=>hTS (hQT (hi hx))))
  · let Q := T.take 49
    have hQT : Q⊆T := (List.take_sublist ..).subset
    exact r49_excluded_using_g35 hs hb i ((List.take_sublist ..).nodup hTn)
      (by simp [List.length_take,Nat.min_eq_left (show 49≤T.length by omega)])
      (L.bound_mono ha.1 hQT) (fun I hi=>hK I (fun _ hx=>hTS (hQT (hi hx)))) g35

include hb in
theorem r61_min_core_k2 {R : List (Fin 145)} (hM : (colorGraph c hs i).MinCore 12 R 5) :
    K2 G R := by
  let L := G
  intro U hu hUR hUL
  have hEven := L.edges2_even U
  apply Classical.byContradiction
  intro hlow
  have he : 128≤L.edges2 U := by change ¬L.edges2 U≤126 at hlow; omega
  have hB := dense12_remainder hs hb i hu hUR hUL he (show 5≤5 by decide) hM.2.1.1
  let F := diff R U
  have hLen := diff_len hM.1 hu hUR
  have hR := L.min_length hM
  change F.length+U.length=R.length at hLen
  have hFL : F.length=49 := by omega
  obtain ⟨a,ha,haa⟩ := L.alpha_exists_of_bound F 4 hB
  exact hM.2.2.2 F (diff_nodup hM.1) diff_sub (by omega) ⟨a,haa,by omega⟩

theorem r61_min_core_degree {R : List (Fin 145)} (hM : (colorGraph c hs i).MinCore 12 R 5) :
    ∀ x∈R, 12≤(colorGraph c hs i).deg R x := by
  let L := G
  intro x hx
  let F := L.outside R [x]
  have hR := L.min_length hM
  have hlen := (L.closed_perm R x).length_eq
  simp only [List.length_append,L.closed_length hM.1 hx] at hlen
  change L.deg R x+1+F.length=R.length at hlen
  have hFB : L.Bound F 4 := L.outside_bound hM.2.1.1 (L.ind_single x) (by simpa using hx)
  obtain ⟨a,hal,ha⟩ := L.alpha_exists_of_bound F 4 hFB
  have hsub : F⊆R := fun _ h => (L.outside_mem.mp h).1
  have hno := hM.2.2.2 F ((List.filter_sublist ..).nodup hM.1) hsub (by omega)
  change 12≤L.deg R x
  by_cases h : 12≤L.deg R x
  · exact h
  · exact False.elim (hno ⟨a,ha,by omega⟩)

end R61Reduction
#print axioms r61_minimal_using_g35
#print axioms r61_min_core_k2
#print axioms r61_min_core_degree
end EG617R12Parent
