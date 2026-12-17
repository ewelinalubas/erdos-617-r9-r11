import R7_RegularReduction
namespace EG617R7Light
open List EG617Core EG617Local

theorem choose_free_from_cross {V : Type} (L : Graph V) {I C : List V}
    (hi : L.Ind I) (hdis : ∀ x∈I,x∉C) (hcross : L.cross I C<(C.length:Int)) :
    ∃ v∈C,L.Ind (v::I) := by
  have hc := count_dominated_le_cross L C I
  have hp := (List.filter_append_perm (fun x => I.any (fun y => L.adj y x)) C).length_eq
  simp only [List.length_append] at hp
  have hpos : 0 < (C.filter (fun x => !(I.any (fun y => L.adj y x)))).length := by omega
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp hpos
  obtain ⟨hvC,hvNo⟩ := List.mem_filter.mp hv
  refine ⟨v,hvC,L.ind_cons hi (fun hvI => hdis v hvI hvC) ?_⟩
  intro y hy
  cases h : L.adj y v
  · exact (L.symm _ _).trans h
  · have hh : I.any (fun y => L.adj y v)=true := List.any_eq_true.mpr ⟨y,hy,h⟩
    rw [hh] at hvNo
    contradiction

section
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

include hb in
theorem extend_over_cliques7 (Bs : List (List (Fin 50))) (I : List (Fin 50))
    (hBs : Bs.flatten.Nodup) (hI : (colorGraph c hs i).Ind I)
    (hdis : ∀ x∈I,x∉Bs.flatten)
    (hcl : ∀ A∈Bs,Clique G A ∧ A.length=7)
    (hsize : I.length+Bs.length≤7) :
    ∃ J : List (Fin 50), (colorGraph c hs i).Ind J ∧ I⊆J ∧ J⊆I++Bs.flatten ∧
        J.length=I.length+Bs.length := by
  let L := G
  induction Bs generalizing I with
  | nil => exact ⟨I,hI,(fun _ hx => hx),(by simp),by simp⟩
  | cons A Bs ih =>
    rw [List.flatten_cons,List.nodup_append] at hBs
    obtain ⟨ha,hBs,hAdis⟩ := hBs
    have ⟨hA,hAl⟩ := hcl A (by simp)
    have hDisA : ∀ x∈I,x∉A :=
      fun x hx hxA => hdis x hx (List.mem_flatten.mpr ⟨A,by simp,hxA⟩)
    have hdeg : ∀ x∈I,L.deg A x≤1 :=
      fun x hx => clique_external_degree hs hb i hA hAl (hDisA x hx)
    have hcross := L.cross_le_of_deg I A 1 hdeg
    have hcross' : L.cross I A < (A.length:Int) := by simp only [Int.natCast_one,Int.mul_one] at hcross; simp at hsize; omega
    obtain ⟨v,hv,hvI⟩ := choose_free_from_cross L hI hDisA hcross'
    have hDisTail : ∀ x∈v::I,x∉Bs.flatten := by
      intro x hx hh
      rcases List.mem_cons.mp hx with hx|hx
      · exact hAdis v hv x hh hx.symm
      · exact hdis x hx (by simp [hh])
    have hsize' : (v::I).length+Bs.length≤7 := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hsize
    obtain ⟨J,hJ,hIJ,hJB,hJl⟩ := ih (v::I) hBs hvI hDisTail
      (fun A h => hcl A (by simp [h])) hsize'
    refine ⟨J,hJ,(fun x hx => hIJ (by simp [hx])),?_,?_⟩
    · intro x hx
      have hh := hJB hx
      simp only [List.flatten_cons,List.mem_append,List.mem_cons] at hh ⊢
      rcases hh with (rfl|hi)|hb'
      · exact Or.inr (Or.inl hv)
      · exact Or.inl hi
      · exact Or.inr (Or.inr hb')
    · simp only [List.length_cons] at hJl ⊢
      omega

end
#print axioms choose_free_from_cross
#print axioms extend_over_cliques7
end EG617R7Light
