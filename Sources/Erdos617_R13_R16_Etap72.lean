import Erdos617_R13_R16_Etap71
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp
set_option maxHeartbeats 0

section Pack
variable {V : Type} [DecidableEq V] (L : Graph V)

def Packing12 (S R : List V) (Q : List (List V)) : Prop :=
  R++Q.flatten~S ∧ ∀ T∈Q, T.length=12 ∧ Clique L T

omit [DecidableEq V] in
theorem packing12_length {S R : List V} {Q : List (List V)} (h : Packing12 L S R Q) :
    R.length+12*Q.length=S.length := by
  have hh := h.1.length_eq
  have hp : Q.flatten.length=12*Q.length := by
    have hc := h.2
    clear h hh
    induction Q with
    | nil => simp
    | cons A B ih =>
      have hA := (hc A (by simp)).1
      have hB := ih (fun T ht=>hc T (List.mem_cons_of_mem _ ht))
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      omega
  rw [List.length_append,hp] at hh
  exact hh

theorem packing12_edge_budget {S R : List V} {Q : List (List V)} (h : Packing12 L S R Q) :
    L.edges2 R+132*Q.length≤L.edges2 S := by
  have hp : 132*(Q.length : Int)≤L.edges2 Q.flatten := by
    have hc := h.2
    clear h
    induction Q with
    | nil => simp [Graph.edges2,Graph.cross]
    | cons A B ih =>
      obtain ⟨hl,ha⟩ := hc A (by simp)
      have hB := ih (fun T ht=>hc T (List.mem_cons_of_mem _ ht))
      have hf := clique_edge_formula L ha
      rw [hl] at hf
      have hE := edges2_partition L (List.Perm.refl (A++B.flatten))
      have hX := L.cross_nonneg A B.flatten
      change L.edges2 (A::B).flatten=L.edges2 A+L.edges2 B.flatten+2*L.cross A B.flatten at hE
      simp only [List.length_cons] at *
      omega
  have hE := edges2_partition L h.1
  have hC := L.cross_nonneg R Q.flatten
  omega

omit [DecidableEq V] in
theorem packing12_max_aux {S : List V} {k : Nat}
    (hBound : ∀ R (Q : List (List V)), Packing12 L S R Q → Q.length≤k) :
    ∃ (R : List V) (Q : List (List V)), Packing12 L S R Q ∧
      ∀ U (T : List (List V)), Packing12 L S U T → T.length≤Q.length := by
  induction k with
  | zero =>
    exact ⟨S,[],⟨by simp,by simp⟩,fun U T hT=>by simpa using hBound U T hT⟩
  | succ k ih =>
    by_cases h : ∃ (R : List V) (Q : List (List V)), Packing12 L S R Q ∧ Q.length=k+1
    · obtain ⟨R,Q,hQ,hQL⟩:=h
      exact ⟨R,Q,hQ,fun U T hT=>by rw [hQL]; exact hBound U T hT⟩
    · exact ih (fun R Q hQ=>by
        have h1 := hBound R Q hQ
        have h2 : Q.length≠k+1 := fun he=>h ⟨R,Q,hQ,he⟩
        omega)

omit [DecidableEq V] in
theorem packing12_max_exists (S : List V) :
    ∃ (R : List V) (Q : List (List V)), Packing12 L S R Q ∧
      ∀ U (T : List (List V)), Packing12 L S U T → T.length≤Q.length := by
  apply packing12_max_aux L (k:=S.length/12)
  intro R Q h
  have hh := packing12_length L h
  omega

theorem packing12_max_remainder_no_clique {S R : List V} {Q : List (List V)}
    (hn : S.Nodup) (h : Packing12 L S R Q)
    (hmax : ∀ U (T : List (List V)), Packing12 L S U T → T.length≤Q.length) :
    ∀ A : List V, A⊆R → Clique L A → A.length=12 → False := by
  intro A hAR hA hAL
  have hRn := (List.nodup_append.mp (h.1.nodup_iff.mpr hn)).1
  have hd := diff_perm hRn hA.1 hAR
  have he : Packing12 L S (diff R A) (A::Q) := by
    refine ⟨?_,?_⟩
    · change diff R A++(A++Q.flatten)~S
      rw [←List.append_assoc]
      exact (hd.append_right _).trans h.1
    · intro T ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨hAL,hA⟩
      · exact h.2 T ht
  have hh := hmax _ _ he
  simp at hh
  omega

end Pack

section Final12
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r12_no_feasible_packing {R : List (Fin 145)} {Q : List (List (Fin 145))}
    (hQ : Packing12 G (List.finRange 145) R Q)
    (hE : (colorGraph c hs i).edges2 (List.finRange 145)≤1740)
    (hK : NoRed12 G R)
    (hB : (colorGraph c hs i).Bound R (12-Q.length))
    (hFD : 0≤(colorGraph c hs i).edges2 R-42*(R.length : Int)+352*((12-Q.length : Nat) : Int))
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) : False := by
  let L := G
  let s := 12-Q.length
  have hLen := packing12_length L hQ
  rw [List.length_finRange] at hLen
  have hp : Q.length≤12 := by omega
  have hSR : R.length=12*s+1 := by dsimp [s]; omega
  have hRn := (List.nodup_append.mp (hQ.1.nodup_iff.mpr (List.nodup_finRange _))).1
  have hBud := packing12_edge_budget L hQ
  change L.edges2 R+132*(Q.length : Int)≤L.edges2 (List.finRange 145) at hBud
  change L.edges2 (List.finRange 145)≤1740 at hE
  change 0≤L.edges2 R-42*(R.length : Int)+352*(s : Int) at hFD
  change L.Bound R s at hB
  have hc : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by dsimp [s] at *; omega
  rcases hc with h0|h1|h2|h3|h4|h5
  · have hne : R≠[] := by intro h; rw [h] at hSR; simp at hSR
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil R hne
    have hh := hB [v] (by simpa using hv) (L.ind_single v)
    simp [h0] at hh
  · let U := R.take 12
    have hu : U⊆R := (List.take_sublist ..).subset
    have hb' : L.Bound U 1 := by rw [h1] at hB; exact L.bound_mono hB hu
    exact hK U hu (bound_one_clique L ((List.take_sublist ..).nodup hRn) hb')
      (by simp [U,List.length_take,Nat.min_eq_left (show 12≤R.length by omega)])
  · let U := R.take 24
    have hu : U⊆R := (List.take_sublist ..).subset
    have hb' : L.Bound U 2 := by rw [h2] at hB; exact L.bound_mono hB hu
    exact no24_of_balanced hs hb i ((List.take_sublist ..).nodup hRn)
      (by simp [List.length_take,Nat.min_eq_left (show 24≤R.length by omega)])
      hb' (fun I hi=>hK I (fun _ hx=>hu (hi hx)))
  · rw [h3] at hB
    exact no_red37 hs hb i hRn (by omega) hB hK
  · rw [h4] at hB
    exact r49_excluded_using_g35 hs hb i hRn (by omega) hB hK g35
  · rw [h5] at hB
    have hq : Q.length=7 := by dsimp [s] at h5; omega
    exact r61_no_red12_excluded hs hb i hRn (by omega) hB hK (by change L.edges2 R≤816; rw [hq] at hBud; omega)

end Final12

/-- The outstanding analytic inputs are listed explicitly: DV on a largest
    packing in a rare colour, the FD bound on its remainder, and sharp G35. -/
theorem erdos617_r12_of_packing_and_sharp35
    (dv_fd : ∀ (c : Fin 145 → Fin 145 → Fin 12) (hs : ∀ x y,c x y=c y x),
      EG617.Balanced 12 c → ∀ i : Fin 12,
      (colorGraph c hs i).edges2 (List.finRange 145)≤1740 →
      ∀ R Q, Packing12 (colorGraph c hs i) (List.finRange 145) R Q →
        (∀ U T,Packing12 (colorGraph c hs i) (List.finRange 145) U T → T.length≤Q.length) →
        (colorGraph c hs i).Bound R (12-Q.length) ∧
        0≤(colorGraph c hs i).edges2 R-42*(R.length : Int)+352*((12-Q.length : Nat) : Int))
    (g35 : ∀ (c : Fin 145 → Fin 145 → Fin 12) (hs : ∀ x y,c x y=c y x),
      EG617.Balanced 12 c → ∀ i : Fin 12, ∀ S : List (Fin 145),
      S.Nodup → S.length=35 → K2 (colorGraph c hs i) S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) : EG617.P 12 := by
  apply (EG617.iff_no_balanced 12).mpr
  intro c hs hb
  obtain ⟨i,hi⟩ := rare_color (r:=12) (by decide) c hs
  change (colorGraph c hs i).edges2 (List.finRange 145)≤1740 at hi
  obtain ⟨R,Q,hQ,hmax⟩ := packing12_max_exists (colorGraph c hs i) (List.finRange 145)
  have hn := List.nodup_finRange 145
  obtain ⟨hB,hFD⟩ := dv_fd c hs hb i hi R Q hQ hmax
  exact r12_no_feasible_packing hs hb i hQ hi (packing12_max_remainder_no_clique _ hn hQ hmax)
    hB hFD (g35 c hs hb i)

#print axioms erdos617_r12_of_packing_and_sharp35
end EG617R12Parent
