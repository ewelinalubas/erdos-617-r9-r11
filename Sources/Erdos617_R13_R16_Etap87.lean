import Erdos617_R13_R16_Etap86
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617Higher EG617R14F41 EG617R14F27 EG617R15Sharp
set_option maxHeartbeats 0

section FD13Triage
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem fd13_trichotomy {R : List (Fin 145)} (hn : R.Nodup)
    {v : Fin 145} (hv : v∈R) (hvD : (colorGraph c hs i).deg R v=12)
    (hmin : ∀ x∈R,12≤(colorGraph c hs i).deg R x) (hK : NoRed12 G R) :
    let C := (colorGraph c hs i).closed R v
    let F := (colorGraph c hs i).outside R [v]
    194≤(colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F ∨
      ShortPair G R C 23 ∨ ∃ X B P, FD13Shape G R C F X B P := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hC : C.length=13 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCS : C⊆R := (List.filter_sublist ..).subset
  have hCn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hK' : NoRed12 L C := fun T hs' ht hl=>hK T (fun _ hz=>hCS (hs' hz)) ht hl
  change 194≤L.edges2 R-L.edges2 F ∨ ShortPair L R C 23 ∨ ∃ X B P,FD13Shape L R C F X B P
  by_cases h : 194≤L.edges2 R-L.edges2 F
  · exact Or.inl h
  by_cases hS : ShortPair L R C 23
  · exact Or.inr (Or.inl hS)
  apply Or.inr
  apply Or.inr
  have hEQ := fd_q13_hard_equality hs hb i hn hCF hC (fun x hx=>hmin x (hCS hx)) hK'
    (by change L.edges2 R-L.edges2 F<194; omega) hS
  have hout := pack35_no_short_pair_bound hs i hS
  obtain ⟨a,b,d,e,hN,hU,hab,hde⟩:=no_red12_two_nonedge_pairs hs hb i hCn hK' hC
  have hNe := hN
  simp at hNe
  have hR24 : 24≤R.length := by
    have hh : ¬R.length≤(L.outside R [a,b]).length+23 :=
      fun he=>hS ⟨a,hU (by simp),b,hU (by simp),by grind,hab,he⟩
    omega
  have hLen := hCF.length_eq
  simp only [List.length_append,hC] at hLen
  have hFL : F.length=(R.length-24)+11 := by omega
  have hCE := color_tur_cap_general hs hb i hCn 1
  rw [hC] at hCE
  change L.edges2 C≤134 at hCE
  obtain ⟨a,b,d,e,h⟩ := fd13core_exists L hn hCF hC hFL (fun x hx=>hmin x (hCS hx)) hN hU hab hde hout hEQ
  by_cases hh : L.deg F b≤L.deg F a
  · exact fd13_shape_oriented L hCF hn hC hFL hCE h hh (fun x hx=>hmin x (hCS hx)) hout
  · exact fd13_shape_oriented L hCF hn hC hFL hCE (fd13core_swap L h) (by omega)
      (fun x hx=>hmin x (hCS hx)) hout

end FD13Triage

section FD13NewCentre
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem fd13_change_centre {R C F X B P : List V} (hn : R.Nodup) (hCF : C++F~R)
    (hShape : FD13Shape L R C F X B P) {y : V} (hy : y∈P) :
    let T := F.filter (L.adj y)
    T.length=2 ∧ L.deg R y=12 ∧ L.closed R y~B++T := by
  let T := F.filter (L.adj y)
  obtain ⟨hXB,_,_,_,hBcl,hPS,_,_,hLink,_,hBdeg⟩:=hShape
  have hyB := hPS hy
  have hP : (X++B)++F~R := (hXB.append_right _).trans hCF
  have hN := List.nodup_append.mp (hP.nodup_iff.mpr hn)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
  have hNd : (B++T).Nodup := List.nodup_append.mpr
    ⟨hBcl.1,hTn,fun x hx z hz=>hN.2.2 x (List.mem_append_right _ hx) z (List.mem_filter.mp hz).1⟩
  have hC : L.closed R y~B++T := by
    apply (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn) hNd).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxR,hxadj⟩ := List.mem_filter.mp hx
      rcases List.mem_append.mp (hP.symm.subset hxR) with hx|hx
      · rcases List.mem_append.mp hx with hxX|hxB
        · exfalso
          have hnx : x≠y := (List.nodup_append.mp hN.1).2.2 x hxX y hyB
          have he : L.adj y x=false := (L.symm _ _).trans ((hLink x hxX y hyB).mpr hy)
          simp [hnx,he] at hxadj
        · exact List.mem_append_left _ hxB
      · have hnx : x≠y := fun e=>hN.2.2 y (List.mem_append_right _ hyB) x hx e.symm
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,by simpa [hnx] using hxadj⟩)
    · intro hx
      apply List.mem_filter.mpr
      rcases List.mem_append.mp hx with hxB|hxT
      · refine ⟨hP.subset (List.mem_append_left _ (List.mem_append_right _ hxB)),?_⟩
        by_cases e : x=y
        · simp [e]
        · simp [hBcl.2 y hyB x hxB (Ne.symm e)]
      · obtain ⟨hxF,hxy⟩:=List.mem_filter.mp hxT
        exact ⟨hP.subset (List.mem_append_right _ hxF),by simp [hxy]⟩
  have hDeg := hBdeg y hyB
  have hTF : T.length=2 := by change L.deg F y=2; simpa [hy] using hDeg.2
  exact ⟨hTF,hDeg.1,hC⟩

theorem fd13_new_high_side {R C F X B P B₀ T : List V} (hn : R.Nodup) (hCF : C++F~R)
    (hShape : FD13Shape L R C F X B P) (hC : C~B₀++T)
    (hB₀ : Clique L B₀) (hT2 : T.length=2) :
    X~T ∧ B~B₀ := by
  obtain ⟨hXB,hX2,hB11',_,hB,hPB,hPn,hP6,hLink,_,_⟩:=hShape
  have hCn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hN := List.nodup_append.mp (hXB.nodup_iff.mpr hCn)
  have hN' := List.nodup_append.mp (hC.nodup_iff.mp hCn)
  have hXT : X⊆T := by
    intro x hxX
    have hxC := hXB.subset (List.mem_append_left _ hxX)
    rcases List.mem_append.mp (hC.subset hxC) with hxB₀|hxT
    · exfalso
      have hPT : P⊆T := by
        intro z hz
        have hzB := hPB hz
        have hzC := hXB.subset (List.mem_append_right _ hzB)
        rcases List.mem_append.mp (hC.subset hzC) with hzB₀|hzT
        · have hzN : x≠z := hN.2.2 x hxX z hzB
          have hf := (hLink x hxX z hzB).mpr hz
          rw [hB₀.2 x hxB₀ z hzB₀ hzN] at hf
          contradiction
        · exact hzT
      have hh := hPn.length_le_of_subset hPT
      omega
    · exact hxT
  have hTX := subset_of_equal_size hN.1 hN'.2.1 hXT (by omega)
  have hp := (List.perm_ext_iff_of_nodup hN.1 hN'.2.1).mpr (fun _=>⟨fun h=>hXT h,fun h=>hTX h⟩)
  have hperm := (hp.symm.append_right B).trans (hXB.trans hC)
  have hh : T++B~T++B₀ := hperm.trans List.perm_append_comm
  exact ⟨hp,List.perm_append_left_iff _ |>.mp hh⟩

end FD13NewCentre
#print axioms fd13_trichotomy
#print axioms fd13_change_centre
#print axioms fd13_new_high_side
end EG617R12Parent
