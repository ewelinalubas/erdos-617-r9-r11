import R7_RegularFloors
namespace EG617R7Light
open List EG617Core EG617Local

section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c)
local notation "F" => (List.finRange 50)

include hb in
theorem rare_regular7 :
    ∃ i : Fin 7, (colorGraph c hs i).edges2 F≤350 ∧
      ∀ x,(colorGraph c hs i).deg F x=7 := by
  obtain ⟨i,hi⟩ := rare_color (r:=7) (by decide) c hs
  let L := colorGraph c hs i
  have he : L.edges2 F≤350 := hi
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by decide)
  have hlo : ¬L.deg F x≤6 := fun h =>
    no_rare_degree_at_most_six hs hb i he (fun y => hmin y (List.mem_finRange y)) h
  have h7 : ∀ y,7≤L.deg F y := fun y => by have h := hmin y (List.mem_finRange y); omega
  refine ⟨i,he,?_⟩
  intro y
  let R := (List.finRange 50).erase y
  have hp : y::R~F := (List.perm_cons_erase (List.mem_finRange y)).symm
  have hn : R.length=49 := by simp [R,List.length_erase_of_mem (List.mem_finRange y)]
  have hlow := L.cross_ge_of_deg R F 7 (fun z _ => h7 z)
  rw [hn] at hlow
  have hv := L.cross_perm_left hp F
  rw [L.cross_cons] at hv
  change (L.deg F y : Int)+L.cross R F=L.edges2 F at hv
  change L.deg F y=7
  have h := h7 y
  omega

variable (i : Fin 7)
local notation "G" => (colorGraph c hs i)
include hb in
theorem regular_has_clique7 (he : (colorGraph c hs i).edges2 F≤350)
    (hreg : ∀ x,(colorGraph c hs i).deg F x=7) :
    ∃ C : List (Fin 50), C⊆F ∧ Clique G C ∧ C.length=7 := by
  let L := G
  let x : Fin 50 := 0
  let W := L.outside F [x]
  have hx : x∈F := List.mem_finRange x
  have hn : (List.finRange 50).Nodup := List.nodup_finRange _
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWsub : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hB : L.Bound W 6 := L.outside_bound (balanced_bounds hs hb i F)
    (L.ind_single x) (by simp)
  have hcut := star7_cost_of_cap L F x hn hx (hreg x)
    (fun y _ => Nat.le_of_eq (hreg y).symm) (fun Q _ hQn hQL => colour_cap8 hs hb i Q hQn hQL)
  change L.edges2 W+68≤L.edges2 F at hcut
  have hlo := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hreg x,List.length_finRange] at hlo
  change 7+1+W.length=50 at hlo
  have hW : W.length=42 := by omega
  apply Classical.byContradiction
  intro hc
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ hCli hL => hc ⟨Q,(fun _ hv => hWsub (hQ hv)),hCli,hL⟩
  have hh := colour_floor6_42 hs hb i W hWn hW hB hNoW
  change 284≤L.edges2 W at hh
  change L.edges2 F≤350 at he
  omega

include hb in
theorem delete_clique7_exact (S C : List (Fin 50)) (hn : S.Nodup) {b : Nat} (hbnd : b≤6)
    (hBnd : (colorGraph c hs i).Bound S b) (hCS : C⊆S) (hC : Clique G C) (h7 : C.length=7) :
    ∃ R : List (Fin 50), R<+S ∧ R++C~S ∧ R.length+7=S.length ∧
      (colorGraph c hs i).Bound R (b-1) ∧
      (colorGraph c hs i).edges2 R+42≤(colorGraph c hs i).edges2 S := by
  let L := G
  let R := S.filter (fun x => !C.contains x)
  obtain ⟨hRn,hRS,hsize,hD⟩ := split_subset hn hC.1 hCS
  have hp : R++C~S := Graph.subset_perm S C hn hC.1 hCS
  have hRb : L.Bound R (b-1) := by
    intro I hIR hI
    by_cases hi : I.length≤b-1
    · exact hi
    have hIS : I⊆S := fun _ h => hRS (hIR h)
    have hmax := hBnd I hIS hI
    have hdeg : ∀ x∈I,L.deg C x≤1 :=
      fun x hx => clique_external_degree hs hb i hC h7 (hD x (hIR hx))
    have hcross := L.cross_le_of_deg I C 1 hdeg
    have hcovered := count_dominated_le_cross L C I
    have hparts := (List.filter_append_perm (fun x => I.any (fun y => L.adj y x)) C).length_eq
    simp only [List.length_append,h7,Int.natCast_one,Int.mul_one] at hparts hcross
    have hpos : 0<(C.filter fun x => !(I.any fun y => L.adj y x)).length := by omega
    obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨hvC,hvNo⟩ := List.mem_filter.mp hv
    have hnew : v∉I := fun hx => hD v (hIR hx) hvC
    have hantic : ∀ y∈I,L.adj v y=false := by
      intro y hy
      cases ha : L.adj y v
      · exact (L.symm _ _).trans ha
      · have ht : I.any (fun y => L.adj y v)=true := List.any_eq_true.mpr ⟨y,hy,ha⟩
        change !(I.any (fun y => L.adj y v))=true at hvNo
        rw [ht] at hvNo
        contradiction
    have hsub : v::I⊆S := by
      intro x hx
      exact (List.mem_cons.mp hx).elim (fun h => h ▸ hCS hvC) (fun h => hIS h)
    have hbad := hBnd _ hsub (L.ind_cons hI hnew hantic)
    simp only [List.length_cons] at hbad
    omega
  have hSplit := cross_split L R C
  have hE := L.edges2_perm hp
  have hCE := clique_edges7 hs i hC h7
  change L.edges2 C=42 at hCE
  have hcross0 := L.cross_nonneg R C
  change R.length+C.length=S.length at hsize
  rw [h7] at hsize
  exact ⟨R,List.filter_sublist ..,hp,hsize,hRb,by change L.edges2 R+42≤L.edges2 S; omega⟩

include hb in
theorem regular_clique_star (Q : List (Fin 50)) (hQ : Clique G Q) (h7 : Q.length=7)
    {x : Fin 50} (hxQ : x∈Q)
    (he : (colorGraph c hs i).edges2 F≤350) (hreg : ∀ x,(colorGraph c hs i).deg F x=7) :
    let D := (colorGraph c hs i).closed F x
    let W := (colorGraph c hs i).outside F [x]
    D.length=8 ∧ W.length=42 ∧ (colorGraph c hs i).edges2 W≤282 ∧
      (colorGraph c hs i).cross W D≤12 := by
  let L := G
  let D := L.closed F x
  let W := L.outside F [x]
  have hx : x∈F := List.mem_finRange x
  have hn : (List.finRange 50).Nodup := List.nodup_finRange _
  have hDn : D.Nodup := (List.filter_sublist ..).nodup hn
  have hD : D.length=8 := by rw [show D=L.closed F x from rfl,L.closed_length hn hx,hreg x]
  have hWD : D++W~F := L.closed_perm F x
  have hlen := hWD.length_eq
  rw [List.length_append,hD,List.length_finRange] at hlen
  have hW : W.length=42 := by omega
  have hQsub : Q⊆D := by
    intro y hy
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,?_⟩
    by_cases h : y=x
    · simp [h]
    · have ha := hQ.2 x hxQ y hy (Ne.symm h)
      change L.adj x y=true at ha
      simp [ha]
  let R := D.filter (fun v => !Q.contains v)
  obtain ⟨_,hRD,hRl,hRQ⟩ := split_subset hDn hQ.1 hQsub
  change R.length+Q.length=D.length at hRl
  rw [hD,h7] at hRl
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<R.length)
  have hyne : y≠x := fun h => hRQ y hy (h ▸ hxQ)
  have hxy : L.adj x y=true := by
    have hh := (List.mem_filter.mp (hRD hy)).2
    simpa [hyne] using hh
  have hDy : 1≤L.deg D y := List.length_pos_iff_exists_mem.mpr
    ⟨x,List.mem_filter.mpr ⟨hQsub hxQ,(L.symm _ _).trans hxy⟩⟩
  have hR1 : R.length=1 := by omega
  have hRy : R~[y] := by
    cases h : R with
    | nil => simp [h] at hy
    | cons a T =>
      rw [h] at hR1 hy
      have hh : T=[] := List.length_eq_zero_iff.mp (by change T.length+1=1 at hR1; omega)
      subst T
      have hy' : y=a := by simpa using hy
      subst a
      exact List.Perm.refl _
  have hSplit : y::Q~D := ((hRy.append_right Q).symm.trans (Graph.subset_perm D Q hDn hQ.1 hQsub))
  have hRem := L.removed_vertex D Q y hSplit
  have hQe := clique_edges7 hs i hQ h7
  change L.edges2 Q=42 at hQe
  have hDe : 44≤L.edges2 D := by omega
  have hCD := L.cross_le_of_deg D F 7 (fun v _ => Nat.le_of_eq (hreg v))
  rw [hD] at hCD
  have hCross : L.cross D F=L.edges2 D+L.cross D W := by
    rw [L.cross_sym D F,← L.cross_perm_left hWD D,L.cross_append_left,L.cross_sym W D]
    rfl
  have hCW : L.cross W D≤12 := by rw [L.cross_sym W D]; omega
  have hCut := star7_cost_of_cap L F x hn hx (hreg x)
    (fun y _ => Nat.le_of_eq (hreg y).symm) (fun A _ hAn hAL => colour_cap8 hs hb i A hAn hAL)
  change L.edges2 W+68≤L.edges2 F at hCut
  change L.edges2 F≤350 at he
  refine ⟨hD,hW,?_,hCW⟩
  change L.edges2 W≤282
  omega


include hb in
theorem regular_residual21_cost {x : Fin 50} (Q : List (Fin 50)) (hQ : Clique G Q)
    (h7 : Q.length=7) (hxQ : x∈Q)
    (he : (colorGraph c hs i).edges2 F≤350) (hreg : ∀ x,(colorGraph c hs i).deg F x=7)
    {R : List (Fin 50)} (hRn : R.Nodup)
    (hRS : R⊆(colorGraph c hs i).outside F [x]) (hR : R.length=21) :
    (colorGraph c hs i).edges2 R≤147 := by
  let L := G
  let W := L.outside F [x]
  let D := L.closed F x
  let B := W.filter (fun y => !R.contains y)
  have ⟨_,hW42,hWe,hCut⟩ := regular_clique_star hs hb i Q hQ h7 hxQ he hreg
  change W.length=42 at hW42
  change L.edges2 W≤282 at hWe
  change L.cross W D≤12 at hCut
  have hWn : W.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange _)
  have hBW : B⊆W := (List.filter_sublist ..).subset
  have hWR : B++R~W := Graph.subset_perm W R hWn hRn hRS
  have hBl := hWR.length_eq
  rw [List.length_append,hW42,hR] at hBl
  have hB21 : B.length=21 := by omega
  have hBD := L.cross_perm_left hWR D
  rw [L.cross_append_left] at hBD
  have hRD0 := L.cross_nonneg R D
  have hBD12 : L.cross B D≤12 := by omega
  have hBF := L.cross_ge_of_deg B F 7 (fun y _ => Nat.le_of_eq (hreg y).symm)
  rw [hB21] at hBF
  have hC : D++W~F := L.closed_perm F x
  have hcross : L.cross B F = L.cross B D+L.cross B W := by
    rw [L.cross_sym B F,← L.cross_perm_left hC B,L.cross_append_left,L.cross_sym D B,L.cross_sym W B]
  have hOut := L.removed_ge_cross W B R hWR
  change L.edges2 R≤147
  omega

end Colour
#print axioms rare_regular7
#print axioms regular_has_clique7
#print axioms regular_clique_star
#print axioms regular_residual21_cost
end EG617R7Light
