import R9PackingRecursion

/- Refines the project-local R8_Complete clique deletion argument to r=9. -/
namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Colour
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

theorem clique_edges9 {C : List (Fin 82)} (hC : Clique G C) (h9 : C.length=9) :
    (colorGraph c hs i).edges2 C=72 := by
  let L := G
  let M := complement L
  have hc : M.Ind C := by
    refine ⟨hC.1,?_⟩
    intro x hx y hy
    by_cases h : x=y
    · subst y; exact M.loopless x
    · have ha := hC.2 x hx y hy h
      change L.adj x y=true at ha
      simp [M,complement,ha]
  have h0 := edges2_ind M hc
  have he := compl_edge_sum L hC.1 h9
  change L.edges2 C+M.edges2 C=(9:Int)*(9-1) at he
  change L.edges2 C=72
  omega

include hb in
theorem cliqueExternal9 {C : List (Fin 82)} (hC : Clique G C) (h9 : C.length=9)
    {x : Fin 82} (out : x∉C) : (colorGraph c hs i).deg C x≤1 := by
  let L := G
  have E := clique_edges9 hs i hC h9
  have cap := colour_cap10 hs hb i (x::C) (List.nodup_cons.mpr ⟨out,hC.1⟩) (by simp [h9])
  have sum := degree_sum_bound_with_split L (x::C) C x (List.Perm.refl _)
  change L.edges2 C=72 at E
  change L.edges2 (x::C)≤74 at cap
  have dd : L.deg (x::C) x=L.deg C x := by simp [Graph.deg,L.loopless]
  rw [dd] at sum
  change L.deg C x≤1
  omega

include hb in
theorem delete_clique9 (S C : List (Fin 82)) (hn : S.Nodup) {b : Nat} (hbnd : b≤8)
    (hBnd : (colorGraph c hs i).Bound S b) (hCS : C⊆S) (hC : Clique G C) (h9 : C.length=9) :
    ∃ R : List (Fin 82), R<+S ∧ R.length+9=S.length ∧
      (colorGraph c hs i).Bound R (b-1) ∧
      (colorGraph c hs i).edges2 R+72≤(colorGraph c hs i).edges2 S ∧ R++C~S := by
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
      fun x hx => cliqueExternal9 hs hb i hC h9 (hD x (hIR hx))
    have hcross := L.cross_le_of_deg I C 1 hdeg
    have hcovered := count_dominated_le_cross L C I
    have hparts := (List.filter_append_perm (fun x => I.any (fun y => L.adj y x)) C).length_eq
    simp only [List.length_append,h9,Int.natCast_one,Int.mul_one] at hparts hcross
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
  have hCE := clique_edges9 hs i hC h9
  change L.edges2 C=72 at hCE
  have hcross0 := L.cross_nonneg R C
  change R.length+C.length=S.length at hsize
  rw [h9] at hsize
  refine ⟨R,List.filter_sublist ..,hsize,hRb,?_,hp⟩
  change L.edges2 R+72≤L.edges2 S
  omega



include hb in
theorem force_block9 (recStep : RecStep9) (terminal : Lower26 c hs i 242)
    (S : List (Fin 82)) (hn : S.Nodup) {d j : Nat} (hd : d≤8) (hj : j<8)
    (hS : S.length=81-d-9*j) (hBnd : (colorGraph c hs i).Bound S (8-j))
    (hBudget : (colorGraph c hs i).edges2 S≤(738:Int)-(d:Int)*((d:Int)+1)-72*(j:Int)) :
    ∃ C : List (Fin 82), C⊆S ∧ Clique G C ∧ C.length=9 := by
  let L := G
  apply Classical.byContradiction
  intro hNot
  have hNo (Q : List (Fin 82)) (hQ : Q⊆S) (hC : Clique L Q) (hQl : Q.length=9) : False :=
    hNot ⟨Q,hQ,hC,hQl⟩
  change L.edges2 S≤(738:Int)-(d:Int)*((d:Int)+1)-72*(j:Int) at hBudget
  by_cases hj5 : j<5
  · have hFlo := colour_recFloor9 hs hb i (5-j) (by omega) recStep terminal S hn
      (show L.Bound S (3+(5-j)) by rwa [show 3+(5-j)=8-j by omega]) hNo
    change (recFloor9 (5-j) S.length:Int)≤L.edges2 S at hFlo
    rw [hS] at hFlo
    have hh := pack9_entry ⟨d,by omega⟩ ⟨j,hj5⟩
    change (738:Int)-(d:Int)*((d:Int)+1)-72*(j:Int)<(recFloor9 (5-j) (81-d-9*j):Int) at hh
    omega
  · have hjCases : j=5 ∨ j=6 ∨ j=7 := by omega
    rcases hjCases with rfl|rfl|rfl
    · have hh := colour_bound_three_max26 hs hb i S hn (show L.Bound S 3 from hBnd) hNo
      omega
    · have hh := colour_bound_two_max17 hs hb i S hn (show L.Bound S 2 from hBnd) hNo
      omega
    · let Q := S.take 9
      have sub : Q<+S := List.take_sublist ..
      have q9 : Q.length=9 := by simp [Q,List.length_take,show 9≤S.length by omega]
      have hQB : L.Bound Q 1 := L.bound_mono (show L.Bound S 1 from hBnd) sub.subset
      exact hNo Q sub.subset (bound_one_clique L (sub.nodup hn) hQB) q9

include hb in
theorem pack9_contradiction (recStep : RecStep9) (terminal : Lower26 c hs i 242)
    (S : List (Fin 82)) (hn : S.Nodup) {d j : Nat} (hd : d≤8) (hj : j≤8)
    (hS : S.length=81-d-9*j) (hBnd : (colorGraph c hs i).Bound S (8-j))
    (hBudget : (colorGraph c hs i).edges2 S≤(738:Int)-(d:Int)*((d:Int)+1)-72*(j:Int)) :
    False := by
  let L := G
  by_cases h : j=8
  · have pos : 0<S.length := by omega
    obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp pos
    have hh := hBnd [u] (by simpa using hu) (L.ind_single u)
    simp [h] at hh
  · obtain ⟨C,hCS,hC,hCl⟩ := force_block9 hs hb i recStep terminal S hn hd (by omega) hS hBnd hBudget
    obtain ⟨T,ht,hTl,hTB,hTE,_⟩ :=
      delete_clique9 hs hb i S C hn (by omega : 8-j≤8) hBnd hCS hC hCl
    have hTL : T.length=81-d-9*(j+1) := by omega
    have hb' : (colorGraph c hs i).Bound T (8-(j+1)) := by
      rwa [show 8-(j+1)=(8-j)-1 by omega]
    have he' : (colorGraph c hs i).edges2 T≤(738:Int)-(d:Int)*((d:Int)+1)-72*((j+1:Nat):Int) := by
      change L.edges2 T+72≤L.edges2 S at hTE
      change L.edges2 S≤(738:Int)-(d:Int)*((d:Int)+1)-72*(j:Int) at hBudget
      change L.edges2 T≤_
      omega
    exact pack9_contradiction recStep terminal T (ht.nodup hn) hd
      (show j+1≤8 by omega) hTL hb' he'
termination_by 8-j
decreasing_by omega

include hb in
theorem rare_colour_with_low9 (recStep : RecStep9) (terminal : Lower26 c hs i 242)
    (rare : (colorGraph c hs i).edges2 (List.finRange 82)≤738)
    (low : ∃ x, (colorGraph c hs i).deg (List.finRange 82) x≤8) : False := by
  let L := G
  let F := List.finRange 82
  have hn : F.Nodup := List.nodup_finRange _
  have hFl : F.length=82 := by simp [F]
  have hFne : F≠[] := by
    intro h
    have hl := congrArg List.length h
    change F.length=0 at hl
    omega
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F hFne
  let W := L.outside F [x]
  let d := L.deg F x
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 8 := L.outside_bound (balanced_bounds hs hb i F)
    (L.ind_single x) (by simpa using hx)
  have hlo := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hFl] at hlo
  change d+1+W.length=82 at hlo
  obtain ⟨y,hy⟩ := low
  have hd : d≤8 := Nat.le_trans (hmin y (List.mem_finRange y)) hy
  have hcut := minimum_removal L F x hn hx hmin
  change L.edges2 W+(d:Int)*((d:Int)+1)≤L.edges2 F at hcut
  change L.edges2 F≤738 at rare
  have hBudget : L.edges2 W≤(738:Int)-(d:Int)*((d:Int)+1)-72*((0:Nat):Int) := by
    simp only [Int.ofNat_zero,Int.mul_zero,Int.sub_zero]
    omega
  exact pack9_contradiction hs hb i recStep terminal W hWn hd (by decide : 0≤8) (by omega) hWb hBudget

end Colour
end EG617R9Work
#print axioms EG617R9Work.rare_colour_with_low9
