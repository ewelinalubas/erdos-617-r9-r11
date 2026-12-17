import R7_UpperFloors
namespace EG617R7Light
open List EG617Core EG617Local

section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

theorem clique_edges7 {C : List (Fin 50)} (hC : Clique G C) (h7 : C.length=7) :
    (colorGraph c hs i).edges2 C=42 := by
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
  have he := compl_edge_sum L hC.1 h7
  change L.edges2 C+M.edges2 C=(7:Int)*(7-1) at he
  change L.edges2 C=42
  omega

include hb in
theorem delete_clique7 (S C : List (Fin 50)) (hn : S.Nodup) {b : Nat} (hbnd : b≤6)
    (hBnd : (colorGraph c hs i).Bound S b) (hCS : C⊆S) (hC : Clique G C) (h7 : C.length=7) :
    ∃ R : List (Fin 50), R<+S ∧ R.length+7=S.length ∧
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
  exact ⟨R,List.filter_sublist ..,hsize,hRb,by change L.edges2 R+42≤L.edges2 S; omega⟩

include hb in
theorem colour_no_bound_three_large (S : List (Fin 50)) (hn : S.Nodup)
    (h22 : 22≤S.length) (h3 : (colorGraph c hs i).Bound S 3) : False := by
  let L := G
  classical
  by_cases hNo : ∀ Q : List (Fin 50),Q⊆S → Clique L Q → Q.length=7 → False
  · have h := colour_bound_three_max21 hs hb i S hn h3 hNo
    omega
  have hEx : ∃ C : List (Fin 50), C⊆S ∧ Clique L C ∧ C.length=7 := by
    apply Classical.byContradiction
    intro h
    exact hNo (fun C h1 h2 h3 => h ⟨C,h1,h2,h3⟩)
  obtain ⟨C,hCS,hC,h7⟩ := hEx
  obtain ⟨R,hRS,hRl,hRb,_⟩ := delete_clique7 hs hb i S C hn (by decide : 3≤6) h3 hCS hC h7
  have hRn := hRS.nodup hn
  by_cases hNo : ∀ Q : List (Fin 50),Q⊆R → Clique L Q → Q.length=7 → False
  · have h := colour_bound_two_max13 hs hb i R hRn hRb hNo
    omega
  have hEx : ∃ C : List (Fin 50), C⊆R ∧ Clique L C ∧ C.length=7 := by
    apply Classical.byContradiction
    intro h
    exact hNo (fun C h1 h2 h3 => h ⟨C,h1,h2,h3⟩)
  obtain ⟨C,hCR,hC,h7⟩ := hEx
  obtain ⟨T,hTR,hTl,hTb,_⟩ := delete_clique7 hs hb i R C hRn (by decide : (3-1 : Nat)≤6) hRb hCR hC h7
  let Q := T.take 8
  have hQT : Q<+T := List.take_sublist ..
  have hQl : Q.length=8 := by simp [Q,List.length_take,Nat.min_eq_left (show 8≤T.length by omega)]
  have hQn : Q.Nodup := hQT.nodup (hTR.nodup hRn)
  have hCli : Clique L Q := bound_one_clique L hQn (L.bound_mono hTb hQT.subset)
  have hCap := colour_cap8 hs hb i Q hQn hQl
  have hMi : (complement L).Ind Q := by
    refine ⟨hQn,?_⟩
    intro x hx y hy
    by_cases h : x=y
    · subst y; exact (complement L).loopless x
    · simp [complement,hCli.2 x hx y hy h]
  have h0 := edges2_ind (complement L) hMi
  have he := compl_edge_sum L hQn hQl
  change L.edges2 Q≤44 at hCap
  omega


private theorem entry_inequalities : ∀ d : Fin 7,
    (350 : Int)-(d.val : Int)*(d.val+1)<(floor6Table (49-d.val) : Int) ∧
    (308 : Int)-(d.val : Int)*(d.val+1)<(floor5Table (42-d.val) : Int) ∧
    (266 : Int)-(d.val : Int)*(d.val+1)<(floor4Table (35-d.val) : Int) := by
  decide +kernel

include hb in
theorem no_rare_degree_at_most_six {x : Fin 50}
    (hRare : (colorGraph c hs i).edges2 (List.finRange 50)≤350)
    (hmin : ∀ y : Fin 50,(colorGraph c hs i).deg (List.finRange 50) x≤
      (colorGraph c hs i).deg (List.finRange 50) y)
    (hd : (colorGraph c hs i).deg (List.finRange 50) x≤6) : False := by
  let L := G
  let F := List.finRange 50
  let W := L.outside F [x]
  let d := L.deg F x
  have hn : F.Nodup := List.nodup_finRange _
  have hx : x∈F := List.mem_finRange x
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hB : L.Bound W 6 := L.outside_bound (balanced_bounds hs hb i F)
    (L.ind_single x) (by simpa using hx)
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx] at hlen
  change d+1+W.length=50 at hlen
  change d≤6 at hd
  have hcut := minimum_removal L F x hn hx (fun y _ => hmin y)
  change L.edges2 W+(d:Int)*((d:Int)+1)≤L.edges2 F at hcut
  change L.edges2 F≤350 at hRare
  have hD := entry_inequalities ⟨d,by omega⟩
  change (350:Int)-(d:Int)*(d+1)<(floor6Table (49-d):Int) ∧
    (308:Int)-(d:Int)*(d+1)<(floor5Table (42-d):Int) ∧
    (266:Int)-(d:Int)*(d+1)<(floor4Table (35-d):Int) at hD
  have hW7 : ∃ C : List (Fin 50),C⊆W ∧ Clique L C ∧ C.length=7 := by
    apply Classical.byContradiction
    intro hno
    have hh := colour_floor6_table hs hb i W hWn (by omega) (by omega) hB
      (fun Q hQ hCli hL => hno ⟨Q,hQ,hCli,hL⟩)
    rw [show W.length=49-d by omega] at hh
    change (floor6Table (49-d) : Int)≤L.edges2 W at hh
    omega
  obtain ⟨C,hCW,hC,hC7⟩ := hW7
  obtain ⟨W1,hW1W,hW1l,hW1b,hW1e⟩ :=
    delete_clique7 hs hb i W C hWn (by decide : 6≤6) hB hCW hC hC7
  have hW1n := hW1W.nodup hWn
  have hW17 : ∃ C : List (Fin 50),C⊆W1 ∧ Clique L C ∧ C.length=7 := by
    apply Classical.byContradiction
    intro hno
    have hh := colour_floor5_table hs hb i W1 hW1n hW1b
      (fun Q hQ hCli hL => hno ⟨Q,hQ,hCli,hL⟩)
    rw [show W1.length=42-d by omega] at hh
    change (floor5Table (42-d) : Int)≤L.edges2 W1 at hh
    change L.edges2 W1+42≤L.edges2 W at hW1e
    omega
  obtain ⟨C,hCW1,hC,hC7⟩ := hW17
  obtain ⟨W2,hW2W,hW2l,hW2b,hW2e⟩ :=
    delete_clique7 hs hb i W1 C hW1n (by decide : (6-1 : Nat)≤6) hW1b hCW1 hC hC7
  have hW2n := hW2W.nodup hW1n
  have hW27 : ∃ C : List (Fin 50),C⊆W2 ∧ Clique L C ∧ C.length=7 := by
    apply Classical.byContradiction
    intro hno
    have hh := colour_floor4_table hs hb i W2 hW2n hW2b
      (fun Q hQ hCli hL => hno ⟨Q,hQ,hCli,hL⟩)
    rw [show W2.length=35-d by omega] at hh
    change (floor4Table (35-d) : Int)≤L.edges2 W2 at hh
    change L.edges2 W1+42≤L.edges2 W at hW1e
    change L.edges2 W2+42≤L.edges2 W1 at hW2e
    omega
  obtain ⟨C,hCW2,hC,hC7⟩ := hW27
  obtain ⟨W3,hW3W,hW3l,hW3b,_⟩ :=
    delete_clique7 hs hb i W2 C hW2n (by decide : (6-1-1 : Nat)≤6) hW2b hCW2 hC hC7
  exact colour_no_bound_three_large hs hb i W3 (hW3W.nodup hW2n) (by omega) hW3b

end Colour
#print axioms delete_clique7
#print axioms colour_no_bound_three_large
#print axioms no_rare_degree_at_most_six
end EG617R7Light
