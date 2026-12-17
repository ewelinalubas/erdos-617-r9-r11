import R8_FloorRecursion
import R7_Extend
/-
  Complete Lean proof of Erdős #617 for r = 8. The earlier mathematical proof
  is Robert Sneiderman, r7-r8/main.tex. This formal route uses a kernel-checked
  floor table, and a regular-case independent transversal in place of Brooks.
-/
namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light
set_option maxHeartbeats 500000

def pivotCost (d : Nat) := if d=8 then 86 else d*(d+1)

set_option maxHeartbeats 0 in
theorem pack_entry_check (d : Fin 9) (j : Fin 4) :
    (520:Int)-pivotCost d.val-56*(j.val:Int) < (recFloor (4-j.val) (64-d.val-8*j.val):Int) := by
  decide +revert +kernel

private theorem freeVertex {V : Type} (L : Graph V) {I C : List V}
    (h : L.cross I C < (C.length : Int)) :
    ∃ a∈C, ∀ b∈I, L.adj b a=false := by
  have hc := count_dominated_le_cross L C I
  have hp := (List.filter_append_perm (fun x => I.any (fun y => L.adj y x)) C).length_eq
  simp only [List.length_append] at hp
  have hpos : 0 < (C.filter (fun x => !(I.any (fun y => L.adj y x)))).length := by omega
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp hpos
  obtain ⟨ha,hNo⟩ := List.mem_filter.mp ha
  refine ⟨a,ha,?_⟩
  intro b hb'
  cases he : L.adj b a
  · rfl
  · have hh : I.any (fun y => L.adj y a)=true := List.any_eq_true.mpr ⟨b,hb',he⟩
    rw [hh] at hNo
    contradiction

private theorem clique_deg_local {V : Type} [DecidableEq V] (L : Graph V) {Q : List V}
    (hQ : Clique L Q) {x : V} (hx : x∈Q) :
    L.deg Q x=Q.length-1 := by
  have h : Q.filter (L.adj x) = Q.erase x := by
    have hh : Q.erase x = Q.filter (fun y => decide (y ≠ x)) := by
      exact (List.Nodup.erase_eq_filter hQ.1 x).trans (List.filter_congr (fun y _ => by by_cases h : y=x <;> simp [h]))
    rw [hh]
    apply List.filter_congr
    intro y hy
    by_cases he : y=x
    · subst y; simp [L.loopless]
    · have ha := hQ.2 x hx y hy (Ne.symm he)
      simp [ha,he]
  change (Q.filter (L.adj x)).length=_
  rw [h,List.length_erase_of_mem hx]

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

theorem clique_edges8 {C : List (Fin 65)} (hC : Clique G C) (h8 : C.length=8) :
    (colorGraph c hs i).edges2 C=56 := by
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
  have he := compl_edge_sum L hC.1 h8
  change L.edges2 C+M.edges2 C=(8:Int)*(8-1) at he
  change L.edges2 C=56
  omega

include hb in
theorem delete_clique8 (S C : List (Fin 65)) (hn : S.Nodup) {b : Nat} (hbnd : b≤7)
    (hBnd : (colorGraph c hs i).Bound S b) (hCS : C⊆S) (hC : Clique G C) (h8 : C.length=8) :
    ∃ R : List (Fin 65), R<+S ∧ R.length+8=S.length ∧
      (colorGraph c hs i).Bound R (b-1) ∧
      (colorGraph c hs i).edges2 R+56≤(colorGraph c hs i).edges2 S ∧ R++C~S := by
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
      fun x hx => clique_external_degree hs hb i hC h8 (hD x (hIR hx))
    have hcross := L.cross_le_of_deg I C 1 hdeg
    have hcovered := count_dominated_le_cross L C I
    have hparts := (List.filter_append_perm (fun x => I.any (fun y => L.adj y x)) C).length_eq
    simp only [List.length_append,h8,Int.natCast_one,Int.mul_one] at hparts hcross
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
  have hCE := clique_edges8 hs i hC h8
  change L.edges2 C=56 at hCE
  have hcross0 := L.cross_nonneg R C
  change R.length+C.length=S.length at hsize
  rw [h8] at hsize
  refine ⟨R,List.filter_sublist ..,hsize,hRb,?_,hp⟩
  change L.edges2 R+56≤L.edges2 S
  omega


include hb in
theorem force_block8 (S : List (Fin 65)) (hn : S.Nodup) {d j : Nat} (hd : d≤8) (hj : j<7)
    (hS : S.length=64-d-8*j) (hBnd : (colorGraph c hs i).Bound S (7-j))
    (hBudget : (colorGraph c hs i).edges2 S≤(520:Int)-pivotCost d-56*(j:Int)) :
    ∃ C : List (Fin 65), C⊆S ∧ Clique G C ∧ C.length=8 := by
  let L := G
  apply Classical.byContradiction
  intro hNot
  have hNo (Q : List (Fin 65)) (hQ : Q⊆S) (hC : Clique L Q) (hQl : Q.length=8) : False :=
    hNot ⟨Q,hQ,hC,hQl⟩
  change L.edges2 S≤(520:Int)-pivotCost d-56*(j:Int) at hBudget
  by_cases hj4 : j<4
  · have hFlo := colour_recFloor hs hb i (4-j) (by omega) S hn
      (show L.Bound S (3+(4-j)) by rwa [show 3+(4-j)=7-j by omega]) hNo
    change (recFloor (4-j) S.length:Int)≤L.edges2 S at hFlo
    rw [hS] at hFlo
    have hh := pack_entry_check ⟨d,by omega⟩ ⟨j,hj4⟩
    change (520:Int)-pivotCost d-56*(j:Int)<(recFloor (4-j) (64-d-8*j):Int) at hh
    omega
  · have hjCases : j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hjCases with rfl|rfl|rfl
    · have h3 : L.Bound S 3 := hBnd
      have hh := colour_bound_three_max24 hs hb i S hn h3 hNo
      have h24 : S.length=24 := by omega
      have hd8 : d=8 := by omega
      subst d
      have hf := colour_floor3_24_sharp hs hb i S hn h24 h3 hNo
      have hNum : pivotCost 8=86 := rfl
      rw [hNum] at hBudget
      change 212≤L.edges2 S at hf
      omega
    · have hh := colour_bound_two_max15 hs hb i S hn (show L.Bound S 2 from hBnd) hNo
      omega
    · have hh := bound_one_implies_at_most_seven L hn (show L.Bound S 1 from hBnd) hNo
      omega

include hb in
theorem pack8_from (S : List (Fin 65)) (hn : S.Nodup) {d j : Nat} (hd : d≤8) (hj : j≤7)
    (hS : S.length=64-d-8*j) (hBnd : (colorGraph c hs i).Bound S (7-j))
    (hBudget : (colorGraph c hs i).edges2 S≤(520:Int)-pivotCost d-56*(j:Int)) :
    ∃ (Bs : List (List (Fin 65))) (R : List (Fin 65)),
      Bs.length=7-j ∧ (Bs.flatten++R)~S ∧
      (∀ C∈Bs,Clique G C ∧ C.length=8) ∧ (colorGraph c hs i).Bound R 0 := by
  let L := G
  by_cases h : j=7
  · exact ⟨[],S,by simp [h],by simp,by simp,by simpa [h] using hBnd⟩
  · obtain ⟨C,hCS,hC,hCl⟩ := force_block8 hs hb i S hn hd (by omega) hS hBnd hBudget
    obtain ⟨T,ht,hTl,hTB,hTE,hTperm⟩ :=
      delete_clique8 hs hb i S C hn (by omega : 7-j≤7) hBnd hCS hC hCl
    have hTL : T.length=64-d-8*(j+1) := by omega
    have hb' : (colorGraph c hs i).Bound T (7-(j+1)) := by
      rwa [show 7-(j+1)=(7-j)-1 by omega]
    have he' : (colorGraph c hs i).edges2 T≤(520:Int)-pivotCost d-56*((j+1:Nat):Int) := by
      change L.edges2 T+56≤L.edges2 S at hTE
      change L.edges2 S≤(520:Int)-pivotCost d-56*(j:Int) at hBudget
      change L.edges2 T≤_
      omega
    obtain ⟨Bs,R,hBs,hPerm,hCs,hBR⟩ := pack8_from T (ht.nodup hn) hd
      (show j+1≤7 by omega) hTL hb' he'
    refine ⟨C::Bs,R,by simp only [List.length_cons]; omega,?_,?_,hBR⟩
    · change (C++Bs.flatten)++R~S
      rw [List.append_assoc]
      exact (hPerm.append_left C).trans (List.perm_append_comm.trans hTperm)
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl|hQ
      · exact ⟨hC,hCl⟩
      · exact hCs Q hQ
termination_by 7-j
decreasing_by omega

include hb in
theorem pack8_in_rare_nonneighbours
    (he : (colorGraph c hs i).edges2 (List.finRange 65)≤520) :
    ∃ (x : Fin 65) (Bs : List (List (Fin 65))),
      let L := G
      let F := List.finRange 65
      let W := L.outside F [x]
      L.deg F x=8 ∧ (∀ y,L.deg F y=8) ∧ Bs.length=7 ∧ Bs.flatten~W ∧
        Bs.flatten.Nodup ∧ (∀ Q∈Bs,Clique L Q ∧ Q.length=8) := by
  let L := G
  let F := List.finRange 65
  have hn : F.Nodup := List.nodup_finRange _
  have hFl : F.length=65 := by simp [F]
  have hFne : F≠[] := by
    intro h
    have hl := congrArg List.length h
    change F.length=0 at hl
    omega
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F hFne
  let W := L.outside F [x]
  let d := L.deg F x
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 7 := L.outside_bound (balanced_bounds hs hb i F)
    (L.ind_single x) (by simpa using hx)
  have hlo := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hFl] at hlo
  change d+1+W.length=65 at hlo
  have hav := L.cross_ge_of_deg F F d hmin
  change (F.length:Int)*d≤L.edges2 F at hav
  rw [hFl] at hav
  change L.edges2 F≤520 at he
  have hd : d≤8 := by omega
  have hBudget : L.edges2 W≤(520:Int)-pivotCost d := by
    by_cases h8 : d=8
    · have hcut := star8_cost hs hb i F x hn hx h8
        (fun y hy => by have h := hmin y hy; change d≤L.deg F y at h; change 8≤L.deg F y; omega)
      change L.edges2 W+86≤L.edges2 F at hcut
      rw [pivotCost,ite_eq_left h8]
      omega
    · have hcut := minimum_removal L F x hn hx hmin
      change L.edges2 W+(d:Int)*((d:Int)+1)≤L.edges2 F at hcut
      rw [pivotCost,ite_eq_right h8]
      simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int]
      omega
  have hWl : W.length=64-d-8*0 := by omega
  obtain ⟨Bs,R,hBs,hPerm,hCl,hBR⟩ :=
    pack8_from hs hb i W hWn hd (by decide : 0≤7) hWl hWb (by simpa using hBudget)
  have hR : R=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have hh := hBR [u] (by simpa using hu) (L.ind_single u)
    simp at hh
  have hP : Bs.flatten~W := by simpa [hR] using hPerm
  have hlB : Bs.flatten.length=8*Bs.length := by
    have aux (Ts : List (List (Fin 65))) (h : ∀ Q∈Ts,Q.length=8) :
        Ts.flatten.length=8*Ts.length := by
      induction Ts with
      | nil => simp
      | cons Q Ts ih =>
        rw [List.flatten_cons,List.length_append,h Q (by simp),ih (fun u hu => h u (by simp [hu])),
          List.length_cons,Nat.mul_add]
        omega
    exact aux Bs (fun Q hQ => (hCl Q hQ).2)
  have hdd : d=8 := by have hh := hP.length_eq; omega
  have hreg (y : Fin 65) : L.deg F y=8 := by
    let T := F.erase y
    have hp : y::T~F := (List.perm_cons_erase (List.mem_finRange y)).symm
    have hlen : T.length=64 := by simp [F,T,List.length_erase_of_mem (List.mem_finRange y)]
    have hi := L.cross_ge_of_deg T F 8 (fun u hu => by
      have hh := hmin u (List.erase_sublist.subset hu)
      change d≤L.deg F u at hh
      omega)
    rw [hlen] at hi
    have hh := L.cross_perm_left hp F
    rw [L.cross_cons] at hh
    change (L.deg F y:Int)+L.cross T F=L.edges2 F at hh
    have hy := hmin y (List.mem_finRange y)
    change d≤L.deg F y at hy
    omega
  exact ⟨x,Bs,hdd,hreg,by simpa using hBs,hP,hP.symm.nodup hWn,hCl⟩


include hb in
theorem extend_over_cliques8 (Bs : List (List (Fin 65))) (I : List (Fin 65))
    (hBs : Bs.flatten.Nodup) (hI : (colorGraph c hs i).Ind I)
    (hdis : ∀ x∈I,x∉Bs.flatten)
    (hcl : ∀ A∈Bs,Clique G A ∧ A.length=8)
    (hsize : I.length+Bs.length≤8) :
    ∃ J : List (Fin 65), (colorGraph c hs i).Ind J ∧ I⊆J ∧ J⊆I++Bs.flatten ∧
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
    have hsize' : (v::I).length+Bs.length≤8 := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hsize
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


include hb in
theorem no_seven_pack8_ordered
    (Q A : List (Fin 65)) (Cs : List (List (Fin 65))) (I : List (Fin 65))
    (hQ : Clique G Q) (hA : Clique G A) (hlQ : Q.length=8) (hlA : A.length=8)
    (hlCs : Cs.length=5)
    (hCs : ∀ C∈Cs,Clique G C ∧ C.length=8)
    (hn : (Q++(A++Cs.flatten)).Nodup)
    (hI : (colorGraph c hs i).Ind I) (hIl : I.length=2)
    (hDis : ∀ p∈I,p∉Q++(A++Cs.flatten))
    (hcross : (colorGraph c hs i).cross Q A≤4) : False := by
  let L := G
  obtain ⟨_,hnd,hdQ⟩ := List.nodup_append.mp hn
  obtain ⟨_,hnCs,hdA⟩ := List.nodup_append.mp hnd
  have hpA (p : Fin 65) (hp : p∈I) : p∉A := fun h =>
    hDis p hp (List.mem_append_right _ (List.mem_append_left _ h))
  have hpQ (p : Fin 65) (hp : p∈I) : p∉Q := fun h =>
    hDis p hp (List.mem_append_left _ h)
  have hpCs (p : Fin 65) (hp : p∈I) : p∉Cs.flatten := fun h =>
    hDis p hp (List.mem_append_right _ (List.mem_append_right _ h))
  have hdeg := L.cross_le_of_deg I A 1 (fun p hp => clique_external_degree hs hb i hA hlA (hpA p hp))
  rw [hIl] at hdeg
  have hx : L.cross (I++Q) A<(A.length:Int) := by
    rw [L.cross_append_left,hlA]
    change L.cross Q A≤4 at hcross
    omega
  obtain ⟨a,ha,hno⟩ := freeVertex L hx
  have haI : a∉I := fun h => hpA a h ha
  change L.Ind I at hI
  have hIa : L.Ind (a::I) := L.ind_cons hI haI
    (fun p hp => (L.symm _ _).trans (hno p (List.mem_append_left _ hp)))
  have haQ : a∉Q := fun h => (hdQ a h a (List.mem_append_left _ ha)) rfl
  have hDis' : ∀ u∈a::I,u∉Cs.flatten := by
    intro u hu
    rcases List.mem_cons.mp hu with huv|hu
    · subst u
      intro h
      exact hdA a ha a h rfl
    · exact hpCs u hu
  obtain ⟨J,hJ,hIJ,hJB,hJl⟩ := extend_over_cliques8 hs hb i Cs (a::I)
    hnCs hIa hDis' hCs (by simp [hlCs,hIl])
  have haJ : a∈J := hIJ (by simp)
  have hJQ : ∀ u∈J,u∉Q := by
    intro u hu huQ
    have hh := hJB hu
    simp only [List.mem_append,List.mem_cons] at hh
    rcases hh with (rfl|hi)|hh
    · exact haQ huQ
    · exact hpQ u hi huQ
    · exact hdQ u huQ u (List.mem_append_right _ hh) rfl
  have hd0 : L.deg Q a=0 := by
    have he : Q.filter (L.adj a)=[] := List.filter_eq_nil_iff.mpr (fun b hb' => by
      have hh := hno b (List.mem_append_right _ hb')
      have hh' := (L.symm a b).trans hh
      simp [hh'])
    change (Q.filter (L.adj a)).length=0
    simp [he]
  have hJ8 : J.length=8 := by simpa [hlCs,hIl] using hJl
  let K := J.erase a
  have hKJ : K⊆J := List.erase_sublist.subset
  have hK7 : K.length=7 := by simp [K,List.length_erase_of_mem haJ,hJ8]
  have hKdeg : ∀ u∈K,L.deg Q u≤1 := fun u hu =>
    clique_external_degree hs hb i hQ hlQ (hJQ u (hKJ hu))
  have hK := L.cross_le_of_deg K Q 1 hKdeg
  rw [hK7] at hK
  have he := L.cross_perm_left (List.perm_cons_erase haJ).symm Q
  rw [L.cross_cons,hd0] at he
  have hcrossJ : L.cross J Q < (Q.length:Int) := by
    change (0:Int)+L.cross K Q=L.cross J Q at he
    rw [hlQ]
    change L.cross K Q≤7 at hK
    omega
  obtain ⟨z,hz,hzJ⟩ := choose_free_from_cross L hJ hJQ hcrossJ
  have hB := balanced_bounds hs hb i (List.finRange 65)
  have hbad := hB (z::J) (fun u _ => List.mem_finRange u) hzJ
  rw [List.length_cons,hJ8] at hbad
  omega

include hb in
theorem no_seven_pack8_regular
    (hreg : ∀ y,(colorGraph c hs i).deg (List.finRange 65) y=8)
    (Bs : List (List (Fin 65))) (hBl : Bs.length=7) (hn : Bs.flatten.Nodup)
    (hCli : ∀ Q∈Bs,Clique G Q ∧ Q.length=8) (I : List (Fin 65))
    (hI : (colorGraph c hs i).Ind I) (hIl : I.length=2)
    (hDis : ∀ u∈I,u∉Bs.flatten) : False := by
  let L := G
  obtain ⟨Q,As,rfl⟩ := List.exists_cons_of_length_pos (show 0<Bs.length by omega)
  obtain ⟨A,Bs,rfl⟩ := List.exists_cons_of_length_pos (show 0<As.length by
    simp only [List.length_cons] at hBl
    omega)
  obtain ⟨B,Rest,rfl⟩ := List.exists_cons_of_length_pos (show 0<Bs.length by
    simp only [List.length_cons] at hBl
    omega)
  have ⟨hQ,hQl⟩ := hCli Q (by simp)
  have ⟨hA,hAl⟩ := hCli A (by simp)
  have ⟨hB,hBlen⟩ := hCli B (by simp)
  have hlR : Rest.length=4 := by simp only [List.length_cons] at hBl; omega
  have hnOld := hn
  change (Q++(A++(B++Rest.flatten))).Nodup at hn
  change ∀ u∈I,u∉Q++(A++(B++Rest.flatten)) at hDis
  have hnQAB : (Q++(A++B)).Nodup := by
    have he : Q++(A++B)<+Q++(A++(B++Rest.flatten)) :=
      ((List.sublist_append_left B Rest.flatten).append_left A).append_left Q
    exact he.nodup hn
  have hcap : ∀ q∈Q,L.deg (A++B) q≤1 := by
    intro q hq
    have hl := ((List.filter_sublist ..).nodup hnQAB).length_le_of_subset
      (show (Q++(A++B)).filter (L.adj q)⊆(List.finRange 65).filter (L.adj q) from fun u hu =>
        List.mem_filter.mpr ⟨List.mem_finRange u,(List.mem_filter.mp hu).2⟩)
    change L.deg (Q++(A++B)) q≤L.deg (List.finRange 65) q at hl
    have hr := hreg q
    change L.deg (List.finRange 65) q=8 at hr
    rw [L.deg_append,clique_deg_local L hQ hq,hQl,hr] at hl
    omega
  have hcut := L.cross_le_of_deg Q (A++B) 1 hcap
  rw [L.cross_append_right,hQl] at hcut
  by_cases hsmall : L.cross Q A≤4
  · exact no_seven_pack8_ordered hs hb i Q A (B::Rest) I hQ hA hQl hAl (by simp [hlR])
      (fun C h => hCli C (by simp [h])) hn hI hIl hDis hsmall
  · have hbsmall : L.cross Q B≤4 := by omega
    have hswap : (Q::B::A::Rest)~(Q::A::B::Rest) := List.Perm.cons _ (List.Perm.swap _ _ _)
    have hNew := hswap.flatten.nodup_iff.mpr hnOld
    have hDis' : ∀ u∈I,u∉(Q::B::A::Rest).flatten :=
      fun u hu hh => hDis u hu (hswap.flatten.subset hh)
    exact no_seven_pack8_ordered hs hb i Q B (A::Rest) I hQ hB hQl hBlen (by simp [hlR])
      (fun C h => hCli C (by
        simp only [List.mem_cons] at h ⊢
        exact Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inr h))))) hNew hI hIl hDis' hbsmall

include hb in
theorem rare_colour_impossible8 (he : (colorGraph c hs i).edges2 (List.finRange 65)≤520) : False := by
  let L := G
  let M := complement L
  let F := List.finRange 65
  obtain ⟨x,Bs,h8,hreg,hBs,hP,hBsn,hCli⟩ := pack8_in_rare_nonneighbours hs hb i he
  let W := L.outside F [x]
  let C := L.closed F x
  have hn : F.Nodup := List.nodup_finRange _
  have hx : x∈F := List.mem_finRange x
  have hcp : C++W~F := L.closed_perm F x
  have hnCW := hcp.symm.nodup hn
  obtain ⟨hCn,_,hD⟩ := List.nodup_append.mp hnCW
  have hCl : C.length=9 := by rw [show C=L.closed F x from rfl,L.closed_length hn hx,h8]
  have hPair : ∃ a∈C,∃ b∈C,M.adj a b=true := by
    apply Classical.byContradiction
    intro hNot
    have hI : M.Ind C := ⟨hCn,fun a ha b hb' => by
      cases h : M.adj a b
      · rfl
      · exact False.elim (hNot ⟨a,ha,b,hb',h⟩)⟩
    have hzero := ind_edges_zero M hI
    have hcomp := compl_edge_sum L hCn hCl
    change L.edges2 C+M.edges2 C=72 at hcomp
    have hcap := colour_cap9 hs hb i C hCn hCl
    change L.edges2 C≤58 at hcap
    omega
  obtain ⟨a,ha,b,hb',hab⟩ := hPair
  obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp hab
  have hI := ind_pair L hne hno
  have hDis : ∀ u∈[a,b],u∉Bs.flatten := by
    intro u hu huf
    have huW : u∈W := hP.subset huf
    have huC : u∈C := by simpa using
      ((show [a,b]⊆C from by simpa using And.intro ha hb') hu)
    exact hD u huC u huW rfl
  exact no_seven_pack8_regular hs hb i hreg Bs hBs hBsn hCli [a,b] hI rfl hDis

end Colour

theorem erdos617_r8 : EG617.P 8 := by
  apply (EG617.iff_no_balanced 8).mpr
  intro c hs hb
  obtain ⟨i,he⟩ := rare_color (r:=8) (by decide) c hs
  exact rare_colour_impossible8 hs hb i he

#print axioms erdos617_r8
#print axioms pack8_in_rare_nonneighbours
#print axioms pack8_from
end EG617R8Terminal

