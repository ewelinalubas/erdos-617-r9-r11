import Erdos617_R13_R16_Etap66
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R15Sharp EG617R14F41 EG617Residues
set_option maxHeartbeats 0

section R34OneOverlap
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r34_one_overlap_impossible {R A B C : List (Fin 145)} (hn : R.Nodup) (hR : R.length=34)
    (hBnd : (colorGraph c hs i).Bound R 3) (hK : K2 G R)
    (hE : (colorGraph c hs i).edges2 R≤384)
    (hAR : A⊆R) (hBR : B⊆R) (hCR : C⊆R)
    (hAL : A.length=11) (hBL : B.length=11) (hCL : C.length=11)
    (hA : Clique G A) (hB : Clique G B) (hC : Clique G C)
    {u : Fin 145} (huA : u∈A) (huB : u∈B)
    (hu : ∀ x∈A, x∈B → x=u)
    (hAC : ∀ x∈A,x∉C) (hBC : ∀ x∈B,x∉C) : False := by
  let L := G
  let W := (diff R [u])
  let H := W.filter fun w => !decide (L.deg R w=11)
  let M := W.filter fun w => decide (L.deg R w=11)
  have huR := hAR huA
  have hmin (x : Fin 145) (hx : x∈R) : 11≤L.deg R x :=
    (r34_many_min_centres hs hb i hn hR hBnd hK hE).1 x hx
  have hUlen : (A.filter B.contains).length≤1 := by
    have h : A.filter B.contains⊆[u] := by
      intro x hx
      simp only [List.mem_filter,List.contains_iff_mem] at hx
      exact List.mem_singleton.mpr (hu x hx.1 hx.2)
    simpa using ((List.filter_sublist ..).nodup hA.1).length_le_of_subset h
  have huD := r34_overlap_degree L hA hB hAR hBR hAL hBL hUlen huA huB
  have hWL := diff_len (I:=[u]) hn (by simp) (by simpa using huR)
  change W.length+1=R.length at hWL
  have hHM := List.filter_append_perm (fun w => decide (L.deg R w=11)) W
  have hML := hHM.length_eq
  rw [List.length_append] at hML
  change M.length+H.length=W.length at hML
  have hM := L.cross_ge_of_deg M R 11 (fun x hx=>hmin x (mem_diff.mp (List.mem_filter.mp hx).1).1)
  have hH := L.cross_ge_of_deg H R 12 (fun x hx=>by
    obtain ⟨hxW,hne⟩:=List.mem_filter.mp hx
    have hm := hmin x (mem_diff.mp hxW).1
    have he : L.deg R x≠11 := by simpa using hne
    omega)
  have hsum' := L.cross_perm_left hHM R
  rw [L.cross_append_left] at hsum'
  change L.cross M R+L.cross H R=L.cross W R at hsum'
  have hsum := L.cross_perm_left (diff_perm (I:=[u]) hn (by simp) (by simpa using huR)) R
  rw [L.cross_append_left] at hsum
  change L.cross W R+L.cross [u] R=L.edges2 R at hsum
  have huCross : L.cross [u] R=(L.deg R u : Int) := by simp [Graph.cross]
  have hHup : H.length≤1 := by
    change L.edges2 R≤384 at hE
    omega
  obtain ⟨z,hz,hzD⟩ : ∃ z∈R,z∉(A++B++C) := by
    apply Classical.byContradiction
    intro h
    have hh : R⊆A++B++C := fun x hx => Classical.byContradiction (fun hh=>h ⟨x,hx,hh⟩)
    have hlen := hn.length_le_of_subset hh
    simp only [List.length_append,hAL,hBL,hCL,hR] at hlen
    omega
  have hzA : z∉A := fun h=>hzD (List.mem_append_left _ (List.mem_append_left _ h))
  have hzB : z∉B := fun h=>hzD (List.mem_append_left _ (List.mem_append_right _ h))
  have hzC : z∉C := fun h=>hzD (List.mem_append_right _ h)
  let F (Q : List (Fin 145)) := Q.filter fun w=> !L.adj z w
  let D (Q : List (Fin 145)) := diff (F Q) [u]
  let P (Q : List (Fin 145)) := (D Q).filter fun w=>decide (L.deg R w=11)
  let J (Q : List (Fin 145)) := (D Q).filter fun w=> !decide (L.deg R w=11)
  have hDS (Q : List (Fin 145)) : D Q⊆Q := fun _ h=>(List.mem_filter.mp (mem_diff.mp h).1).1
  have hPS (Q : List (Fin 145)) : P Q⊆D Q := (List.filter_sublist ..).subset
  have hDn (Q : List (Fin 145)) (hn' : Q.Nodup) : (D Q).Nodup := diff_nodup ((List.filter_sublist ..).nodup hn')
  have hJH (Q : List (Fin 145)) (hQR : Q⊆R) : J Q⊆H := by
    intro x hx
    obtain ⟨hx',he⟩:=List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨mem_diff.mpr ⟨hQR (hDS Q hx'),(mem_diff.mp hx').2⟩,he⟩
  have hJAB : (J A++J B).Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup (hDn A hA.1),
      (List.filter_sublist ..).nodup (hDn B hB.1),?_⟩
    intro x hx y hy he
    subst y
    have hx' := (List.mem_filter.mp hx).1
    have hy' := (List.mem_filter.mp hy).1
    exact (mem_diff.mp hx').2 (List.mem_singleton.mpr (hu x (hDS A hx') (hDS B hy')))
  have hJlen := hJAB.length_le_of_subset (show J A++J B⊆H by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h=>hJH A hAR h) (fun h=>hJH B hBR h))
  rw [List.length_append] at hJlen
  have hDP (Q : List (Fin 145)) : (P Q).length+(J Q).length=(D Q).length := by
    simpa only [List.length_append] using (List.filter_append_perm (fun w=>decide (L.deg R w=11)) (D Q)).length_eq
  have hDlo (Q : List (Fin 145)) (hQ : Clique L Q) (hQL : Q.length=11) (hQR : Q⊆R) (hzQ : z∉Q) :
      2≤(D Q).length := by
    have ht : 3≤(F Q).length := r34_k2_gaps hs i hK hQ hQL hQR hz hzQ
    by_cases h : u∈F Q
    · have hFn : (F Q).Nodup := (List.filter_sublist ..).nodup hQ.1
      have he := diff_len (I:=[u]) hFn (by simp) (by simpa using h)
      change (D Q).length+1=(F Q).length at he
      omega
    · have hEq : D Q=F Q := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hne : x≠u := fun e=>h (e ▸ hx)
        simp [hne]
      rw [hEq]
      omega
  have hP1 := hDP A
  have hP2 := hDP B
  have hD1 := hDlo A hA hAL hAR hzA
  have hD2 := hDlo B hB hBL hBR hzB
  have hAP : 1≤(P A).length := by omega
  have hBP : 1≤(P B).length := by omega
  have hsel (X Y : List (Fin 145)) (hx : Clique L X) (hy : Clique L Y)
      (hxL : X.length=11) (hyL : Y.length=11) (hxR : X⊆R) (hyR : Y⊆R)
      (hX : z∉X) (hY : z∉Y) (hd : ∀ x∈P Y,x∉X)
      (hXC : ∀ x∈X,x∉C) (hYC : ∀ x∈Y,x∉C)
      (hp : 1≤(P X).length) (hq : 2≤(P Y).length) : False := by
    have hFS : F C⊆C := (List.filter_sublist ..).subset
    have fP (Q : List (Fin 145)) : P Q⊆Q := fun _ hx=>hDS Q (hPS Q hx)
    have fdeg (Q : List (Fin 145)) (x) (hx : x∈P Q) : L.deg R x=11 := of_decide_eq_true (List.mem_filter.mp hx).2
    have fadj (Q : List (Fin 145)) (x) (hx : x∈F Q) : L.adj z x=false := by
      simpa using (List.mem_filter.mp hx).2
    exact r34_four_from_tripartite L hn hBnd hx hy hxR hyR hxL hyL (fP X) (fP Y)
      ((List.filter_sublist ..).nodup (hDn Y hy.1)) hd hp hq (fdeg X) (fdeg Y)
      ((List.filter_sublist ..).nodup hC.1) (fun _ hx=>hCR (hFS hx))
      (r34_k2_gaps hs i hK hC hCL hCR hz hzC)
      (fun x hx hc=>hXC x hc (hFS hx)) (fun x hx hc=>hYC x hc (hFS hx))
      hz hX hY (fun h=>hzC (hFS h))
      (fun x hx=>fadj X x (mem_diff.mp (hPS X hx)).1)
      (fun x hx=>fadj Y x (mem_diff.mp (hPS Y hx)).1) (fadj C)
  by_cases hbb : 2≤(P B).length
  · exact hsel A B hA hB hAL hBL hAR hBR hzA hzB
      (fun x hx hxA=>(mem_diff.mp (hPS B hx)).2 (List.mem_singleton.mpr (hu x hxA (hDS B (hPS B hx)))))
      hAC hBC hAP hbb
  · exact hsel B A hB hA hBL hAL hBR hAR hzB hzA
      (fun x hx hxB=>(mem_diff.mp (hPS A hx)).2 (List.mem_singleton.mpr (hu x (hDS A (hPS A hx)) hxB)))
      hBC hAC hBP (by omega)
end R34OneOverlap
#print axioms r34_one_overlap_impossible

section R34End
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r34_edges_lower {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=34)
    (hBnd : (colorGraph c hs i).Bound R 3) (hK : K2 G R) :
    386≤(colorGraph c hs i).edges2 R := by
  let L := G
  by_cases hE : L.edges2 R≤384
  · exfalso
    obtain ⟨A,B,C,hAR,hBR,hCR,hAL,hBL,hCL,hA,hB,hC,hab,hac,hbc⟩ :=
      r34_three_cliques hs hb i hn hR hBnd hK hE
    have hm (x : Fin 145) (hx : x∈R) : 11≤L.deg R x :=
      (r34_many_min_centres hs hb i hn hR hBnd hK hE).1 x hx
    have join {X Y Z : List (Fin 145)} (hXR : X⊆R) (hYR : Y⊆R) (hZR : Z⊆R)
        (hXL : X.length=11) (hYL : Y.length=11) (hZL : Z.length=11)
        (hX : Clique L X) (hY : Clique L Y) (hZ : Clique L Z)
        (hxy : ¬X~Y) (hxz : ¬X~Z) (hyz : ¬Y~Z)
        {u : Fin 145} (huX : u∈X) (huY : u∈Y) : False := by
      have hh := r34_overlap_degree L hX hY hXR hYR hXL hYL
        (r34_distinct_clique_overlap hs hb i hK hX hY hXR hYR hXL hYL hxy) huX huY
      have ht := r34_excess_at_overlap L hn hR hE hm (hXR huX) hh
      have iXY (x) (hx : x∈X) (hy : x∈Y) : x=u := by
        by_cases he : x=u
        · exact he
        · have hv := r34_overlap_degree L hX hY hXR hYR hXL hYL
            (r34_distinct_clique_overlap hs hb i hK hX hY hXR hYR hXL hYL hxy) hx hy
          have hd := ht x (hXR hx) he
          omega
      have iXZ (x) (hx : x∈X) (hz : x∈Z) : x=u := by
        by_cases he : x=u
        · exact he
        · have hv := r34_overlap_degree L hX hZ hXR hZR hXL hZL
            (r34_distinct_clique_overlap hs hb i hK hX hZ hXR hZR hXL hZL hxz) hx hz
          have hd := ht x (hXR hx) he
          omega
      have iYZ (x) (hy : x∈Y) (hz : x∈Z) : x=u := by
        by_cases he : x=u
        · exact he
        · have hv := r34_overlap_degree L hY hZ hYR hZR hYL hZL
            (r34_distinct_clique_overlap hs hb i hK hY hZ hYR hZR hYL hZL hyz) hy hz
          have hd := ht x (hYR hy) he
          omega
      by_cases huZ : u∈Z
      · let P := diff X [u]
        let Q := diff Y [u]
        let T := diff Z [u]
        have eX := diff_len (I:=[u]) hX.1 (by simp) (by simpa using huX)
        have eY := diff_len (I:=[u]) hY.1 (by simp) (by simpa using huY)
        have eZ := diff_len (I:=[u]) hZ.1 (by simp) (by simpa using huZ)
        change P.length+1=X.length at eX
        change Q.length+1=Y.length at eY
        change T.length+1=Z.length at eZ
        have hnPQ : (P++Q).Nodup := by
          refine List.nodup_append.mpr ⟨diff_nodup hX.1,diff_nodup hY.1,?_⟩
          intro x hx y hy he
          subst y
          exact (mem_diff.mp hx).2 (List.mem_singleton.mpr (iXY x (mem_diff.mp hx).1 (mem_diff.mp hy).1))
        have hnPQT : (P++Q++T).Nodup := by
          refine List.nodup_append.mpr ⟨hnPQ,diff_nodup hZ.1,?_⟩
          intro x hx y hy he
          subst y
          rcases List.mem_append.mp hx with hx|hx
          · exact (mem_diff.mp hx).2 (List.mem_singleton.mpr (iXZ x (mem_diff.mp hx).1 (mem_diff.mp hy).1))
          · exact (mem_diff.mp hx).2 (List.mem_singleton.mpr (iYZ x (mem_diff.mp hx).1 (mem_diff.mp hy).1))
        have subN (K : List (Fin 145)) (hKR : K⊆R) (hKc : Clique L K) (huK : u∈K) :
            diff K [u]⊆R.filter (L.adj u) := by
          intro x hx
          obtain ⟨hxK,hne⟩:=mem_diff.mp hx
          exact List.mem_filter.mpr ⟨hKR hxK,hKc.2 u huK x hxK (Ne.symm (by simpa using hne))⟩
        have hSub : P++Q++T⊆R.filter (L.adj u) := by
          intro x hx
          rcases List.mem_append.mp hx with hx|hx
          · exact (List.mem_append.mp hx).elim (fun h=>subN X hXR hX huX h) (fun h=>subN Y hYR hY huY h)
          · exact subN Z hZR hZ huZ hx
        have hlo := hnPQT.length_le_of_subset hSub
        simp only [List.length_append] at hlo
        change P.length+Q.length+T.length≤L.deg R u at hlo
        have huHi := L.cross_ge_of_deg (diff R [u]) R 11 (fun x hx=>hm x (mem_diff.mp hx).1)
        have huLen := diff_len (I:=[u]) hn (by simp) (by simpa using hXR huX)
        have hsu := L.cross_perm_left (diff_perm (I:=[u]) hn (by simp) (by simpa using hXR huX)) R
        rw [L.cross_append_left] at hsu
        change L.cross (diff R [u]) R+L.cross [u] R=L.edges2 R at hsu
        have huCross : L.cross [u] R=(L.deg R u : Int) := by simp [Graph.cross]
        change (diff R [u]).length+1=R.length at huLen
        omega
      · exact r34_one_overlap_impossible hs hb i hn hR hBnd hK hE hXR hYR hZR hXL hYL hZL hX hY hZ
          huX huY iXY (fun x hx hz=>huZ (iXZ x hx hz ▸ hz)) (fun x hy hz=>huZ (iYZ x hy hz ▸ hz))
    by_cases hAB : ∃ x∈A,x∈B
    · obtain ⟨x,hx,hy⟩ := hAB
      exact join hAR hBR hCR hAL hBL hCL hA hB hC hab hac hbc hx hy
    by_cases hAC : ∃ x∈A,x∈C
    · obtain ⟨x,hx,hy⟩ := hAC
      exact join hAR hCR hBR hAL hCL hBL hA hC hB hac hab (fun h=>hbc h.symm) hx hy
    by_cases hBC : ∃ x∈B,x∈C
    · obtain ⟨x,hx,hy⟩ := hBC
      exact join hBR hCR hAR hBL hCL hAL hB hC hA hbc (fun h=>hab h.symm) (fun h=>hac h.symm) hx hy
    let Bk (j : Fin 3) := if j=0 then A else if j=1 then B else C
    have enum (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by omega
    apply r34_disjoint_three_impossible hs hb i hn hR hBnd hK hE Bk
    · intro j; rcases enum j with rfl|rfl|rfl
      · simpa [Bk] using hAR
      · simpa [Bk] using hBR
      · simpa [Bk,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide] using hCR
    · intro j; rcases enum j with rfl|rfl|rfl
      · simpa [Bk] using hAL
      · simpa [Bk] using hBL
      · simpa [Bk,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide] using hCL
    · intro j; rcases enum j with rfl|rfl|rfl
      · simpa [Bk] using hA
      · simpa [Bk] using hB
      · simpa [Bk,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide] using hC
    · intro j k he x hx hy
      rcases enum j with rfl|rfl|rfl <;> rcases enum k with rfl|rfl|rfl
      all_goals first | exact he rfl | skip
      all_goals simp [Bk,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide] at hx hy
      · exact hAB ⟨x,hx,hy⟩
      · exact hAC ⟨x,hx,hy⟩
      · exact hAB ⟨x,hy,hx⟩
      · exact hBC ⟨x,hx,hy⟩
      · exact hAC ⟨x,hy,hx⟩
      · exact hBC ⟨x,hy,hx⟩
  · change 386≤L.edges2 R
    have hEven := L.edges2_even R
    omega
end R34End
#print axioms r34_edges_lower
end EG617R12Parent
