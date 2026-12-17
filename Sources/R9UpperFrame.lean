import R9UpperCommon

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

structure ThreeFrame (G : Graph V) (S : List V) (K : Fin 3 → List V) (H : List V) : Prop where
  sn : S.Nodup
  sizeH : H.length=2
  sizeK : ∀ i,(K i).length=8
  cl : ∀ i,Clique G (K i)
  ks : ∀ i,K i⊆S
  hs : H⊆S
  groupDis : ∀ i j,i≠j → ∀ v∈K i,v∉K j
  hubDis : ∀ v∈H,∀ i,v∉K i
  covers : ∀ v∈S,v∈H ∨ ∃ i,v∈K i
  budget : charge (weight G S) S≤6

theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have p : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  exact p.imp Fin.ext (fun h=>h.imp Fin.ext Fin.ext)

theorem charge_at_least_length (w : V → Nat) {T : List V} (h : ∀ x∈T,1≤w x) :
    T.length≤charge w T := by simpa using charge_lb T 1 h

theorem charge_one_of_tight (w : V → Nat) {T : List V} (_tn : T.Nodup)
    (h : ∀ x∈T,1≤w x) (tight : charge w T≤T.length) {x : V} (hx : x∈T) : w x=1 := by
  let R := T.erase x
  have E := ((List.perm_cons_erase hx).map w).sum_nat
  change charge w T=w x+charge w R at E
  have Rl : R.length=T.length-1 := List.length_erase_of_mem hx
  have sum := charge_at_least_length w (T:=R) (fun u hu=>h u (List.erase_sublist.subset hu))
  have hi := h x hx
  have pos := List.length_pos_of_mem hx
  omega

theorem clique_dominant (G : Graph V) {S Q H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (qS : Q⊆S) (qc : Clique G Q) (q8 : Q.length=8) :
    ∃ i : Fin 3, 6≤(part Q (K i)).length := by
  apply Classical.byContradiction
  intro err
  let P (i : Fin 3) := part Q (K i)
  let U := (P 0 ++ P 1) ++ P 2
  have lim (i : Fin 3) : (P i).length≤5 := by
    by_cases h : 6≤(P i).length
    · exact False.elim (err ⟨i,h⟩)
    · omega
  have sub (i : Fin 3) (v : V) (hv : v∈P i) : v∈Q ∧ v∈K i := part_mem.mp hv
  have nn (i : Fin 3) : (P i).Nodup := (List.filter_sublist ..).nodup qc.1
  have dis (i j : Fin 3) (ij : i≠j) (v : V) (hv : v∈P i) (z : V) (hz : z∈P j) :
      v≠z := by
    rintro rfl
    exact T.groupDis i j ij v (sub i v hv).2 (sub j v hz).2
  have un : U.Nodup := List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨nn 0,nn 1,dis 0 1 (by decide)⟩,nn 2,fun v hv z hz =>
      (List.mem_append.mp hv).elim (fun h=>dis 0 2 (by decide) v h z hz)
        (fun h=>dis 1 2 (by decide) v h z hz)⟩
  have byGroup (v : V) (hv : v∈U) : ∃ i,v∈P i := by
    rcases List.mem_append.mp hv with u|c
    · exact (List.mem_append.mp u).elim (fun a=>⟨0,a⟩) (fun b=>⟨1,b⟩)
    · exact ⟨2,c⟩
  have us : U⊆S := fun v hv=>by
    obtain ⟨i,hi⟩ := byGroup v hv
    exact qS (sub i v hi).1
  have subset : Q⊆U++H := by
    intro v hv
    rcases T.covers v (qS hv) with hw|⟨i,hi⟩
    · exact List.mem_append_right _ hw
    · have h : v∈P i := part_mem.mpr ⟨hv,hi⟩
      rcases three_cases i with rfl|rfl|rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
      · exact List.mem_append_left _ (List.mem_append_right _ h)
  have ul := qc.1.length_le_of_subset subset
  rw [List.length_append,q8,T.sizeH] at ul
  have charge1 (v : V) (hv : v∈U) : 1≤weight G S v := by
    obtain ⟨i,hi⟩ := byGroup v hv
    have B := clique_reassign_cost G (T.ks i) qS (T.cl i) qc (T.sizeK i) q8
      (sub i v hi).2 (sub i v hi).1
    have C := lim i
    change 6≤(P i).length+weight G S v at B
    omega
  have chargeU := charge_le (w:=weight G S) un T.sn us
  have oneU := charge_at_least_length (weight G S) charge1
  have bu := T.budget
  have ue : U.length=6 := by omega
  have chargeUL : charge (weight G S) U≤U.length := by omega
  have zeroFive (i : Fin 3) : (P i).length=0 ∨ (P i).length=5 := by
    by_cases i0 : (P i).length=0
    · exact Or.inl i0
    · obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(P i).length)
      have vu : v∈U := by
        rcases three_cases i with rfl|rfl|rfl
        · exact List.mem_append_left _ (List.mem_append_left _ hv)
        · exact List.mem_append_left _ (List.mem_append_right _ hv)
        · exact List.mem_append_right _ hv
      have v1 := charge_one_of_tight (weight G S) un charge1 chargeUL vu
      have V := clique_reassign_cost G (T.ks i) qS (T.cl i) qc (T.sizeK i) q8
        (sub i v hv).2 (sub i v hv).1
      change 6≤(P i).length+weight G S v at V
      have W := lim i
      exact Or.inr (by omega)
  simp only [U,List.length_append] at ue
  rcases zeroFive 0 with a|a <;> rcases zeroFive 1 with b|b <;>
    rcases zeroFive 2 with c|c <;> omega

theorem outside_excludes_own (G : Graph V) {S : List V} {y : V}
    {K : Fin 3 → List V} {H : List V} (T : ThreeFrame G S K H)
    {i : Fin 3} (yi : y∈K i) :
    ∀ x∈G.outside S [y],x∉K i := by
  intro x hx xi
  have neq : x≠y := fun e=>(G.outside_mem.mp hx).2.1 (by simp [e])
  have xy := (G.outside_mem.mp hx).2.2 y (by simp)
  rw [(T.cl i).2 y yi x xi (Ne.symm neq)] at xy
  contradiction

theorem pivot_receiver (G : Graph V) {S : List V} {K : Fin 3 → List V} {H : List V}
    (T : ThreeFrame G S K H)
    (piv : ∀ y∈S,weight G S y=0 →
      ∃ (L R : List V), L++R~G.outside S [y] ∧
        L.length=8 ∧ R.length=8 ∧ Clique G L ∧ Clique G R)
    {y x : V} {i : Fin 3} (yi : y∈K i) (yr : weight G S y=0)
    (xs : x∈S) (xy : x≠y) (axy : G.adj x y=false) :
    ∃ j : Fin 3,∃ Q : List V,j≠i ∧ Q⊆G.outside S [y] ∧
      Q.length=8 ∧ Clique G Q ∧ x∈Q ∧ 6≤(part Q (K j)).length := by
  obtain ⟨L,R,pr,l8,r8,cl,cr⟩ := piv y (T.ks i yi) yr
  have xout : x∈G.outside S [y] := G.outside_mem.mpr
    ⟨xs,by simpa using xy,by simpa using (G.symm y x).trans axy⟩
  have ext (Q : List V) (qW : Q⊆G.outside S [y]) (q8 : Q.length=8)
      (cq : Clique G Q) (xQ : x∈Q) :
      ∃ j : Fin 3,∃ Q : List V,j≠i ∧ Q⊆G.outside S [y] ∧
        Q.length=8 ∧ Clique G Q ∧ x∈Q ∧ 6≤(part Q (K j)).length := by
    obtain ⟨j,hj⟩ := clique_dominant G T
      (fun _ z=>(G.outside_mem.mp (qW z)).1) cq q8
    refine ⟨j,Q,?_,qW,q8,cq,xQ,hj⟩
    intro eq
    subst j
    obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(part Q (K i)).length)
    obtain ⟨vq,vi⟩ := part_mem.mp hv
    exact outside_excludes_own G T yi v (qW vq) vi
  rcases List.mem_append.mp (pr.mem_iff.mpr xout) with hl|hr
  · exact ext L (fun _ z=>pr.subset (List.mem_append_left _ z)) l8 cl hl
  · exact ext R (fun _ z=>pr.subset (List.mem_append_right _ z)) r8 cr hr

end EG617R9Upper

