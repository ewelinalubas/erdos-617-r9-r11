import R9UpperFinish

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

theorem make_frame (G : Graph V) {S A B C : List V} {h h' : V}
    (nd : S.Nodup) (perm : ((A++B)++C)++[h,h']~S)
    (a8 : A.length=8) (b8 : B.length=8) (c8 : C.length=8)
    (ac : Clique G A) (bc : Clique G B) (cc : Clique G C)
    (bud : charge (weight G S) S≤6) :
    ∃ K : Fin 3 → List V, ThreeFrame G S K [h,h'] := by
  let K (i : Fin 3) := if i=0 then A else if i=1 then B else C
  have K0 : K 0=A := by simp [K]
  have K1 : K 1=B := by simp [K]
  have K2 : K 2=C := by simp [K]
  obtain ⟨on,_,od⟩ := List.nodup_append.mp (perm.nodup_iff.mpr nd)
  obtain ⟨abn,_,abc⟩ := List.nodup_append.mp on
  obtain ⟨_,_,ab⟩ := List.nodup_append.mp abn
  have AB (v : V) (va : v∈A) : v∉B := fun e=>ab v va v e rfl
  have AC (v : V) (va : v∈A) : v∉C := fun e=>abc v (List.mem_append_left _ va) v e rfl
  have BC (v : V) (vb : v∈B) : v∉C := fun e=>abc v (List.mem_append_right _ vb) v e rfl
  have ord (l : Fin 3) (v : V) (vk : v∈K l) : v∈(A++B)++C := by
    rcases three_cases l with rfl|rfl|rfl
    · rw [K0] at vk
      exact List.mem_append_left _ (List.mem_append_left _ vk)
    · rw [K1] at vk
      exact List.mem_append_left _ (List.mem_append_right _ vk)
    · rw [K2] at vk
      exact List.mem_append_right _ vk
  refine ⟨K,⟨nd,by simp,?_,?_,?_,?_,?_,?_,?_,bud⟩⟩
  · intro l
    rcases three_cases l with rfl|rfl|rfl <;> first | rwa [K0] | rwa [K1] | rwa [K2]
  · intro l
    rcases three_cases l with rfl|rfl|rfl <;> first | rwa [K0] | rwa [K1] | rwa [K2]
  · intro l v vk
    exact perm.subset (List.mem_append_left _ (ord l v vk))
  · intro v hv
    exact perm.subset (List.mem_append_right _ hv)
  · intro i j ij x xi xj
    rcases three_cases i with si|si|si <;> rcases three_cases j with sj|sj|sj
    all_goals rw [si] at xi; rw [sj] at xj
    all_goals first
      | exact ij (si.trans sj.symm)
      | exact AB x (K0 ▸ xi) (K1 ▸ xj)
      | exact AB x (K0 ▸ xj) (K1 ▸ xi)
      | exact AC x (K0 ▸ xi) (K2 ▸ xj)
      | exact AC x (K0 ▸ xj) (K2 ▸ xi)
      | exact BC x (K1 ▸ xi) (K2 ▸ xj)
      | exact BC x (K1 ▸ xj) (K2 ▸ xi)
  · intro v vh l vl
    exact od v (ord l v vl) v vh rfl
  · intro v hv
    rcases List.mem_append.mp (perm.mem_iff.mpr hv) with ho|hh
    · rcases List.mem_append.mp ho with ab|c
      · rcases List.mem_append.mp ab with a|b
        · exact Or.inr ⟨0,K0.symm ▸ a⟩
        · exact Or.inr ⟨1,K1.symm ▸ b⟩
      · exact Or.inr ⟨2,K2.symm ▸ c⟩
    · exact Or.inl hh

theorem list_two {T : List V} (h : T.length=2) : ∃ a b : V,T=[a,b] := by
  cases T with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons] at h
      have q0 : q.length=0 := by omega
      exact ⟨a,b,by rw [List.length_eq_zero_iff.mp q0]⟩

theorem three_frame_exists (G : Graph V) {S : List V}
    (nd : S.Nodup) (n26 : S.length=26) (bud : charge (weight G S) S≤6)
    (piv : Pivots G S) {x : V} (xs : x∈S) (xr : weight G S x=0) :
    ∃ K : Fin 3 → List V,∃ h h' : V,h≠h' ∧ ThreeFrame G S K [h,h'] := by
  obtain ⟨A,B,AB,a8,b8,ac,bc⟩ := piv x xs xr
  let W := G.outside S [x]
  have wS : W⊆S := fun _ h=>(G.outside_mem.mp h).1
  have wn : W.Nodup := (List.filter_sublist ..).nodup nd
  have w16 := AB.length_eq
  rw [List.length_append,a8,b8] at w16
  have w16' : W.length=16 := w16.symm
  have wbud := charge_le (w:=weight G S) wn nd wS
  have yes : ∃ y∈W,weight G S y=0 := by
    apply Classical.byContradiction
    intro err
    have low (v : V) (vw : v∈W) : 1≤weight G S v := by
      by_cases vv : weight G S v=0
      · exact False.elim (err ⟨v,vw,vv⟩)
      · omega
    have Wb := charge_at_least_length (weight G S) low
    omega
  obtain ⟨y,yw,yr⟩ := yes
  have szy := (G.outside_mem.mp yw).2
  have xy : x≠y := fun e=>szy.1 (by simp [e])
  have xyo : x∈G.outside S [y] := G.outside_mem.mpr
    ⟨xs,by simpa using xy,by simpa using (G.symm y x).trans (szy.2 x (by simp))⟩
  obtain ⟨L,R,LR,l8,r8,lc,rc⟩ := piv y (wS yw) yr
  have cliqueC : ∃ C : List V,C⊆S ∧ C.length=8 ∧ Clique G C ∧ x∈C := by
    rcases List.mem_append.mp (LR.mem_iff.mpr xyo) with h|h
    · exact ⟨L,fun _ v=>(G.outside_mem.mp (LR.subset (List.mem_append_left _ v))).1,l8,lc,h⟩
    · exact ⟨R,fun _ v=>(G.outside_mem.mp (LR.subset (List.mem_append_right _ v))).1,r8,rc,h⟩
  obtain ⟨C,cS,c8,cc,xc⟩ := cliqueC
  have cDis (v : V) (vc : v∈C) : v∉W := by
    intro vw
    have vx : x≠v := fun d=>(G.outside_mem.mp vw).2.1 (by simp [d])
    have e := (G.outside_mem.mp vw).2.2 x (by simp)
    rw [cc.2 x xc v vc vx] at e
    contradiction
  let O := (A++B)++C
  have on : O.Nodup := List.nodup_append.mpr
    ⟨AB.nodup_iff.mpr wn,cc.1,fun v va u uc d=>cDis u uc (AB.subset (d ▸ va))⟩
  have os : O⊆S := fun _ q=>(List.mem_append.mp q).elim (fun p=>wS (AB.subset p)) (fun p=>cS p)
  have ol : O.length=24 := by simp [O,a8,b8,c8]
  let H := S.filter (fun v=>!O.contains v)
  have P : H++O~S := Graph.subset_perm S O nd on os
  have h2 := P.length_eq
  rw [List.length_append,ol,n26] at h2
  obtain ⟨h,h',hh⟩ := list_two (T:=H) (by omega : H.length=2)
  have J : O++[h,h']~S := List.perm_append_comm.trans (by simpa only [hh] using P)
  have HN : [h,h'].Nodup := (List.nodup_append.mp (J.nodup_iff.mpr nd)).2.1
  have ne : h≠h' := fun d=>(List.nodup_cons.mp HN).1 (by simp [d])
  obtain ⟨K,Kf⟩ := make_frame G nd J a8 b8 c8 ac bc cc bud
  exact ⟨K,h,h',ne,Kf⟩

theorem cross_pivot_impossible (G : Graph V) {S : List V}
    (nd : S.Nodup) (n26 : S.length=26) (cap : G.edges2 S≤240)
    (minD : ∀ a∈S,9≤G.deg S a)
    (no9 : ∀ Q : List V,Q⊆S → Clique G Q → Q.length=9 → False)
    (piv : Pivots G S) : False := by
  have e := upper_charge_budget G n26 cap minD
  have yes : ∃ x∈S,weight G S x=0 := by
    apply Classical.byContradiction
    intro err
    have low (x : V) (xs : x∈S) : 1≤weight G S x := by
      by_cases vv : weight G S x=0
      · exact False.elim (err ⟨x,xs,vv⟩)
      · omega
    have hit := charge_at_least_length (weight G S) low
    omega
  obtain ⟨x,xs,xr⟩ := yes
  obtain ⟨K,h,h',ne,T⟩ := three_frame_exists G nd n26 e piv xs xr
  exact upper_frame_false G T ne piv no9

theorem upper_all_pivots {c : Fin 82→Fin 82→Fin 9}
    (hs : ∀ x y,c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
    (S : List (Fin 82)) (nd : S.Nodup) (n26 : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3)
    (no9 : ∀ Q : List (Fin 82),Q⊆S → Clique (colorGraph c hs i) Q → Q.length=9 → False)
    (cap : (colorGraph c hs i).edges2 S≤240)
    (highEvery : ∀ x∈S,(colorGraph c hs i).deg S x=9 →
        116≤(complement (colorGraph c hs i)).edges2 ((colorGraph c hs i).outside S [x])) : False := by
  let G := colorGraph c hs i
  have minD := (order26_defect_pivot hs hb i S nd n26 h3 no9 cap).1
  apply cross_pivot_impossible G nd n26 cap minD no9
  intro x xs x0
  have d : 9≤G.deg S x := minD x xs
  have x9 : G.deg S x=9 := by unfold weight at x0; omega
  have I := mapTerminal26At hs hb i S nd n26 h3 no9 cap x xs x9
  have big := highEvery x xs x9
  let W := G.outside S [x]
  obtain ⟨L,R,pr,l8,r8,lI,rI⟩ := dense_core16_bipartite (complement G)
    (S:=W) I.coreNodup I.coreSize I.coreTriangle I.coreAlpha big
  exact ⟨L,R,pr,l8,r8,complement_ind_clique G lI,complement_ind_clique G rI⟩

end EG617R9Upper
#print axioms EG617R9Upper.cross_pivot_impossible
#print axioms EG617R9Upper.upper_all_pivots

