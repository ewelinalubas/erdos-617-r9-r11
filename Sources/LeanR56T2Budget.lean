import LeanR56T2Setup

/-! The two units of ordered-edge slack simultaneously pay for the missing
matrix contacts, the excess on the seven remaining vertices and the pair
charges. GU §4.2 (8)–(9). -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues
open EG617Pivot EG617R12Local EG617R15Sharp EG617Higher EG617R12Parent EG617H66
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

theorem r56_matrix_slack {a b c d : V} (hn : [a,b,c,d].Nodup) :
    let off := ((G.outside [a,b] [c,d]).length:Int)+(G.outside [c,d] [a,b]).length
    off≤2*(G.cross [a,b] [c,d]+off-2) := by
  have hh := hn
  simp at hh
  have ac : a≠c := by grind
  have ad : a≠d := by grind
  have bc : b≠c := by grind
  have bd : b≠d := by grind
  have sym {x y : V} (s : Bool) (h : G.adj x y=s) : G.adj y x=s :=
    (G.symm y x).trans h
  cases hac : G.adj a c <;> cases had : G.adj a d <;>
      cases hbc : G.adj b c <;> cases hbd : G.adj b d <;>
    simp [Graph.cross,Graph.deg,Graph.outside,ac,ad,bc,bd,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,
      hac,had,hbc,hbd,sym _ hac,sym _ had,sym _ hbc,sym _ hbd]

theorem r56_pair_cross_lower {S C F : List V} {v x y : V}
    (st : R56T2Setup G S C F v) (xc : x∈C) (yc : y∈C) (xy : x≠y)
    (miss : G.adj x y=false) : (11:Int)+(G.outside C [x,y]).length≤G.cross [x,y] F := by
  have hn := st.whole.nodup_iff.mpr st.hn
  have dis (z : V) (zf : z∈F) : z∉[x,y] := by
    intro hz
    have zc : z∈C := by
      simp at hz
      rcases hz with rfl|rfl <;> assumption
    exact (List.nodup_append.mp hn).2.2 z zc z zf rfl
  have H := outside_charge_general G hn st.whole.subset dis (st.short x xc y yc xy miss)
  rw [st.fl] at H
  exact H

theorem r56_cross_one_lower {W S : List V} (_wn : W.Nodup) (x : V) (xw : x∈W)
    (min : ∀ y∈W,12≤G.deg S y) :
    (G.deg S x : Int)+12*((W.length:Int)-1)≤G.cross W S := by
  have he := List.perm_cons_erase xw
  have hp := G.cross_perm_left he S
  rw [G.cross_cons] at hp
  have ht := G.cross_ge_of_deg (W.erase x) S 12
    (fun z hz => min z (List.erase_sublist.subset hz))
  rw [List.length_erase_of_mem xw] at ht
  have lt : 0<W.length := List.length_pos_iff_exists_mem.mpr ⟨x,xw⟩
  omega

theorem r56_outside_pair_degree {W : List V} {x a b : V}
    (xw : x∈W) (xa : x≠a) (xb : x≠b) :
    ((opposite G).deg [a,b] x:Int)≤1+(G.outside W [a,b]).length := by
  cases ha : G.adj x a <;> cases hb : G.adj x b
  · have h : x∈G.outside W [a,b] := G.outside_mem.mpr
      ⟨xw,by simp [xa,xb],by simp [(G.symm a x).trans ha,(G.symm b x).trans hb]⟩
    have len : 0<(G.outside W [a,b]).length := List.length_pos_iff_exists_mem.mpr ⟨x,h⟩
    simp [Graph.deg,opposite,xa,xb,ha,hb]
    omega
  · simp [Graph.deg,opposite,xa,xb,ha,hb]
    omega
  · simp [Graph.deg,opposite,xa,xb,ha,hb]
    omega
  · simp [Graph.deg,opposite,xa,xb,ha,hb]
    omega

structure R56TripleBudget (S C F W : List V) (a b c d e f : V) : Prop where
  wL : W.length=7
  wcl : Clique G W
  wd : ∀ x∈W,G.deg S x≤13
  wx : ∀ x∈W,G.deg F x≤4
  pairA : G.cross [a,b] F≤13
  pairB : G.cross [c,d] F≤13
  pairD : G.cross [e,f] F≤13
  crossing : 10≤(opposite G).cross [a,b,c,d,e,f] W

theorem r56_triple_budget {S C F : List V} {v a b c d e f : V}
    (st : R56T2Setup G S C F v)
    (hn : [a,b,c,d,e,f].Nodup) (sub : [a,b,c,d,e,f]⊆C)
    (ab : G.adj a b=false) (cd : G.adj c d=false) (ef : G.adj e f=false) :
    R56TripleBudget G S C F (diff C [a,b,c,d,e,f]) a b c d e f := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  let U := A++B++D
  let W := diff C U
  have un : U.Nodup := hn
  have uc : U⊆C := sub
  have wn : W.Nodup := diff_nodup st.cn
  have wc : W⊆C := diff_sub
  have p : W++U~C := diff_perm st.cn un uc
  have pl := p.length_eq
  change (W++U).length=C.length at pl
  rw [List.length_append,st.cl] at pl
  have uL : U.length=6 := rfl
  have wl : W.length=7 := by omega
  have wd (x : V) (hw : x∈W) : x∉U := (mem_diff.mp hw).2
  have hh := hn
  simp at hh
  have wcl : Clique G W := by
    refine ⟨wn,?_⟩
    intro x xw y yw xy
    cases exy : G.adj x y
    · exfalso
      have n8 : [a,b,c,d,e,f,x,y].Nodup := by
        have xU := wd x xw
        have yU := wd y yw
        change x∉[a,b,c,d,e,f] at xU
        change y∉[a,b,c,d,e,f] at yU
        simp at xU yU
        simp
        grind
      have s8 : [a,b,c,d,e,f,x,y]⊆C := by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first | exact wc (by assumption) | exact sub (by simp)
      apply st.no4
      exact ⟨a,b,c,d,e,f,x,y,n8,s8,by simp [opposite,ab,show a≠b by grind],
        by simp [opposite,cd,show c≠d by grind],by simp [opposite,ef,show e≠f by grind],
        by simp [opposite,exy,xy]⟩
    · rfl
  have nAB : [a,b,c,d].Nodup := un.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U)
  have nAD : [a,b,e,f].Nodup := un.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U)
  have nBD : [c,d,e,f].Nodup := un.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U)
  have eqA : (G.outside C A).length=(G.outside W A).length+(G.outside U A).length := by
    rw [← outside_perm_length G p,outside_append_pair,List.length_append]
  have eqB : (G.outside C B).length=(G.outside W B).length+(G.outside U B).length := by
    rw [← outside_perm_length G p,outside_append_pair,List.length_append]
  have eqD : (G.outside C D).length=(G.outside W D).length+(G.outside U D).length := by
    rw [← outside_perm_length G p,outside_append_pair,List.length_append]
  have aLow := r56_pair_cross_lower G st (sub (by simp : a∈[a,b,c,d,e,f]))
    (sub (by simp : b∈[a,b,c,d,e,f])) (by grind) ab
  change (11:Int)+(G.outside C A).length≤G.cross A F at aLow
  have bLow := r56_pair_cross_lower G st (sub (by simp : c∈[a,b,c,d,e,f]))
    (sub (by simp : d∈[a,b,c,d,e,f])) (by grind) cd
  change (11:Int)+(G.outside C B).length≤G.cross B F at bLow
  have dLow := r56_pair_cross_lower G st (sub (by simp : e∈[a,b,c,d,e,f]))
    (sub (by simp : f∈[a,b,c,d,e,f])) (by grind) ef
  change (11:Int)+(G.outside C D).length≤G.cross D F at dLow
  rw [eqA] at aLow
  rw [eqB] at bLow
  rw [eqD] at dLow
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil,Nat.zero_add,Nat.add_zero] at aLow bLow dLow
  have Sl := cut_slack_exact G st.whole st.cn un uc
  change G.edges2 S-G.edges2 F-(C.length:Int)*((C.length:Int)-1)-
       (2*G.cross U F+G.edges2 U-(U.length:Int)*((U.length:Int)-1)) =
    2*(G.cross W S-(W.length:Int)*((C.length:Int)-1))+
       ((W.length:Int)*((W.length:Int)-1)-G.edges2 W) at Sl
  have unw := G.cross_ge_of_deg W S 12 (fun x hx=>st.min x (st.cs (wc hx)))
  have clw := clique_edge_formula G wcl
  rw [wl] at clw
  -- Abbreviations keep omega from unfolding the four unrelated crossings.
  have eU := EG617Critical.edges2_three_parts G A B D
  rw [edges2_ind G (ind_pair G (by grind) ab),edges2_ind G (ind_pair G (by grind) cd),
      edges2_ind G (ind_pair G (by grind) ef)] at eU
  change G.edges2 U = _ at eU
  rw [st.cl,uL,wl,clw,eU] at Sl
  simp only [U,Graph.cross_append_left] at Sl
  rw [wl] at unw
  have cap := st.cost
  have mAB := pair_matrix_bound G nAB
  have mAD := pair_matrix_bound G nAD
  have mBD := pair_matrix_bound G nBD
  have sAB := r56_matrix_slack G nAB
  have sAD := r56_matrix_slack G nAD
  have sBD := r56_matrix_slack G nBD
  change 2≤G.cross A B+(G.outside A B).length+(G.outside B A).length at mAB
  change 2≤G.cross A D+(G.outside A D).length+(G.outside D A).length at mAD
  change 2≤G.cross B D+(G.outside B D).length+(G.outside D B).length at mBD
  change ((G.outside A B).length:Int)+(G.outside B A).length≤
    2*(G.cross A B+(((G.outside A B).length:Int)+(G.outside B A).length)-2) at sAB
  change ((G.outside A D).length:Int)+(G.outside D A).length≤
    2*(G.cross A D+(((G.outside A D).length:Int)+(G.outside D A).length)-2) at sAD
  change ((G.outside B D).length:Int)+(G.outside D B).length≤
    2*(G.cross B D+(((G.outside B D).length:Int)+(G.outside D B).length)-2) at sBD
  have paid : G.cross W S - 84 + (G.outside W A).length + (G.outside W B).length +
      (G.outside W D).length ≤ 1 := by omega
  have lowCross : 10≤(opposite G).cross U W := by
    have ec := complement_edges G un
    have hcc := complement_edges G st.cn
    have hcw := complement_edges G wn
    rw [uL] at ec
    rw [wl,clw] at hcw
    have q := edges2_partition (opposite G) p
    have masa := st.gapMass
    rw [(opposite G).cross_sym W U] at q
    omega
  have pa : G.cross A F≤13 := by omega
  have pb : G.cross B F≤13 := by omega
  have pd : G.cross D F≤13 := by omega
  refine ⟨wl,wcl,?_,?_,pa,pb,pd,lowCross⟩
  · intro x xw
    have lo := r56_cross_one_lower G wn x xw (fun y hy=>st.min y (st.cs (wc hy)))
    rw [wl] at lo
    omega
  · intro x xw
    have xd := wd x xw
    change x∉[a,b,c,d,e,f] at xd
    simp at xd
    have ta := r56_outside_pair_degree G xw (show x≠a by grind) (show x≠b by grind)
    have tb := r56_outside_pair_degree G xw (show x≠c by grind) (show x≠d by grind)
    have td := r56_outside_pair_degree G xw (show x≠e by grind) (show x≠f by grind)
    change ((opposite G).deg A x:Int)≤1+(G.outside W A).length at ta
    change ((opposite G).deg B x:Int)≤1+(G.outside W B).length at tb
    change ((opposite G).deg D x:Int)≤1+(G.outside W D).length at td
    have wxIso : (opposite G).deg W x=0 := by
      unfold Graph.deg
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      by_cases h : x=y
      · simp [h,(opposite G).loopless]
      · simp [opposite,h,wcl.2 x xw y hy h]
    have eq1 := deg_split (opposite G) p x
    have eq2 := deg_split G st.whole x
    have cc := complement_degree G st.cn (wc xw)
    rw [st.cl] at cc
    have eu : (opposite G).deg U x=(opposite G).deg A x+(opposite G).deg B x+(opposite G).deg D x := by
      simp only [U,Graph.deg,List.filter_append,List.length_append]
    have lo := r56_cross_one_lower G wn x xw (fun y hy=>st.min y (st.cs (wc hy)))
    rw [wl] at lo
    omega

end EG617R11

#print axioms EG617R11.r56_triple_budget

