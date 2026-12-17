import LeanR56T2Budget

/-! Local GU matching manipulations: orient and exchange actual gaps, never
a numerical matching alone. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues
open EG617Pivot EG617R12Local EG617R15Sharp EG617Higher EG617R12Parent EG617H66
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

structure R56M3 (C W : List V) (a b c d e f : V) : Prop where
  hn : [a,b,c,d,e,f].Nodup
  sub : [a,b,c,d,e,f]⊆C
  rest : W=diff C [a,b,c,d,e,f]
  ab : (opposite G).adj a b=true
  cd : (opposite G).adj c d=true
  ef : (opposite G).adj e f=true

theorem R56M3.budget {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v) :
    R56TripleBudget G S C F W a b c d e f := by
  rw [m.rest]
  exact r56_triple_budget G s m.hn m.sub (opp_split G m.ab).2 (opp_split G m.cd).2 (opp_split G m.ef).2

theorem R56M3.v_rest {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v) : v∈W := by
  rw [m.rest]
  refine mem_diff.mpr ⟨s.vc,?_⟩
  have ab := m.ab
  have cd := m.cd
  have ef := m.ef
  have aa := s.iso a (m.sub (by simp : a∈[a,b,c,d,e,f]))
  have ba := s.iso b (m.sub (by simp : b∈[a,b,c,d,e,f]))
  have ca := s.iso c (m.sub (by simp : c∈[a,b,c,d,e,f]))
  have da := s.iso d (m.sub (by simp : d∈[a,b,c,d,e,f]))
  have ea := s.iso e (m.sub (by simp : e∈[a,b,c,d,e,f]))
  have fa := s.iso f (m.sub (by simp : f∈[a,b,c,d,e,f]))
  intro h
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [ab] at ba
    contradiction
  · rw [(opposite G).symm v a,ab] at aa
    contradiction
  · rw [cd] at da
    contradiction
  · rw [(opposite G).symm v c,cd] at ca
    contradiction
  · rw [ef] at fa
    contradiction
  · rw [(opposite G).symm v e,ef] at ea
    contradiction

theorem r56_diff_right_perm {C A B : List V} (p : A~B) :
    diff C A=diff C B := by
  unfold diff
  apply List.filter_congr
  intro x _
  simp [p.mem_iff]

theorem R56M3.transport {C W : List V} {a b c d e f x y z u j k : V}
    (m : R56M3 G C W a b c d e f)
    (p : [x,y,z,u,j,k]~[a,b,c,d,e,f])
    (xy : (opposite G).adj x y=true) (zu : (opposite G).adj z u=true)
    (jk : (opposite G).adj j k=true) : R56M3 G C W x y z u j k :=
  ⟨p.nodup_iff.mpr m.hn,p.subset.trans m.sub,m.rest.trans (r56_diff_right_perm p.symm),xy,zu,jk⟩

theorem R56M3.rotate {C W : List V} {a b c d e f : V}
    (m : R56M3 G C W a b c d e f) : R56M3 G C W c d e f a b :=
  m.transport G (List.perm_append_comm (l₁:=[c,d,e,f]) (l₂:=[a,b])) m.cd m.ef m.ab

theorem R56M3.swapFirst {C W : List V} {a b c d e f : V}
    (m : R56M3 G C W a b c d e f) : R56M3 G C W c d a b e f :=
  m.transport G ((List.perm_append_comm (l₁:=[c,d]) (l₂:=[a,b])).append_right [e,f]) m.cd m.ab m.ef

theorem R56M3.exchange {C W : List V} {a b c d e f z : V}
    (m : R56M3 G C W a b c d e f) (zw : z∈W) (az : (opposite G).adj a z=true) :
    R56M3 G C (diff C [a,z,c,d,e,f]) a z c d e f := by
  have zo := mem_diff.mp (m.rest ▸ zw)
  have old := m.hn
  simp at old
  have zz := zo.2
  simp at zz
  refine ⟨by simp; grind,?_,rfl,az,m.cd,m.ef⟩
  intro y hy
  simp at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact zo.1 | exact m.sub (by simp)

theorem R56M3.rest_keep {C W : List V} {a b c d e f z y : V}
    (m : R56M3 G C W a b c d e f) (yw : y∈W) (yz : y≠z) :
    y∈diff C [a,z,c,d,e,f] := by
  have old := mem_diff.mp (m.rest ▸ yw)
  refine mem_diff.mpr ⟨old.1,?_⟩
  simp at old
  simp
  grind

theorem R56M3.rest_gain {C W : List V} {a b c d e f z : V}
    (m : R56M3 G C W a b c d e f) (zw : z∈W) : b∈diff C [a,z,c,d,e,f] := by
  have zo := (mem_diff.mp (m.rest ▸ zw)).2
  have old := m.hn
  simp at old zo
  refine mem_diff.mpr ⟨m.sub (by simp),?_⟩
  simp
  grind

theorem r56_deg_pos {Q : Graph V} {W : List V} {x : V} :
    0<Q.deg W x ↔ ∃ z∈W,Q.adj x z=true := by
  unfold Graph.deg
  simp only [List.length_pos_iff_exists_mem,List.mem_filter]

theorem r56_deg_one {Q : Graph V} {W : List V} (wn : W.Nodup) {x z : V}
    (h : ∀ t∈W,Q.adj x t=true → t=z) : Q.deg W x≤1 := by
  unfold Graph.deg
  have hn := (List.filter_sublist (p:=Q.adj x) (l:=W)).nodup wn
  have hsub : W.filter (Q.adj x)⊆[z] := by
    intro t ht
    obtain ⟨tw,ax⟩ := List.mem_filter.mp ht
    simpa using h t tw ax
  exact hn.length_le_of_subset hsub

theorem r56_contact_other {Q : Graph V} {W : List V} (wn : W.Nodup) {x z : V}
    (h : 2≤Q.deg W x) : ∃ t∈W,t≠z ∧ Q.adj x t=true := by
  apply Classical.byContradiction
  intro no
  have u := r56_deg_one (Q:=Q) wn (x:=x) (z:=z)
    (fun t tw ax => Classical.byContradiction (fun h => no ⟨t,tw,h,ax⟩))
  omega

theorem R56M3.cap6 {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v) {x : V} (xc : x∈C) :
    (opposite G).deg W x≤6 := by
  have vn := m.v_rest G s
  have bu := m.budget G s
  have wN : W.Nodup := by rw [m.rest]; exact diff_nodup s.cn
  have h : (W.filter ((opposite G).adj x))⊆W.erase v := by
    intro y hy
    obtain ⟨yw,axy⟩ := List.mem_filter.mp hy
    have ne : y≠v := by
      intro e
      subst y
      rw [(opposite G).symm x v,s.iso x xc] at axy
      contradiction
    exact (List.mem_erase_of_ne ne).mpr yw
  have le := ((List.filter_sublist ..).nodup wN).length_le_of_subset h
  rw [List.length_erase_of_mem vn,bu.wL] at le
  exact le

theorem R56M3.cross_lower_endpoint {S C F W : List V} {v a b c d e f x z : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (xc : x∈C) (zw : z∈W) (xz : (opposite G).adj x z=true) : 7≤G.deg F x := by
  have h := opp_split G xz
  have zc := (mem_diff.mp (m.rest ▸ zw)).1
  have lo := r56_pair_cross_lower G s xc zc h.1 h.2
  have wz := (m.budget G s).wx z zw
  simp only [Graph.cross_cons,Graph.cross_nil_left] at lo
  omega

theorem R56M3.one_sided {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v) :
    (opposite G).deg W a=0 ∨ (opposite G).deg W b=0 := by
  by_cases ha : (opposite G).deg W a=0
  · exact Or.inl ha
  by_cases hb : (opposite G).deg W b=0
  · exact Or.inr hb
  obtain ⟨x,xw,ax⟩ := r56_deg_pos.mp (by omega : 0<(opposite G).deg W a)
  obtain ⟨y,yw,by'⟩ := r56_deg_pos.mp (by omega : 0<(opposite G).deg W b)
  have l := m.cross_lower_endpoint G s (m.sub (by simp : a∈[a,b,c,d,e,f])) xw ax
  have r := m.cross_lower_endpoint G s (m.sub (by simp : b∈[a,b,c,d,e,f])) yw by'
  have ub := (m.budget G s).pairA
  simp only [Graph.cross_cons,Graph.cross_nil_left] at ub
  omega

theorem r56_orientPair (Q : Graph V) {W : List V} {a b : V}
    (ab : Q.adj a b=true) (side : Q.deg W a=0 ∨ Q.deg W b=0) :
    ∃ x y,[x,y]~[a,b] ∧ Q.adj x y=true ∧ Q.deg W y=0 := by
  rcases side with h|h
  · exact ⟨b,a,List.Perm.swap _ _ _,(Q.symm b a).trans ab,h⟩
  · exact ⟨a,b,List.Perm.refl _,ab,h⟩

theorem R56M3.orient {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v) :
    ∃ x y z u j k, R56M3 G C W x y z u j k ∧
      (opposite G).deg W y=0 ∧ (opposite G).deg W u=0 ∧ (opposite G).deg W k=0 := by
  obtain ⟨x,y,p,xy,y0⟩ := r56_orientPair (opposite G) m.ab (m.one_sided G s)
  obtain ⟨z,u,p',zu,u0⟩ := r56_orientPair (opposite G) m.cd ((m.rotate G).one_sided G s)
  obtain ⟨j,k,p'',jk,k0⟩ := r56_orientPair (opposite G) m.ef (((m.rotate G).rotate G).one_sided G s)
  exact ⟨x,y,z,u,j,k,m.transport G ((p.append p').append p'') xy zu jk,y0,u0,k0⟩

end EG617R11

#print axioms EG617R11.R56M3.one_sided
#print axioms EG617R11.R56M3.orient

