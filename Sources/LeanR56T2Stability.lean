import LeanR56T2MatchUtils

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues
open EG617Pivot EG617R12Local EG617R15Sharp EG617Higher EG617R12Parent EG617H66
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

def r56_active3 (W : List V) (a b c d e f : V) : Prop :=
  0<(opposite G).deg W a ∧ 0<(opposite G).deg W c ∧ 0<(opposite G).deg W e ∧
  (opposite G).deg W b=0 ∧ (opposite G).deg W d=0 ∧ (opposite G).deg W f=0

theorem R56M3.active_mass {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (b0 : (opposite G).deg W b=0) (d0 : (opposite G).deg W d=0)
    (f0 : (opposite G).deg W f=0) :
    10≤(opposite G).deg W a+(opposite G).deg W c+(opposite G).deg W e := by
  have p := (m.budget G s).crossing
  simp only [Graph.cross_cons,Graph.cross_nil_left,b0,d0,f0,Int.natCast_zero,Int.zero_add,Int.add_zero] at p
  omega

theorem R56M3.no_four_from_passive_edge {S C F W : List V} {v a b c d e f x y : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (xw : x∈W) (yw : y∈W) (ax : (opposite G).adj a x=true)
    (cy : (opposite G).adj c y=true) (bd : (opposite G).adj b d=true) : x=y := by
  apply Classical.byContradiction
  intro xy
  have xn := mem_diff.mp (m.rest ▸ xw)
  have yn := mem_diff.mp (m.rest ▸ yw)
  have h := m.hn
  have xU := xn.2
  have yU := yn.2
  simp at h xU yU
  have nd : [a,x,c,y,b,d,e,f].Nodup := by simp; grind
  have sb : [a,x,c,y,b,d,e,f]⊆C := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact xn.1 | exact yn.1 | exact m.sub (by simp)
  exact s.no4 ⟨a,x,c,y,b,d,e,f,nd,sb,ax,cy,bd,m.ef⟩

theorem R56M3.passive_nonedge {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (aa : 0<(opposite G).deg W a) (cc : 0<(opposite G).deg W c)
    (b0 : (opposite G).deg W b=0) (d0 : (opposite G).deg W d=0)
    (f0 : (opposite G).deg W f=0) : (opposite G).adj b d=false := by
  cases h : (opposite G).adj b d
  · rfl
  · exfalso
    obtain ⟨x,xw,ax⟩ := r56_deg_pos.mp aa
    obtain ⟨y,yw,cy⟩ := r56_deg_pos.mp cc
    have wn : W.Nodup := (m.budget G s).wcl.1
    have aa1 := r56_deg_one (Q:=opposite G) wn
      (fun z zw az => m.no_four_from_passive_edge G s zw yw az cy h)
    have cc1 := r56_deg_one (Q:=opposite G) wn
      (fun z zw cz => (m.no_four_from_passive_edge G s xw zw ax cz h).symm)
    have ee6 := m.cap6 G s (m.sub (by simp : e∈[a,b,c,d,e,f]))
    have K := m.active_mass G s b0 d0 f0
    omega

theorem R56M3.upgrade {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (aa : 2≤(opposite G).deg W a) (cc : 2≤(opposite G).deg W c)
    (h : (opposite G).adj b e=true ∨ (opposite G).adj b f=true) :
    ∃ W' a' b' c' d' e' f', R56M3 G C W' a' b' c' d' e' f' ∧
      r56_active3 G W' a' b' c' d' e' f' := by
  obtain ⟨z,zw,az⟩ := r56_deg_pos.mp (by omega : 0<(opposite G).deg W a)
  let W' := diff C [a,z,c,d,e,f]
  have mm : R56M3 G C W' a z c d e f := m.exchange G zw az
  have wn := (m.budget G s).wcl.1
  obtain ⟨t,tw,tz,at'⟩ := r56_contact_other wn (z:=z) aa
  obtain ⟨r,rw,rz,cr⟩ := r56_contact_other wn (z:=z) cc
  have aPos : 0<(opposite G).deg W' a := r56_deg_pos.mpr ⟨t,m.rest_keep G tw tz,at'⟩
  have cPos : 0<(opposite G).deg W' c := r56_deg_pos.mpr ⟨r,m.rest_keep G rw rz,cr⟩
  have z0 := (mm.one_sided G s).resolve_left (by omega)
  have d0 := ((mm.rotate G).one_sided G s).resolve_left (by omega)
  have bn : b∈W' := m.rest_gain G zw
  have el : 0<(opposite G).deg W' e ∨ 0<(opposite G).deg W' f := by
    rcases h with h|h
    · exact Or.inl (r56_deg_pos.mpr ⟨b,bn,((opposite G).symm e b).trans h⟩)
    · exact Or.inr (r56_deg_pos.mpr ⟨b,bn,((opposite G).symm f b).trans h⟩)
  rcases el with pos|pos
  · have f0 := (((mm.rotate G).rotate G).one_sided G s).resolve_left (by omega)
    exact ⟨W',a,z,c,d,e,f,mm,aPos,cPos,pos,z0,d0,f0⟩
  · have e0 := (((mm.rotate G).rotate G).one_sided G s).resolve_right (by omega)
    have p : [a,z,c,d,f,e]~[a,z,c,d,e,f] :=
      (List.Perm.refl [a,z,c,d]).append (List.Perm.swap _ _ _)
    have mm' := mm.transport G p mm.ab mm.cd (((opposite G).symm f e).trans mm.ef)
    exact ⟨W',a,z,c,d,f,e,mm',aPos,cPos,pos,z0,d0,e0⟩

theorem R56M3.k1_forbids_dead_pair {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (b0 : (opposite G).deg W b=0) (d0 : (opposite G).deg W d=0)
    (e0 : (opposite G).deg W e=0) (f0 : (opposite G).deg W f=0)
    (bd : (opposite G).adj b d=false) (be : (opposite G).adj b e=false)
    (bf : (opposite G).adj b f=false) (de : (opposite G).adj d e=false)
    (df : (opposite G).adj d f=false) : False := by
  let Q := opposite G
  let T := [b,d,e,f]
  let J := T++W
  have B := m.budget G s
  have wC : W⊆C := by rw [m.rest]; exact diff_sub
  have tU : T⊆[a,b,c,d,e,f] := by simp [T]
  have tN : T.Nodup := m.hn.sublist (by simp : [b,d,e,f]<+[a,b,c,d,e,f])
  have Jn : J.Nodup := List.nodup_append.mpr ⟨tN,B.wcl.1,fun x xt y yw eq => by
    have nr := (mem_diff.mp (m.rest ▸ yw)).2
    exact nr (eq ▸ tU xt)⟩
  have Js : J⊆S := fun _ h => (List.mem_append.mp h).elim
    (fun hx=>s.cs (m.sub (tU hx))) (fun hx=>s.cs (wC hx))
  have jl : J.length=11 := by simp [J,T,B.wL]
  have eg := s.k1 J Jn Js jl
  have ce := complement_edges G Jn
  rw [jl] at ce
  have wz := clique_edge_formula G B.wcl
  have cW := complement_edges G B.wcl.1
  rw [wz] at cW
  have tEQ : Q.edges2 T=2 := by
    have hf := m.ef
    dsimp [Q,T]
    simp [Graph.edges2,Graph.cross,Graph.deg,(opposite G).loopless,bd,be,bf,de,df,hf,
      ((opposite G).symm d b).trans bd,((opposite G).symm e b).trans be,
      ((opposite G).symm f b).trans bf,((opposite G).symm e d).trans de,
      ((opposite G).symm f d).trans df,((opposite G).symm f e).trans hf]
  have tW : Q.cross T W=0 := by
    simp [Q,T,Graph.cross_cons,Graph.cross_nil_left,b0,d0,e0,f0]
  have ee := edges2_partition Q (List.Perm.refl J)
  change Q.edges2 J=Q.edges2 T+Q.edges2 W+2*Q.cross T W at ee
  change G.edges2 J+Q.edges2 J=110 at ce
  change (W.length:Int)*((W.length:Int)-1)+Q.edges2 W=_ at cW
  omega

theorem R56M3.two_to_three {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (b0 : (opposite G).deg W b=0) (d0 : (opposite G).deg W d=0)
    (e0 : (opposite G).deg W e=0) (f0 : (opposite G).deg W f=0) :
    ∃ W' x y z u j k, R56M3 G C W' x y z u j k ∧ r56_active3 G W' x y z u j k := by
  have al := m.cap6 G s (m.sub (by simp : a∈[a,b,c,d,e,f]))
  have cl := m.cap6 G s (m.sub (by simp : c∈[a,b,c,d,e,f]))
  have mass := m.active_mass G s b0 d0 f0
  by_cases bEF : (opposite G).adj b e=true ∨ (opposite G).adj b f=true
  · exact m.upgrade G s (by omega) (by omega) bEF
  by_cases dEF : (opposite G).adj d e=true ∨ (opposite G).adj d f=true
  · exact (m.swapFirst G).upgrade G s (by omega) (by omega) dEF
  have bd := m.passive_nonedge G s (by omega) (by omega) b0 d0 f0
  exact False.elim (m.k1_forbids_dead_pair G s b0 d0 e0 f0 bd
    (Bool.eq_false_iff.mpr (fun h => bEF (Or.inl h)))
    (Bool.eq_false_iff.mpr (fun h => bEF (Or.inr h)))
    (Bool.eq_false_iff.mpr (fun h => dEF (Or.inl h)))
    (Bool.eq_false_iff.mpr (fun h => dEF (Or.inr h))))

theorem r56_exists_active3 {S C F : List V} {v : V} (s : R56T2Setup G S C F v) :
    ∃ W a b c d e f, R56M3 G C W a b c d e f ∧ r56_active3 G W a b c d e f := by
  obtain ⟨a,b,c,d,e,f,hn,sub,ab,cd,ef⟩ := s.has3
  let W := diff C [a,b,c,d,e,f]
  have m : R56M3 G C W a b c d e f := ⟨hn,sub,rfl,ab,cd,ef⟩
  obtain ⟨a,b,c,d,e,f,m,b0,d0,f0⟩ := m.orient G s
  by_cases a0 : (opposite G).deg W a=0
  · exact (m.rotate G).two_to_three G s d0 f0 a0 b0
  by_cases c0 : (opposite G).deg W c=0
  · exact ((m.rotate G).rotate G).two_to_three G s f0 b0 c0 d0
  by_cases e0 : (opposite G).deg W e=0
  · exact m.two_to_three G s b0 d0 e0 f0
  exact ⟨W,a,b,c,d,e,f,m,by omega,by omega,by omega,b0,d0,f0⟩

theorem R56M3.passive_degree {S C F W : List V} {v a b c d e f : V}
    (m : R56M3 G C W a b c d e f) (s : R56T2Setup G S C F v)
    (aa : 0<(opposite G).deg W a) : G.deg S b≤13 := by
  obtain ⟨z,zw,az⟩ := r56_deg_pos.mp aa
  exact ((m.exchange G zw az).budget G s).wd b (m.rest_gain G zw)

/-- GU §4.2 local stability: clique ten through every true centre, with
degrees at most thirteen on its entire vertex set. -/
theorem r56_t2_clique_at_centre {S C F : List V} {v : V}
    (s : R56T2Setup G S C F v) :
    ∃ B, B⊆S ∧ Clique G B ∧ B.length=10 ∧ v∈B ∧ ∀ x∈B,G.deg S x≤13 := by
  obtain ⟨W,a,b,c,d,e,f,m,ap,cp,ep,b0,d0,f0⟩ := r56_exists_active3 G s
  let Q := opposite G
  have hW : ∀ x∈W, x∉[a,b,c,d,e,f] := fun x hx => (mem_diff.mp (m.rest ▸ hx)).2
  have br : b∉W := fun h => hW b h (by simp)
  have dr : d∉W := fun h => hW d h (by simp)
  have fr : f∉W := fun h => hW f h (by simp)
  have H := m.hn
  simp at H
  have qbd := m.passive_nonedge G s ap cp b0 d0 f0
  have qdf := (m.rotate G).passive_nonedge G s cp ep d0 f0 b0
  have qfb := ((m.rotate G).rotate G).passive_nonedge G s ep ap f0 b0 d0
  have qbf := (Q.symm b f).trans qfb
  have sW := (m.budget G s)
  have wi : Q.Ind W := by
    refine ⟨sW.wcl.1,?_⟩
    intro x hx y hy
    by_cases h : x=y
    · simp [h,Q.loopless]
    · simp [Q,opposite,h,sW.wcl.2 x hx y hy h]
  have iF := Q.ind_cons wi fr (fun x hx=>deg_zero_adj Q f0 hx)
  have drF : d∉f::W := by simp; grind
  have brDF : b∉d::f::W := by simp; grind
  have iD : Q.Ind (d::f::W) := Q.ind_cons iF drF (fun x hx=>(List.mem_cons.mp hx).elim
    (fun h => h.symm ▸ qdf) (fun hx=>deg_zero_adj Q d0 hx))
  have iB : Q.Ind (b::d::f::W) := Q.ind_cons iD brDF (fun x hx=>by
    simp at hx
    rcases hx with rfl|rfl|hx
    · exact qbd
    · exact qbf
    · exact deg_zero_adj Q b0 hx)
  have ob := m.passive_degree G s ap
  have od := (m.rotate G).passive_degree G s cp
  have of' := ((m.rotate G).rotate G).passive_degree G s ep
  have wC : W⊆C := by rw [m.rest]; exact diff_sub
  refine ⟨b::d::f::W,?_,red_clique_of_opposite G iB,by simp [sW.wL],by simp [m.v_rest G s],?_⟩
  · intro x hx
    apply s.cs
    simp at hx
    rcases hx with rfl|rfl|rfl|hx
    all_goals first | exact wC hx | exact m.sub (by simp)
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|hx <;> first | assumption | exact sW.wd x hx

end EG617R11

#print axioms EG617R11.r56_exists_active3
#print axioms EG617R11.r56_t2_clique_at_centre

