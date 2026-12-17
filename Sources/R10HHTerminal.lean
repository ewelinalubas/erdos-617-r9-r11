import R10HHAllCenters

namespace EG617R10
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher
open EG617R14F41 EG617R14F27 EG617Residues EG617H66 EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

private theorem pairwise_of_nodup_mem {A : Type} {P : A→A→Prop} (l : List A) (hn : l.Nodup)
    (h : ∀ a∈l,∀ b∈l,a≠b→P a b) : l.Pairwise P := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨aN,tN⟩ := List.nodup_cons.mp hn
    exact List.pairwise_cons.mpr
      ⟨fun b bt=>h a (by simp) b (List.mem_cons_of_mem _ bt) (fun e=>aN (e.symm ▸ bt)),
        ih tN (fun a ha b hb=>h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩

private theorem flatten_nodup_disjoint {A : Type} (l : List (List A))
    (hN : ∀ s∈l,s.Nodup)
    (hD : l.Pairwise (fun a b=>∀ x∈a,∀ y∈b,x≠y)) : l.flatten.Nodup := by
  induction l with
  | nil => simp
  | cons s t ih =>
    change (s++t.flatten).Nodup
    refine List.nodup_append.mpr ⟨hN s (by simp),
      ih (fun q qm=>hN q (List.mem_cons_of_mem _ qm)) (List.pairwise_cons.mp hD).2,?_⟩
    intro x hx y hy
    obtain ⟨Q,qm,yQ⟩ := List.mem_flatten.mp hy
    exact (List.pairwise_cons.mp hD).1 Q qm x hx y yQ

variable {V : Type} [DecidableEq V] (L : Graph V)

/-- The full r=10 HH terminal, with no GB/FD assumption.
Neither the clique pack nor the context of other colours is used. -/
theorem hh_exclude41 {R : List V} (hn : R.Nodup) (hR : R.length=41)
    (hb : L.Bound R 4) (tur : Tur10 L R) (nc : NoClique10 L R) (budget : L.edges2 R≤470) :
    False := by
  have min := hh_all_min11 L hn hR hb tur nc budget
  obtain ⟨v,hv,_hmin,hd|hd⟩ := hh_minimum_degree hn hR hb tur nc budget
  · have := min v hv
    omega
  obtain ⟨⟨B,X,shape⟩,_⟩ := hh_shape_at_min11 L hn hR hb tur nc budget min hv hd
  have hBR : B⊆R := fun _ h=>(List.mem_filter.mp (shape.split.subset (List.mem_append_left _ h))).1
  have allC (b : V) (bB : b∈B) :
      hh_CentreShape L R b B (tailAt L R B b) ∧
        ∀ z∈L.outside R [b],L.deg (L.outside R [b]) z=10 := by
    obtain ⟨⟨C,Y,S⟩,reg⟩ := hh_shape_at_min11 L hn hR hb tur nc budget min
      (hBR bB) (shape.baseDegree b bB)
    exact ⟨hh_canonical_base_shape L hn shape.baseClique shape.baseSize hBR bB S,reg⟩
  let Ts := tailClasses L R B
  have tsN : Ts.Nodup := uniqueKeys_nodup _
  have sreg (T : List V) (tm : T∈Ts) : ∃ t∈B,tailAt L R B t=T :=
    (mem_tailClasses L).mp tm
  have tsS (T : List V) (tm : T∈Ts) : T⊆R ∧ T.length=3 ∧ T.Nodup ∧ ∀ x∈T,x∉B := by
    obtain ⟨t,tB,rfl⟩ := sreg T tm
    have H := (allC t tB).1
    exact ⟨fun _ h=>((mem_tailAt L tB).mp h).1,H.highSize,H.highClique.1,fun _ h=>((mem_tailAt L tB).mp h).2.1⟩
  have tsBetween (T : List V) (tm : T∈Ts) (S : List V) (sm : S∈Ts)
      (ne : T≠S) : ∀ x∈T,∀ y∈S,x≠y ∧ L.adj x y=false := by
    obtain ⟨t,tB,rfl⟩ := sreg T tm
    obtain ⟨s,sB,rfl⟩ := sreg S sm
    obtain ⟨dis,ant⟩ := hh_distinct_tails_anticomplete L tB sB (allC t tB).1 (allC s sB).1 ne
    exact fun x hx y hy=>⟨fun e=>dis x hx (e.symm ▸ hy),ant x hx y hy⟩
  have pp := pairwise_of_nodup_mem Ts tsN tsBetween
  have tsFlatN := flatten_nodup_disjoint Ts (fun T tm=>(tsS T tm).2.2.1)
    (pp.imp (fun H x hx y hy=>(H x hx y hy).1))
  have tsFlatL := flatten_len_three Ts (fun T tm=>(tsS T tm).2.1)
  have Tsne : Ts≠[] := by
    have V : v∈B := shape.centreInBase
    have E : tailAt L R B v∈Ts := (mem_tailClasses L).mpr ⟨v,V,rfl⟩
    intro e
    simp [e] at E
  let A := B++Ts.flatten
  let Z := R.filter (fun z=>!A.contains z)
  have an : A.Nodup := List.nodup_append.mpr ⟨shape.baseClique.1,tsFlatN,by
    intro x xb y yy ne
    obtain ⟨T,tm,hy⟩ := List.mem_flatten.mp yy
    exact (tsS T tm).2.2.2 y hy (ne ▸ xb)⟩
  have asub : A⊆R := by
    intro x hx
    rcases List.mem_append.mp hx with hb|hf
    · exact hBR hb
    · obtain ⟨T,tm,h⟩ := List.mem_flatten.mp hf
      exact (tsS T tm).1 h
  obtain ⟨zn,zs,zz,zdis⟩ := split_subset hn an asub
  change Z.length+A.length=R.length at zz
  have size : Z.length+3*Ts.length=32 := by
    have Aeq : A.length=9+3*Ts.length := by simp [A,shape.baseSize,tsFlatL]
    omega
  have zFB (b : V) (bB : b∈B) (z : V) (zz : z∈Z) : z∈L.outside R [b] := by
    have nA := zdis z zz
    apply L.outside_mem.mpr
    refine ⟨zs zz,?_,?_⟩
    · intro hz
      exact nA (List.mem_append_left _ ((List.mem_singleton.mp hz).symm ▸ bB))
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      cases H : L.adj y z
      · rfl
      · exfalso
        have tail : z∈tailAt L R B y := (mem_tailAt L bB).mpr ⟨zs zz,
          fun Bz=>nA (List.mem_append_left _ Bz),H⟩
        have tm : tailAt L R B y∈Ts := (mem_tailClasses L).mpr ⟨y,bB,rfl⟩
        exact nA (List.mem_append_right _ (List.mem_flatten_of_mem tm tail))
  have zD (T : List V) (tm : T∈Ts) (z : V) (zm : z∈Z) :
      L.deg R z=L.deg T z+10 := by
    obtain ⟨b,bB,rfl⟩ := sreg T tm
    have F := zFB b bB z zm
    have Dz := (allC b bB).2 z F
    have nzB : L.deg B z=0 := by
      unfold Graph.deg
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro y yB
      have E := (L.outside_mem.mp (zFB y yB z zm)).2.2 y (by simp)
      simp [L.symm z y,E]
    have eqR := deg_cut_two L (L.closed_perm R b) z
    have eqC := deg_cut_two L (allC b bB).1.split z
    omega
  have tsCross (T : List V) (tm : T∈Ts) : L.cross Z T=24 := by
    obtain ⟨b,bB,rfl⟩ := sreg T tm
    let T := tailAt L R B b
    let F := L.outside R [b]
    have S := (allC b bB).1
    have part := (List.nodup_append.mp ((L.closed_perm R b).nodup_iff.mpr hn)).2.2
    have FNC := (List.nodup_append.mp ((L.closed_perm R b).nodup_iff.mpr hn)).2.1
    have deg (x : V) (xm : x∈T) : L.deg Z x=8 := by
      have de : L.deg F x=8 := S.highExternalDegree x xm
      have first : Z.filter (L.adj x)⊆F.filter (L.adj x) := fun _ h=>
        List.mem_filter.mpr ⟨zFB b bB _ (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
      have second : F.filter (L.adj x)⊆Z.filter (L.adj x) := by
        intro y h
        obtain ⟨yf,xy⟩ := List.mem_filter.mp h
        apply List.mem_filter.mpr
        refine ⟨List.mem_filter.mpr ⟨(L.outside_mem.mp yf).1,?_⟩,xy⟩
        have yn : y∉A := by
          intro all
          rcases List.mem_append.mp all with yB|ym
          · exact part y (S.split.subset (List.mem_append_left _ yB)) y yf rfl
          · obtain ⟨Y,ym,yy⟩ := List.mem_flatten.mp ym
            by_cases eq : T=Y
            · have yT : y∈T := eq.symm ▸ yy
              exact part y (S.split.subset (List.mem_append_right _ yT)) y yf rfl
            · exact Bool.noConfusion (xy.symm.trans ((tsBetween T tm Y ym eq x xm y yy).2))
        simpa using yn
      have l1 := ((List.filter_sublist ..).nodup zn).length_le_of_subset first
      have l2 := ((List.filter_sublist ..).nodup FNC).length_le_of_subset second
      change L.deg Z x≤L.deg F x at l1
      change L.deg F x≤L.deg Z x at l2
      omega
    have low := L.cross_ge_of_deg T Z 8 (fun x hx=>by rw [deg x hx]; decide)
    have high := L.cross_le_of_deg T Z 8 (fun x hx=>by rw [deg x hx]; decide)
    rw [S.highSize] at low high
    rw [L.cross_sym Z T]
    omega
  exact hh_triples_terminal L Ts hb nc zn zs Tsne size pp
    (fun T tm=>⟨(tsS T tm).1,(tsS T tm).2.1,
      fun z zm zT=>zdis z zm (List.mem_append_right _ (List.mem_flatten_of_mem tm zT)),
      fun z zm=>by have A := min z (zs zm); have B := zD T tm z zm; omega,tsCross T tm⟩)
    (fun T tm S sm z zm=>by have A := zD T tm z zm; have B := zD S sm z zm; omega)

end EG617R10
#print axioms EG617R10.hh_exclude41
