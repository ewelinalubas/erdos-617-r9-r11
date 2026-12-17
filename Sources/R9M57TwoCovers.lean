import R9M57SameHub

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def Covers (F : Graph V) (W C : List V) : Prop :=
  ∀ a∈W,∀ b∈W,F.adj a b=true → a∈C ∨ b∈C

theorem coverNotBothOutside {F : Graph V} {W C : List V} (cov : Covers F W C) :
    ∀ a∈W,∀ b∈W,a∉C → b∉C → F.adj a b=false := by
  intro a ha b hb sa sb
  cases e : F.adj a b
  · rfl
  · exact False.elim ((cov a ha b hb e).elim sa sb)

theorem cover57Geometry (F : Graph V) (W C D : List V)
    (wn : W.Nodup) (w16 : W.length=16)
    (cn : C.Nodup) (dn : D.Nodup) (c8 : C.length=8) (d8 : D.length=8)
    (cW : C⊆W) (dW : D⊆W) (cCov : Covers F W C) (dCov : Covers F W D)
    (maxD : ∀ a∈W,F.deg W a≤8) (tri : EG617R7Light.TriangleFreeOn F W) (m57 : F.edges2 W=114)
    (base : List V) (baseN : base.Nodup) (base2 : base.length=2)
    (bc : base⊆C) (bd : base⊆D) (different : ∃ a∈C,a∉D) :
    let I := C.filter (fun a=>D.contains a)
    let Z := W.filter (fun a=>!(C.contains a || D.contains a))
    I.length=7 ∧ Z.length=7 ∧
      (∀ a∈I,∀ b∈Z,F.adj a b=true) ∧ (∀ b∈Z,7≤F.deg W b) := by
  let I := C.filter (fun a=>D.contains a)
  let A := residue C D
  let B := residue D C
  let R := residue W I
  let Z := W.filter (fun a=>!(C.contains a || D.contains a))
  have CI (x : V) : x∈I ↔ x∈C ∧ x∈D := by simp [I]
  have CA (x : V) : x∈A ↔ x∈C ∧ x∉D := residueIn C D x
  have CB (x : V) : x∈B ↔ x∈D ∧ x∉C := residueIn D C x
  have CZ (x : V) : x∈Z ↔ x∈W ∧ x∉C ∧ x∉D := by simp [Z]
  have RI (x : V) : x∈R ↔ x∈W ∧ x∉I := residueIn W I x
  have iC : I⊆C := (List.filter_sublist ..).subset
  have iD : I⊆D := fun x h=>(CI x).mp h |>.2
  have aR : A⊆R := fun x h=>(RI x).mpr
    ⟨cW ((CA x).mp h).1,fun e=>((CA x).mp h).2 ((CI x).mp e).2⟩
  have bR : B⊆R := fun x h=>(RI x).mpr
    ⟨dW ((CB x).mp h).1,fun e=>((CB x).mp h).2 ((CI x).mp e).1⟩
  have zR : Z⊆R := fun x h=>(RI x).mpr
    ⟨((CZ x).mp h).1,fun e=>((CZ x).mp h).2.1 ((CI x).mp e).1⟩
  have RW : R⊆W := (List.filter_sublist ..).subset
  have iW : I⊆W := fun _ h=>cW (iC h)
  have In : I.Nodup := (List.filter_sublist ..).nodup cn
  have An : A.Nodup := (List.filter_sublist ..).nodup cn
  have Bn : B.Nodup := (List.filter_sublist ..).nodup dn
  have Rn : R.Nodup := (List.filter_sublist ..).nodup wn
  have Zn : Z.Nodup := (List.filter_sublist ..).nodup wn
  have baseI : base⊆I := fun x e=>(CI x).mpr ⟨bc e,bd e⟩
  have ge2 := baseN.length_le_of_subset baseI
  rw [base2] at ge2
  have ABn : (A++B).Nodup := List.nodup_append.mpr ⟨An,Bn,fun a p b q e=>by
    subst b
    exact ((CA a).mp p).2 ((CB a).mp q).1⟩
  have ABC : A++I~C :=
    List.perm_append_comm.trans (List.filter_append_perm (fun x=>D.contains x) C)
  have Ir : I~D.filter (fun a=>C.contains a) := by
    apply (List.perm_ext_iff_of_nodup In ((List.filter_sublist ..).nodup dn)).mpr
    intro x
    simp [CI,And.comm]
  have BDC := List.perm_append_comm.trans (List.filter_append_perm (fun x=>C.contains x) D)
  have BDI : B++I~D := (Ir.append_left B).trans BDC
  have aLen := ABC.length_eq
  have bLen := BDI.length_eq
  rw [List.length_append,c8] at aLen
  rw [List.length_append,d8] at bLen
  have zLt : I.length<8 := by
    obtain ⟨a,ha,an⟩ := different
    have e : a∈A := (CA a).mpr ⟨ha,an⟩
    have pos := List.length_pos_of_mem e
    omega
  have ABZ : (A++B)++Z~R := by
    have az (x : V) (h : x∈A++B) (y : V) (j : y∈Z) : x≠y := by
      intro e
      subst y
      rcases List.mem_append.mp h with t|t
      · exact ((CZ x).mp j).2.1 ((CA x).mp t).1
      · exact ((CZ x).mp j).2.2 ((CB x).mp t).1
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨ABn,Zn,az⟩) Rn).mpr
    intro x
    rw [List.mem_append,List.mem_append,CA,CB,CZ,RI,CI]
    constructor
    · rintro ((⟨xc,xd⟩|⟨xd,xc⟩)|⟨xw,xc,xd⟩)
      · exact ⟨cW xc,fun h=>xd h.2⟩
      · exact ⟨dW xd,fun h=>xc h.1⟩
      · exact ⟨xw,fun h=>xc h.1⟩
    · rintro ⟨xw,no⟩
      by_cases xc : x∈C <;> by_cases xd : x∈D
      · exact False.elim (no ⟨xc,xd⟩)
      · exact Or.inl (Or.inl ⟨xc,xd⟩)
      · exact Or.inl (Or.inr ⟨xd,xc⟩)
      · exact Or.inr ⟨xw,xc,xd⟩
  have only (x : V) (hx : x∈R) (y : V) (hy : y∈R) (e : F.adj x y=true) :
      (x∈A ∧ y∈B) ∨ (x∈B ∧ y∈A) := by
    rcases cCov x (RW hx) y (RW hy) e with c|c
    · have nd : x∉D := fun h=>((RI x).mp hx).2 ((CI x).mpr ⟨c,h⟩)
      have hd := (dCov x (RW hx) y (RW hy) e).resolve_left nd
      have nc : y∉C := fun h=>((RI y).mp hy).2 ((CI y).mpr ⟨h,hd⟩)
      exact Or.inl ⟨(CA x).mpr ⟨c,nd⟩,(CB y).mpr ⟨hd,nc⟩⟩
    · have nd : y∉D := fun h=>((RI y).mp hy).2 ((CI y).mpr ⟨c,h⟩)
      have hd := (dCov x (RW hx) y (RW hy) e).resolve_right nd
      have nc : x∉C := fun h=>((RI x).mp hx).2 ((CI x).mpr ⟨h,hd⟩)
      exact Or.inr ⟨(CB x).mpr ⟨hd,nc⟩,(CA y).mpr ⟨c,nd⟩⟩
  have A0 : F.edges2 A=0 := crossZero F A A
    (fun x hx y hy=>coverNotBothOutside dCov x (RW (aR hx)) y (RW (aR hy))
      ((CA x).mp hx).2 ((CA y).mp hy).2)
  have B0 : F.edges2 B=0 := crossZero F B B
    (fun x hx y hy=>coverNotBothOutside cCov x (RW (bR hx)) y (RW (bR hy))
      ((CB x).mp hx).2 ((CB y).mp hy).2)
  have noneZ (U : List V) (uR : U⊆R) : F.cross U Z=0 := by
    apply crossZero
    intro a ha b hb
    cases e : F.adj a b
    · rfl
    · rcases only a (uR ha) b (zR hb) e with q|q
      · exact False.elim (((CZ b).mp hb).2.2 ((CB b).mp q.2).1)
      · exact False.elim (((CZ b).mp hb).2.1 ((CA b).mp q.2).1)
  have zZ : F.edges2 Z=0 := noneZ Z zR
  have zAB := noneZ (A++B) (fun _ q=>(List.mem_append.mp q).elim (fun h=>aR h) (fun h=>bR h))
  have R2 := F.edges2_perm ABZ
  rw [cross_split,cross_split,A0,B0,zZ,zAB] at R2
  have R2' : F.edges2 R=2*F.cross A B := by omega
  have boundAB := F.cross_le_of_deg A B B.length (fun a _=>List.length_filter_le _ _)
  have IR := Graph.subset_perm W I wn In iW
  change R++I~W at IR
  have Ed := F.edges2_perm IR
  rw [cross_split,F.cross_sym R I,m57,R2'] at Ed
  have IC := F.cross_perm_left IR I
  rw [F.cross_append_left,F.cross_sym R I,F.cross_sym W I] at IC
  change F.cross I R+F.edges2 I=F.cross I W at IC
  have high := F.cross_le_of_deg I W 8 (fun a h=>maxD a (iW h))
  have inz := F.cross_nonneg I I
  change 0≤F.edges2 I at inz
  have t7 : I.length=7 := by
    have seven : I.length=2 ∨ I.length=3 ∨ I.length=4 ∨ I.length=5 ∨ I.length=6 ∨ I.length=7 := by omega
    rcases seven with h|h|h|h|h|h
    all_goals first | exact h | (
      have hA : A.length=8-I.length := by omega
      have hB : B.length=8-I.length := by omega
      rw [h] at hA hB high
      rw [hA,hB] at boundAB
      omega)
  have a1 : A.length=1 := by omega
  have b1 : B.length=1 := by omega
  have I0 : F.edges2 I=0 := by rw [t7] at high; rw [a1,b1] at boundAB; omega
  have I56 : F.cross I W=56 := by rw [t7] at high; rw [a1,b1] at boundAB; omega
  have AB1 : F.cross A B=1 := by rw [t7] at high; rw [a1,b1] at boundAB; omega
  obtain ⟨u,ua⟩ := List.length_eq_one_iff.mp a1
  obtain ⟨v,vb⟩ := List.length_eq_one_iff.mp b1
  have uW : u∈W := RW (aR (by simp [ua]))
  have vW : v∈W := RW (bR (by simp [vb]))
  have uv : F.adj u v=true := by
    rw [ua,vb] at AB1
    change ((F.deg [v] u:Int)+0)=1 at AB1
    cases e : F.adj u v <;> simp [Graph.deg,e] at AB1 ⊢
  have R9 : R.length=9 := by
    have K := IR.length_eq
    rw [List.length_append,t7,w16] at K
    omega
  have z7 : Z.length=7 := by
    have K := ABZ.length_eq
    rw [List.length_append,List.length_append,a1,b1,R9] at K
    omega
  have hz : F.cross I [u,v]≤7 := by
    have hx (a : V) (ha : a∈I) : F.deg [u,v] a≤1 := by
      cases hu : F.adj a u <;> cases hv : F.adj a v
      · simp [Graph.deg,hu,hv]
      · simp [Graph.deg,hu,hv]
      · simp [Graph.deg,hu,hv]
      · have au : F.adj u a=true := (F.symm _ _).trans hu
        have av : F.adj v a=true := (F.symm _ _).trans hv
        have bad := tri u uW v vW a (iW ha) uv au
        rw [bad] at av
        contradiction
    have K := F.cross_le_of_deg I [u,v] 1 hx
    rw [t7] at K
    omega
  have vz := F.cross_perm_left ABZ I
  rw [F.cross_append_left,F.cross_sym (A++B) I,F.cross_sym Z I,F.cross_sym R I,ua,vb] at vz
  change F.cross I [u,v]+F.cross I Z=F.cross I R at vz
  have zbound := F.cross_le_of_deg I Z Z.length (fun a _=>List.length_filter_le _ _)
  rw [z7,t7] at zbound
  have eqZ : F.cross I Z=(I.length:Int)*Z.length := by rw [t7,z7]; omega
  have full := crossFull F I Z eqZ
  refine ⟨t7,z7,full,?_⟩
  intro b hb
  have hh : I⊆W.filter (F.adj b) := fun a ha=>List.mem_filter.mpr
    ⟨iW ha,(F.symm _ _).trans (full a ha b hb)⟩
  have deg := In.length_le_of_subset hh
  change I.length≤F.deg W b at deg
  simpa [t7] using deg

end EG617R9Work
#print axioms EG617R9Work.cover57Geometry
