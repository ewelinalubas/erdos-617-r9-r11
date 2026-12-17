import LeanR56Floor43
import Erdos617_R13_R16_Etap60

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617SmallShared hiding Tur
open EG617R12Parent EG617R15Sharp EG617R12G35
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

def R43Tail (R B : List V) (b : V) : Prop :=
  let X := tailAt G R B b
  X.length=2 ∧
  (∀ x∈X,G.deg B x≤2) ∧
  (∀ y∈B,(∀ x∈X,G.adj x y=true) ∨ ∀ x∈X,G.adj x y=false) ∧
  (∀ x∈X,∀ z∈G.outside R [b],G.adj x z=true → ∀ y∈B,G.adj y z=false)

theorem r56_K1_floor43_tail {R B : List V} (rn : R.Nodup) (rl : R.length=43)
    (rb : G.Bound R 4) (rk : K1_11 G R) (rt : Tur G 11 R)
    (re : G.edges2 R≤474) (lo : ∀ x∈R,11≤G.deg R x)
    (br : B⊆R) (bc : Clique G B) (bl : B.length=10)
    {v : V} (vb : v∈B) (dv : G.deg R v=11) : R43Tail G R B v := by
  let C := G.closed R v
  let F := G.outside R [v]
  let T := tailAt G R B v
  have cf : C++F~R := G.closed_perm R v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr rn)
  have fs : F⊆R := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆R := fun _ h=>cf.subset (List.mem_append_left _ h)
  have cl : C.length=12 := by rw [show C.length=G.deg R v+1 from G.closed_length rn (br vb),dv]
  have fl : F.length=31 := by have H := cf.length_eq; simp [cl,rl] at H; omega
  have bC : B⊆C := clique_subset_closed G bc br vb
  have perm : C~B++T := (diff_perm cn bc.1 bC).symm.trans List.perm_append_comm
  have tl : T.length=2 := by have H := perm.length_eq; simp [cl,bl] at H; omega
  obtain ⟨X,B',P,profile,pL⟩ := r56_K1_floor43_shape_at G rn rl rb rk rt re lo (br vb) dv
  obtain ⟨xp,bp⟩ := fdone_new_high_side G rn cf profile perm bc tl
  obtain ⟨xc,xl,bl',_,bc',ps,pn,_,link,xd,bd⟩ := profile
  have room (x : V) (hx : x∈X) : G.deg B x≤2 := by
    have H := (bp.filter (G.adj x)).length_eq
    change G.deg B' x=G.deg B x at H
    have F := (List.filter_append_perm (G.adj x) B').length_eq
    simp only [List.length_append,bl'] at F
    change G.deg B' x+(B'.filter (fun y=> !G.adj x y)).length=10 at F
    have I : P⊆B'.filter (fun y=> !G.adj x y) :=
      fun y hy=>List.mem_filter.mpr ⟨ps hy,by simp [(link x hx y (ps hy)).mpr hy]⟩
    have J := pn.length_le_of_subset I
    omega
  have no := noK11_of_k1_11 G rk
  refine ⟨tl,fun x hx=>room x (xp.symm.subset hx),?_,?_⟩
  · intro y hy
    have y' := bp.symm.subset hy
    by_cases h : y∈P
    · exact Or.inr (fun x hx=>(link x (xp.symm.subset hx) y y').mpr h)
    · apply Or.inl
      intro x hx
      cases eq : G.adj x y
      · exact False.elim (h ((link x (xp.symm.subset hx) y y').mp eq))
      · rfl
  · intro x hx z zf xz y yb
    have hx' := xp.symm.subset hx
    have yb' := bp.symm.subset yb
    have xC := xc.subset (List.mem_append_left _ hx')
    have yC := xc.subset (List.mem_append_right _ yb')
    by_cases yp : y∈P
    · have non := (link x hx' y yb').mpr yp
      have ne := (List.nodup_append.mp (xc.nodup_iff.mpr cn)).2.2 x hx' y yb'
      have cap := r56_alpha4_pair_outside G rn rb no rt (cs xC) (cs yC) ne non
      have zc : G.cross [x,y] F=10 := by
        have h1 : G.deg F x=8 := (xd x hx').1
        have h2 : G.deg F y=if y∈P then 2 else 0 := (bd y yb').2
        simp [yp] at h2
        simp [G.cross_cons,G.cross_nil_left]
        omega
      exact fdone_pair_no_shared G fn fs (q:=21) (j:=10) fl ne
        (fun h=>dis x xC x h rfl) (fun h=>dis y yC y h rfl) cap zc z zf xz
    · have h := (bd y yb').2
      simp [yp] at h
      exact deg_zero G h zf

theorem r56_R43_tails_anticomplete {R B : List V} {b d : V}
    (hb : b∈B) (hd : d∈B)
    (hS : R43Tail G R B b) (hT : R43Tail G R B d)
    (hne : tailAt G R B b≠tailAt G R B d) :
    (∀ x∈tailAt G R B b,x∉tailAt G R B d) ∧
      ∀ x∈tailAt G R B b,∀ y∈tailAt G R B d,G.adj x y=false := by
  have incl (a c : V) (ab : a∈B) (cb : c∈B)
      (shape : R43Tail G R B a) {x : V} (xa : x∈tailAt G R B a) (xc : x∈tailAt G R B c) :
      tailAt G R B a⊆tailAt G R B c := by
    have he := (mem_tailAt G cb).mp xc
    have all : ∀ y∈tailAt G R B a,G.adj y c=true := by
      rcases shape.2.2.1 c cb with hh|hh
      · exact hh
      · exact Bool.noConfusion ((hh x xa).symm.trans ((G.symm _ _).trans he.2.2))
    intro y hy
    have hy' := (mem_tailAt G ab).mp hy
    exact (mem_tailAt G cb).mpr ⟨hy'.1,hy'.2.1,(G.symm _ _).trans (all y hy)⟩
  have hdis : ∀ x∈tailAt G R B b,x∉tailAt G R B d := by
    intro x hx hy
    exact hne (tailAt_eq_of_membership G (fun z=>⟨fun h=>incl b d hb hd hS hx hy h,
      fun h=>incl d b hd hb hT hy hx h⟩))
  refine ⟨hdis,?_⟩
  intro x hx y hy
  obtain ⟨hyR,hynB,hdAdj⟩ := (mem_tailAt G hd).mp hy
  have heny : y≠b := fun he => hynB (he.symm ▸ hb)
  have he : G.adj b y=false := by
    cases he : G.adj b y
    · rfl
    · exact False.elim (hdis y ((mem_tailAt G hb).mpr ⟨hyR,hynB,he⟩) hy)
  have hyout : y∈G.outside R [b] := G.outside_mem.mpr ⟨hyR,by simpa using heny,by simpa using he⟩
  cases hxy : G.adj x y
  · rfl
  · exact Bool.noConfusion (hdAdj.symm.trans (hS.2.2.2 x hx y hyout hxy d hd))

theorem r56_K1_floor43_regular_excluded {R : List V} (rn : R.Nodup) (rl : R.length=43)
    (rb : G.Bound R 4) (rk : K1_11 G R) (rt : Tur G 11 R)
    (re : G.edges2 R≤474) (lo : ∀ x∈R,11≤G.deg R x) {v : V} (vr : v∈R) (dv : G.deg R v=11) : False := by
  obtain ⟨X,B,P,shape,_⟩ := r56_K1_floor43_shape_at G rn rl rb rk rt re lo vr dv
  have br : B⊆R := fun _ h=>(List.filter_sublist ..).subset (shape.1.subset (List.mem_append_right _ h))
  have bl := shape.2.2.1
  have bc := shape.2.2.2.2.1
  have tails (b : V) (hb : b∈B) : R43Tail G R B b :=
    r56_K1_floor43_tail G rn rl rb rk rt re lo br bc bl hb (shape.2.2.2.2.2.2.2.2.2.2 b hb).1
  let Ts := tailClasses G R B
  have sz (T : List V) (ht : T∈Ts) : (B.filter (fun b=>decide (tailAt G R B b=T))).length≤2 := by
    obtain ⟨b,hb,rfl⟩ := (mem_tailClasses G).mp ht
    have hh := (tails b hb).1
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(tailAt G R B b).length)
    have sub : B.filter (fun y=>decide (tailAt G R B y=tailAt G R B b))⊆B.filter (G.adj x) := by
      intro y hy
      obtain ⟨hyB,hTail⟩ := List.mem_filter.mp hy
      have eq := of_decide_eq_true hTail
      have xt : x∈tailAt G R B y := eq ▸ hx
      exact List.mem_filter.mpr ⟨hyB,(G.symm _ _).trans ((mem_tailAt G hyB).mp xt).2.2⟩
    have hl := ((List.filter_sublist ..).nodup bc.1).length_le_of_subset sub
    exact Nat.le_trans hl ((tails b hb).2.1 x hx)
  have many := bounded_fibres (tailAt G R B) B Ts 2
    (fun x hx => (mem_tailClasses G).mpr ⟨x,hx,rfl⟩) sz
  rw [bl] at many
  have nt : Ts.Nodup := uniqueKeys_nodup _
  obtain ⟨I,iL,iI,proof⟩ := independent_transversal G Ts (·∈R) nt
    (fun T ht => by
      obtain ⟨b,hb,rfl⟩ := (mem_tailClasses G).mp ht
      have h := (tails b hb).1
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(tailAt G R B b).length)
      exact ⟨x,hx,((mem_tailAt G hb).mp hx).1⟩)
    (fun A hA B' hB' ne => by
       obtain ⟨a,ha,rfl⟩ := (mem_tailClasses G).mp hA
       obtain ⟨b,hb,rfl⟩ := (mem_tailClasses G).mp hB'
       have hp := r56_R43_tails_anticomplete G ha hb (tails a ha) (tails b hb) ne
       exact fun x hx y hy => ⟨fun he => hp.1 _ hx (he.symm ▸ hy),hp.2 x hx y hy⟩)
  have contradiction := rb I (fun x hx => by obtain ⟨_,_,_,hr⟩ := proof x hx; exact hr) iI
  omega

theorem r56_alpha4_K1_floor43 {R : List V} (rn : R.Nodup) (rl : R.length=43)
    (rb : G.Bound R 4) (rk : K1_11 G R) (rt : Tur G 11 R) : 476≤G.edges2 R := by
  apply Classical.byContradiction
  intro small
  have parity := G.edges2_even R
  have re : G.edges2 R≤474 := by omega
  have no := noK11_of_k1_11 G rk
  obtain ⟨v,vr,mn⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at rl)
  let C := G.closed R v
  let F := G.outside R [v]
  have cf : C++F~R := G.closed_perm R v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr rn)
  have fs : F⊆R := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆R := fun _ h=>cf.subset (List.mem_append_left _ h)
  have min := r56_alpha4_degree G rn rb no rt vr
  rw [rl] at min
  have sum := G.cross_ge_of_deg R R (G.deg R v) mn
  change (R.length:Int)*G.deg R v≤G.edges2 R at sum
  rw [rl] at sum
  have cl : C.length=G.deg R v+1 := G.closed_length rn vr
  have sizes := cf.length_eq
  rw [List.length_append,rl] at sizes
  have fB : G.Bound F 3 := G.outside_bound rb (G.ind_single v) (by simpa using vr)
  have fk := noK11_mono G no fs
  have ft := tur11_mono G rt fs
  have casesD : G.deg R v=9 ∨ G.deg R v=10 ∨ G.deg R v=11 := by omega
  rcases casesD with dv|dv|dv
  · have cL : C.length=10 := by omega
    have fL : F.length=33 := by omega
    have E := (r56_alpha3_floor_32_33 G fn (Or.inr fL) fB fk ft).2 fL
    have loss := deletion_min_degree_lower G cf (show ∀ x∈C,9≤G.deg R x from
      fun x hx=>by have D:=mn x (cs hx); omega)
    rw [cL] at loss
    have cap := G.cross_self_bound C
    change G.edges2 C≤(C.length:Int)*((C.length:Int)-1) at cap
    rw [cL] at cap
    omega
  · have cL : C.length=11 := by omega
    have fL : F.length=32 := by omega
    have E := (r56_alpha3_floor_32_33 G fn (Or.inl fL) fB fk ft).1 fL
    obtain ⟨x,xc,y,yc,xy,non⟩ := r56_some_gap G cn cL (noK11_mono G no cs)
    have out := r56_alpha4_pair_outside G rn rb no rt (cs xc) (cs yc) xy non
    have cost := r56_one_pair_charge G rn cf cL (fun x hx=>by have D:=mn x (cs hx); omega) xc yc xy non out
    rw [fL] at cost
    omega
  · exact r56_K1_floor43_regular_excluded G rn rl rb rk rt re
      (fun x hx=>by have D:=mn x hx; omega) vr dv

end EG617R11
#print axioms EG617R11.r56_alpha4_K1_floor43

