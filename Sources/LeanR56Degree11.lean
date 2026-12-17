import LeanR56PairCost

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617SmallShared hiding Tur
open EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

theorem r56_min_closed_child_outside {S I : List V} (mn : G.MinCore 11 S 5)
    {v : V} (vs : v∈S) (is : I⊆G.outside S [v]) (iI : G.Ind I) :
    (G.outside (G.outside S [v]) I).length≤11*(5-(I.length+1)) := by
  have vI : v∉I := fun vi => (G.outside_mem.mp (is vi)).2.1 (by simp)
  have ind := G.ind_cons iI vI (fun z hz => (G.outside_mem.mp (is hz)).2.2 v (by simp))
  have sub : v::I⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ vs)
    (fun h => (G.outside_mem.mp (is h)).1)
  have H := r56_min_outside G mn sub ind (by simp)
  have eq : G.outside (G.outside S [v]) I = G.outside S (v::I) := by
    unfold Graph.outside
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    simp only [List.contains_cons,List.contains_nil,List.any_cons,List.any_nil,Bool.or_false]
    grind
  rw [eq]
  simpa only [List.length_cons] using H

/-- GU §4.4: saturation at any degree-eleven centre in a true R56. -/
theorem r56_center11_shape {S : List V} (mn : G.MinCore 11 S 5) (sL : S.length=56)
    (no : NoK11 G S) (tur : Tur G 11 S) (bud : G.edges2 S≤682)
    (deg : ∀ x∈S,11≤G.deg S x) {v : V} (vs : v∈S) (dv : G.deg S v=11) :
    let C := G.closed S v
    let F := G.outside S [v]
    (G.edges2 S=682 ∧ G.edges2 F=514) ∧ ∃ X B P, r56_FDOneShape G 11 S C F X B P := by
  let C := G.closed S v
  let F := G.outside S [v]
  have cf : C++F~S := G.closed_perm S v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr mn.1)
  have fs : F⊆S := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆S := fun _ h=>cf.subset (List.mem_append_left _ h)
  have cl : C.length=12 := by rw [show C.length=G.deg S v+1 from G.closed_length mn.1 vs,dv]
  have fl : F.length=44 := by have H := cf.length_eq; simp [cl,sL] at H; omega
  have fB : G.Bound F 4 := G.outside_bound mn.2.1.1 (G.ind_single v) (by simpa using vs)
  have low := r56_alpha4_floor44 G fn fl fB (noK11_mono G no fs) (tur11_mono G tur fs)
  have hout (x : V) (xc : x∈C) (y : V) (yc : y∈C) (xy : x≠y) (non : G.adj x y=false) :
      (G.outside S [x,y]).length≤33 :=
    r56_min_outside G mn (by simp [cs xc,cs yc]) (ind_pair G xy non) (by simp)
  obtain ⟨a,b,c,d,nd,dc,ab,cd⟩ := r56_two_gaps G cn cl cs no tur
  have ch := fd_two_pairs_lower_general G mn.1 cf (by omega)
    (fun x hx=>by have D:=deg x (cs hx); omega) nd dc ab cd hout
  rw [fl,cl] at ch
  have ce := tur C cn cs 1
  rw [cl] at ce
  have eq : G.edges2 S-G.edges2 F=168 := by omega
  obtain ⟨a,b,c,d,co⟩ := r56_fdonecore_exists G (r:=11) (by decide)
    mn.1 cf cl fl (fun x hx=>deg x (cs hx)) nd dc ab cd hout eq
  have Ccap : G.edges2 C≤112 := by omega
  change (G.edges2 S=682 ∧ G.edges2 F=514) ∧ ∃ X B P, r56_FDOneShape G 11 S C F X B P
  refine ⟨⟨by omega,by omega⟩,?_⟩
  by_cases or : G.deg F b≤G.deg F a
  · exact r56_fdone_shape_oriented G (by decide) cf mn.1 cl fl Ccap co or (fun x hx=>deg x (cs hx)) hout
  · exact r56_fdone_shape_oriented G (by decide) cf mn.1 cl fl Ccap (r56_fdonecore_swap G co)
      (by omega) (fun x hx=>deg x (cs hx)) hout

theorem r56_child44_min11 {S : List V} (mn : G.MinCore 11 S 5)
    (no : NoK11 G S) (tur : Tur G 11 S)
    {v : V} (vs : v∈S)
    (fl : (G.outside S [v]).length=44) (edge : G.edges2 (G.outside S [v])=514) :
    ∀ x∈G.outside S [v],11≤G.deg (G.outside S [v]) x := by
  let F := G.outside S [v]
  have fn : F.Nodup := (List.filter_sublist ..).nodup mn.1
  have fs : F⊆S := (List.filter_sublist ..).subset
  have fB : G.Bound F 4 := G.outside_bound mn.2.1.1 (G.ind_single v) (by simpa using vs)
  have ft := tur11_mono G tur fs
  have fk := noK11_mono G no fs
  obtain ⟨w,wf,min⟩ := Graph.argmin_list (G.deg F) F (by change F.length=44 at fl; intro h; simp [h] at fl)
  let C := G.closed F w
  let J := G.outside F [w]
  have cf : C++J~F := G.closed_perm F w
  obtain ⟨cn,jn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr fn)
  have jf : J⊆F := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cF : C⊆F := fun _ h=>cf.subset (List.mem_append_left _ h)
  have cl : C.length=G.deg F w+1 := G.closed_length fn wf
  change F.length=44 at fl
  change G.edges2 F=514 at edge
  have sizes := cf.length_eq
  rw [List.length_append,fl] at sizes
  have ge := r56_min_closed_child_outside G mn vs (I:=[w]) (by simpa using wf) (G.ind_single w)
  change J.length≤33 at ge
  have dw : 11≤G.deg F w := by
    apply Classical.byContradiction
    intro low
    have cl' : C.length=11 := by omega
    have jl : J.length=33 := by omega
    have jb : G.Bound J 3 := G.outside_bound fB (G.ind_single w) (by simpa using wf)
    have je := (r56_alpha3_floor_32_33 G jn (Or.inr jl) jb (noK11_mono G fk jf) (tur11_mono G ft jf)).2 jl
    obtain ⟨x,xc,y,yc,xy,non⟩ := r56_some_gap G cn cl' (noK11_mono G fk cF)
    have out := r56_min_closed_child_outside G mn vs (I:=[x,y]) (show [x,y]⊆F from by simp [cF xc,cF yc]) (ind_pair G xy non)
    change (G.outside F [x,y]).length≤22 at out
    have H := r56_one_pair_charge G fn cf cl' (fun z hz=>by have J:=min z (cF hz); omega) xc yc xy non out
    rw [jl] at H
    omega
  exact fun x hx => Nat.le_trans dw (min x hx)

/-- Complete degree-eleven branch of R56; no remaining finite or graph premise. -/
theorem r56_excludes_degree11 {S : List V} (mn : G.MinCore 11 S 5) (sL : S.length=56)
    (no : NoK11 G S) (tur : Tur G 11 S) (bud : G.edges2 S≤682)
    (deg : ∀ x∈S,11≤G.deg S x) {v : V} (vs : v∈S) (dv : G.deg S v=11) : False := by
  let C := G.closed S v
  let F := G.outside S [v]
  have cf : C++F~S := G.closed_perm S v
  have cs : C⊆S := fun _ h=>cf.subset (List.mem_append_left _ h)
  have fs : F⊆S := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cl : C.length=12 := by rw [show C.length=G.deg S v+1 from G.closed_length mn.1 vs,dv]
  have fl : F.length=44 := by have H := cf.length_eq; simp [cl,sL] at H; omega
  obtain ⟨⟨se,fe⟩,X,B,P,shape⟩ := r56_center11_shape G mn sL no tur bud deg vs dv
  have fmin := r56_child44_min11 G mn no tur vs fl fe
  have ppos : 5≤P.length := shape.2.2.2.2.2.2.2.1
  obtain ⟨b,bp⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<P.length)
  have bs : b∈S := cs (shape.1.subset (List.mem_append_right _ (shape.2.2.2.2.2.1 bp)))
  let C' := G.closed S b
  let F' := G.outside S [b]
  obtain ⟨tL,db,cb⟩ := r56_fdone_change_centre G mn.1 cf shape bp
  obtain ⟨_,X',B',P',shape'⟩ := r56_center11_shape G mn sL no tur bud deg bs db
  have cf' : C'++F'~S := G.closed_perm S b
  obtain ⟨x',b'⟩ := r56_fdone_new_high_side G mn.1 cf' shape' cb shape.2.2.2.2.1 tL
  have xpos : 0<X.length := by have Q:=shape.2.1; omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp xpos
  have xs : x∈S := cs (shape.1.subset (List.mem_append_left _ hx))
  have xb : x≠b := by
    have P := (List.nodup_append.mp (((shape.1.append_right F).trans cf).nodup_iff.mpr mn.1)).1
    exact (List.nodup_append.mp P).2.2 x hx b (shape.2.2.2.2.2.1 bp)
  have ab : G.adj x b=false := (shape.2.2.2.2.2.2.2.2.1 x hx b (shape.2.2.2.2.2.1 bp)).mpr bp
  have mx (z : V) (zf : z∈F) (xz : G.adj x z=true) : 11+1≤G.deg S z := by
    have D := deg_cut_two G cf z
    have p : 0<G.deg C z := by
      have h : x∈C.filter (G.adj z) := List.mem_filter.mpr
        ⟨shape.1.subset (List.mem_append_left _ hx),(G.symm z x).trans xz⟩
      exact List.length_pos_iff_exists_mem.mpr ⟨x,h⟩
    have m : 11≤G.deg F z := fmin z zf
    omega
  have out (a : V) (ac : a∈C) (b : V) (bc : b∈C) (ne : a≠b) (non : G.adj a b=false) :
      (G.outside S [a,b]).length≤S.length-(2*11+1) := by
    rw [sL]
    exact r56_min_outside G mn (by simp [cs ac,cs bc]) (ind_pair G ne non) (by simp)
  have cross := r56_fdone_second_shape_pair_cost G (r:=11) rfl mn.1 sL
    (r56_TurShared G tur) cf deg shape shape' hx bp x' b' out mx
  let Z := G.outside S [x,b]
  let W := diff S Z
  have is : [x,b]⊆S := by simp [xs,bs]
  have zs : Z⊆S := (List.filter_sublist ..).subset
  have zn : Z.Nodup := (List.filter_sublist ..).nodup mn.1
  have zb : G.Bound Z 3 := G.outside_bound mn.2.1.1 (ind_pair G xb ab) is
  have floor := r56_edge_floor_fd G zn zb (noK11_mono G no zs) (tur11_mono G tur zs)
  have size := diff_len mn.1 zn zs
  change W.length+Z.length=S.length at size
  change fdU 11*(W.length:Int)-2*fdW 11+16≤G.edges2 S-G.edges2 Z at cross
  unfold fdU fdW at cross
  omega

end EG617R11
#print axioms EG617R11.r56_excludes_degree11

