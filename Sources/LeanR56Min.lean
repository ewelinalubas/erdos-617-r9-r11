import LeanR56SmallFour

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

theorem r56_TurShared {S : List V} (t : Tur G 11 S) : EG617SmallShared.Tur G 11 S :=
  fun W ws wn k=>t W wn ws k

private theorem r56PairTable :
    ((List.range 24).all fun q=>decide
     ((q≤20→18*(q:Int)+EG617SmallShared.pairCap 11 q≤560) ∧
      (q≤23→14*(q:Int)+EG617SmallShared.pairCap 11 q≤568))) = true := by decide +kernel

/-- On the real remainder R56 the cut from an independent pair cannot
use at most 20 vertices at minimum degree 10, or at most 23 at degree 12. -/
theorem r56_pair_outside_caps {S : List V} (hn : S.Nodup) (sL : S.length=56)
    (hB : G.Bound S 5) (no : NoK11 G S) (tur : Tur G 11 S) (bud : G.edges2 S≤682)
    {x y : V} (xs : x∈S) (ys : y∈S) (xy : x≠y) (notAdj : G.adj x y=false) {d : Nat}
    (deg : ∀ z∈S,d≤G.deg S z) (casesD : d=10 ∨ d=12) :
    (G.outside S [x,y]).length≤if d=10 then 35 else 32 := by
  let F := G.outside S [x,y]
  let W := diff S F
  have fS : F⊆S := (List.filter_sublist ..).subset
  have fn : F.Nodup := (List.filter_sublist ..).nodup hn
  have wS : W⊆S := diff_sub
  have wn : W.Nodup := diff_nodup hn
  have wp : W++F~S := diff_perm hn fn fS
  have wl := wp.length_eq
  simp only [List.length_append,sL] at wl
  have fB : G.Bound F 3 := G.outside_bound hB (ind_pair G xy notAdj) (by simp [xs,ys])
  have fd := EG617SmallShared.fd_s4_no_clique G (Or.inr rfl) fn
    (r56_TurShared G (tur11_mono G tur fS)) fB (noK11_mono G no fS)
  have fd' : 0≤G.edges2 F-38*(F.length:Int)+870 := by simpa [EG617SmallShared.S4] using fd
  have D := EG617R12Parent.deletion_min_degree_lower G wp (fun v hv=>deg v (wS hv))
  have cap := EG617SmallShared.pairCap_bound G (by decide : 0<11) (r56_TurShared G tur) wS wn
  have num : 576≤(38-2*(d:Int))*W.length+EG617SmallShared.pairCap 11 W.length := by
    have I : (W.length:Int)+(F.length:Int)=56 := by omega
    have DD : 2*(d:Int)*W.length-G.edges2 W≤G.edges2 S-G.edges2 F := by
      change 2*(W.length:Int)*d-G.edges2 W≤G.edges2 S-G.edges2 F at D
      rwa [Int.mul_comm (2*(W.length:Int)) _,show (d:Int)*(2*(W.length:Int))=2*(d:Int)*W.length by grind] at D
    grind
  change F.length≤if d=10 then 35 else 32
  rcases casesD with rfl|rfl
  · change F.length≤35
    apply Classical.byContradiction
    intro h
    have ht : W.length<24 := by omega
    have J := of_decide_eq_true (List.all_eq_true.mp r56PairTable _ (List.mem_range.mpr ht))
    have L := J.1 (by omega)
    omega
  · change F.length≤32
    apply Classical.byContradiction
    intro h
    have ht : W.length<24 := by omega
    have J := of_decide_eq_true (List.all_eq_true.mp r56PairTable _ (List.mem_range.mpr ht))
    have L := J.2 (by omega)
    omega

/-- A real graph R56 (not yet MIN) has minimum degree at least 11.
Uses only the weak 45-vertex floor and the 46-vertex obstruction. -/
theorem r56_minimum11 {S : List V} (hn : S.Nodup) (sL : S.length=56)
    (hB : G.Bound S 5) (no : NoK11 G S) (tur : Tur G 11 S) (bud : G.edges2 S≤682) :
    ∀ x∈S,11≤G.deg S x := by
  obtain ⟨v,hv,mn⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at sL)
  let C := G.closed S v
  let F := G.outside S [v]
  have cf : C++F~S := G.closed_perm S v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr hn)
  have fS : F⊆S := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cS : C⊆S := fun _ h=>cf.subset (List.mem_append_left _ h)
  have fb : G.Bound F 4 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have sizes := cf.length_eq
  rw [List.length_append,sL] at sizes
  have cl : C.length=G.deg S v+1 := G.closed_length hn hv
  have lo : 10≤G.deg S v := by
    apply Classical.byContradiction
    intro H
    let T := F.take 46
    have ts : T<+F := List.take_sublist ..
    have TL : T.length=46 := by simp [T,List.length_take,Nat.min_eq_left (show 46≤F.length by omega)]
    have sub : T⊆S := fun _ h=>fS (ts.subset h)
    exact r56_no46_alpha4 G (ts.nodup fn) TL (G.bound_mono fb ts.subset)
      (noK11_mono G no sub) (tur11_mono G tur sub)
  have lo' : 11≤G.deg S v := by
    apply Classical.byContradiction
    intro HH
    have ten : G.deg S v=10 := by omega
    have cl' : C.length=11 := by omega
    have fl' : F.length=45 := by omega
    have E := r56_r45_weak_edge_floor G fn fl' fb (noK11_mono G no fS) (tur11_mono G tur fS)
    obtain ⟨x,xc,y,yc,xy,non⟩ : ∃ x∈C,∃ y∈C,x≠y ∧ G.adj x y=false := by
      apply Classical.byContradiction
      intro H
      apply no C cS ⟨cn,?_⟩ cl'
      intro x hx y hy xy
      cases h : G.adj x y
      · exact False.elim (H ⟨x,hx,y,hy,xy,h⟩)
      · rfl
    let U := [x,y]
    have un : U.Nodup := (ind_pair G xy non).1
    have uC : U⊆C := by simp [U,xc,yc]
    have uf : (U++F).Nodup := List.nodup_append.mpr ⟨un,fn,fun x hx y hy=>dis x (uC hx) y hy⟩
    have us : U++F⊆S := List.append_subset.mpr ⟨fun _ h=>cS (uC h),fS⟩
    have dF (z : V) (zf : z∈F) : z∉U := fun h=>dis z (uC h) z zf rfl
    have dmin : ∀ x∈S,10≤G.deg S x := by simpa only [ten] using mn
    have op := r56_pair_outside_caps G hn sL hB no tur bud (cS xc) (cS yc) xy non dmin (Or.inl rfl)
    change (G.outside S U).length≤if (10:Nat)=10 then 35 else 32 at op
    change (G.outside S U).length≤35 at op
    have sh := outside_charge_general G uf us dF op
    change ((F.length:Int)-35)+(G.outside U U).length≤G.cross U F at sh
    rw [fl',outside_same_empty] at sh
    have cost := cut_cost G cf cn un uC (fun x hx=>by have P:= dmin x (cS hx); omega) (by omega)
    rw [edges2_ind G (ind_pair G xy non),cl'] at cost
    change 2*G.cross U F+0-2≤G.edges2 S-G.edges2 F-110 at cost
    omega
  exact fun x hx=>Nat.le_trans lo' (mn x hx)

/-- Every 56-point input at the budget under consideration is a genuine
minimal core, obtained here before any use of GU. -/
theorem r56_min_core {S : List V} (hn : S.Nodup) (sL : S.length=56) (hA : G.Alpha S 5)
    (no : NoK11 G S) (tur : Tur G 11 S) (bud : G.edges2 S≤682) :
    G.MinCore 11 S 5 := by
  have deg := r56_minimum11 G hn sL hA.1 no tur bud
  refine ⟨hn,hA,by omega,?_⟩
  intro T tn ts tlt hex
  obtain ⟨a,ha,hl⟩ := hex
  have size : a≤4 := by omega
  have a4 : a=4 := by
    have A : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases A with rfl|rfl|rfl|rfl|rfl
    · exfalso
      obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<T.length)
      have contradiction := ha.1 [v] (by simpa using hv) (G.ind_single v)
      simp at contradiction
    · exfalso
      have C := clique_len_le10 G no ts (bound_one_clique G tn ha.1)
      omega
    · have C := capTwo21_of_noK11 G tn ha.1 (noK11_mono G no ts) (tur11_mono G tur ts)
      omega
    · have C := capThree33_of_noK11 G tn ha.1 (noK11_mono G no ts) (tur11_mono G tur ts)
      omega
    · rfl
  subst a
  let R := T.take 45
  have rst : R<+T := List.take_sublist ..
  have rL : R.length=45 := by simp [R,List.length_take,Nat.min_eq_left (show 45≤T.length by omega)]
  have rs : R⊆S := fun _ h=>ts (rst.subset h)
  have rn := rst.nodup tn
  have low := r56_r45_weak_edge_floor G rn rL (G.bound_mono ha.1 rst.subset)
    (noK11_mono G no rs) (tur11_mono G tur rs)
  let W := diff S R
  have wp : W++R~S := diff_perm hn rn rs
  have ws : W⊆S := diff_sub
  have wn := diff_nodup (I:=R) hn
  have wl : W.length=11 := by have H := wp.length_eq; simp [rL,sL] at H; omega
  have C : ¬Clique G W := fun H=>no W ws H wl
  have up := missing_one_ordered G C wn
  rw [wl] at up
  have loss := deletion_min_degree_lower G wp (fun x hx=>deg x (ws hx))
  rw [wl] at loss
  omega

theorem r56_min_outside {S I : List V} (h : G.MinCore 11 S 5)
    (is : I⊆S) (iI : G.Ind I) (ipos : 0<I.length) :
    (G.outside S I).length≤11*(5-I.length) := by
  let F := G.outside S I
  have fn : F.Nodup := (List.filter_sublist ..).nodup h.1
  have fs : F⊆S := (List.filter_sublist ..).subset
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp ipos
  have fL : F.length<S.length := G.outside_strict hv is
  have bound := G.outside_bound h.2.1.1 iI is
  obtain ⟨a,al,ha⟩ := G.alpha_exists_of_bound F (5-I.length) bound
  have E := h.2.2.2 F fn fs fL
  apply Classical.byContradiction
  intro H
  change ¬F.length≤11*(5-I.length) at H
  exact E ⟨a,ha,by omega⟩

end EG617R11
#print axioms EG617R11.r56_pair_outside_caps
#print axioms EG617R11.r56_minimum11
#print axioms EG617R11.r56_min_core

