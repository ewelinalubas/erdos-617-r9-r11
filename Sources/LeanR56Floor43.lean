import LeanR56ChildFloors
import LeanR56GB21

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617SmallShared hiding Tur
open EG617R12Parent EG617R15Sharp
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

theorem r56_alpha3_K1_floor31 {R : List V} (rn : R.Nodup) (rl : R.length=31)
    (rb : G.Bound R 3) (rk : K1_11 G R) (rt : Tur G 11 R) : 310≤G.edges2 R := by
  apply Classical.byContradiction
  intro small
  have parity := G.edges2_even R
  have no := noK11_of_k1_11 G rk
  obtain ⟨v,vr,mn⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at rl)
  let C := G.closed R v
  let F := G.outside R [v]
  have cf : C++F~R := G.closed_perm R v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr rn)
  have fs : F⊆R := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆R := fun _ h=>cf.subset (List.mem_append_left _ h)
  have min := r56_alpha3_degree G rn rb no rt vr
  rw [rl] at min
  have sum := G.cross_ge_of_deg R R (G.deg R v) mn
  change (R.length:Int)*G.deg R v≤G.edges2 R at sum
  rw [rl] at sum
  have nine : G.deg R v=9 := by omega
  have cl : C.length=10 := by rw [show C.length=G.deg R v+1 from G.closed_length rn vr,nine]
  have fl : F.length=21 := by have H := cf.length_eq; simp [cl,rl] at H; omega
  have fB : G.Bound F 2 := G.outside_bound rb (G.ind_single v) (by simpa using vr)
  have fe := r56_alpha2_K1_floor21 G fn fl fB (k1_11_mono G rk fs)
  have loss := deletion_min_degree_lower G cf (show ∀ x∈C,9≤G.deg R x from
    fun x hx=>by have D:=mn x (cs hx); omega)
  rw [cl] at loss
  have cap := G.cross_self_bound C
  change G.edges2 C≤(C.length:Int)*((C.length:Int)-1) at cap
  rw [cl] at cap
  omega

/-- At each degree-eleven center in the alleged FD-zero order-43 child,
the existing shared FD hard shape applies and its high vertices attach
to exactly two base vertices. -/
theorem r56_K1_floor43_shape_at {R : List V} (rn : R.Nodup) (rl : R.length=43)
    (rb : G.Bound R 4) (rk : K1_11 G R) (rt : Tur G 11 R)
    (re : G.edges2 R≤474) (lo : ∀ x∈R,11≤G.deg R x)
    {v : V} (vr : v∈R) (dv : G.deg R v=11) :
    let C := G.closed R v
    let F := G.outside R [v]
    ∃ X B P, FDOneShape G 11 R C F X B P ∧ P.length=8 := by
  let C := G.closed R v
  let F := G.outside R [v]
  have cf : C++F~R := G.closed_perm R v
  obtain ⟨cn,fn,dis⟩ := List.nodup_append.mp (cf.nodup_iff.mpr rn)
  have fs : F⊆R := fun _ h=>cf.subset (List.mem_append_right _ h)
  have cs : C⊆R := fun _ h=>cf.subset (List.mem_append_left _ h)
  have cl : C.length=12 := by rw [show C.length=G.deg R v+1 from G.closed_length rn vr,dv]
  have fl : F.length=31 := by have H := cf.length_eq; simp [cl,rl] at H; omega
  have fB : G.Bound F 3 := G.outside_bound rb (G.ind_single v) (by simpa using vr)
  have fe := r56_alpha3_K1_floor31 G fn fl fB (k1_11_mono G rk fs) (tur11_mono G rt fs)
  have no := noK11_of_k1_11 G rk
  have short : ¬FDShort G R C (2*11-1) := by
    rintro ⟨x,xc,y,yc,xy,non,small⟩
    have H := r56_alpha4_pair_outside G rn rb no rt (cs xc) (cs yc) xy non
    omega
  have bad : G.edges2 R-G.edges2 F<fdU 11*(11+1)-fdW 11 := by unfold fdU fdW; omega
  obtain ⟨X,B,P,shape⟩ := fdone_hard_shape G (Or.inr rfl) rn cf cl
    (r56_TurShared G rt) (fun x hx=>lo x (cs hx)) (noK11_mono G no cs) bad short
  have xs : X⊆R := fun _ h=>cs (shape.1.subset (List.mem_append_left _ h))
  have xn : X.Nodup := (List.nodup_append.mp (shape.1.nodup_iff.mpr cn)).1
  have xl := shape.2.1
  have xpos : 0<X.length := by omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp xpos
  have d := (shape.2.2.2.2.2.2.2.2.2.1 x hx).2
  have min := lo x (xs hx)
  have up : P.length≤8 := by omega
  have exactP : P.length=8 := by
    apply Classical.byContradiction
    intro ne
    let U := diff R X
    have ur : U⊆R := diff_sub
    have perm : U++X~R := diff_perm rn xn xs
    have ul : U.length=41 := by have H:=perm.length_eq; simp [rl,xl] at H; omega
    have sU := G.cross_ge_of_deg U R 11 (fun x hx=>lo x (ur hx))
    have sX := G.cross_ge_of_deg X R 12 (fun x hx=>by have d:=(shape.2.2.2.2.2.2.2.2.2.1 x hx).2; omega)
    rw [ul] at sU
    rw [xl] at sX
    have eq := G.cross_perm_left perm R
    rw [G.cross_append_left] at eq
    change G.cross U R+G.cross X R=G.edges2 R at eq
    omega
  exact ⟨X,B,P,shape,exactP⟩

end EG617R11
#print axioms EG617R11.r56_alpha3_K1_floor31
#print axioms EG617R11.r56_K1_floor43_shape_at

