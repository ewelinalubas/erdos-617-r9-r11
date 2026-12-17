import R9UpperCounting

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def Pivots (G : Graph V) (S : List V) : Prop :=
  ∀ y∈S,weight G S y=0 →
    ∃ (L R : List V), L++R~G.outside S [y] ∧
      L.length=8 ∧ R.length=8 ∧ Clique G L ∧ Clique G R

structure Aligned (G : Graph V) (S : List V) (K : Fin 3 → List V)
    (y : V) (L R : List V) (j k : Fin 3) : Prop where
  lp : L++R~G.outside S [y]
  ll : L.length=8
  rl : R.length=8
  lc : Clique G L
  rc : Clique G R
  ld : 6≤(part L (K j)).length
  rd : 6≤(part R (K k)).length
  jk : j≠k

theorem Aligned.flip {G : Graph V} {S L R : List V} {K : Fin 3 → List V}
    {y : V} {j k : Fin 3} (A : Aligned G S K y L R j k) : Aligned G S K y R L k j :=
  ⟨List.perm_append_comm.trans A.lp,A.rl,A.ll,A.rc,A.lc,A.rd,A.ld,Ne.symm A.jk⟩

theorem Aligned.left {G : Graph V} {S L R : List V} {K : Fin 3 → List V}
    {y : V} {j k : Fin 3} (A : Aligned G S K y L R j k) : L⊆G.outside S [y] :=
  fun _ h=>A.lp.subset (List.mem_append_left _ h)

theorem Aligned.right {G : Graph V} {S L R : List V} {K : Fin 3 → List V}
    {y : V} {j k : Fin 3} (A : Aligned G S K y L R j k) : R⊆G.outside S [y] := A.flip.left

theorem aligned_pivot (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (piv : Pivots G S) {y : V} {i : Fin 3}
    (yi : y∈K i) (yr : weight G S y=0) :
    ∃ j k : Fin 3,∃ L R : List V,j≠i ∧ k≠i ∧ Aligned G S K y L R j k := by
  obtain ⟨L,R,pr,l8,r8,cl,cr⟩ := piv y (T.ks i yi) yr
  have lW : L⊆G.outside S [y] := fun _ h=>pr.subset (List.mem_append_left _ h)
  have rW : R⊆G.outside S [y] := fun _ h=>pr.subset (List.mem_append_right _ h)
  have lS : L⊆S := fun _ h=>(G.outside_mem.mp (lW h)).1
  have rS : R⊆S := fun _ h=>(G.outside_mem.mp (rW h)).1
  obtain ⟨j,hj⟩ := clique_dominant G T lS cl l8
  obtain ⟨k,hk⟩ := clique_dominant G T rS cr r8
  have notOwn {Q : List V} (qW : Q⊆G.outside S [y]) {b : Fin 3}
      (B : 6≤(part Q (K b)).length) : b≠i := by
    rintro rfl
    obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(part Q (K b)).length)
    obtain ⟨vq,vi⟩ := part_mem.mp hv
    exact outside_excludes_own G T yi v (qW vq) vi
  refine ⟨j,k,L,R,notOwn lW hj,notOwn rW hk,⟨pr,l8,r8,cl,cr,hj,hk,?_⟩⟩
  intro eq
  subst k
  have nd : (L++R).Nodup := pr.nodup_iff.mpr ((List.filter_sublist ..).nodup T.sn)
  let U := part L (K j) ++ part R (K j)
  have un : U.Nodup := by
    have e : U=part (L++R) (K j) := by simp [U,part]
    rw [e]
    exact (List.filter_sublist ..).nodup nd
  have uK : U⊆K j := fun _ h=>(List.mem_append.mp h).elim
    (fun z=>(part_mem.mp z).2) (fun z=>(part_mem.mp z).2)
  have sz := un.length_le_of_subset uK
  change (part L (K j) ++ part R (K j)).length≤(K j).length at sz
  rw [List.length_append,T.sizeK j] at sz
  omega

theorem pivot_pack_facing (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (piv : Pivots G S) {y x : V} {i : Fin 3}
    (yi : y∈K i) (yr : weight G S y=0) (xs : x∈S) (xy : x≠y)
    (ax : G.adj y x=false) :
    ∃ j k : Fin 3,∃ L R : List V,j≠i ∧ k≠i ∧ Aligned G S K y L R j k ∧ x∈L := by
  obtain ⟨j,k,L,R,ji,ki,J⟩ := aligned_pivot G T piv yi yr
  have xo : x∈G.outside S [y] := G.outside_mem.mpr ⟨xs,by simpa using xy,by simpa using ax⟩
  rcases List.mem_append.mp (J.lp.mem_iff.mpr xo) with l|r
  · exact ⟨j,k,L,R,ji,ki,J,l⟩
  · exact ⟨k,j,R,L,ki,ji,J.flip,r⟩

theorem move_or_hit (G : Graph V) {S H L R : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) {y b w : V} {i j k : Fin 3}
    (A : Aligned G S K y L R j k) (yi : y∈K i) (ji : j≠i)
    (bL : b∈L) (wj : w∈K j) (bw : G.adj b w=false) (wb : w≠b) :
    G.adj y w=true ∨
      (w∈R ∧ 4≤weight G S w ∧ 6≤G.deg (K k) w) := by
  cases h : G.adj y w
  · have wy : w≠y := fun e=>T.groupDis j i ji w wj (e.symm ▸ yi)
    have wW : w∈G.outside S [y] := G.outside_mem.mpr ⟨T.ks j wj,by simpa using wy,by simpa using h⟩
    have wR : w∈R := by
      rcases List.mem_append.mp (A.lp.mem_iff.mpr wW) with wL|wR
      · have d := A.lc.2 b bL w wL (Ne.symm wb)
        rw [bw] at d
        contradiction
      · exact wR
    have dis (x : V) (xk : x∈K k) : x∉K j := T.groupDis k j (Ne.symm A.jk) x xk
    have Rsub : R⊆S := fun _ ht => (G.outside_mem.mp (A.right ht)).1
    exact Or.inr ⟨wR,light_cannot_switch G (T.ks j) (T.ks k) Rsub (T.cl j) (T.cl k).1
      A.rc (T.sizeK j) wj wR dis A.rd,
      Nat.le_trans A.rd (receiver_neighbours G A.rc wR (T.groupDis j k A.jk w wj))⟩
  · exact Or.inl rfl

theorem distinct_switches_impossible (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) {x y : V} (xs : x∈S) (ys : y∈S) (xy : x≠y)
    (ex : 4≤weight G S x) (ey : 4≤weight G S y) : False := by
  have B := charge_le (w:=weight G S) (U:=[x,y]) (by simp [xy]) T.sn (by simpa using And.intro xs ys)
  change weight G S x + (weight G S y + 0) ≤ charge (weight G S) S at B
  have b := T.budget
  omega

theorem alternate_receiver_unique (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) {z : V} {i j k : Fin 3} (zi : z∈K i)
    (ji : j≠i) (ki : k≠i) (hj : 6≤G.deg (K j) z) (hk : 6≤G.deg (K k) z) :
    j=k := by
  apply Classical.byContradiction
  intro ne
  have nd : (K j++K k).Nodup := List.nodup_append.mpr
    ⟨(T.cl j).1,(T.cl k).1,fun v hv w hw d=>T.groupDis j k ne v hv (d.symm ▸ hw)⟩
  have sub : K j++K k⊆S := fun _ e=>(List.mem_append.mp e).elim (fun p=>T.ks j p) (fun p=>T.ks k p)
  have dis (v : V) (h : v∈K j++K k) : v∉K i := (List.mem_append.mp h).elim
    (T.groupDis j i ji v) (T.groupDis k i ki v)
  have E := exterior_capacity G (T.ks i) sub nd (T.cl i) (T.sizeK i) dis zi
  rw [G.deg_append] at E
  have P := point_charge (w:=weight G S) T.sn (T.ks i zi)
  have B := T.budget
  omega

end EG617R9Upper
#print axioms EG617R9Upper.move_or_hit

