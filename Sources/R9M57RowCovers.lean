import R9M57TwoCovers

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W : List V}

def RowSet (G : Graph V) (W : List V) (a : V) : List V := W.filter (G.adj a)

theorem subsetPermOfSameSize {A B : List V} (an : A.Nodup) (bn : B.Nodup)
    (sub : A⊆B) (sz : A.length=B.length) : A~B := by
  have P := Graph.subset_perm B A bn an sub
  have e := P.length_eq
  rw [List.length_append,sz] at e
  have h : B.filter (fun x=>!A.contains x)=[] := List.length_eq_zero_iff.mp (by omega)
  rw [h,List.nil_append] at P
  exact P

theorem row8Cover (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    {a b : V} (an : a∈N) (bn : b∈N) (e : (complement G).adj a b=true)
    (cost : G.deg W a+G.deg W b=8) :
    let P := RowSet G W a
    let Q := RowSet G W b
    (P++Q).Nodup ∧ (P++Q)⊆W ∧ Covers (complement G) W (P++Q) := by
  let F := complement G
  let P := RowSet G W a
  let Q := RowSet G W b
  let p (x : V) := G.adj a x || G.adj b x
  let Y := W.filter p
  let R := W.filter (fun x=>!(p x))
  have PW : P⊆W := (List.filter_sublist ..).subset
  have QW : Q⊆W := (List.filter_sublist ..).subset
  have Pn : P.Nodup := (List.filter_sublist ..).nodup C.coreNodup
  have Qn : Q.Nodup := (List.filter_sublist ..).nodup C.coreNodup
  have Yn : Y.Nodup := (List.filter_sublist ..).nodup C.coreNodup
  have RW : R⊆W := (List.filter_sublist ..).subset
  have Yx (x : V) : x∈Y ↔ x∈P ∨ x∈Q := by
    simp [Y,p,P,Q,RowSet,and_or_left]
  have Rx (x : V) : x∈R ↔ x∈W ∧ G.adj a x=false ∧ G.adj b x=false := by
    simp [R,p]
  have RO : R⊆G.outside W [a,b] := by
    intro x h
    obtain ⟨xW,d,e⟩ := (Rx x).mp h
    have xa : x≠a := fun eq=>dis a an (eq ▸ xW)
    have xb : x≠b := fun eq=>dis b bn (eq ▸ xW)
    refine G.outside_mem.mpr ⟨xW,by simp [xa,xb],?_⟩
    intro z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl|rfl <;> assumption
  have bern := C.rowPairCover a an b bn e
  have Ri : F.Ind R := by
    refine ⟨(List.filter_sublist ..).nodup C.coreNodup,?_⟩
    intro x hx y hy
    cases t : F.adj x y
    · rfl
    · obtain ⟨ne,d⟩ := (complement_true_iff G x y).mp t
      have imposs := bern [x,y] (by simpa using And.intro (RO hx) (RO hy)) (ind_pair G ne d)
      simp at imposs
  have R8 := C.coreAlpha R RW Ri
  have Ppart := List.filter_append_perm p W
  have yR := Ppart.length_eq
  change (Y++R).length=W.length at yR
  rw [List.length_append,C.coreSize] at yR
  have y8 : 8≤Y.length := by omega
  have sub : P⊆Y := fun _ h=>(Yx _).mpr (Or.inl h)
  let rest := residue Y P
  have sort := Graph.subset_perm Y P Yn Pn sub
  change rest++P~Y at sort
  have rr : rest=Q.filter (fun x=>!P.contains x) := by
    change (W.filter p).filter _=(W.filter (G.adj b)).filter _
    simp only [List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases pa : G.adj a x=true <;> by_cases pb : G.adj b x=true <;>
      simp [p,P,RowSet,pa,pb,hx]
  have qcap : rest.length≤Q.length := by rw [rr]; exact List.length_filter_le _ _
  have actual := sort.length_eq
  rw [List.length_append] at actual
  have sq : P.length+Q.length=8 := cost
  have resteq : rest.length=Q.length := by omega
  have restSub : rest.Sublist Q := by rw [rr]; exact List.filter_sublist
  have eqQ : rest=Q := restSub.eq_of_length resteq
  have disc (x : V) (px : x∈P) (y : V) (qy : y∈Q) : x≠y := by
    intro xy
    subst y
    rw [←eqQ] at qy
    exact ((residueIn Y P x).mp qy).2 px
  refine ⟨List.nodup_append.mpr ⟨Pn,Qn,disc⟩,List.append_subset.mpr ⟨PW,QW⟩,?_⟩
  intro x hx y hy H
  apply Classical.byContradiction
  intro no
  have px : ¬x∈P ∧ ¬x∈Q := ⟨fun h=>no (Or.inl (List.mem_append_left _ h)),
    fun h=>no (Or.inl (List.mem_append_right _ h))⟩
  have py : ¬y∈P ∧ ¬y∈Q := ⟨fun h=>no (Or.inr (List.mem_append_left _ h)),
    fun h=>no (Or.inr (List.mem_append_right _ h))⟩
  have U (z : V) (zw : z∈W) (zP : z∉P) (zQ : z∉Q) : z∈R := by
    have xa : G.adj a z=false := by
      cases w : G.adj a z
      · rfl
      · exact False.elim (zP (List.mem_filter.mpr ⟨zw,w⟩))
    have xb : G.adj b z=false := by
      cases w : G.adj b z
      · rfl
      · exact False.elim (zQ (List.mem_filter.mpr ⟨zw,w⟩))
    exact (Rx z).mpr ⟨zw,xa,xb⟩
  rw [Ri.2 x (U x hx px.1 px.2) y (U y hy py.1 py.2)] at H
  contradiction

theorem cover2FromRows {F : Graph V} {W P J : List V}
    (nd : (P++J).Nodup) (sub : (P++J)⊆W) (two : J.length=2)
    (wn : W.Nodup) (cov : Covers F W (P++J)) :
    Cover2 F (residue W P) J := by
  obtain ⟨_,Jn,exclude⟩ := List.nodup_append.mp nd
  have Jsub : J⊆residue W P := by
    intro a ha
    exact (residueIn W P a).mpr ⟨sub (List.mem_append_right _ ha),
      fun h=>exclude a h a ha rfl⟩
  refine ⟨Jsub,Jn,two,⟨(List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup wn),?_⟩⟩
  intro x hx y hy
  obtain ⟨xr,xj⟩ := (residueIn (residue W P) J x).mp hx
  obtain ⟨yr,yj⟩ := (residueIn (residue W P) J y).mp hy
  obtain ⟨xw,xp⟩ := (residueIn W P x).mp xr
  obtain ⟨yw,yp⟩ := (residueIn W P y).mp yr
  exact coverNotBothOutside cov x xw y yw (fun e=>(List.mem_append.mp e).elim xp xj)
    (fun e=>(List.mem_append.mp e).elim yp yj)

end EG617R9Work
#print axioms EG617R9Work.row8Cover
#print axioms EG617R9Work.cover2FromRows
