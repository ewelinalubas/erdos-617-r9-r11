import R9M56Leaves

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def residue (S A : List V) : List V := S.filter (fun x=>!A.contains x)

structure Cover2 (F : Graph V) (R J : List V) : Prop where
  subset : J⊆R
  nd : J.Nodup
  size : J.length=2
  rest : F.Ind (residue R J)

theorem residueIn (S A : List V) (x : V) :
    x∈residue S A ↔ x∈S ∧ x∉A := by simp [residue]

theorem cover2Hits (F : Graph V) {R J : List V} (cov : Cover2 F R J)
    {a b : V} (aR : a∈R) (bR : b∈R) (ab : F.adj a b=true) :
    a∈J ∨ b∈J := by
  apply Classical.byContradiction
  intro o
  have aa := (residueIn R J a).mpr ⟨aR,fun h=>o (Or.inl h)⟩
  have bb := (residueIn R J b).mpr ⟨bR,fun h=>o (Or.inr h)⟩
  rw [cov.rest.2 a aa b bb] at ab
  contradiction

theorem cover2Forced (F : Graph V) {R J : List V} (rn : R.Nodup)
    (cov : Cover2 F R J) {a : V} (aR : a∈R) (big : 3≤F.deg R a) : a∈J := by
  apply Classical.byContradiction
  intro not
  have sub : R.filter (F.adj a)⊆J := by
    intro b hb
    obtain ⟨h,e⟩ := List.mem_filter.mp hb
    exact (cover2Hits F cov aR h e).resolve_left not
  have H := ((List.filter_sublist ..).nodup rn).length_le_of_subset sub
  change F.deg R a≤J.length at H
  rw [cov.size] at H
  omega

theorem cover2ContainsOnly {J : List V} (n : J.Nodup) (sz : J.length=2)
    {a b : V} (ab : a≠b) (aj : a∈J) (bj : b∈J) :
    J⊆[a,b] := by
  have sub : [a,b]⊆J := by simpa using And.intro aj bj
  have h := Graph.subset_perm J [a,b] n (by simp [ab]) sub
  have k := h.length_eq
  rw [List.length_append] at k
  change (residue J [a,b]).length+[a,b].length=J.length at k
  have empty : residue J [a,b]=[] := List.length_eq_zero_iff.mp (by simpa [sz] using k)
  change residue J [a,b]++[a,b]~J at h
  rw [empty,List.nil_append] at h
  exact h.symm.subset

theorem cover2HasBig (F : Graph V) {R J : List V} (rn : R.Nodup)
    (cov : Cover2 F R J) (e18 : 18≤F.edges2 R) :
    ∃ z∈R, 5≤F.deg R z := by
  let D := residue R J
  have per := Graph.subset_perm R J rn cov.nd cov.subset
  change D++J~R at per
  have E := F.edges2_perm per
  rw [cross_split,edges2_ind F cov.rest,F.cross_sym D J] at E
  have P := F.cross_perm_left per J
  rw [F.cross_append_left,F.cross_sym D J,F.cross_sym R J] at P
  change F.cross J D+F.edges2 J=F.cross J R at P
  have b : F.edges2 R≤2*F.cross J R := by
    have Z := F.cross_nonneg J J
    change 0≤F.edges2 J at Z
    omega
  apply Classical.byContradiction
  intro neg
  have small : ∀ a∈J,F.deg R a≤4 := by
    intro a ha
    by_cases h : 5≤F.deg R a
    · exact False.elim (neg ⟨a,cov.subset ha,h⟩)
    · omega
  have H := F.cross_le_of_deg J R 4 small
  rw [cov.size] at H
  omega

theorem no57SameHub (F : Graph V) (W P : List V)
    (wn : W.Nodup) (w16 : W.length=16) (p6 : P.length=6) (pn : P.Nodup) (pW : P⊆W)
    (tri : EG617R7Light.TriangleFreeOn F W) (alpha : F.Bound W 8)
    (maxD : ∀ a∈W,F.deg W a≤8) (level : F.edges2 W=114)
    (mustCover : ∀ w∈residue W P,7≤F.deg W w →
      ∃ J : List V, Cover2 F (residue W P) J ∧ w∈J) : False := by
  let R := residue W P
  have PW := Graph.subset_perm W P wn pn pW
  change R++P~W at PW
  have Rn : R.Nodup := (List.filter_sublist ..).nodup wn
  have RW : R⊆W := (List.filter_sublist ..).subset
  have R10 : R.length=10 := by
    have H := PW.length_eq
    rw [List.length_append,p6,w16] at H
    omega
  have eR : 18≤F.edges2 R := by
    have eq := F.edges2_perm PW
    rw [cross_split,F.cross_sym R P,level] at eq
    have C := F.cross_perm_left PW P
    rw [F.cross_append_left,F.cross_sym R P,F.cross_sym W P] at C
    change F.cross P R+F.edges2 P=F.cross P W at C
    have ds := F.cross_le_of_deg P W 8 (fun a ha=>maxD a (pW ha))
    rw [p6] at ds
    have pp := F.cross_nonneg P P
    change 0≤F.edges2 P at pp
    omega
  have Jh : ∃ J : List V,Cover2 F R J := by
    by_cases h : ∃ w∈R,7≤F.deg W w
    · obtain ⟨w,rw,hw⟩ := h
      obtain ⟨J,c,_⟩ := mustCover w rw hw
      exact ⟨J,c⟩
    · have low := F.cross_le_of_deg R W 6 (fun a ha=>by
        have L : ¬7≤F.deg W a := fun E=>h ⟨a,ha,E⟩
        omega)
      have hi := F.cross_le_of_deg P W 8 (fun a ha=>maxD a (pW ha))
      rw [R10] at low
      rw [p6] at hi
      have E := F.cross_perm_left PW W
      rw [F.cross_append_left] at E
      change F.cross R W+F.cross P W=F.edges2 W at E
      omega
  obtain ⟨J,c⟩ := Jh
  obtain ⟨z,zR,z5⟩ := cover2HasBig F Rn c eR
  let Z := R.erase z
  have zN : z∉Z := Rn.not_mem_erase
  have ZR : Z⊆R := List.erase_sublist.subset
  have Z9 : Z.length=9 := by rw [show Z.length=R.length-1 from List.length_erase_of_mem zR,R10]
  have En : ∃ u∈Z,∃ v∈Z,F.adj u v=true := by
    apply Classical.byContradiction
    intro no
    have i : F.Ind Z := ⟨Rn.erase _,fun a ha b hb=>by
      cases h : F.adj a b
      · rfl
      · exact False.elim (no ⟨a,ha,b,hb,h⟩)⟩
    have e := alpha Z (fun _ q=>RW (ZR q)) i
    omega
  obtain ⟨u,uZ,v,vZ,uv⟩ := En
  have uvn : u≠v := by intro e; subst v; exact Bool.false_ne_true ((F.loopless u).symm.trans uv)
  have zneU : z≠u := by intro e; subst u; exact zN uZ
  have zneV : z≠v := by intro e; subst v; exact zN vZ
  have unP : u∉P := ((residueIn W P u).mp (ZR uZ)).2
  have vnP : v∉P := ((residueIn W P v).mp (ZR vZ)).2
  have znP : z∉P := ((residueIn W P z).mp zR).2
  have coverSubset (J : List V) (C : Cover2 F R J) : J⊆[z,u,v] := by
    have a := cover2Forced F Rn C zR (by omega)
    rcases cover2Hits F C (ZR uZ) (ZR vZ) uv with b|b
    · exact (cover2ContainsOnly C.nd C.size zneU a b).trans (by simp)
    · exact (cover2ContainsOnly C.nd C.size zneV a b).trans (by simp)
  have highR (x : V) (xR : x∈R) (xbig : 7≤F.deg W x) : x∈[z,u,v] := by
    obtain ⟨J,cj,jh⟩ := mustCover x xR xbig
    exact coverSubset J cj jh
  let Q := P++[z,u,v]
  have QW : Q⊆W := by
    intro x h
    rcases List.mem_append.mp h with e|e
    · exact pW e
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at e
      rcases e with rfl|rfl|rfl
      · exact RW zR
      · exact RW (ZR uZ)
      · exact RW (ZR vZ)
  have Qn : Q.Nodup := by
    refine List.nodup_append.mpr ⟨pn,by simp [zneU,zneV,uvn],?_⟩
    intro a ha b hb e
    subst a
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact znP ha
    · exact unP ha
    · exact vnP ha
  let D := residue W Q
  have dq := Graph.subset_perm W Q wn Qn QW
  change D++Q~W at dq
  have D7 : D.length=7 := by
    have E := dq.length_eq
    simp [Q,p6,w16] at E
    omega
  have low (a : V) (ha : a∈D) : F.deg W a≤6 := by
    obtain ⟨aW,ad⟩ := (residueIn W Q a).mp ha
    have anP : a∉P := fun h=>ad (List.mem_append_left _ h)
    have ar : a∈R := (residueIn W P a).mpr ⟨aW,anP⟩
    by_cases h : 7≤F.deg W a
    · exact False.elim (ad (List.mem_append_right _ (highR a ar h)))
    · omega
  have qsum := F.cross_perm_left dq W
  rw [F.cross_append_left] at qsum
  change F.cross D W+F.cross Q W=F.edges2 W at qsum
  unfold Q at qsum
  rw [F.cross_append_left,F.cross_cons,F.cross_cons,F.cross_cons,F.cross_nil_left] at qsum
  have dc := F.cross_le_of_deg D W 6 low
  have pc := F.cross_le_of_deg P W 8 (fun a ha=>maxD a (pW ha))
  rw [D7] at dc
  rw [p6] at pc
  have uz := maxD z (RW zR)
  have uu := maxD u (RW (ZR uZ))
  have vv := maxD v (RW (ZR vZ))
  have u8 : F.deg W u=8 := by omega
  have v8 : F.deg W v=8 := by omega
  obtain ⟨Ju,cu,uJ⟩ := mustCover u (ZR uZ) (by omega)
  obtain ⟨Jv,cv,vJ⟩ := mustCover v (ZR vZ) (by omega)
  have Uin := cover2ContainsOnly cu.nd cu.size zneU (cover2Forced F Rn cu zR (by omega)) uJ
  have Vin := cover2ContainsOnly cv.nd cv.size zneV (cover2Forced F Rn cv zR (by omega)) vJ
  have uRcap : F.deg R u≤2 := by
    have sub : R.filter (F.adj u)⊆[z,v] := by
      intro b h
      obtain ⟨bR,e⟩ := List.mem_filter.mp h
      have not : u∉Jv := by intro x; simpa [Ne.symm zneU,uvn] using Vin x
      exact Vin ((cover2Hits F cv (ZR uZ) bR e).resolve_left not)
    exact ((List.filter_sublist ..).nodup Rn).length_le_of_subset sub
  have vRcap : F.deg R v≤2 := by
    have sub : R.filter (F.adj v)⊆[z,u] := by
      intro b h
      obtain ⟨bR,e⟩ := List.mem_filter.mp h
      have not : v∉Ju := by intro x; simpa [Ne.symm zneV,Ne.symm uvn] using Uin x
      exact Uin ((cover2Hits F cu (ZR vZ) bR e).resolve_left not)
    exact ((List.filter_sublist ..).nodup Rn).length_le_of_subset sub
  have allP (x : V) (xx : F.deg W x=8) (rr : F.deg R x≤2) : ∀ a∈P,F.adj x a=true := by
    have e := (PW.filter (F.adj x)).length_eq
    change F.deg (R++P) x=F.deg W x at e
    rw [F.deg_append,xx] at e
    intro a aP
    cases t : F.adj x a
    · have short : F.deg P x<P.length := List.length_filter_lt_length_iff_exists.mpr
        ⟨a,aP,by simp [t]⟩
      omega
    · rfl
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<P.length)
  have ua := allP u u8 uRcap a ha
  have va := allP v v8 vRcap a ha
  have no := tri u (RW (ZR uZ)) v (RW (ZR vZ)) a (pW ha) uv ua
  rw [no] at va
  contradiction

end EG617R9Work
#print axioms EG617R9Work.no57SameHub
