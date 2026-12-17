import LeanR11ChildContact

/-! Card II §6: the minimum-degree-eleven branch cannot occur. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
private theorem largest_clique_9_or_10 {S : List V} (no : NoK11 G S)
    (has9 : ∃ B : List V,B⊆S ∧ Clique G B ∧ 9≤B.length) :
    ∃ B : List V,B⊆S ∧ Clique G B ∧ 9≤B.length ∧
      ∀ C : List V,C⊆S → Clique G C → C.length≤B.length := by
  by_cases has10 : ∃ B : List V,B⊆S ∧ Clique G B ∧ B.length=10
  · obtain ⟨B,h,cl,len⟩ := has10
    refine ⟨B,h,cl,by omega,?_⟩
    intro C cS cc
    rw [len]
    exact clique_len_le10 G no cS cc
  · obtain ⟨B,h,cl,len⟩ := has9
    refine ⟨B,h,cl,len,?_⟩
    intro C cS cc
    have cle := clique_len_le10 G no cS cc
    have cneq : C.length≠10 := fun he => has10 ⟨C,cS,cc,he⟩
    omega

omit [DecidableEq V] in
private theorem missing_into_largest {S B : List V} (bS : B⊆S) (cl : Clique G B)
    (mx : ∀ C : List V,C⊆S → Clique G C → C.length≤B.length)
    {x : V} (hx : x∈S) (xn : x∉B) : ∃ y∈B,G.adj x y=false := by
  apply Classical.byContradiction
  intro absent
  have all (y : V) (hy : y∈B) : G.adj x y=true := by
    cases e : G.adj x y
    · exact False.elim (absent ⟨y,hy,e⟩)
    · rfl
  have cl' : Clique G (x::B) := by
    refine ⟨List.nodup_cons.mpr ⟨xn,cl.1⟩,?_⟩
    intro u hu v hv uv
    rcases List.mem_cons.mp hu with ux | hu'
    · subst u
      rcases List.mem_cons.mp hv with vx | hv'
      · exact False.elim (uv vx.symm)
      · exact all v hv'
    · rcases List.mem_cons.mp hv with vx | hv'
      · subst v
        exact (G.symm u x).trans (all u hu')
      · exact cl.2 u hu' v hv' uv
  have sub : x::B⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hx) (fun h => bS h)
  have impossible := mx (x::B) sub cl'
  simp only [List.length_cons] at impossible
  omega

theorem g33_impossible {S : List V} (hn : S.Nodup) (sL : S.length=33)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S) : False := by
  have no := noK11_of_k2_11 G k
  have reg := g33_regular G hn sL hB k tur
  obtain ⟨B,bS,cl,bl,mx⟩ := largest_clique_9_or_10 G no (g33_has_large_clique G hn sL hB k tur)
  let O := diff S B
  have on : O.Nodup := diff_nodup hn
  have os : O⊆S := diff_sub
  have split := diff_perm hn cl.1 bS
  have len := diff_len hn cl.1 bS
  change O.length+B.length=S.length at len
  have bmax := clique_len_le10 G no bS cl
  have outsideCap (x : V) (hx : x∈O) : G.deg B x≤3 := by
    have info := mem_diff.mp hx
    obtain ⟨y,hy,miss⟩ := missing_into_largest G bS cl mx info.1 info.2
    have h := contact_bound_from_missing G hn hB no cl bS info.1 hy info.2 miss
    rw [sL,reg x info.1,reg y (bS hy)] at h
    omega
  have dis {I : List V} (iO : I⊆O) (x : V) (hx : x∈B) : x∉I :=
    fun hi => (mem_diff.mp (iO hi)).2 hx
  have no2 : ¬G.Bound O 2 := fun hb => by
    have impossible := capTwo20_of_k2 G os on hb k tur
    omega
  obtain ⟨I,io,ind,il⟩ := ind_of_not_bound G no2
  have bLower := independent_triple_covers G hB bS (List.Subset.trans io os) ind il (dis io)
  have bUpper := G.cross_le_of_deg I B 3 (fun x hx => outsideCap x (io hx))
  rw [il] at bUpper
  have bl9 : B.length=9 := by omega
  have ol : O.length=24 := by omega
  have degExact (x : V) (hx : x∈O) : G.deg B x=3 := by
    let T := G.outside O [x]
    have tS : T⊆O := (List.filter_sublist ..).subset
    have tn : T.Nodup := (List.filter_sublist ..).nodup on
    have upper : G.deg O x ≤ 12 := by
      have hh := deg_mono G (x:=x) on os
      rw [reg x (os hx)] at hh
      exact hh
    have ht := (G.closed_perm O x).length_eq
    rw [List.length_append,G.closed_length on hx,ol] at ht
    change G.deg O x+1+T.length=24 at ht
    have nclique : ¬Clique G T := fun hc => by
      have impossible := mx T (List.Subset.trans tS os) hc
      omega
    have pair : ∃ y∈T,∃ z∈T,y≠z ∧ G.adj y z=false := by
      apply Classical.byContradiction
      intro noPair
      apply nclique
      refine ⟨tn,?_⟩
      intro y hy z hz yz
      cases h : G.adj y z
      · exact False.elim (noPair ⟨y,hy,z,hz,yz,h⟩)
      · rfl
    obtain ⟨y,hy,z,hz,yz,hynz⟩ := pair
    obtain ⟨hyO,hyx,hxy⟩ := G.outside_mem.mp hy
    obtain ⟨hzO,hzx,hxz⟩ := G.outside_mem.mp hz
    have hxy' : x ≠ y := fun e => hyx (by simp [e])
    have hxz' : x ≠ z := fun e => hzx (by simp [e])
    have tri := ind_triple G hxy' hxz' yz (hxy _ (by simp)) (hxz _ (by simp)) hynz
    have sub : [x,y,z]⊆O := by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hx
      · exact hyO
      · exact hzO
    have low := independent_triple_covers G hB bS (List.Subset.trans sub os) tri (by simp) (dis sub)
    rw [bl9,G.cross_cons,G.cross_cons,G.cross_cons,G.cross_nil_left] at low
    have bx := outsideCap x hx
    have by' := outsideCap y hyO
    have bz := outsideCap z hzO
    omega
  have high := G.cross_ge_of_deg O B 3 (fun x hx => Nat.le_of_eq (degExact x hx).symm)
  rw [ol] at high
  have low : G.cross B O≤36 := by
    have localBound (x : V) (hx : x∈B) : G.deg O x≤4 := by
      have eq := (split.filter (G.adj x)).length_eq
      change G.deg (O++B) x=G.deg S x at eq
      rw [G.deg_append,clique_deg_eq G cl hx,bl9,reg x (bS hx)] at eq
      omega
    have hh := G.cross_le_of_deg B O 4 localBound
    rw [bl9] at hh
    omega
  rw [G.cross_sym B O] at low
  omega

/-- This dispatch uses the actual ordinary child of the given degree-11
centre; the child's constraints are inherited from the same R45. -/
theorem r45_center11_impossible {S : List V} (hn : S.Nodup) (sL : S.length=45)
    (hB : G.Bound S 4) (k : K2_11 G S) (tur : Tur G 11 S)
    {v : V} (hv : v∈S) (degree : G.deg S v=11) : False := by
  let T := G.outside S [v]
  have ts : T⊆S := (List.filter_sublist ..).subset
  have tn : T.Nodup := (List.filter_sublist ..).nodup hn
  have tB : G.Bound T 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have l := (G.closed_perm S v).length_eq
  rw [List.length_append,G.closed_length hn hv,degree,sL] at l
  change 11+1+T.length=45 at l
  exact g33_impossible G tn (by omega) tB (k2_11_mono G k ts) (tur11_mono G tur ts)

end EG617R11

#print axioms EG617R11.g33_impossible
#print axioms EG617R11.r45_center11_impossible
