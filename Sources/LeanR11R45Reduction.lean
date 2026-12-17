import LeanR11CapTwo

/-! The inherited K2 constraint and exact minimum-degree alternatives
for the 45-point remainder in card II §§4.1–4.3. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
/-- The single and paired contact caps to a near 11-clique, both from
TUR in the very same graph. -/
theorem near11_contact_caps {S B : List V} (tur : Tur G 11 S)
    (bN : B.Nodup) (bS : B⊆S) (bL : B.length=11) (bE : 106≤G.edges2 B) :
    (∀ x∈S,x∉B → G.deg B x≤3) ∧
    ∀ x∈S,∀ y∈S,x∉B → y∉B → x≠y → G.deg B x+G.deg B y≤5 := by
  constructor
  · intro x hx xn
    have nd : (x::B).Nodup := List.nodup_cons.mpr ⟨xn,bN⟩
    have s : x::B⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hx) (fun h => bS h)
    have cap := tur (x::B) nd s 1
    rw [List.length_cons,bL] at cap
    change G.edges2 (x::B)≤112 at cap
    have rem := G.removed_vertex (x::B) B x (List.Perm.refl _)
    have degEq : G.deg (x::B) x=G.deg B x := by simp [Graph.deg,G.loopless]
    rw [degEq] at rem
    omega
  · intro x hx y hy xn yn xy
    have lN : ([x,y] : List V).Nodup := by simp [xy]
    have nd : ([x,y]++B).Nodup := List.nodup_append.mpr
      ⟨lN,bN,fun a ha b hb eq => by
        subst b
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl
        · exact xn hb
        · exact yn hb⟩
    have sub : [x,y]++B⊆S := by
      refine List.append_subset.mpr ⟨?_,bS⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have cap := tur ([x,y]++B) nd sub 1
    rw [List.length_append,bL] at cap
    change G.edges2 ([x,y]++B)≤116 at cap
    have split := edges2_partition G (List.Perm.refl ([x,y]++B))
    have z := G.cross_nonneg [x,y] [x,y]
    change 0≤G.edges2 [x,y] at z
    rw [G.cross_cons,G.cross_cons,G.cross_nil_left] at split
    omega

omit [DecidableEq V] in
/-- Independent lists of exact length follow from failure of an independence cap. -/
theorem ind_of_not_bound {S : List V} {k : Nat} (h : ¬ G.Bound S k) :
    ∃ I : List V,I⊆S ∧ G.Ind I ∧ I.length=k+1 := by
  apply Classical.byContradiction
  intro no
  apply h
  intro I hIS hI
  by_cases small : I.length≤k
  · exact small
  · let T := I.take (k+1)
    have sub : T<+I := List.take_sublist ..
    have len : T.length=k+1 := by
      simp [T,List.length_take,Nat.min_eq_left (show k+1≤I.length by omega)]
    exact False.elim (no ⟨T,fun _ ht => hIS (sub.subset ht),
      ⟨sub.nodup hI.1,fun x hx y hy => hI.2 x (sub.subset hx) y (sub.subset hy)⟩,len⟩)

/-- Card II §4.1: a near K11, together with a 4-set independent in its
34-point complement, gives an independent 5-set. -/
theorem r45_k2 {S : List V} (hn : S.Nodup) (sL : S.length=45)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) : K2_11 G S := by
  intro B bn bs bl
  by_cases ok : G.edges2 B≤104
  · exact ok
  · exfalso
    have even := G.edges2_even B
    have bE : 106≤G.edges2 B := by omega
    obtain ⟨one,two⟩ := near11_contact_caps G tur bn bs bl bE
    let O := diff S B
    have on : O.Nodup := diff_nodup hn
    have os : O⊆S := diff_sub
    have oL : O.length=34 := by
      have hh := diff_len hn bn bs
      change O.length+B.length=S.length at hh
      omega
    have notthree : ¬ G.Bound O 3 := fun cap =>
      no34_three G on oL cap (noK11_mono G no os) (tur11_mono G tur os)
    obtain ⟨I,io,hI,iL⟩ := ind_of_not_bound G notthree
    have iS : I⊆S := List.Subset.trans io os
    have antib (x : V) (hx : x∈I) : x∉B := (mem_diff.mp (io hx)).2
    have cross : G.cross I B≤9 := by
      by_cases exists3 : ∃ x∈I,G.deg B x=3
      · obtain ⟨x,hx,hx3⟩ := exists3
        let T := I.erase x
        have tl : T.length=3 := by simp [T,List.length_erase_of_mem hx,iL]
        have tsub : T⊆I := List.erase_sublist.subset
        have bound (y : V) (hy : y∈T) : G.deg B y≤2 := by
          have neq : x≠y := by
            intro eq
            subst y
            exact (List.Nodup.not_mem_erase hI.1) hy
          have h := two x (iS hx) y (iS (tsub hy)) (antib x hx) (antib y (tsub hy)) neq
          omega
        have rest := G.cross_le_of_deg T B 2 bound
        rw [tl] at rest
        have eq := G.cross_perm_left (List.perm_cons_erase hx).symm B
        rw [G.cross_cons,hx3] at eq
        change (3 : Int)+G.cross T B=G.cross I B at eq
        omega
      · have rest := G.cross_le_of_deg I B 2 (fun x hx => by
          have h := one x (iS hx) (antib x hx)
          have hn : G.deg B x≠3 := fun eq => exists3 ⟨x,hx,eq⟩
          omega)
        rw [iL] at rest
        omega
    have zdis (x : V) (hx : x∈B) : x∉I := fun hy => antib x hy hx
    have available := EG617R14F41.outside_shore_lower G zdis
    have pos : 0<(G.outside B I).length := by rw [bl] at available; omega
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
    obtain ⟨hxB,hxN,hxI⟩ := G.outside_mem.mp hx
    have ind := G.ind_cons hI hxN (fun y hy => (G.symm x y).trans (hxI y hy))
    have ss : x::I⊆S := fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ bs hxB) (fun h => iS h)
    have impossible := hB (x::I) ss ind
    simp [iL] at impossible

/-- Card II §4.3 holds on the actual R45 using the order-34 obstruction.
The resulting min-degree split uses only the target budget 286. -/
theorem r45_minimum_degree {S : List V} (hn : S.Nodup) (sL : S.length=45)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) (hE : G.edges2 S≤572) :
    ∃ x∈S,(∀ y∈S,G.deg S x≤G.deg S y) ∧ (G.deg S x=11 ∨ G.deg S x=12) := by
  have min (x : V) (hx : x∈S) : 11≤G.deg S x := by
    let A := G.outside S [x]
    have aS : A⊆S := (List.filter_sublist ..).subset
    have an : A.Nodup := (List.filter_sublist ..).nodup hn
    have ab : G.Bound A 3 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
    have small := capThree33_of_noK11 G an ab (noK11_mono G no aS) (tur11_mono G tur aS)
    have size := (G.closed_perm S x).length_eq
    rw [List.length_append,G.closed_length hn hx,sL] at size
    change G.deg S x+1+A.length=45 at size
    omega
  have hne := List.length_pos_iff.mp (by omega : 0<S.length)
  obtain ⟨x,hx,hMin⟩ := Graph.argmin_list (G.deg S) S hne
  have low := min x hx
  have sum := G.cross_ge_of_deg S S (G.deg S x) hMin
  rw [sL] at sum
  change (45:Int)*G.deg S x≤G.edges2 S at sum
  exact ⟨x,hx,hMin,by omega⟩

end EG617R11

#print axioms EG617R11.r45_k2
#print axioms EG617R11.r45_minimum_degree
