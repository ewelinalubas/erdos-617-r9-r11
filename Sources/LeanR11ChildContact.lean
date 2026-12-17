import LeanR11SmallChildren

/-! Pair and triple contact bounds shared by the two actual cap-three children. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
theorem clique_len_le10 {S A : List V} (no : NoK11 G S)
    (aS : A⊆S) (cl : Clique G A) : A.length≤10 := by
  by_cases short : A.length≤10
  · exact short
  · let Q := A.take 11
    have qsub : Q<+A := List.take_sublist ..
    exact False.elim (no Q (fun _ hx => aS (qsub.subset hx))
      ⟨qsub.nodup cl.1,fun x hx y hy => cl.2 x (qsub.subset hx) y (qsub.subset hy)⟩
      (by simp [Q,List.length_take,Nat.min_eq_left (show 11≤A.length by omega)]))

/-- The antineighbours of an independent pair in a cap-three graph form a
clique, hence have at most ten vertices if K11 is forbidden. -/
theorem outside_pair_at_most10 {S : List V} (hn : S.Nodup) (hB : G.Bound S 3)
    (no : NoK11 G S) {x y : V} (hx : x∈S) (hy : y∈S)
    (xy : x≠y) (notAdj : G.adj x y=false) : (G.outside S [x,y]).length≤10 := by
  let A := G.outside S [x,y]
  have sub : A⊆S := (List.filter_sublist ..).subset
  have ab : G.Bound A 1 :=
    G.outside_bound hB (ind_pair G xy notAdj) (by simp [hx,hy])
  exact clique_len_le10 G no sub (bound_one_clique G ((List.filter_sublist ..).nodup hn) ab)

/-- II (25) before substituting the size and the degree bounds. Every
neighbour of x in B is a common neighbour of x and a nonneighbour y∈B. -/
theorem contact_bound_from_missing {S B : List V} (hn : S.Nodup) (hB : G.Bound S 3)
    (no : NoK11 G S) (cl : Clique G B) (bS : B⊆S)
    {x y : V} (hx : x∈S) (hy : y∈B) (xn : x∉B) (hxy : G.adj x y=false) :
    S.length+G.deg B x≤12+G.deg S x+G.deg S y := by
  have xy : x≠y := fun e => xn (e.symm ▸ hy)
  have lim := outside_pair_at_most10 G hn hB no hx (bS hy) xy hxy
  have eq := EG617R13Finish.outside_pair_common G hn hx (bS hy) xy hxy
  have incl : B.filter (G.adj x)⊆S.filter (fun z => G.adj x z && G.adj y z) := by
    intro z hz
    obtain ⟨hzB,axz⟩ := List.mem_filter.mp hz
    have yz : y≠z := by
      intro h
      subst z
      rw [hxy] at axz
      contradiction
    exact List.mem_filter.mpr ⟨bS hzB,by rw [axz, cl.2 y hy z hzB yz]; rfl⟩
  have sz := ((List.filter_sublist ..).nodup cl.1).length_le_of_subset incl
  change G.deg B x≤_ at sz
  omega

/-- II (28): an actual independent triple must hit all of B. -/
theorem independent_triple_covers {S B I : List V} (hB : G.Bound S 3)
    (bS : B⊆S) (iS : I⊆S) (hI : G.Ind I) (iL : I.length=3)
    (dis : ∀ x∈B,x∉I) : (B.length : Int)≤G.cross I B := by
  have low := EG617R14F41.outside_shore_lower G dis
  have empty : (G.outside B I).length=0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(G.outside B I).length)
    obtain ⟨zb,zi,zn⟩ := G.outside_mem.mp hz
    have ss : z::I⊆S := fun _ h => (List.mem_cons.mp h).elim
      (fun e => e ▸ bS zb) (fun h => iS h)
    have impossible := hB (z::I) ss (G.ind_cons hI zi (fun x hx => (G.symm z x).trans (zn x hx)))
    simp [iL] at impossible
  omega

end EG617R11

#print axioms EG617R11.contact_bound_from_missing
#print axioms EG617R11.independent_triple_covers
