import Erdos617_R13_R16_Etap2

namespace EG617Local
open List EG617Core
variable {V : Type} [DecidableEq V] (G : Graph V)

def Clique (C : List V) : Prop :=
  C.Nodup ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true

theorem split_subset {H C : List V} (hH : H.Nodup) (hC : C.Nodup) (hs : C ⊆ H) :
    let F := H.filter (fun x => !C.contains x)
    F.Nodup ∧ F ⊆ H ∧ F.length + C.length = H.length ∧
      (∀ x ∈ F, x ∉ C) := by
  let F := H.filter (fun x => !C.contains x)
  have he := (Graph.subset_perm H C hH hC hs).length_eq
  simp only [List.length_append] at he
  exact ⟨(List.filter_sublist ..).nodup hH, (List.filter_sublist ..).subset, he,
    fun x hx => by simpa [F] using (List.mem_filter.mp hx).2⟩

omit [DecidableEq V] in
theorem count_dominated_le_cross (C I : List V) :
    ((C.filter (fun x => I.any (fun y => G.adj y x))).length : Int) ≤ G.cross I C := by
  induction I with
  | nil => simp [Graph.cross]
  | cons y I ih =>
    rw [G.cross_cons]
    have hUnion (f g : V → Bool) (C : List V) :
        (C.filter (fun x => f x || g x)).length ≤
          (C.filter f).length + (C.filter g).length := by
      induction C with
      | nil => simp
      | cons x C ihC =>
        cases h1 : f x <;> cases h2 : g x <;> simp [h1,h2] <;> omega
    have hu := hUnion (G.adj y) (fun x => I.any (fun z => G.adj z x)) C
    change ((C.filter (fun x => G.adj y x || I.any (fun z => G.adj z x))).length : Int) ≤ _
    unfold Graph.deg
    omega

/-- An induced r-clique cannot be contained in a core with a < r when every
    external point has at most one neighbor in the clique. -/
theorem no_core_clique_from_external {r a : Nat} {H C : List V}
    (hc : G.MinCore r H a) (ha : 1 ≤ a) (har : a < r)
    (hC : C.Nodup) (hCH : C ⊆ H) (hCr : C.length = r)
    (he : ∀ x ∈ H, x ∉ C → G.deg C x ≤ 1) : False := by
  let F := H.filter (fun x => !C.contains x)
  obtain ⟨hFn, hFH, hlen, hdis⟩ := split_subset hc.1 hC hCH
  change F.length + C.length = H.length at hlen
  have hHL := G.min_length hc
  have hFsmall : F.length < H.length := by omega
  obtain ⟨a', ha', hA⟩ := G.alpha_exists_of_bound F a (G.bound_mono hc.2.1.1 hFH)
  have hmin := G.min_bound hc hFn hFH hFsmall hA.1
  change F.length ≤ r*a' at hmin
  have hprod : r*a = r*(a-1)+r := by
    conv => lhs; rw [show a = (a-1)+1 by omega, Nat.mul_add, Nat.mul_one]
  have hfL : F.length = r*(a-1)+1 := by omega
  have hae : a' = a := by
    by_cases h : a' = a
    · exact h
    · have hmul := Nat.mul_le_mul_left r (show a' ≤ a-1 by omega)
      omega
  obtain ⟨I, hIF, hI, hIa⟩ := hA.2
  have hIH : I ⊆ H := fun _ hx => hFH (hIF hx)
  have hIC : ∀ x ∈ I, x ∉ C := fun x hx => hdis x (hIF hx)
  have hdeg : ∀ x ∈ I, G.deg C x ≤ 1 := fun x hx => he x (hIH hx) (hIC x hx)
  have hU := G.cross_le_of_deg I C 1 hdeg
  have hD := count_dominated_le_cross G C I
  have hp := (List.filter_append_perm (fun x => I.any (fun y => G.adj y x)) C).length_eq
  simp only [List.length_append, Int.natCast_one, Int.mul_one] at hU hp
  have hpos : 0 < (C.filter (fun x => !(I.any (fun y => G.adj y x)))).length := by omega
  obtain ⟨v, hv⟩ := List.length_pos_iff_exists_mem.mp hpos
  have hvC := (List.mem_filter.mp hv).1
  have hvN : ∀ x ∈ I, G.adj v x = false := by
    have hv' := (List.mem_filter.mp hv).2
    intro x hx
    by_cases hh : G.adj x v = false
    · exact (G.symm _ _).trans hh
    · have ht : G.adj x v = true := by cases h : G.adj x v <;> simp_all
      have ha' : I.any (fun y => G.adj y v) := List.any_eq_true.mpr ⟨x,hx,ht⟩
      simp [ha'] at hv'
  have hvnot : v ∉ I := fun hx => hIC v hx hvC
  have hCons := G.ind_cons hI hvnot hvN
  have hsub : v::I ⊆ H := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun h => h ▸ hCH hvC) (fun h => hIH h)
  have hu := hc.2.1.1 _ hsub hCons
  simp only [List.length_cons] at hu
  omega

section Coloring
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced r c)

include hb in
theorem all_colors_on_list {Q : List (Fin (r*r+1))} (hn : Q.Nodup)
    (hL : Q.length = r+1) (j : Fin r) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ c x y = j := by
  let f (z : Fin (r+1)) := Q[z.val]'(by omega)
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y he
    exact Fin.ext (hn.eq_of_getElem_eq _ _ he)
  obtain ⟨x,y,hxy,he⟩ := hb f hinj j
  exact ⟨f x, List.getElem_mem _, f y, List.getElem_mem _,
    fun h => hxy (hinj x y h), he⟩

include hb in
theorem clique_external_degree (i : Fin r) {C : List (Fin (r*r+1))}
    (hC : Clique (colorGraph c hs i) C) (hL : C.length = r)
    {v : Fin (r*r+1)} (hv : v ∉ C) :
    (colorGraph c hs i).deg C v ≤ 1 := by
  let J := (List.finRange r).erase i
  let D := C.filter (fun x => decide (c v x ≠ i))
  have hcolor : ∀ j ∈ J, ∃ x ∈ C, c v x = j := by
    intro j hj
    have hji : j ≠ i := fun h => (List.nodup_finRange r).not_mem_erase (h ▸ hj)
    obtain ⟨x,hx,y,hy,hxy,he⟩ := all_colors_on_list hb
      (List.nodup_cons.mpr ⟨hv,hC.1⟩) (by simp [hL]) j
    rcases List.mem_cons.mp hx with hx | hx <;>
      rcases List.mem_cons.mp hy with hy | hy
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact ⟨y,hy,hx ▸ he⟩
    · exact ⟨x,hx,(congrArg (fun z => c z x) hy.symm).trans ((hs y x).trans he)⟩
    · have hr := hC.2 x hx y hy hxy
      simp [colorGraph, hxy, he, hji] at hr
  have hsub : J ⊆ D.map (c v) := by
    intro j hj
    obtain ⟨x,hx,he⟩ := hcolor j hj
    have hn : j ≠ i := fun h => (List.nodup_finRange r).not_mem_erase (h ▸ hj)
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx,by simp [he,hn]⟩,he⟩
  have hn := (List.erase_sublist (a := i)).nodup (List.nodup_finRange r)
  have hlen := hn.length_le_of_subset hsub
  have hJ : J.length = r-1 := by
    simp [J, List.length_erase_of_mem (List.mem_finRange i)]
  have splitting : ((colorGraph c hs i).deg C v) + D.length = r := by
    have h := (List.filter_append_perm (fun x => decide (c v x = i)) C).length_eq
    simp only [List.length_append, hL] at h
    have h1 : C.filter ((colorGraph c hs i).adj v) =
        C.filter (fun x => decide (c v x = i)) := by
      apply List.filter_congr
      intro x hx
      have hne : v ≠ x := fun he => hv (he ▸ hx)
      simp [colorGraph,hne]
    have h2 : C.filter (fun x => !decide (c v x = i)) = D := by
      apply List.filter_congr
      intro x _
      simp
    unfold Graph.deg
    rw [h1, ← h2]
    exact h
  change J.length ≤ (D.map (c v)).length at hlen
  rw [hJ, List.length_map] at hlen
  omega

include hb in
theorem no_core_clique {i : Fin r} {H C : List (Fin (r*r+1))} {a : Nat}
    (hCore : (colorGraph c hs i).MinCore r H a) (ha : 1 ≤ a) (har : a < r)
    (hc : Clique (colorGraph c hs i) C) (hC : C ⊆ H) (hL : C.length = r) : False :=
  no_core_clique_from_external _ hCore ha har hc.1 hC hL
    (fun _ _ h => clique_external_degree hs hb i hc hL h)

#print axioms clique_external_degree
#print axioms no_core_clique
end Coloring

end EG617Local


namespace EG617Local
open List EG617Core
variable {V : Type} [DecidableEq V] (G : Graph V)

private theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hh := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega)
    simpa [Int.neg_mul_neg] using hh

private theorem absDeletion (r z n b e e' : Int)
    (he : z*(z-1) ≤ e-e') :
    e'-(2*r-1)*(n-z)+r*r*(b-1) + (z-r)*(z-r) ≤
      e-(2*r-1)*n+r*r*b := by grind

/-- Deleting a closed minimum-degree neighborhood decreases potential by
    at least the square of the difference of its size from r. -/
theorem drop_closed (r b : Nat) (S : List V) (hn : S.Nodup)
    {v : V} (hv : v ∈ S) (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x)
    (hb : 1 ≤ b) :
    let F := G.outside S [v]
    let t := (G.deg S v : Int)+1-r
    G.pot r F (b-1) + t*t ≤ G.pot r S b := by
  let C := G.closed S v
  let F := G.outside S [v]
  have hp := G.closed_perm S v
  have hz : C.length = G.deg S v+1 := G.closed_length hn hv
  have hmin' : ∀ x ∈ C, C.length-1 ≤ G.deg S x := by
    intro x hx
    have hh := hmin x (List.mem_filter.mp hx).1
    omega
  have hCpos : 0 < C.length := by omega
  have he := G.removed_closed_bound S C F hp hmin' hCpos
  have hL := hp.length_eq
  simp only [List.length_append] at hL
  change C.length + F.length = S.length at hL
  have hLI : (F.length : Int) = (S.length : Int)-(C.length : Int) := by omega
  have ht : (G.deg S v : Int)+1-(r : Int) = (C.length : Int)-r := by omega
  dsimp
  change G.pot r F (b-1) + _ ≤ _
  rw [ht]
  unfold Graph.pot
  rw [hLI, Int.ofNat_sub hb]
  exact absDeletion _ _ _ _ _ _ he

/-- A direct induction proves nonnegativity of the potential; no appeal to Turán. -/
theorem pot_nonneg (r b : Nat) (S : List V) (hn : S.Nodup) (hb : G.Bound S b) :
    0 ≤ G.pot r S b := by
  by_cases hne : S = []
  · subst S
    unfold Graph.pot Graph.edges2 Graph.cross
    simp
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  · obtain ⟨v,hv,hd⟩ := Graph.argmin_list (G.deg S) S hne
    let F := G.outside S [v]
    have hsub : [v] ⊆ S := by simpa using hv
    have hbl : 1 ≤ b := hb [v] hsub (G.ind_single v)
    have hF : F.Nodup := (List.filter_sublist ..).nodup hn
    have hfsmall : F.length < S.length :=
      G.outside_strict (by simp : v ∈ [v]) hsub
    have h1 := pot_nonneg r (b-1) F hF (G.outside_bound hb (G.ind_single v) hsub)
    have h2 := drop_closed G r b S hn hv hd hbl
    have h3 := square_nonnegative ((G.deg S v : Int)+1-r)
    dsimp at h2
    change 0 ≤ G.pot r S b
    change 0 ≤ G.pot r F (b-1) at h1
    change G.pot r F (b-1) + _ ≤ _ at h2
    omega
termination_by S.length

omit [DecidableEq V] in
theorem pot_degree_bound {b : Nat} {d : Int} {S : List V} {v : V}
    (hL : (S.length : Int) = 13*(b : Int)-d)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) :
    EG617.R13.degreeBound b d ((G.deg S v : Int)-12) ≤ G.pot 13 S b := by
  have he := G.cross_ge_of_deg S S (G.deg S v) hmin
  unfold EG617.R13.degreeBound Graph.pot Graph.edges2
  change _ ≤ G.cross S S - 25*(S.length : Int)+169*(b : Int)
  change 13*d+(13*(b : Int)-d)*((G.deg S v : Int)-12) ≤ _
  rw [← hL, Int.mul_sub]
  omega

omit [DecidableEq V] in
theorem pot_r13_parity {b : Nat} {d : Int} {S : List V}
    (hL : (S.length : Int) = 13*(b : Int)-d) :
    G.pot 13 S b % 2 = d % 2 := by
  have h := G.edges2_even S
  unfold Graph.pot
  omega

def GraphResidual (H : List V) (b : Nat) (d p : Int) : Prop :=
  ∃ F : List V, F.Nodup ∧ F ⊆ H ∧ (F.length : Int) = 13*(b : Int)-d ∧
    G.Bound F b ∧ G.pot 13 F b = p

/-- The outstanding manuscript inputs have their precise geometric types here.
    They are ordinary hypotheses, not axioms: a K13 exclusion, the 26-vertex
    threshold, and the two positive-cost deletion cases. -/
structure LocalInputs (H : List V) : Prop where
  no13 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 13 → False
  no26 : ∀ C : List V, C.Nodup → C ⊆ H → G.Bound C 2 → C.length = 26 → False
  cost0 : ∀ (F : List V) (b : Nat) (d : Int) (v : V),
    F.Nodup → F ⊆ H → (F.length : Int) = 13*(b : Int)-d → G.Bound F b →
    v ∈ F → (∀ x ∈ F, G.deg F v ≤ G.deg F x) → G.deg F v = 12 →
    24-2*d + G.pot 13 (G.outside F [v]) (b-1) ≤ G.pot 13 F b
  cost1 : ∀ (F : List V) (b : Nat) (d : Int) (v : V),
    F.Nodup → F ⊆ H → (F.length : Int) = 13*(b : Int)-d → G.Bound F b →
    v ∈ F → (∀ x ∈ F, G.deg F v ≤ G.deg F x) → G.deg F v = 13 → -1 ≤ d →
    41-4*d + G.pot 13 (G.outside F [v]) (b-1) ≤ G.pot 13 F b

omit [DecidableEq V] in
theorem bound_one_clique {F : List V} (hn : F.Nodup) (hb : G.Bound F 1) : Clique G F := by
  refine ⟨hn, ?_⟩
  intro x hx y hy hxy
  by_cases h : G.adj x y = true
  · exact h
  · have hf : G.adj x y = false := by cases hh : G.adj x y <;> simp_all
    have hI : G.Ind [x,y] := G.ind_cons (G.ind_single y) (by simpa using hxy)
      (by simpa using hf)
    have hs : [x,y] ⊆ F := by simpa using And.intro hx hy
    have hh := hb _ hs hI
    simp at hh

theorem residual_of_graph {H : List V} {a : Nat} (hc : G.MinCore 13 H a)
    (inputs : LocalInputs G H) :
    ∀ b d p, GraphResidual G H b d p → EG617.R13.Residual b d p := by
  apply EG617.R13.of_residual_system (GraphResidual G H)
  · intro b d p h _
    obtain ⟨F, hFn, hFH, hL, hB, hP⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hb,rfl⟩
      subst b
      exact inputs.no13 F hFH (bound_one_clique G hFn hB) (by omega)
    · rw [← hP]
      exact pot_nonneg G 13 b F hFn hB
    · rw [← hP]
      exact pot_r13_parity G hL
  · intro b d p h hb hd
    obtain ⟨F, hFn, hFH, hL, hB, hP⟩ := h
    have hno : ¬ (b+1=2 ∧ d=0) := by
      rintro ⟨h,rfl⟩
      exact inputs.no26 F hFn hFH (h ▸ hB) (by omega)
    refine ⟨hno, hP ▸ pot_r13_parity G hL, ?_⟩
    have hn0 : F ≠ [] := by intro hf; simp [hf] at hL; omega
    obtain ⟨v,hv,hmin⟩ := Graph.argmin_list (G.deg F) F hn0
    let t : Int := (G.deg F v : Int)-12
    have hp := pot_degree_bound G hL hmin
    have hp' : EG617.R13.degreeBound (b+1) d t ≤ p := hP ▸ hp
    by_cases hhi : 2 ≤ t
    · left
      have hnon : 0 ≤ 13*((b+1 : Nat) : Int)-d := by omega
      have hh := Int.mul_le_mul_of_nonneg_left hhi hnon
      change 13*d+(13*((b+1 : Nat) : Int)-d)*2 ≤ p
      change 13*d+(13*((b+1 : Nat) : Int)-d)*t ≤ p at hp'
      omega
    · right
      let F' := G.outside F [v]
      let q := G.pot 13 F' b
      have hsub : [v] ⊆ F := by simpa using hv
      have hh := G.min_outside hc hFn hFH hB (G.ind_single v) hsub
        (by simp : v ∈ [v])
      have hh' : F'.length ≤ 13*b := by simpa [F'] using hh
      have hper := (G.closed_perm F v).length_eq
      have hcl := G.closed_length hFn hv
      simp only [List.length_append] at hper
      have hlen : (F'.length : Int) = 13*(b : Int)-(d+t) := by
        change ((G.outside F [v]).length : Int) = _
        dsimp [t]
        omega
      have htlow : -d ≤ t := by omega
      have hdh : -1 ≤ d := by omega
      have hn : F'.Nodup := (List.filter_sublist ..).nodup hFn
      have hF' : F' ⊆ H := fun _ hx => hFH (G.outside_mem.mp hx).1
      have hB' : G.Bound F' b := by
        simpa [F'] using G.outside_bound hB (G.ind_single v) hsub
      refine ⟨t,q, htlow, by omega,hp', ?_, F', hn,hF',hlen,hB',rfl⟩
      by_cases hneg : t < 0
      · have hx := drop_closed G 13 (b+1) F hFn hv hmin (by omega)
        dsimp at hx
        have hcast : ((G.deg F v : Int)+1-13) = t := by dsimp [t]; omega
        rw [hcast] at hx
        simp only [EG617.R13.cost, hneg, ite_true]
        change t*t + G.pot 13 F' b ≤ p
        change G.pot 13 F' b + t*t ≤ G.pot 13 F (b+1) at hx
        omega
      · by_cases hz : t = 0
        · have hz' : G.deg F v = 12 := by dsimp [t] at hz; omega
          have hx := inputs.cost0 F (b+1) d v hFn hFH hL hB hv hmin hz'
          rw [Nat.add_sub_cancel, hP] at hx
          simp [EG617.R13.cost, hz, q, F'] at ⊢
          exact hx
        · have h1 : G.deg F v = 13 := by dsimp [t] at *; omega
          have hx := inputs.cost1 F (b+1) d v hFn hFH hL hB hv hmin h1 hdh
          rw [Nat.add_sub_cancel, hP] at hx
          simp only [EG617.R13.cost, hneg, hz, ite_false]
          exact hx

theorem core13_large_impossible {H : List V} {a : Nat} (hc : G.MinCore 13 H a)
    (inputs : LocalInputs G H) (hlo : 7 ≤ a) (hhi : a ≤ 12)
    (hp : G.pot 13 H a ≤ 157) : False := by
  have hsize := G.min_length hc
  have hL : (H.length : Int) = 13*(a : Int)-(-1) := by
    simp
    exact_mod_cast hsize
  have hr := residual_of_graph G hc inputs a (-1) _ ⟨H,hc.1,
    fun _ h => h,hL,hc.2.1.1,rfl⟩
  exact EG617.R13.large_cores_excluded a _ hlo hhi hp hr

#print axioms drop_closed
#print axioms pot_nonneg
#print axioms residual_of_graph
#print axioms core13_large_impossible

end EG617Local

namespace EG617Local
open List EG617Core
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The cut bound PRZ, with ordered-edge counts. U is any part of the removed
    neighborhood C. The size of C is one more than the minimum degree. -/
theorem cut_cost {S C F U : List V} (hp : C++F ~ S) (hn : C.Nodup)
    (hu : U.Nodup) (hs : U ⊆ C)
    (hm : ∀ x ∈ C, C.length-1 ≤ G.deg S x) (hC : 0 < C.length) :
    2*G.cross U F + G.edges2 U - (U.length : Int)*((U.length : Int)-1) ≤
      G.edges2 S - G.edges2 F - (C.length : Int)*((C.length : Int)-1) := by
  let W := C.filter (fun x => !U.contains x)
  have hWP : W++U ~ C := Graph.subset_perm C U hn hu hs
  have hWS : W ⊆ C := (List.filter_sublist ..).subset
  have hlen := hWP.length_eq
  simp only [List.length_append] at hlen
  change W.length+U.length = C.length at hlen
  have hlenI : (C.length : Int) = (W.length : Int)+U.length := by omega
  have hdeg := G.cross_ge_of_deg W S (C.length-1) (fun x hx => hm x (hWS hx))
  have hnat : ((C.length-1 : Nat) : Int) = (C.length : Int)-1 := by omega
  rw [hnat] at hdeg
  have hU := G.cross_self_bound W
  have h1 := G.removed_exact S C F hp
  have h2 : G.cross C S = G.edges2 C + G.cross C F := by
    unfold Graph.edges2
    rw [G.cross_sym C S, ← G.cross_perm_left hp C, G.cross_sym (C++F) C,
      G.cross_append_right]
  have h3 : G.cross C F = G.cross W F + G.cross U F := by
    rw [← G.cross_perm_left hWP F, G.cross_append_left]
  have h4 : G.edges2 C = G.edges2 W + 2*G.cross W U + G.edges2 U := by
    rw [← G.edges2_perm hWP]
    unfold Graph.edges2
    simp only [Graph.cross_append_left, Graph.cross_append_right]
    rw [G.cross_sym U W]
    omega
  have h5 : G.cross W S = G.edges2 W + G.cross W U + G.cross W F := by
    rw [G.cross_sym W S, ← G.cross_perm_left hp W, G.cross_sym (C++F) W,
      G.cross_append_right, G.cross_sym W C, ← G.cross_perm_left hWP W,
      G.cross_append_left, G.cross_sym U W]
    rfl
  have hpol : 2*((W.length : Int)*((C.length : Int)-1)) -
        (W.length : Int)*((W.length : Int)-1) =
      (C.length : Int)*((C.length : Int)-1) -
        (U.length : Int)*((U.length : Int)-1) := by
    rw [hlenI]
    grind
  omega

/-- MIN-F yields the required number of cross-neighbors outside the deleted
    closed neighborhood, without demanding disjoint neighborhoods. -/
theorem cut_domination {r a b : Nat} {H S C F I : List V}
    (hc : G.MinCore r H a) (hs : S.Nodup) (hSH : S ⊆ H) (hB : G.Bound S b)
    (hp : C++F ~ S) (hIC : I ⊆ C) (hi : G.Ind I) (hn : I ≠ []) :
    (F.length : Int)-r*(b-I.length : Nat) ≤ G.cross I F := by
  cases I with
  | nil => exact False.elim (hn rfl)
  | cons v I =>
    let J := v::I
    let D := F.filter (fun x => !(J.any fun y => G.adj y x))
    have hCF : (C++F).Nodup := hp.nodup_iff.mpr hs
    have hF : F.Nodup := (List.nodup_append.mp hCF).2.1
    have hdis : ∀ x ∈ F, x ∉ C := fun x hx hx' =>
      (List.nodup_append.mp hCF).2.2 x hx' x hx rfl
    have hJS : J ⊆ S := fun x hx => hp.mem_iff.mp
      (List.mem_append.mpr (Or.inl (hIC hx)))
    have hDS : D ⊆ G.outside S J := by
      intro x hx
      obtain ⟨hxF,hx0⟩ := List.mem_filter.mp hx
      refine G.outside_mem.mpr ⟨hp.mem_iff.mp (List.mem_append.mpr (Or.inr hxF)),
        fun hh => hdis x hxF (hIC hh), ?_⟩
      intro y hy
      by_cases h : G.adj y x = false
      · exact h
      · have ht : G.adj y x = true := by cases h' : G.adj y x <;> simp_all
        have h' : J.any (fun y => G.adj y x) :=
          List.any_eq_true.mpr ⟨y,hy,ht⟩
        simp [h'] at hx0
    have hDN : D.Nodup := (List.filter_sublist ..).nodup hF
    have hDL := hDN.length_le_of_subset hDS
    have hh := G.min_outside hc hs hSH hB hi hJS (by change v ∈ v::I; simp)
    change (G.outside S J).length ≤ r*(b-J.length) at hh
    have hdom := count_dominated_le_cross G F J
    have hlen := (List.filter_append_perm (fun x => J.any (fun y => G.adj y x)) F).length_eq
    simp only [List.length_append] at hlen
    change (F.filter (fun x => J.any (fun y => G.adj y x))).length + D.length = F.length at hlen
    change (F.length : Int)-r*(b-J.length : Nat) ≤ G.cross J F
    omega

theorem cost_zero_from_no13 {H S : List V} {a b : Nat} {d : Int} {v : V}
    (hc : G.MinCore 13 H a)
    (no13 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 13 → False)
    (hs : S.Nodup) (hSH : S ⊆ H) (hL : (S.length : Int) = 13*(b : Int)-d)
    (hB : G.Bound S b) (hv : v ∈ S)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hm : G.deg S v = 12) :
    24-2*d + G.pot 13 (G.outside S [v]) (b-1) ≤ G.pot 13 S b := by
  classical
  let C := G.closed S v
  let F := G.outside S [v]
  have hCL : C.length = 13 := by
    change (G.closed S v).length = 13
    rw [G.closed_length hs hv, hm]
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hs
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hp : C++F ~ S := G.closed_perm S v
  have Hmiss : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.adj x y = false := by
    apply Classical.byContradiction
    intro hn
    apply no13 C (fun _ hx => hSH (hCS hx)) ⟨hCN, ?_⟩ hCL
    intro x hx y hy hxy
    cases h : G.adj x y
    · exact False.elim (hn ⟨x,hx,y,hy,hxy,h⟩)
    · rfl
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := Hmiss
  have hind : G.Ind [x,y] := G.ind_cons (G.ind_single y) (by simpa using hxy)
    (by simpa using hgap)
  have hui : [x,y] ⊆ C := by simpa using And.intro hx hy
  have hmin' : ∀ w ∈ C, C.length-1 ≤ G.deg S w := by
    intro w hw
    have hh := hmin w (hCS hw)
    omega
  have hcost := cut_cost G hp hCN hind.1 hui hmin' (by omega)
  have hdom := cut_domination G hc hs hSH hB hp hui hind (by simp)
  have hflen := hp.length_eq
  simp only [List.length_append] at hflen
  change C.length+F.length=S.length at hflen
  have hb : 2 ≤ b := by
    have hh := hB [x,y] (fun _ hz => hCS (hui hz)) hind
    simpa using hh
  have hcast : ((b-1 : Nat) : Int) = (b : Int)-1 := by omega
  have hcast2 : ((b-2 : Nat) : Int) = (b : Int)-2 := by omega
  simp only [List.length_cons, List.length_nil] at hcost hdom
  change (F.length : Int)-13*((b-2 : Nat) : Int) ≤ G.cross [x,y] F at hdom
  rw [hcast2] at hdom
  have hfE : G.edges2 [x,y] = 0 := by
    simp [Graph.edges2, Graph.cross, Graph.deg, G.loopless, hgap, (G.symm y x).trans hgap]
  rw [hCL, hfE] at hcost
  change 24-2*d + G.pot 13 F (b-1) ≤ G.pot 13 S b
  unfold Graph.pot
  rw [hcast]
  omega

#print axioms cut_cost
#print axioms cut_domination
#print axioms cost_zero_from_no13

end EG617Local

namespace EG617Local
open List EG617Core
variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
theorem ind_pair {x y : V} (hne : x ≠ y) (hf : G.adj x y = false) :
    G.Ind [x,y] :=
  G.ind_cons (G.ind_single y) (by simpa using hne) (by simpa using hf)

omit [DecidableEq V] in
theorem ind_triple {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : G.adj x y = false) (hy : G.adj x z = false) (hz : G.adj y z = false) :
    G.Ind [x,y,z] := by
  apply G.ind_cons (ind_pair G hyz hz)
  · simp [hxy,hxz]
  · intro w hw
    simp at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact hy

omit [DecidableEq V] in
theorem edges2_ind {I : List V} (hi : G.Ind I) : G.edges2 I = 0 := by
  have hd : ∀ x ∈ I, G.deg I x ≤ 0 := by
    intro x hx
    unfold Graph.deg
    apply Nat.le_of_eq
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    simp [hi.2 x hx y hy]
  have h := G.cross_le_of_deg I I 0 hd
  have h' := G.cross_nonneg I I
  unfold Graph.edges2
  omega

omit [DecidableEq V] in
theorem has_gap {C : List V} (h : ¬Clique G C) (hn : C.Nodup) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.adj x y = false := by
  apply Classical.byContradiction
  intro hh
  apply h
  refine ⟨hn, ?_⟩
  intro x hx y hy hxy
  cases hg : G.adj x y
  · exact False.elim (hh ⟨x,hx,y,hy,hxy,hg⟩)
  · rfl

theorem cost_one_from_no13 {H S : List V} {a b : Nat} {d : Int} {v : V}
    (hc : G.MinCore 13 H a)
    (no13 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 13 → False)
    (hs : S.Nodup) (hSH : S ⊆ H) (hL : (S.length : Int) = 13*(b : Int)-d)
    (hB : G.Bound S b) (hv : v ∈ S)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hm : G.deg S v = 13)
    (hd : -1 ≤ d) :
    41-4*d + G.pot 13 (G.outside S [v]) (b-1) ≤ G.pot 13 S b := by
  classical
  let C := G.closed S v
  let F := G.outside S [v]
  have hCL : C.length = 14 := by
    change (G.closed S v).length = 14
    rw [G.closed_length hs hv, hm]
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hs
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hCH : C ⊆ H := fun _ h => hSH (hCS h)
  have hp : C++F ~ S := G.closed_perm S v
  have hmin' : ∀ w ∈ C, C.length-1 ≤ G.deg S w := by
    intro w hw
    have hh := hmin w (hCS hw)
    omega
  have hflen := hp.length_eq
  simp only [List.length_append] at hflen
  have hCLpos : 0 < C.length := by omega
  by_cases htri : ∃ I : List V, I ⊆ C ∧ I.length = 3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := htri
    have hb : 3 ≤ b := by
      have hh := hB I (fun _ hz => hCS (hIC hz)) hInd
      omega
    have hcst := cut_cost G hp hCN hInd.1 hIC hmin' hCLpos
    have hd0 := cut_domination G hc hs hSH hB hp hIC hInd
      (by intro h; simp [h] at hIL)
    rw [hCL, hIL, edges2_ind G hInd] at hcst
    rw [hIL, Int.ofNat_sub hb] at hd0
    change 41-4*d + G.pot 13 F (b-1) ≤ G.pot 13 S b
    unfold Graph.pot
    rw [Int.ofNat_sub (show 1 ≤ b by omega)]
    omega
  · have hnot : ¬ Clique G C := by
      intro h
      exact no13 (C.erase v) (fun _ hx => hCH (List.erase_sublist.subset hx))
        ⟨List.erase_sublist.nodup hCN, fun x hx y hy => h.2 x (List.erase_sublist.subset hx)
          y (List.erase_sublist.subset hy)⟩ (by
            have hev : v ∈ C := by simp [C,Graph.closed,hv]
            rw [List.length_erase_of_mem hev,hCL])
    obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hnot hCN
    have hag (z : V) (hz : z ∈ C) :
        ∃ u ∈ C, ∃ w ∈ C, u ≠ z ∧ w ≠ z ∧ u ≠ w ∧ G.adj u w = false := by
      have hn : (C.erase z).Nodup := List.erase_sublist.nodup hCN
      have hno : ¬Clique G (C.erase z) := fun h =>
        no13 _ (fun _ hh => hCH (List.erase_sublist.subset hh)) h (by
          rw [List.length_erase_of_mem hz, hCL])
      obtain ⟨u,hu,w,hw,huw,hg⟩ := has_gap G hno hn
      have huz : u ≠ z := fun h => hCN.not_mem_erase (h ▸ hu)
      have hwz : w ≠ z := fun h => hCN.not_mem_erase (h ▸ hw)
      exact ⟨u,List.erase_sublist.subset hu,w,List.erase_sublist.subset hw,huz,hwz,huw,hg⟩
    have disjointPair : ∃ x' y' z w : V,
        [x',y',z,w].Nodup ∧ [x',y',z,w] ⊆ C ∧
        G.adj x' y' = false ∧ G.adj z w = false := by
      obtain ⟨u,hu,w,hw,hux,hwx,huw,hg⟩ := hag x hx
      by_cases hUy : u = y
      · subst u
        obtain ⟨s,hS,t,hT,hsy,hty,hst,hg'⟩ := hag y hy
        by_cases hsx : s = x
        · subst s
          have htw : t ≠ w := by
            intro hh
            subst t
            apply htri
            exact ⟨[x,y,w],by simpa using And.intro hx (And.intro hy hw),rfl,
              ind_triple G hxy (Ne.symm hwx) huw hgap hg' hg⟩
          exact ⟨x,t,y,w,by simp [hst,hxy,Ne.symm hwx,hty,htw,huw],
            by simpa using And.intro hx (And.intro hT (And.intro hy hw)),hg',hg⟩
        · by_cases htx : t = x
          · subst t
            have hsw : s ≠ w := by
              intro hh
              subst s
              apply htri
              exact ⟨[x,y,w],by simpa using And.intro hx (And.intro hy hw),rfl,
                ind_triple G hxy (Ne.symm hwx) huw hgap
                  ((G.symm _ _).trans hg') hg⟩
            exact ⟨x,s,y,w,by simp [Ne.symm hst,hxy,Ne.symm hwx,hsy,hsw,huw],
              by simpa using And.intro hx (And.intro hS (And.intro hy hw)),
              (G.symm _ _).trans hg',hg⟩
          · exact ⟨x,y,s,t,by simp [hxy,Ne.symm hsx,Ne.symm htx,Ne.symm hsy,Ne.symm hty,hst],
              by simpa using And.intro hx (And.intro hy (And.intro hS hT)),hgap,hg'⟩
      · by_cases hWy : w = y
        · subst w
          obtain ⟨s,hS,t,hT,hsy,hty,hst,hg'⟩ := hag y hy
          by_cases hsx : s = x
          · subst s
            have htu : t ≠ u := by
              intro hh
              subst t
              apply htri
              exact ⟨[x,y,u],by simpa using And.intro hx (And.intro hy hu),rfl,
                ind_triple G hxy (Ne.symm hux) (Ne.symm huw) hgap hg'
                  ((G.symm _ _).trans hg)⟩
            exact ⟨x,t,y,u,by simp [hst,hxy,Ne.symm hux,hty,htu,Ne.symm huw],
              by simpa using And.intro hx (And.intro hT (And.intro hy hu)),hg',
              (G.symm _ _).trans hg⟩
          · by_cases htx : t = x
            · subst t
              have hsu : s ≠ u := by
                intro hh
                subst s
                apply htri
                exact ⟨[x,y,u],by simpa using And.intro hx (And.intro hy hu),rfl,
                  ind_triple G hxy (Ne.symm hux) (Ne.symm huw) hgap
                    ((G.symm _ _).trans hg') ((G.symm _ _).trans hg)⟩
              exact ⟨x,s,y,u,by simp [Ne.symm hst,hxy,Ne.symm hux,hsy,hsu,Ne.symm huw],
                by simpa using And.intro hx (And.intro hS (And.intro hy hu)),
                (G.symm _ _).trans hg',(G.symm _ _).trans hg⟩
            · exact ⟨x,y,s,t,by simp [hxy,Ne.symm hsx,Ne.symm htx,Ne.symm hsy,Ne.symm hty,hst],
                by simpa using And.intro hx (And.intro hy (And.intro hS hT)),hgap,hg'⟩
        · exact ⟨x,y,u,w,by simp [hxy,Ne.symm hux,Ne.symm hwx,Ne.symm hUy,Ne.symm hWy,huw],
            by simpa using And.intro hx (And.intro hy (And.intro hu hw)),hgap,hg⟩
    obtain ⟨p,q,z,w,hU,hUC,hpq,hzw⟩ := disjointPair
    have hxC : p ∈ C ∧ q ∈ C ∧ z ∈ C ∧ w ∈ C := by simpa using hUC
    have hneq : p ≠ q ∧ p ≠ z ∧ p ≠ w ∧ q ≠ z ∧ q ≠ w ∧ z ≠ w := by
      simp at hU
      grind
    have hI : G.Ind [p,q] := ind_pair G hneq.1 hpq
    have hJ : G.Ind [z,w] := ind_pair G hneq.2.2.2.2.2 hzw
    have hIC : [p,q] ⊆ C := by simpa using And.intro hxC.1 hxC.2.1
    have hJC : [z,w] ⊆ C := by simpa using And.intro hxC.2.2.1 hxC.2.2.2
    have hb : 2 ≤ b := by
      have hh := hB [p,q] (fun _ hz => hCS (hIC hz)) hI
      simpa using hh
    have hDz := cut_domination G hc hs hSH hB hp hIC hI (by simp)
    have hDw := cut_domination G hc hs hSH hB hp hJC hJ (by simp)
    have hcut := cut_cost G hp hCN hU hUC hmin' hCLpos
    have haud (u : V) (hu : u ∈ C) (hpu : p ≠ u) (hqu : q ≠ u) :
        1 ≤ G.deg [p,q] u := by
      by_cases hx : G.adj u p = true
      · simp [Graph.deg,hx]
      · by_cases hy : G.adj u q = true
        · cases h : G.adj u p <;> simp [Graph.deg,hy,h]
        · have hx' : G.adj u p = false := by cases h : G.adj u p <;> simp_all
          have hy' : G.adj u q = false := by cases h : G.adj u q <;> simp_all
          exfalso
          apply htri
          refine ⟨[p,q,u], ?_, rfl, ind_triple G hneq.1 hpu hqu hpq
            ((G.symm _ _).trans hx') ((G.symm _ _).trans hy')⟩
          simpa using And.intro hxC.1 (And.intro hxC.2.1 hu)
    have hzwpq := G.cross_ge_of_deg [z,w] [p,q] 1 (by
      intro u h
      simp at h
      rcases h with h | h
      · rw [h]; exact haud z hxC.2.2.1 hneq.2.1 hneq.2.2.2.1
      · rw [h]; exact haud w hxC.2.2.2 hneq.2.2.1 hneq.2.2.2.2.1)
    have hquad : 4 ≤ G.edges2 [p,q,z,w] := by
      change 4 ≤ G.edges2 ([p,q]++[z,w])
      unfold Graph.edges2
      simp only [Graph.cross_append_left, Graph.cross_append_right]
      rw [G.cross_sym [p,q] [z,w]]
      have hb₁ := G.cross_nonneg [p,q] [p,q]
      have hb₂ := G.cross_nonneg [z,w] [z,w]
      simp at hzwpq
      omega
    have hcross : G.cross [p,q,z,w] F = G.cross [p,q] F+G.cross [z,w] F :=
      G.cross_append_left [p,q] [z,w] F
    simp only [List.length_cons, List.length_nil] at hcut hDz hDw
    rw [hCL,hcross] at hcut
    rw [Int.ofNat_sub hb] at hDz hDw
    change 41-4*d + G.pot 13 F (b-1) ≤ G.pot 13 S b
    unfold Graph.pot
    rw [Int.ofNat_sub (show 1 ≤ b by omega)]
    omega

#print axioms cost_one_from_no13

end EG617Local

namespace EG617Local
open List EG617Core
variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c)
    {i : Fin 13} {H : List (Fin 170)} {a : Nat}

include hb in
theorem local_inputs_of_no26
    (hc : (colorGraph c hs i).MinCore 13 H a) (ha : 1 ≤ a) (har : a < 13)
    (no26 : ∀ C : List (Fin 170), C.Nodup → C ⊆ H →
      (colorGraph c hs i).Bound C 2 → C.length = 26 → False) :
    LocalInputs (colorGraph c hs i) H := by
  let G := colorGraph c hs i
  have hn : ∀ C : List (Fin 170), C ⊆ H → Clique G C → C.length = 13 → False :=
    fun C hC hK hL => no_core_clique hs hb hc ha har hK hC hL
  exact ⟨hn, no26, fun _ _ _ _ => cost_zero_from_no13 G hc hn,
    fun _ _ _ _ => cost_one_from_no13 G hc hn⟩

include hb in
theorem graph_exclusion_7_to_12
    (hc : (colorGraph c hs i).MinCore 13 H a) (ha : 7 ≤ a) (har : a ≤ 12)
    (hP : (colorGraph c hs i).pot 13 H a ≤ 157)
    (no26 : ∀ C : List (Fin 170), C.Nodup → C ⊆ H →
      (colorGraph c hs i).Bound C 2 → C.length = 26 → False) : False :=
  core13_large_impossible _ hc (local_inputs_of_no26 hs hb hc
    (by omega) (by omega) no26) ha har hP

theorem no_core_a2_of_no26 {V : Type} [DecidableEq V] (G : Graph V)
    {H : List V} (hc : G.MinCore 13 H 2)
    (no26 : ∀ C : List V, C.Nodup → C ⊆ H → G.Bound C 2 → C.length = 26 → False) :
    False := by
  have he := G.min_length hc
  cases H with
  | nil => simp at he
  | cons v S =>
    have hsub : S ⊆ v::S := fun _ h => List.mem_cons_of_mem _ h
    exact no26 S (List.nodup_cons.mp hc.1).2 hsub (G.bound_mono hc.2.1.1 hsub) (by
      simp only [List.length_cons] at he
      omega)

#print axioms local_inputs_of_no26
#print axioms graph_exclusion_7_to_12
#print axioms no_core_a2_of_no26

end EG617Local

namespace EG617Local
open List EG617Core
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- A vertex cover can be built with at most one vertex per edge. -/
theorem edges_ge_size_minus_bound (S : List V) (b : Nat) (hn : S.Nodup)
    (hb : G.Bound S b) : 2*((S.length : Int)-b) ≤ G.edges2 S := by
  by_cases he : ∃ v ∈ S, 1 ≤ G.deg S v
  · obtain ⟨v,hv,hd⟩ := he
    let F := S.erase v
    have hsub : F ⊆ S := List.erase_sublist.subset
    have hlen : F.length = S.length-1 := List.length_erase_of_mem hv
    have hsmall : F.length < S.length := by have := List.length_pos_of_mem hv; omega
    have hr := edges_ge_size_minus_bound F b (List.erase_sublist.nodup hn)
      (G.bound_mono hb hsub)
    have hrem := G.removed_vertex S F v (List.perm_cons_erase hv).symm
    omega
  · have hi : G.Ind S := by
      refine ⟨hn, ?_⟩
      intro x hx y hy
      by_cases h : G.adj x y = false
      · exact h
      · have ht : G.adj x y = true := by cases hh : G.adj x y <;> simp_all
        have hpos : 1 ≤ G.deg S x := (List.length_pos_iff_exists_mem.mpr
          ⟨y,List.mem_filter.mpr ⟨hy,ht⟩⟩)
        exact False.elim (he ⟨x,hx,hpos⟩)
    have hh := hb S (fun _ hx => hx) hi
    have hnon := G.cross_nonneg S S
    unfold Graph.edges2
    omega
termination_by S.length

def opposite : Graph V where
  adj x y := decide (x ≠ y) && !G.adj x y
  symm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h, G.symm x y]
  loopless x := by simp

theorem complement_degree {S : List V} (hn : S.Nodup) {v : V} (hv : v ∈ S) :
    G.deg S v + (opposite G).deg S v = S.length-1 := by
  let T := S.erase v
  have hp := (List.perm_cons_erase hv).symm
  have hnT : v ∉ T := hn.not_mem_erase
  have hcomp : T.filter ((opposite G).adj v) = T.filter (fun x => !G.adj v x) := by
    apply List.filter_congr
    intro x hx
    have hne : v ≠ x := fun h => hnT (h ▸ hx)
    simp [opposite,hne]
  have h1 : G.deg S v = (T.filter (G.adj v)).length := by
    have h := (hp.filter (G.adj v)).length_eq
    simpa [Graph.deg,G.loopless] using h.symm
  have h2 : (opposite G).deg S v = (T.filter (fun x => !G.adj v x)).length := by
    have h := (hp.filter ((opposite G).adj v)).length_eq
    rw [← hcomp]
    simpa [Graph.deg,(opposite G).loopless] using h.symm
  rw [h1,h2]
  have h := (List.filter_append_perm (G.adj v) T).length_eq
  simp only [List.length_append] at h
  exact h.trans (List.length_erase_of_mem hv)

theorem complement_edges {S : List V} (hn : S.Nodup) :
    G.edges2 S + (opposite G).edges2 S = (S.length : Int)*((S.length : Int)-1) := by
  by_cases h : S = []
  · simp [h,Graph.edges2,Graph.cross]
  · have hpos : 0 < S.length := List.length_pos_iff.mpr h
    change sumOn (fun x => (G.deg S x : Int)) S +
      sumOn (fun x => ((opposite G).deg S x : Int)) S = _
    rw [← sumOn_add]
    have he : sumOn (fun x => (G.deg S x : Int) + ((opposite G).deg S x : Int)) S =
        sumOn (fun _ => (S.length : Int)-1) S := by
      apply sumOn_eq_of_mem
      intro x hx
      have he := complement_degree G hn hx
      omega
    rw [he]
    have hh (S : List V) (k : Int) : sumOn (fun _ => k) S = (S.length : Int)*k := by
      induction S with
      | nil => simp [sumOn]
      | cons x S ih =>
        change k + sumOn (fun _ => k) S = _
        rw [ih]
        simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul, Int.one_mul]
        omega
    exact hh S _

theorem color26_edges_le {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c)
    (i : Fin 13) {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length = 26) :
    (colorGraph c hs i).edges2 S ≤ 338 := by
  let J := (List.finRange 13).erase i
  let e (j : Fin 13) := (colorGraph c hs j).edges2 S
  have hJ : J.length = 12 := by simp [J, List.length_erase_of_mem (List.mem_finRange i)]
  have he : ∀ j ∈ J, 26 ≤ e j := by
    intro j _
    have h := edges_ge_size_minus_bound (colorGraph c hs j) S 13 hn
      (balanced_bounds hs hb j S)
    rw [hL] at h
    exact h
  have hl := sumOn_ge e J 26 he
  rw [hJ] at hl
  have hp := (List.perm_cons_erase (List.mem_finRange i)).map e
  have sumperm (A B : List Int) (h : A ~ B) : A.sum = B.sum := by
    induction h with
    | nil => rfl
    | cons x h ih => simp only [List.sum_cons,ih]
    | swap x y S => simp only [List.sum_cons]; omega
    | trans _ _ h h' => exact h.trans h'
  have hsum : sumOn e (List.finRange 13) = e i + sumOn e J := sumperm _ _ hp
  have htot := colors_partition c hs S
  rw [complete_edges 170 S hn,hL] at htot
  change sumOn e _ = _ at htot
  rw [hsum] at htot
  change e i ≤ _
  omega


def TriangleFreeOn (L : Graph V) (S : List V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, L.adj x y = true → L.adj x z = true →
    L.adj y z = true → False

omit [DecidableEq V] in
theorem trianglefree_neighbor_ind (L : Graph V) {S : List V} (hn : S.Nodup)
    (ht : TriangleFreeOn L S) {x : V} (hx : x ∈ S) :
    L.Ind (S.filter (L.adj x)) := by
  refine ⟨(List.filter_sublist ..).nodup hn, ?_⟩
  intro u hu v hv
  obtain ⟨huS,hxu⟩ := List.mem_filter.mp hu
  obtain ⟨hvS,hxv⟩ := List.mem_filter.mp hv
  cases h : L.adj u v
  · rfl
  · exact False.elim (ht x hx u huS v hvS hxu hxv h)

omit [DecidableEq V] in
theorem trianglefree_disjoint_degrees (L : Graph V) {S T : List V} (hn : T.Nodup)
    (ht : TriangleFreeOn L S) (hTS : T ⊆ S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (he : L.adj x y = true) :
    L.deg T x + L.deg T y ≤ T.length := by
  let A := T.filter (L.adj x)
  let B := T.filter (L.adj y)
  have hnAB : (A++B).Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup hn,
      (List.filter_sublist ..).nodup hn, ?_⟩
    intro u hu v hv huv
    subst v
    obtain ⟨huT,hxu⟩ := List.mem_filter.mp hu
    have hyu := (List.mem_filter.mp hv).2
    exact ht x hx y hy u (hTS huT) he hxu hyu
  have hsub : A++B ⊆ T := by
    intro v hv
    exact (List.mem_append.mp hv).elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
  have hh := hnAB.length_le_of_subset hsub
  change A.length+B.length ≤ T.length
  simpa only [List.length_append] using hh

/-- A special proof of the 26-vertex case, avoiding a shortest odd cycle.
    Neighborhoods of an edge have 12+12 points and leave exactly two
    vertices. One of those vertices misses an entire neighborhood. -/
theorem trianglefree_reg26 (L : Graph V) {S : List V} (hn : S.Nodup)
    (hL : S.length = 26) (ht : TriangleFreeOn L S)
    (hd : ∀ x ∈ S, L.deg S x = 12) :
    ∃ I : List V, I ⊆ S ∧ L.Ind I ∧ I.length = 13 := by
  have hpos : 0 < S.length := by omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hpos
  let A := S.filter (L.adj x)
  have hAL : A.length = 12 := hd x hx
  obtain ⟨y,hyA⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
  obtain ⟨hy,hxy⟩ := List.mem_filter.mp hyA
  let B := S.filter (L.adj y)
  have hBL : B.length = 12 := hd y hy
  have hA : L.Ind A := trianglefree_neighbor_ind L hn ht hx
  have hB : L.Ind B := trianglefree_neighbor_ind L hn ht hy
  have hab : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,by
    intro z hz z' hz' he
    subst z'
    exact ht x hx y hy z (List.mem_filter.mp hz).1 hxy
      (List.mem_filter.mp hz).2 (List.mem_filter.mp hz').2⟩
  have hAB : A++B ⊆ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
  let D := S.filter fun z => !(A++B).contains z
  have hp := Graph.subset_perm S (A++B) hn hab hAB
  have hDL := hp.length_eq
  simp only [List.length_append] at hDL
  have hD : D.length = 2 := by
    change D.length + (A.length+B.length) = S.length at hDL
    omega
  obtain ⟨w,hwD⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < D.length)
  have hwS := (List.mem_filter.mp hwD).1
  have hwAB : w ∉ A++B := by simpa using (List.mem_filter.mp hwD).2
  have degs (z : V) (hz : z ∈ S) :
      L.deg S z = L.deg A z + L.deg B z + L.deg D z := by
    have hh := (hp.filter (L.adj z)).length_eq
    change (List.filter (L.adj z) (D++(A++B))).length = _ at hh
    simp only [List.filter_append,List.length_append] at hh
    unfold Graph.deg
    omega
  have degD (z : V) : L.deg D z ≤ 2 := by
    have h := List.length_filter_le (L.adj z) D
    unfold Graph.deg
    omega
  have zero_deg (T : List V) (hi : L.Ind T) {z : V} (hz : z ∈ T) :
      L.deg T z = 0 := by
    unfold Graph.deg
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u hu
    simp [hi.2 z hz u hu]
  have no_both : L.deg A w = 0 ∨ L.deg B w = 0 := by
    by_cases hwa : L.deg A w = 0
    · exact Or.inl hwa
    by_cases hwb : L.deg B w = 0
    · exact Or.inr hwb
    exfalso
    obtain ⟨p,hpA⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (A.filter (L.adj w)).length from by exact Nat.pos_of_ne_zero hwa)
    obtain ⟨q,hqB⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (B.filter (L.adj w)).length from by exact Nat.pos_of_ne_zero hwb)
    obtain ⟨hp0,hwp⟩ := List.mem_filter.mp hpA
    obtain ⟨hq0,hwq⟩ := List.mem_filter.mp hqB
    have hpS := (List.mem_filter.mp hp0).1
    have hqS := (List.mem_filter.mp hq0).1
    have hpa := zero_deg A hA hp0
    have hqb := zero_deg B hB hq0
    have hsa := trianglefree_disjoint_degrees L hA.1 ht (List.filter_sublist ..).subset hwS hqS hwq
    have hsb := trianglefree_disjoint_degrees L hB.1 ht (List.filter_sublist ..).subset hwS hpS hwp
    have hpDeg := degs p hpS
    have hqDeg := degs q hqS
    have hwDeg := degs w hwS
    have h1 := degD p
    have h2 := degD q
    have h3 := degD w
    have h4 := hd p hpS
    have h5 := hd q hqS
    have h6 := hd w hwS
    omega
  have build (T : List V) (hsub : T ⊆ S) (hh : T.length = 12)
      (hi : L.Ind T) (hnot : w ∉ T) (hz : L.deg T w = 0) :
      ∃ I : List V, I ⊆ S ∧ L.Ind I ∧ I.length = 13 := by
    have hf := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz)
    refine ⟨w::T, ?_, L.ind_cons hi hnot (fun z hz => by simpa using hf z hz),
      by simp [hh]⟩
    intro z hz
    exact (List.mem_cons.mp hz).elim (fun h => h ▸ hwS) (fun h => hsub h)
  rcases no_both with h | h
  · exact build A (List.filter_sublist ..).subset hAL hA
      (fun hh => hwAB (List.mem_append.mpr (Or.inl hh))) h
  · exact build B (List.filter_sublist ..).subset hBL hB
      (fun hh => hwAB (List.mem_append.mpr (Or.inr hh))) h

theorem no26_of_balanced {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c)
    (i : Fin 13) {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length = 26)
    (hB : (colorGraph c hs i).Bound S 2)
    (no13 : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 13 → False) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  have hTF : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have split (p q : Fin 170) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxyn,hxy0⟩ := split x y hxy
    obtain ⟨hxzn,hxz0⟩ := split x z hxz
    obtain ⟨hyzn,hyz0⟩ := split y z hyz
    have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
    have hh := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
    simp at hh
  have oppToClique {I : List (Fin 170)} (hi : L.Ind I) : Clique G I := by
    refine ⟨hi.1, ?_⟩
    intro x hx y hy hxy
    have h := hi.2 x hx y hy
    simpa [L,opposite,hxy] using h
  have upper : ∀ v ∈ S, L.deg S v ≤ 12 := by
    intro v hv
    by_cases h : L.deg S v ≤ 12
    · exact h
    · let N := S.filter (L.adj v)
      let I := N.take 13
      have hN : L.Ind N := trianglefree_neighbor_ind L hn hTF hv
      have hsub : I ⊆ N := (List.take_sublist ..).subset
      have hIN : I.Nodup := (List.take_sublist ..).nodup hN.1
      have hI : L.Ind I := ⟨hIN, fun x hx y hy => hN.2 x (hsub hx) y (hsub hy)⟩
      have hIL : I.length = 13 := by
        change (N.take 13).length = 13
        rw [List.length_take, Nat.min_eq_left]
        change 13 ≤ L.deg S v
        omega
      exact False.elim (no13 I (fun _ hx => (List.mem_filter.mp (hsub hx)).1)
        (oppToClique hI) hIL)
  have hedge := color26_edges_le hs hb i hn hL
  change G.edges2 S ≤ 338 at hedge
  have hecomp := complement_edges G hn
  rw [hL] at hecomp
  have heL : 312 ≤ L.edges2 S := by change 312 ≤ (opposite G).edges2 S; omega
  have regular : ∀ x ∈ S, L.deg S x = 12 := by
    intro x hx
    let T := S.erase x
    have hsT : T ⊆ S := List.erase_sublist.subset
    have htL : T.length = 25 := by rw [show T = S.erase x by rfl, List.length_erase_of_mem hx,hL]
    have hcalc := L.cross_perm_left (List.perm_cons_erase hx) S
    rw [L.cross_cons] at hcalc
    change L.edges2 S = (L.deg S x : Int)+L.cross T S at hcalc
    have hu := L.cross_le_of_deg T S 12 (fun z hz => upper z (hsT hz))
    rw [htL] at hu
    have hh := upper x hx
    omega
  obtain ⟨I,hIS,hI,hIL⟩ := trianglefree_reg26 L hn hL hTF regular
  exact no13 I hIS (oppToClique hI) hIL

theorem graph_exclusion_7_to_12_unconditional {i : Fin 13} {H : List (Fin 170)} {a : Nat}
    {c : Fin 170 → Fin 170 → Fin 13} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 13 c)
    (hc : (colorGraph c hs i).MinCore 13 H a) (ha : 7 ≤ a) (har : a ≤ 12)
    (hP : (colorGraph c hs i).pot 13 H a ≤ 157) : False :=
  graph_exclusion_7_to_12 hs hb hc ha har hP
    (fun S hn hsub hB hL => no26_of_balanced hs hb i hn hL hB
      (fun I hI hK hIL => no_core_clique hs hb hc (by omega) (by omega)
        hK (fun _ hx => hsub (hI hx)) hIL))

theorem core13_remaining {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) :
    ∃ (i : Fin 13) (H : List (Fin 170)) (a : Nat),
      (a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 13) ∧
        (colorGraph c hs i).MinCore 13 H a ∧ H.length = 13*a+1 ∧
          (colorGraph c hs i).pot 13 H a ≤ 157 := by
  obtain ⟨i,H,a,hhi,hC,hL,_,hP⟩ := core_of_balanced (by decide : 0 < 13) hs hb
  have ha := core_alpha_ge_two (by decide : 2 ≤ 13) hs hb i hC
  change (colorGraph c hs i).pot 13 H a ≤ 157 at hP
  have h2 : a ≠ 2 := by
    intro he
    subst a
    refine no_core_a2_of_no26 _ hC (fun T hT hTH hB hL => ?_)
    exact no26_of_balanced hs hb i hT hL hB (fun C hCT hK hCL =>
      no_core_clique hs hb hC (by decide) (by decide) hK (fun _ hx => hTH (hCT hx)) hCL)
  have hlarge : ¬ (7 ≤ a ∧ a ≤ 12) := fun h =>
    graph_exclusion_7_to_12_unconditional hs hb hC h.1 h.2 hP
  refine ⟨i,H,a,by omega,hC,hL,hP⟩

theorem core13_two_main_branches {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c)
    {i : Fin 13} {H : List (Fin 170)} {a : Nat}
    (hc : (colorGraph c hs i).MinCore 13 H a) (ha : a = 5 ∨ a = 6)
    (hP : (colorGraph c hs i).pot 13 H a ≤ 157) :
    (if a = 5 then 119 else 145) ≤ (colorGraph c hs i).pot 13 H a ∧
      ∃ v ∈ H, ((colorGraph c hs i).deg H v = 13 ∨ (colorGraph c hs i).deg H v = 14) ∧
        ∀ x ∈ H, (colorGraph c hs i).deg H v ≤ (colorGraph c hs i).deg H x := by
  let G := colorGraph c hs i
  have hno : ∀ C : List (Fin 170), C.Nodup → C ⊆ H → G.Bound C 2 →
      C.length = 26 → False := by
    intro C hn hCH hB hL
    exact no26_of_balanced hs hb i hn hL hB (fun D hDC hK hDL =>
      no_core_clique hs hb hc (by omega) (by omega) hK
        (fun _ hx => hCH (hDC hx)) hDL)
  have hIn := local_inputs_of_no26 hs hb hc (by omega) (by omega) hno
  have hL := G.min_length hc
  have hLI : (H.length : Int) = 13*(a : Int)-(-1) := by
    simp
    exact_mod_cast hL
  have hR := residual_of_graph G hc hIn a (-1) _ ⟨H,hc.1,
    fun _ h => h,hLI,hc.2.1.1,rfl⟩
  have hne : H ≠ [] := by intro hf; simp [hf] at hL
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hge := G.min_degree hc hv
  have hl := G.cross_ge_of_deg H H (G.deg H v) hm
  change (H.length : Int)*(G.deg H v : Int) ≤ G.edges2 H at hl
  change G.pot 13 H a ≤ 157 at hP
  unfold Graph.pot at hP
  have hmax : G.deg H v ≤ 14 := by
    by_cases h : G.deg H v ≤ 14
    · exact h
    · have hprod := Int.mul_le_mul_of_nonneg_left (show 15 ≤ (G.deg H v : Int)
        by omega) (show (0:Int) ≤ H.length by omega)
      rcases ha with h5 | h6
      · have ht : H.length = 66 := by omega
        rw [ht, h5] at hP
        rw [ht] at hprod
        rw [ht] at hl
        omega
      · have ht : H.length = 79 := by omega
        rw [ht, h6] at hP
        rw [ht] at hprod
        rw [ht] at hl
        omega
  refine ⟨?_,v,hv,by change G.deg H v = 13 ∨ G.deg H v = 14; omega,hm⟩
  rcases ha with h5 | h6
  · subst a
    exact EG617.R13.core66_lower _ hR
  · subst a
    exact EG617.R13.core79_lower _ hR

#print axioms core13_two_main_branches
#print axioms core13_remaining
#print axioms trianglefree_reg26
#print axioms no26_of_balanced
#print axioms graph_exclusion_7_to_12_unconditional
end EG617Local
