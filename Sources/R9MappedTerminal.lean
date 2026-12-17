import R9_Order26Defects

namespace EG617R9Work
open List EG617Core EG617Local EG617Small EG617R7Light EG617R9Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

structure TerminalIncidence {V : Type} [DecidableEq V] (L : Graph V) (N W : List V) : Prop where
  shellSize : N.length=9
  coreSize : W.length=16
  shellNodup : N.Nodup
  coreNodup : W.Nodup
  coreTriangle : EG617R7Light.TriangleFreeOn (complement L) W
  coreAlpha : (complement L).Bound W 8
  coreMaxDeg : ∀ u∈W,(complement L).deg W u≤8
  coreDensity : 112≤(complement L).edges2 W ∧ (complement L).edges2 W≤128
  shellFour : L.Bound N 3
  shellAlpha : (complement L).Bound N 7
  shellAtLeast : 16≤(complement L).edges2 N
  colAtMost : ∀ b∈W, 2*(L.deg N b:Int)+12≤(complement L).edges2 N
  subDensity : ∀ T : List V, T⊆W → T.Nodup → ∀ k : Nat,
    8*(2*(k:Int)*T.length-(k:Int)*(k+1)*9)≤(complement L).edges2 T
  row : ∀ a∈N,(complement L).deg N a≤L.deg W a
  col : ∀ b∈W,(complement L).deg W b≤L.deg N b+6
  rowPairCover : ∀ a∈N,∀ b∈N, (complement L).adj a b=true →
    L.Bound (L.outside W [a,b]) 1
  rowTripleCover : ∀ I : List V, I⊆N → L.Ind I → I.length=3 →
    L.outside W I=[]
  rowNoClique : ∀ a∈N,∀ Q : List V, Q⊆W.filter (L.adj a) → Clique L Q → Q.length=8 → False
  ledger : 2*L.cross N W≤(complement L).edges2 N+(complement L).edges2 W-90

variable {V : Type} [DecidableEq V]

theorem excludeRowTriple (L : Graph V) {S N W I : List V}
    (hN : N⊆S) (hW : W⊆S) (h3 : L.Bound S 3)
    (hI : I⊆N) (ind : L.Ind I) (hIl : I.length=3) :
    L.outside W I=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  have H := L.outside_mem.mp hu
  have nxt : u::I⊆S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact hW H.1
    · exact hN (hI e)
  have HI := h3 (u::I) nxt (L.ind_cons ind H.2.1 (fun z hz=>(L.symm u z).trans (H.2.2 z hz)))
  simp [hIl] at HI

theorem rowCannotContainClique (L : Graph V) {S N W Q : List V} {a : V}
    (hn : N⊆S) (hw : W⊆S) (ha : a∈N)
    (no9 : ∀ T : List V, T⊆S → Clique L T → T.length=9 → False)
    (hq : Q⊆W.filter (L.adj a)) (cl : Clique L Q) (hQ : Q.length=8) : False := by
  have na : a∉Q := by
    intro H
    have H' := (List.mem_filter.mp (hq H)).2
    rw [L.loopless] at H'
    contradiction
  have ss : a::Q⊆S := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact hn ha
    · exact hw (List.mem_filter.mp (hq e)).1
  apply no9 (a::Q) ss _ (by simp [hQ])
  refine ⟨List.nodup_cons.mpr ⟨na,cl.1⟩,?_⟩
  intro x hx y hy d
  rcases List.mem_cons.mp hx with rfl|e <;> rcases List.mem_cons.mp hy with rfl|f
  · exact False.elim (d rfl)
  · exact (List.mem_filter.mp (hq f)).2
  · exact (L.symm _ _).trans (List.mem_filter.mp (hq e)).2
  · exact cl.2 x e y f d

section Colour
variable {c : Fin 82→Fin 82→Fin 9}
  (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

include hb in
theorem mapTerminal26At (S : List (Fin 82)) (nd : S.Nodup) (len : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3) (no9 : ∀ T : List (Fin 82), T⊆S → Clique G T → T.length=9 → False)
    (cap : (colorGraph c hs i).edges2 S≤240)
    (x : Fin 82) (hx : x∈S) (x9 : (colorGraph c hs i).deg S x=9) :
    TerminalIncidence G (S.filter ((colorGraph c hs i).adj x)) ((colorGraph c hs i).outside S [x]) := by
  let L := G
  let M := complement L
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have Ns : N⊆S := (List.filter_sublist ..).subset
  have Ws : W⊆S := (List.filter_sublist ..).subset
  have Nn : N.Nodup := (List.filter_sublist ..).nodup nd
  have Wn : W.Nodup := (List.filter_sublist ..).nodup nd
  have Dis (a : Fin 82) (ha : a∈N) : a∉W := by
    intro A
    have q := (L.outside_mem.mp A).2.2 x (by simp)
    rw [(List.mem_filter.mp ha).2] at q
    contradiction
  have W2 : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have tr := trianglefree_complement_of_bound_two L W2
  have a8 := complement_bound8_of_no9 L (fun Q hQ=>no9 Q (fun _ q=>Ws (hQ q)))
  have d8 (a : Fin 82) (ha : a∈W) : M.deg W a≤8 :=
    a8 _ (List.filter_sublist ..).subset (triangle_neigh_ind M Wn tr ha)
  obtain ⟨n9,w16,c112,c128,rows,cols,_,_,_⟩ :=
    (order26_defect_pivot hs hb i S nd len h3 no9 cap).2 x hx x9
  change N.length=9 at n9
  change W.length=16 at w16
  have shell := no_nine_clique_bounds_neigh_complement L hx no9
  have noX : x∉N := by simp [N,L.loopless]
  have F := compl_edge_sum L Nn (show N.length=9 from n9)
  change L.edges2 N+M.edges2 N=72 at F
  have E₀ : L.edges2 (x::N)=18+L.edges2 N := by
    have H := degree_sum_bound_with_split L (x::N) N x (List.Perm.refl _)
    have D : L.deg (x::N) x=9 := by
      change ((x::N).filter (L.adj x)).length=9
      simp only [List.filter_cons,L.loopless,Bool.false_eq_true,ite_false]
      rw [List.filter_eq_self.mpr (fun z hz=>(List.mem_filter.mp hz).2),n9]
    rw [D] at H
    omega
  have shellCap : 16≤M.edges2 N := by
    have E₁ := colour_cap10 hs hb i (x::N) (List.nodup_cons.mpr ⟨noX,Nn⟩) (by simp [n9])
    change L.edges2 (x::N)≤74 at E₁
    omega
  refine ⟨n9,w16,Nn,Wn,tr,a8,d8,⟨c112,c128⟩,
    L.bound_mono h3 Ns,shell,shellCap,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hB
    have bx : b≠x := by
      intro q
      subst b
      exact (L.outside_mem.mp hB).2.1 (by simp)
    have bN : b∉N := fun T=>Dis b T hB
    have bn : b∉x::N := fun T=>(List.mem_cons.mp T).elim bx bN
    have cap11 := colour_cap11 hs hb i (b::x::N)
      (List.nodup_cons.mpr ⟨bn,List.nodup_cons.mpr ⟨noX,Nn⟩⟩) (by simp [n9])
    have bNot : L.adj b x=false := (L.symm _ _).trans ((L.outside_mem.mp hB).2.2 x (by simp))
    have D : L.deg (b::x::N) b=L.deg N b := by
      simp [Graph.deg,L.loopless,bNot]
    have eq := degree_sum_bound_with_split L (b::x::N) (x::N) b (List.Perm.refl _)
    rw [D,E₀] at eq
    change L.edges2 (b::x::N)≤78 at cap11
    change 2*(L.deg N b:Int)+12≤M.edges2 N
    omega
  · intro T _ Tn k
    have capT := colour_cap9 hs hb i T Tn k
    have eq := compl_edge_sum L Tn (rfl : T.length=T.length)
    change L.edges2 T+M.edges2 T=(T.length:Int)*((T.length:Int)-1) at eq
    change L.edges2 T≤_ at capT
    change _≤M.edges2 T
    omega
  · intro a ha
    have H := rows a ha
    change L.deg W a = M.deg N a+(L.deg S a-9) at H
    change M.deg N a≤L.deg W a
    omega
  · intro b hB
    have H := cols b hB
    change L.deg N b+6=M.deg W b+(L.deg S b-9) at H
    change M.deg W b≤L.deg N b+6
    omega
  · intro a ha b hB e
    exact (EG617R8Terminal.nonedge_rows_cover L S N W Ns Ws Dis h3 ha hB e).1
  · intro I
    exact excludeRowTriple L Ns Ws h3
  · intro a ha Q hq cl q8
    exact rowCannotContainClique L Ns Ws ha no9 hq cl q8
  · have hp := closed_neigh_perm L nd hx
    have ledger := degree_sum_bound_with_split L S (N++W) x hp
    rw [x9,cross_split] at ledger
    have F := compl_edge_sum L Nn (show N.length=9 from n9)
    have T := compl_edge_sum L Wn (show W.length=16 from w16)
    change L.edges2 N+M.edges2 N=72 at F
    change L.edges2 W+M.edges2 W=240 at T
    change L.edges2 S≤240 at cap
    change 2*L.cross N W≤M.edges2 N+M.edges2 W-90
    omega

include hb in
theorem mapTerminal26 (S : List (Fin 82)) (nd : S.Nodup) (len : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3) (no9 : ∀ T : List (Fin 82), T⊆S → Clique G T → T.length=9 → False)
    (cap : (colorGraph c hs i).edges2 S≤240) :
    ∃ x∈S, (colorGraph c hs i).deg S x=9 ∧ TerminalIncidence G (S.filter ((colorGraph c hs i).adj x)) ((colorGraph c hs i).outside S [x]) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,_,_,_,hx9,_,_⟩ :=
    order26_27_only_core16 hs hb i S nd len (Or.inl rfl) h3 no9 (by simpa using cap)
  have x9 : L.deg S x=9 := by change L.deg S x=26-17 at hx9; omega
  exact ⟨x,hx,x9,mapTerminal26At hs hb i S nd len h3 no9 cap x hx x9⟩

end Colour
end EG617R9Work

#print axioms EG617R9Work.mapTerminal26

#print axioms EG617R9Work.mapTerminal26At
