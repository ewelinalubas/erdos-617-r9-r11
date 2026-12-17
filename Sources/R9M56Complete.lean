import R9M56Hub

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W : List V}

theorem excludeM56 (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    (core56 : (complement G).edges2 W=112) : False := by
  obtain ⟨T,f,tp,f8,f11,fen,loc⟩ := mappedScalar56 C dis core56
  have cmp (a : V) (ha : a∈T) (b : V) (hb : b∈T) (e : (complement G).adj a b=true) :
      partnerCompatible (G.deg W a) (G.deg W b)=true :=
    colDegreeCompatibility C dis (tp.subset ha) (tp.subset hb) e
  have choices : f=8 ∨ f=9 ∨ f=10 ∨ f=11 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  · rw [scalar56f8] at loc
    exact List.not_mem_nil loc
  · rw [scalar56f9] at loc
    have byType :
        T.map (G.deg W)=[4,4,4,4,4,0,0,0,0] ∨
        T.map (G.deg W)=[6,6,2,2,2,2,0,0,0] := by simpa using loc
    rcases byType with a|a
    · exact supportFive C tp cmp (Or.inl a) (by omega)
    · exact supportTwoHubs C tp dis cmp (k:=4) a (Or.inl rfl) fen
  · rw [scalar56f10] at loc
    have byType :
        T.map (G.deg W)=[4,4,4,4,4,0,0,0,0] ∨
        T.map (G.deg W)=[4,4,4,4,4,1,0,0,0] ∨
        T.map (G.deg W)=[5,4,4,4,4,0,0,0,0] := by simpa using loc
    exact supportFive C tp cmp byType (by omega)
  · rw [scalar56f11] at loc
    have a : T.map (G.deg W)=[6,6,2,2,2,2,2,0,0] := by simpa using loc
    exact supportTwoHubs C tp dis cmp (k:=5) a (Or.inr rfl) fen

section Actual
variable {c : Fin 82→Fin 82→Fin 9}
  (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)

include hb in
theorem mapTerminal26Above56 (S : List (Fin 82)) (nd : S.Nodup) (len : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3)
    (no9 : ∀ T : List (Fin 82), T⊆S → Clique (colorGraph c hs i) T → T.length=9 → False)
    (cap : (colorGraph c hs i).edges2 S≤240) :
    let G := colorGraph c hs i
    ∃ x∈S, G.deg S x=9 ∧ TerminalIncidence G (S.filter (G.adj x)) (G.outside S [x]) ∧
      114≤(complement G).edges2 (G.outside S [x]) := by
  let G := colorGraph c hs i
  obtain ⟨x,hx,d,C⟩ := mapTerminal26 hs hb i S nd len h3 no9 cap
  have dis (a : Fin 82) (ha : a∈S.filter (G.adj x)) : a∉G.outside S [x] := by
    intro w
    have H := (G.outside_mem.mp w).2.2 x (by simp)
    rw [(List.mem_filter.mp ha).2] at H
    contradiction
  have low := C.coreDensity.1
  have parity := (complement G).edges2_even (G.outside S [x])
  have ex : (complement G).edges2 (G.outside S [x])≠112 :=
    fun eq=>excludeM56 C dis eq
  refine ⟨x,hx,d,C,?_⟩
  change 112≤(complement G).edges2 (G.outside S [x]) at low
  change 114≤(complement G).edges2 (G.outside S [x])
  omega
end Actual
end EG617R9Work

#print axioms EG617R9Work.excludeM56
#print axioms EG617R9Work.mapTerminal26Above56
