import R10HHCenter
import R10HHLocalGate

namespace EG617R10
open List EG617Core EG617Local EG617Small
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Independent transversal for a list of mutually disjoint anticomplete
blocks, using fixed nonempty allowed lists within the blocks. -/
theorem hh_transversal (Bs : List (List V)) (allowed : V→Prop)
    (dis : Bs.Pairwise (fun A B => ∀ x∈A,∀ y∈B,x≠y ∧ G.adj x y=false))
    (ok : ∀ X∈Bs,∃ x∈X,allowed x) :
    ∃ I : List V, G.Ind I ∧ I.length=Bs.length ∧
      ∀ x∈I,(∃ B∈Bs,x∈B) ∧ allowed x := by
  induction Bs with
  | nil => exact ⟨[],by simp [Graph.Ind],rfl,by simp⟩
  | cons B Bs ih =>
    obtain ⟨x,xb,xa⟩ := ok B (by simp)
    obtain ⟨I,ii,il,im⟩ := ih (List.pairwise_cons.mp dis).2
      (fun X x=>ok X (List.mem_cons_of_mem _ x))
    have R (y : V) (yi : y∈I) : x≠y ∧ G.adj x y=false := by
      obtain ⟨⟨Y,ym,yy⟩,_⟩ := im y yi
      exact (List.pairwise_cons.mp dis).1 Y ym x xb y yy
    refine ⟨x::I,G.ind_cons ii (fun h=>(R x h).1 rfl) (fun y hy=>(R y hy).2),by simp [il],?_⟩
    intro y yy
    rcases List.mem_cons.mp yy with rfl|yy
    · exact ⟨⟨B,by simp,xb⟩,xa⟩
    · obtain ⟨⟨Y,ym,hY⟩,Y'⟩ := im y yy
      exact ⟨⟨Y,List.mem_cons_of_mem _ ym,hY⟩,Y'⟩

theorem hh_spare_triple {X I : List V} (xl : X.length=3)
    (il : I.length≤2) (miss : ∀ u∈I,u∉X ∧ G.deg X u≤1) :
    ∃ x∈X,x∉I ∧ ∀ u∈I,G.adj x u=false := by
  have E := G.cross_le_of_deg I X 1 (fun u uu=>(miss u uu).2)
  obtain ⟨x,xX,xA⟩ : ∃ x∈X,∀ u∈I,G.adj x u=false := by
    apply Classical.byContradiction
    intro N
    have d (x : V) (h : x∈X) : 1≤G.deg I x := by
      by_cases W : 1≤G.deg I x
      · exact W
      · have d : G.deg I x=0 := by omega
        have R := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp d)
        exact False.elim (N ⟨x,h,fun u hu=>by simpa using R u hu⟩)
    have C := G.cross_ge_of_deg X I 1 d
    rw [xl,G.cross_sym X I] at C
    omega
  exact ⟨x,xX,fun xI=>(miss x xI).1 xX,xA⟩

/-- §5 endpoint once the disjoint anticomplete triples have actually
been extracted. Counts (including the common contact profile) are graph
quantities, not a purported classification imported from a log. -/
theorem hh_triples_terminal {S L : List V} (Bs : List (List V))
    (hb : G.Bound S 4) (nc : NoClique10 G S) (ln : L.Nodup) (ls : L⊆S)
    (nonempty : Bs≠[]) (size : L.length+3*Bs.length=32)
    (dis : Bs.Pairwise (fun A B => ∀ x∈A,∀ y∈B,x≠y ∧ G.adj x y=false))
    (blocks : ∀ X∈Bs, X⊆S ∧ X.length=3 ∧ (∀ z∈L,z∉X) ∧
      (∀ z∈L,1≤G.deg X z) ∧ G.cross L X=24)
    (same : ∀ X∈Bs,∀ Y∈Bs,∀ z∈L,G.deg X z=G.deg Y z) : False := by
  have localMem (I : List V) (it : ∀ x∈I,(∃ B∈Bs,x∈B) ∧ True) : I⊆S := by
    intro x h
    obtain ⟨⟨B,bb,xb⟩,_⟩ := it x h
    exact (blocks B bb).1 xb
  obtain ⟨I,ii,il,it⟩ := hh_transversal G Bs (fun _=>True) dis
    (fun X x=>by
      have c := (blocks X x).2.1
      obtain ⟨v,vx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<X.length)
      exact ⟨v,vx,True.intro⟩)
  have ub := hb I (localMem I it) ii
  obtain ⟨X,xm⟩ := List.exists_mem_of_ne_nil Bs nonempty
  have Xmin := (blocks X xm).2.2.2.1
  have XE := (blocks X xm).2.2.2.2
  have Lmin := G.cross_ge_of_deg L X 1 Xmin
  have kRange : Bs.length=3 ∨ Bs.length=4 := by omega
  let L₁ := L.filter (fun z=>decide (G.deg X z=1))
  let L₂ := L.filter (fun z=>!L₁.contains z)
  have l1sub : L₁⊆L := (List.filter_sublist ..).subset
  have l1n : L₁.Nodup := (List.filter_sublist ..).nodup ln
  have split : L₂++L₁~L := Graph.subset_perm L L₁ ln l1n l1sub
  have sum := split.length_eq
  rw [List.length_append] at sum
  have C₁ := G.cross_ge_of_deg L₁ X 1 (fun z z1=>Xmin z (l1sub z1))
  have C₂ := G.cross_ge_of_deg L₂ X 2 (fun z z2=>by
    obtain ⟨zl,z2'⟩ := List.mem_filter.mp z2
    have A := Xmin z zl
    have N : z∉L₁ := by simpa using z2'
    by_cases H : G.deg X z=1
    · exact False.elim (N (List.mem_filter.mpr ⟨zl,decide_eq_true H⟩))
    · omega)
  have count := G.cross_perm_left split X
  rw [G.cross_append_left,XE] at count
  have l1l : 16≤L₁.length := by omega
  have make (J : List V) (jl : J⊆L₁) (jB : J.length≤2) (ji : G.Ind J)
      (enough : 5≤Bs.length+J.length) : False := by
    let allowed (z : V) := z∉J ∧ ∀ u∈J,G.adj z u=false
    have ask (Y : List V) (ym : Y∈Bs) : ∃ z∈Y,allowed z := by
      apply hh_spare_triple G (blocks Y ym).2.1 jB
      intro u hu
      have zl := l1sub (jl hu)
      have deg1 : G.deg X u=1 := of_decide_eq_true (List.mem_filter.mp (jl hu)).2
      exact ⟨(blocks Y ym).2.2.1 u zl,by rw [←same X xm Y ym u zl,deg1]; omega⟩
    obtain ⟨Q,qi,ql,qm⟩ := hh_transversal G Bs allowed dis ask
    have con : G.Ind (Q++J) := G.ind_append qi ji
      (fun x xq=>(qm x xq).2.1)
      (fun x xq y yj=>(qm x xq).2.2 y yj)
    have H := hb (Q++J) (fun x h=>(List.mem_append.mp h).elim
      (fun h=>by obtain ⟨B,b1,b2⟩ := (qm x h).1; exact (blocks B b1).1 b2)
      (fun h=>ls (l1sub (jl h)))) con
    rw [List.length_append,ql] at H
    omega
  rcases kRange with k3|k4
  · have cl : Clique G L₁ := by
      refine ⟨l1n,?_⟩
      intro x xx y yy xy
      cases hxy : G.adj x y
      · exact False.elim (make [x,y] (by
          intro z zz
          rcases (by simpa using zz : z=x ∨ z=y) with rfl|rfl <;> assumption)
          (by simp) (ind_pair G xy hxy) (by simp [k3]))
      · rfl
    let T := L₁.take 10
    have sb : T<+L₁ := List.take_sublist ..
    have Tl : T.length=10 := by simp [T,List.length_take,Nat.min_eq_left (show 10≤L₁.length by omega)]
    exact nc T (fun x h=>ls (l1sub (sb.subset h)))
      ⟨sb.nodup cl.1,fun x xx y yy xy=>cl.2 x (sb.subset xx) y (sb.subset yy) xy⟩ Tl
  · obtain ⟨z,zz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<L₁.length)
    exact make [z] (by simpa using zz) (by simp) (G.ind_single z) (by simp [k4])

end EG617R10
#print axioms EG617R10.hh_triples_terminal
