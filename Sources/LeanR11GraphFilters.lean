import LeanR11ProfileBase
import LeanR11Order

/-! Graph soundness of contacts: II's F1, F2, and F3 and a reusable
anti-neighbour restriction. Every selection below is from the actual graph. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot EG617R15Sharp
open EG617Small.R11Contact
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

def turCap11 (n : Nat) : Int :=
  let k := n/11
  (n:Int)*((n:Int)-1)-10*(2*(k:Int)*n-(k:Int)*((k:Int)+1)*11)

private theorem turCap11_checked :
    ∀ n : Fin 33, turCap11 n.val ≤ 2*(D11 n.val:Int) := by
  decide +kernel

omit [DecidableEq V] in
theorem tur_on_32 {S A : List V} (tur : Tur G 11 S)
    (an : A.Nodup) (aS : A⊆S) (le : A.length≤32) :
    G.edges2 A≤2*(D11 A.length:Int) := by
  have t := tur A an aS (A.length/11)
  change G.edges2 A≤turCap11 A.length at t
  exact Int.le_trans t (turCap11_checked ⟨A.length,by omega⟩)

omit [DecidableEq V] in
theorem G32ContactBase.permOutside {S B O A : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (p : A~O) : G32ContactBase G S B A L h where
  part := (p.append_right B).trans b.part
  oN := p.nodup_iff.mpr b.oN
  oS := p.subset.trans b.oS
  oL := p.length_eq.trans b.oL
  bS := b.bS
  cl := b.cl
  bL := b.bL
  dis x hx := b.dis x (p.subset hx)
  Lmax := b.Lmax
  Leven := b.Leven
  hMax := b.hMax
  oSum := (sum_map_perm p (excess11 G S)).trans b.oSum
  dSum := (sum_map_perm p (G.deg B)).trans b.dSum
  dBound x hx := b.dBound x (p.subset hx)
  slack x hx := b.slack x (p.subset hx)

omit [DecidableEq V] in
theorem sorted_contact_base {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) :
    ∃ A, G32ContactBase G S B A L h ∧
      (A.map (G.deg B)).Pairwise (fun i j => j≤i) := by
  let rel := fun x y => decide (G.deg B y≤G.deg B x)
  let A := O.mergeSort rel
  refine ⟨A,b.permOutside G (List.mergeSort_perm _ _),?_⟩
  apply List.pairwise_map.mpr
  have p := List.pairwise_mergeSort
    (le := rel)
    (fun x y z xy yz => decide_eq_true (Nat.le_trans
      (of_decide_eq_true yz) (of_decide_eq_true xy)))
    (fun x y => by simpa [rel] using (Nat.le_total (G.deg B y) (G.deg B x))) O
  simpa only [rel,decide_eq_true_eq] using p

/-- F1: TUR on the actual prefix and the actual clique. -/
theorem contact_prefix {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (tur : Tur G 11 S) :
    PrefixOK (O.map (G.deg B)) := by
  intro j hj
  rw [List.length_map] at hj
  let A := O.take j
  have aO : A<+O := List.take_sublist ..
  have al : A.length=j := by simp [A,Nat.min_eq_left hj]
  have an : (A++B).Nodup := by
    refine List.nodup_append.mpr ⟨aO.nodup b.oN,b.cl.1,?_⟩
    exact fun x hx y hy e => b.dis x (aO.subset hx) (e.symm ▸ hy)
  have ss : A++B⊆S := fun _ hx => (List.mem_append.mp hx).elim
    (fun hh => b.oS (aO.subset hh)) (fun hh => b.bS hh)
  have len : (A++B).length=10+j := by simp [al,b.bL,Nat.add_comm]
  have cut := tur_on_32 G tur an ss (by rw [len]; have := b.oL; omega)
  rw [len] at cut
  have part := edges2_partition G (List.Perm.refl (A++B))
  have eb := clique_edge_formula G b.cl
  rw [b.bL] at eb
  have ea := (show 0≤G.edges2 A from G.cross_nonneg A A)
  have eq := contactSum_cast G B A
  rw [← List.map_take]
  change contactSum G B A ≤ D11 (10+j)-45
  omega

theorem subset_values_le_top (f : V→Nat) {I T : List V} (inT : I⊆T)
    (inn : I.Nodup) (tn : T.Nodup)
    (sort : (T.map f).Pairwise (fun i j => j≤i)) :
    (I.map f).sum≤((T.map f).take I.length).sum := by
  let A := T.filter (fun y => decide (y∈I))
  have aT : A<+T := List.filter_sublist
  have an := aT.nodup tn
  have p : I~A := by
    apply (List.perm_ext_iff_of_nodup inn an).mpr
    intro x
    simp [A]
    exact fun h => inT h
  have low := sum_sublist_le_top (aT.map f) sort
  rwa [List.length_map,← p.length_eq,← sum_map_perm p f] at low

/-- F2: deleting any one actual outside vertex leaves an independent
triple, and that triple has a combined contact of at least ten. -/
theorem contact_avoid_vertex {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (hB : G.Bound S 3)
    (k : K2_11 G S) (tur : Tur G 11 S)
    (sort : (O.map (G.deg B)).Pairwise (fun i j => j≤i)) {x : V} (hx : x∈O) :
    10≤(((O.map (G.deg B)).erase (G.deg B x)).take 3).sum := by
  let T := O.erase x
  have tO : T<+O := List.erase_sublist
  have tn := tO.nodup b.oN
  have ts : T⊆S := tO.subset.trans b.oS
  have tl : T.length=21 := by simp [T,List.length_erase_of_mem hx,b.oL]
  have no2 : ¬G.Bound T 2 := by
    intro bt
    have := capTwo20_of_k2 G ts tn bt k tur
    omega
  obtain ⟨I,it,ii,il⟩ := ind_of_not_bound G no2
  have lo := independent_triple_covers G hB b.bS (it.trans ts) ii il
    (fun y hy hi => b.dis y (tO.subset (it hi)) hy)
  rw [b.bL,← contactSum_cast] at lo
  have bound := subset_values_le_top (G.deg B) it ii.1 tn (sort.sublist (tO.map _))
  rw [il] at bound
  change contactSum G B I≤(((O.erase x).map (G.deg B)).take 3).sum at bound
  rw [sorted_map_erase (G.deg B) hx sort] at bound
  omega

theorem contact_avoid {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (hB : G.Bound S 3)
    (k : K2_11 G S) (tur : Tur G 11 S)
    (sort : (O.map (G.deg B)).Pairwise (fun i j => j≤i)) :
    dropMaxOK (O.map (G.deg B)) := by
  apply dropMax_of_all
  · intro hn
    have q := congrArg List.length hn
    simp [b.oL] at q
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact contact_avoid_vertex G b hB k tur sort hx

theorem outside_one_sublist {O : List V} (on : O.Nodup) (x : V) :
    G.outside O [x] <+ O.erase x := by
  have eq : G.outside O [x] =
      (O.erase x).filter (fun y => !G.adj x y) := by
    rw [List.Nodup.erase_eq_filter on]
    simp [Graph.outside,List.filter_filter, Bool.and_comm]
    congr 1
  rw [eq]
  exact List.filter_sublist

theorem outside_one_length {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (minDegree : ∀ x∈S,11≤G.deg S x)
    {x : V} (hx : x∈O) :
    (G.outside O [x]).length=10+G.deg B x-excess11 G S x := by
  have p := (G.closed_perm O x).length_eq
  rw [List.length_append,G.closed_length b.oN hx,b.oL] at p
  have min := minDegree x (b.oS hx)
  have d := deg_split G b.part x
  unfold excess11
  omega

theorem outside_pair_contacts {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (hB : G.Bound S 3)
    {x y z : V} (hx : x∈O) (hy : y∈G.outside O [x]) (hz : z∈G.outside O [x])
    (yz : y≠z) (e : G.adj y z=false) :
    10≤G.deg B x+G.deg B y+G.deg B z := by
  obtain ⟨yo,yx,axy⟩ := G.outside_mem.mp hy
  obtain ⟨zo,zx,axz⟩ := G.outside_mem.mp hz
  have xy : x≠y := fun e => yx (by simp [e])
  have xz : x≠z := fun e => zx (by simp [e])
  have tri := ind_triple G xy xz yz (axy _ (by simp)) (axz _ (by simp)) e
  have sub : [x,y,z]⊆O := by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> assumption
  have h := independent_triple_covers G hB b.bS (sub.trans b.oS) tri (by simp)
    (fun z hz hi => b.dis z (sub hi) hz)
  rw [b.bL] at h
  simp only [Graph.cross_cons,Graph.cross_nil_left] at h
  omega

/-- F3: when the true antineighbour set has order >10, it contains a missing
edge. Its endpoints and the selected vertex form an independent triple. -/
theorem contact_through_vertex {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (hB : G.Bound S 3) (k : K2_11 G S)
    (minDegree : ∀ x∈S,11≤G.deg S x)
    (sort : (O.map (G.deg B)).Pairwise (fun i j => j≤i)) {x : V} (hx : x∈O) :
    Through (O.map (G.deg B)) (excess11 G S x) (G.deg B x) := by
  intro ad
  let U := G.outside O [x]
  have uT : U<+O.erase x := outside_one_sublist G b.oN x
  have tn : (O.erase x).Nodup := List.erase_sublist.nodup b.oN
  have un := uT.nodup tn
  have us : U⊆S := uT.subset.trans (List.erase_sublist.subset.trans b.oS)
  have ul := outside_one_length G b minDegree hx
  change U.length=10+G.deg B x-excess11 G S x at ul
  have nclique : ¬Clique G U := fun cl => by
    have := clique_len_le10 G (noK11_of_k2_11 G k) us cl
    omega
  have pair : ∃ y∈U,∃ z∈U,y≠z ∧ G.adj y z=false := by
    apply Classical.byContradiction
    intro noPair
    apply nclique
    refine ⟨un,?_⟩
    intro y hy z hz yz
    cases e : G.adj y z
    · exact False.elim (noPair ⟨y,hy,z,hz,yz,e⟩)
    · rfl
  obtain ⟨y,hy,z,hz,yz,miss⟩ := pair
  have h := outside_pair_contacts G b hB hx hy hz yz miss
  have sub : [y,z]⊆O.erase x := by
    intro q hq
    simp at hq
    rcases hq with rfl|rfl
    · exact uT.subset hy
    · exact uT.subset hz
  have upper := subset_values_le_top (G.deg B) sub
    (by simpa using yz) tn (sort.sublist ((show O.erase x <+ O from List.erase_sublist).map _))
  rw [sorted_map_erase (G.deg B) hx sort] at upper
  change G.deg B y+G.deg B z ≤
    (((O.map (G.deg B)).erase (G.deg B x)).take 2).sum at upper
  omega

end EG617R11

#print axioms EG617R11.sorted_contact_base
#print axioms EG617R11.contact_prefix
#print axioms EG617R11.contact_avoid
#print axioms EG617R11.contact_through_vertex

