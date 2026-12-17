import Erdos617_R13_R16_Etap19

/-! # YO: redukcja #617 do minimalnego rdzenia z pivotami, dla kazdego r >= 12
Definicje i tezy przygotowane przez koordynatora. Definicji i tresci tez NIE zmieniamy. -/

set_option linter.unusedSectionVars false

namespace EG617Pivot
open List EG617Core EG617Local EG617Small

section Defs
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- TUR dla kazdego podzbioru S. Liczymy krawedzie podwojnie; dla k = |T|/r prawa strona to 2*D_r(|T|). -/
def Tur (r : Nat) (S : List V) : Prop :=
  ∀ T : List V, T.Nodup → T ⊆ S → ∀ k : Nat,
    G.edges2 T ≤ (T.length : Int)*((T.length : Int)-1) -
      ((r-1 : Nat) : Int)*(2*(k : Int)*T.length - (k : Int)*(k+1)*r)

/-- Maska: numery pivotow widzianych przez x. -/
def mask {b : Nat} (piv : Fin b → V) (x : V) : List (Fin b) :=
  (List.finRange b).filter fun i => G.adj x (piv i)

/-- Wiersz C_i: pivot i wszystkie punkty widzace tylko pivot i. -/
def row {b : Nat} (S : List V) (piv : Fin b → V) (i : Fin b) : List V :=
  S.filter fun x => decide (x = piv i) || decide (mask G piv x = [i])

/-- Punkty podwojne. -/
def doubles {b : Nat} (S : List V) (piv : Fin b → V) : List V :=
  S.filter fun x => decide ((mask G piv x).length = 2)

/-- Punkty podwojne o obu pivotach w I. -/
def doublesIn {b : Nat} (S : List V) (piv : Fin b → V) (I : List (Fin b)) : List V :=
  (doubles G S piv).filter fun x => (mask G piv x).all fun i => decide (i ∈ I)

/-- Deficyt d_i = r - |C_i|. -/
def deficit {b : Nat} (r : Nat) (S : List V) (piv : Fin b → V) (i : Fin b) : Nat :=
  r - (row G S piv i).length

/-- Klasa R(r,b) z ustalonymi pivotami. Dla b = r to klasa L(r). -/
structure PivotCore (r b : Nat) (S : List V) (piv : Fin b → V) : Prop where
  nodup : S.Nodup
  size : S.length = r*b+1
  bound : G.Bound S b
  tur : Tur G r S
  piv_mem : ∀ i, piv i ∈ S
  piv_inj : ∀ i j, piv i = piv j → i = j
  piv_ind : ∀ i j, G.adj (piv i) (piv j) = false
  mask_card : ∀ x ∈ S, (∀ i, x ≠ piv i) →
    1 ≤ (mask G piv x).length ∧ (mask G piv x).length ≤ 2
  doubles_le : (doubles G S piv).length ≤ r

end Defs

/-- Rdzen o najmniejszym b wsrod wszystkich rdzeni WSZYSTKICH barw tego samego kolorowania. -/
def MinPivotCore {r : Nat} (c : Fin (r*r+1) → Fin (r*r+1) → Fin r)
    (hs : ∀ x y, c x y = c y x) (i : Fin r) (b : Nat)
    (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)) : Prop :=
  PivotCore (colorGraph c hs i) r b S piv ∧
  ∀ (i' : Fin r) (b' : Nat) (S' : List (Fin (r*r+1))) (piv' : Fin b' → Fin (r*r+1)),
    1 ≤ b' → b' < b → ¬ PivotCore (colorGraph c hs i') r b' S' piv'

section Basics
variable {V : Type} [DecidableEq V] {G : Graph V} {r b : Nat} {S : List V} {piv : Fin b → V}

theorem mem_mask {x : V} {i : Fin b} : i ∈ mask G piv x ↔ G.adj x (piv i) = true := by
  simp [mask]

theorem mask_piv (h : PivotCore G r b S piv) (i : Fin b) : mask G piv (piv i) = [] := by
  simp [mask, h.piv_ind i]

/-- Punkt wiersza i nie widzi cudzych pivotow. -/
theorem row_other (h : PivotCore G r b S piv) {i k : Fin b} {x : V}
    (hx : x ∈ row G S piv i) (hk : k ≠ i) : G.adj x (piv k) = false := by
  have hx' := (List.mem_filter.mp hx).2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hx'
  rcases hx' with e | e
  · subst e; exact h.piv_ind i k
  · by_cases ha : G.adj x (piv k) = true
    · have := mem_mask.mpr ha
      rw [e] at this
      exact absurd (List.mem_singleton.mp this) hk
    · simpa using ha

/-- Wiersze sa rozlaczne. -/
theorem row_disjoint (h : PivotCore G r b S piv) {i j : Fin b} {x : V}
    (hi : x ∈ row G S piv i) (hj : x ∈ row G S piv j) : i = j := by
  have h1 := (List.mem_filter.mp hi).2
  have h2 := (List.mem_filter.mp hj).2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with e | e <;> rcases h2 with f | f
  · exact h.piv_inj i j (e.symm.trans f)
  · rw [e, mask_piv h] at f; simp at f
  · rw [f, mask_piv h] at e; simp at e
  · rw [e] at f; simpa using f

/-- T0a. Wiersz jest klika. -/
theorem row_clique (h : PivotCore G r b S piv) (i : Fin b) : Clique G (row G S piv i) := by
  refine ⟨(List.filter_sublist ..).nodup h.nodup,?_⟩
  intro x hx y hy hxy
  have hxS := (List.mem_filter.mp hx).1
  have hyS := (List.mem_filter.mp hy).1
  have hx' := (List.mem_filter.mp hx).2
  have hy' := (List.mem_filter.mp hy).2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hx' hy'
  rcases hx' with rfl|hx'
  · rcases hy' with rfl|hy'
    · exact False.elim (hxy rfl)
    · exact (G.symm _ _).trans (mem_mask.mp (by simp [hy']))
  rcases hy' with rfl|hy'
  · exact mem_mask.mp (by simp [hx'])
  cases ha : G.adj x y
  · exfalso
    let K := (List.finRange b).filter (fun j => decide (j ≠ i))
    have hK (j : Fin b) (hj : j∈K) : j≠i := by
      simpa using (List.mem_filter.mp hj).2
    have hKn : K.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange b)
    have hlen : K.length+1=b := by
      have hh := (Graph.subset_perm (List.finRange b) [i] (List.nodup_finRange b)
        (by simp) (by simp)).length_eq
      simpa [K, List.length_append] using hh
    have hPn : (K.map piv).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {a d} _ _ hne hh => hne (h.piv_inj a d hh))
        (List.nodup_iff_pairwise_ne.mp hKn)
    have hP : G.Ind (K.map piv) := ⟨hPn,fun u hu v hv => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
      exact h.piv_ind a d⟩
    have hNot (u : V) (hu : mask G piv u=[i]) : u∉K.map piv := by
      intro hh
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
      rw [mask_piv h] at hu
      contradiction
    have hY := G.ind_cons hP (hNot y hy') (by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      exact row_other h hy (hK j hj))
    have hX := G.ind_cons (v:=x) hY (fun hh => (List.mem_cons.mp hh).elim hxy (hNot x hx')) (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ha
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
        exact row_other h hx (hK j hj))
    have hsub : x::y::K.map piv ⊆ S := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hxS
      · rcases List.mem_cons.mp hv with rfl|hv
        · exact hyS
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
          exact h.piv_mem j
    have hh := h.bound _ hsub hX
    simp only [List.length_cons,List.length_map] at hh
    omega
  · rfl

private theorem tur_no_large_clique (hr : 3≤r) (ht : Tur G r S)
    {Q : List V} (hQ : Clique G Q) (hQS : Q⊆S) : Q.length≤r := by
  by_cases hl : Q.length≤r
  · exact hl
  let T := Q.take (r+1)
  have htQ : T<+Q := List.take_sublist ..
  have hL : T.length=r+1 := by simp [T,List.length_take,Nat.min_eq_left (show r+1≤Q.length by omega)]
  have hT : Clique G T := ⟨htQ.nodup hQ.1,fun u hu v hv => hQ.2 u (htQ.subset hu) v (htQ.subset hv)⟩
  have htur := ht T hT.1 (fun _ hv => hQS (htQ.subset hv)) 1
  rw [EG617Critical.clique_edges2 G hT, hL] at htur
  have hlin : 2*(1:Int)*(↑(r+1 : Nat):Int)-1*(1+1)*(r:Int)=2 := by omega
  change _ ≤ (↑(r+1 : Nat):Int)*((↑(r+1 : Nat):Int)-1) -
      ((r-1:Nat):Int)*(2*(1:Int)*(↑(r+1 : Nat):Int)-1*(1+1)*(r:Int)) at htur
  rw [hlin,Int.mul_comm _ (2:Int)] at htur
  omega

/-- T0b. Wiersz ma najwyzej r punktow (TUR na r+1 punktach, k = 1). -/
theorem row_le (hr : 3 ≤ r) (h : PivotCore G r b S piv) (i : Fin b) :
    (row G S piv i).length ≤ r := by
  exact tur_no_large_clique hr h.tur (row_clique h i) (List.filter_sublist ..).subset

private def rowsOf (G : Graph V) (S : List V) (piv : Fin b → V) (I : List (Fin b)) : List V :=
  I.flatMap (row G S piv)

private theorem row_sub (i : Fin b) : row G S piv i ⊆ S := (List.filter_sublist ..).subset

private theorem rows_nodup (h : PivotCore G r b S piv) {I : List (Fin b)} (hn : I.Nodup) :
    (rowsOf G S piv I).Nodup := by
  induction I with
  | nil => simp [rowsOf]
  | cons i I ih =>
    obtain ⟨hi,hIn⟩ := List.nodup_cons.mp hn
    change (row G S piv i++rowsOf G S piv I).Nodup
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup h.nodup,ih hIn,?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨j,hj,hxj⟩ := List.mem_flatMap.mp hy
    exact hi ((row_disjoint h hx hxj).symm ▸ hj)

private theorem row_not_double {i : Fin b} {x : V} (h : PivotCore G r b S piv)
    (hx : x∈row G S piv i) (hd : x∈doubles G S piv) : False := by
  have hh : (mask G piv x).length=2 := by simpa [doubles] using (List.mem_filter.mp hd).2
  have hh' := (List.mem_filter.mp hx).2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh'
  rcases hh' with e|e
  · rw [e,mask_piv h] at hh
    contradiction
  · rw [e] at hh
    simp at hh

private theorem rows_sub (I : List (Fin b)) : rowsOf G S piv I ⊆ S := by
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  exact row_sub i hi

private theorem rows_doubles_perm (h : PivotCore G r b S piv) :
    rowsOf G S piv (List.finRange b) ++ doubles G S piv ~ S := by
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨rows_nodup h (List.nodup_finRange b),
      (List.filter_sublist ..).nodup h.nodup,fun u hu v hv e => by
        subst v
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hu
        exact row_not_double h hi hv⟩) h.nodup).mpr
  intro x
  constructor
  · intro hx
    exact List.append_subset.mpr ⟨rows_sub (G:=G) (S:=S) (piv:=piv) (List.finRange b),(List.filter_sublist ..).subset⟩ hx
  · intro hx
    by_cases he : ∃ i,x=piv i
    · obtain ⟨i,rfl⟩ := he
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp [row,h.piv_mem]⟩)
    · have hL := h.mask_card x hx (fun i hi => he ⟨i,hi⟩)
      by_cases h2 : (mask G piv x).length=2
      · exact List.mem_append_right _ (by simp [hx,h2])
      · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (by omega : (mask G piv x).length=1)
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp [row,hx,hi]⟩)

private theorem rows_deficit_sum (hr : 3≤r) (h : PivotCore G r b S piv) (I : List (Fin b)) :
    (rowsOf G S piv I).length+(I.map (deficit G r S piv)).sum=r*I.length := by
  induction I with
  | nil => simp [rowsOf]
  | cons i I ih =>
    have hh := row_le hr h i
    simp only [rowsOf,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_succ] at ih ⊢
    have hd : deficit G r S piv i=r-(row G S piv i).length := rfl
    omega

/-- T0c. Punktow podwojnych jest 1 + suma deficytow. -/
theorem doubles_card (hr : 3 ≤ r) (h : PivotCore G r b S piv) :
    (doubles G S piv).length = 1 + ((List.finRange b).map (deficit G r S piv)).sum := by
  have hh := (rows_doubles_perm h).length_eq
  rw [List.length_append,h.size] at hh
  have hh' := rows_deficit_sum hr h (List.finRange b)
  rw [List.length_finRange] at hh'
  omega

/-- T0d. Fakt (K): punkt spoza kliki K_r ma w niej najwyzej jednego sasiada. -/
theorem adj_clique_le_one (hr : 3 ≤ r) (ht : Tur G r S) {Q : List V} (hQ : Clique G Q)
    (hQS : Q ⊆ S) (hl : Q.length = r) {x : V} (hx : x ∈ S) (hxQ : x ∉ Q) :
    G.deg Q x ≤ 1 := by
  have hn := List.nodup_cons.mpr ⟨hxQ,hQ.1⟩
  have hs : x::Q ⊆ S := by simpa using And.intro hx hQS
  have he := EG617Residues.edges2_partition G (A:=[x]) (B:=Q) (List.Perm.refl (x::Q))
  change G.edges2 (x::Q)=G.edges2 [x]+G.edges2 Q+2*G.cross [x] Q at he
  rw [G.deg_self_single,EG617Critical.clique_edges2 G hQ,G.cross_cons,G.cross_nil_left,Int.add_zero,hl] at he
  have htur := ht (x::Q) hn hs 1
  have hL : (x::Q).length=r+1 := by simp [hl]
  rw [hL] at htur
  have hlin : 2*(1:Int)*(↑(r+1 : Nat):Int)-1*(1+1)*(r:Int)=2 := by omega
  change _ ≤ (↑(r+1 : Nat):Int)*((↑(r+1 : Nat):Int)-1) -
      ((r-1:Nat):Int)*(2*(1:Int)*(↑(r+1 : Nat):Int)-1*(1+1)*(r:Int)) at htur
  rw [hlin,Int.mul_comm _ (2:Int),he] at htur
  simp only [Int.natCast_add,Int.natCast_one,Int.add_sub_cancel] at htur
  rw [Int.add_mul] at htur
  simp only [Int.one_mul,Int.zero_add] at htur
  rw [Int.mul_sub,Int.mul_one] at htur
  omega

end Basics

section LemmaW
variable {V : Type} [DecidableEq V] {G : Graph V} {r b : Nat} {S : List V} {piv : Fin b → V}

/-- T1. Lemat W. J to numery wierszy, y i to wybrany punkt wiersza i. -/
theorem lemma_W (h : PivotCore G r b S piv) {X : List V} (hX : G.Ind X)
    (hXS : X ⊆ S) (hXp : ∀ x ∈ X, ∀ i, x ≠ piv i)
    {I J : List (Fin b)} (hIn : I.Nodup)
    (hI : ∀ x ∈ X, ∀ i, G.adj x (piv i) = true → i ∈ I)
    (hJn : J.Nodup) (hJI : J ⊆ I) (y : Fin b → V)
    (hy : ∀ i ∈ J, y i ∈ row G S piv i)
    (hyN : ∀ i ∈ J, y i ∉ X)
    (hyX : ∀ i ∈ J, ∀ x ∈ X, G.adj (y i) x = false)
    (hyy : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → G.adj (y i) (y j) = false) :
    X.length + J.length ≤ I.length := by
  let K := (List.finRange b).filter fun k => decide (k ∉ I)
  have hKn : K.Nodup := (List.nodup_finRange b).sublist List.filter_sublist
  have hK : ∀ k ∈ K, k ∉ I := fun k hk => by simpa using (List.mem_filter.mp hk).2
  have hKL : I.length + K.length = b := by
    have hp := (Graph.subset_perm (List.finRange b) I (List.nodup_finRange b) hIn
      (fun _ _ => List.mem_finRange _)).length_eq
    have hp' : b = K.length + I.length := by simpa [K] using hp.symm
    omega
  have hYn : (J.map y).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hJn)
    intro a d ha hd hne he
    have hx := hy a ha
    rw [he] at hx
    exact hne (row_disjoint h hx (hy d hd))
  have hPn : (K.map piv).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hKn)
    intro a d _ _ hne he
    exact hne (h.piv_inj a d he)
  have hY : G.Ind (J.map y) := by
    refine ⟨hYn, ?_⟩
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    by_cases he : a = d
    · subst d; exact G.loopless _
    · exact hyy a ha d hd he
  have hP : G.Ind (K.map piv) := by
    refine ⟨hPn, ?_⟩
    intro u hu v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    exact h.piv_ind a d
  have hYP : G.Ind (J.map y ++ K.map piv) := by
    refine G.ind_append hY hP ?_ ?_
    · intro u hu hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,hk,he⟩ := List.mem_map.mp hv
      have hr : piv k ∈ row G S piv k := by simp [row, h.piv_mem k]
      rw [he] at hr
      have hak := row_disjoint h (hy a ha) hr
      exact hK k hk (hak ▸ hJI ha)
    · intro u hu v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
      exact row_other h (hy a ha) (fun e => hK k hk (e ▸ hJI ha))
  have hall : G.Ind (X ++ (J.map y ++ K.map piv)) := by
    refine G.ind_append hX hYP ?_ ?_
    · intro x hx hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        exact hyN a ha hx
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
        exact hXp _ hx k rfl
    · intro x hx v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        exact (G.symm _ _).trans (hyX a ha x hx)
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
        by_cases ha : G.adj x (piv k) = true
        · exact absurd (hI x hx k ha) (hK k hk)
        · simpa using ha
  have hsub : X ++ (J.map y ++ K.map piv) ⊆ S := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hXS hv
    · rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        exact (List.mem_filter.mp (hy a ha)).1
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
        exact h.piv_mem k
  have hb := h.bound _ hsub hall
  simp only [List.length_append, List.length_map] at hb
  omega

end LemmaW

section Restrict
variable {V : Type} [DecidableEq V] {G : Graph V} {r b : Nat} {S : List V} {piv : Fin b → V}

private theorem pivot_map_nodup (h : PivotCore G r b S piv) {I : List (Fin b)} (hn : I.Nodup) :
    (I.map piv).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {a d} _ _ hne hh => hne (h.piv_inj a d hh))
    (List.nodup_iff_pairwise_ne.mp hn)

private theorem pivots_ind (h : PivotCore G r b S piv) {I : List (Fin b)} (hn : I.Nodup) :
    G.Ind (I.map piv) := by
  refine ⟨pivot_map_nodup h hn,?_⟩
  intro u hu v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact h.piv_ind a d

private theorem index_inj {I : List (Fin b)} (hn : I.Nodup) {a d : Fin I.length}
    (hm : I.get a=I.get d) : a=d := by
  apply Fin.ext
  exact hn.getElem_inj.mp hm

private theorem submask_le {I : List (Fin b)} (hn : I.Nodup) (x : V) :
    (mask G (fun j => piv (I.get j)) x).length ≤ (mask G piv x).length := by
  let A := mask G (fun j => piv (I.get j)) x
  have hnA : A.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange _)
  have hmap : (A.map I.get).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {_ _} _ _ hne hh => hne (index_inj hn hh))
      (List.nodup_iff_pairwise_ne.mp hnA)
  have hsub : A.map I.get ⊆ mask G piv x := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mem_mask.mpr ((mem_mask (G:=G) (piv:=fun j => piv (I.get j))).mp hj)
  have hl := hmap.length_le_of_subset hsub
  simpa [A] using hl

private theorem core_restrict (h : PivotCore G r b S piv) {T : List V} (hTn : T.Nodup)
    (hTS : T⊆S) {I : List (Fin b)} (hIn : I.Nodup)
    (hP : ∀ i∈I,piv i∈T) (hsize : T.length=r*I.length+1) (hbound : G.Bound T I.length) :
    PivotCore G r I.length T (fun j => piv (I.get j)) := by
  let p := fun j : Fin I.length => piv (I.get j)
  have hpi : ∀ j,p j∈T := fun j => hP _ (List.get_mem I j)
  refine ⟨hTn,hsize,hbound,fun U hn hU k => h.tur U hn (fun _ hx => hTS (hU hx)) k,
    hpi,fun i j he => index_inj hIn (h.piv_inj _ _ he),fun i j => h.piv_ind _ _,?_,?_⟩
  · intro x hx hxp
    change 1≤(mask G p x).length ∧ (mask G p x).length≤2
    have hu := submask_le (G:=G) (piv:=piv) hIn x
    have h2 : (mask G piv x).length≤2 := by
      by_cases he : ∃ j,x=piv j
      · obtain ⟨j,rfl⟩ := he
        simp [mask_piv h]
      · exact (h.mask_card x (hTS hx) (fun j hh => he ⟨j,hh⟩)).2
    refine ⟨?_,by change (mask G p x).length≤(mask G piv x).length at hu; omega⟩
    apply List.length_pos_iff.mpr
    intro he
    have he' : ∀ j∈I,G.adj x (piv j)=false := by
      intro j hj
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp hj
      cases ha : G.adj x (piv j)
      · rfl
      · have hm : k∈mask G p x := mem_mask.mpr (by change G.adj x (piv (I.get k))=true; rw [hk]; exact ha)
        rw [he] at hm
        contradiction
    have hi := G.ind_cons (v:=x) (pivots_ind h hIn) (by
      intro hh
      obtain ⟨j,hj,hje⟩ := List.mem_map.mp hh
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp hj
      exact hxp k (by rw [hk]; exact hje.symm))
      (by
        intro y hy
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact he' j hj)
    have hsub : x::I.map piv ⊆ T := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact hP j hj
    have hh := hbound _ hsub hi
    simp only [List.length_cons,List.length_map] at hh
    omega
  · have hh : doubles G T p ⊆ doubles G S piv := by
      intro x hx
      have ht : x∈T := (List.mem_filter.mp hx).1
      have h2 : (mask G p x).length=2 := by simpa [doubles] using (List.mem_filter.mp hx).2
      have hu := submask_le (G:=G) (piv:=piv) hIn x
      change (mask G p x).length≤(mask G piv x).length at hu
      have hxp : ∀ j,x≠piv j := by
        intro j he
        have hz : (mask G piv x).length=0 := by rw [he,mask_piv h]; rfl
        omega
      have hU := (h.mask_card x (hTS ht) hxp).2
      exact List.mem_filter.mpr ⟨hTS ht,by simpa using (show (mask G piv x).length=2 by omega)⟩
    exact Nat.le_trans (((List.filter_sublist ..).nodup hTn).length_le_of_subset hh) h.doubles_le

private theorem free_of_clique (hr : 3≤r) (ht : Tur G r S)
    {Q Y : List V} (hQ : Clique G Q) (hQS : Q⊆S) (hL : Q.length=r)
    (hYS : Y⊆S) (hdis : ∀ y∈Y,y∉Q) (hY : Y.length<r) :
    ∃ x∈Q,∀ y∈Y,G.adj x y=false := by
  apply Classical.byContradiction
  intro hh
  have h1 : ∀ x∈Q,1≤G.deg Y x := by
    intro x hx
    by_cases hz : 1≤G.deg Y x
    · exact hz
    · exact False.elim (hh ⟨x,hx,fun y hy => EG617Regular.deg_zero G (by omega) hy⟩)
  have h2 : ∀ y∈Y,G.deg Q y≤1 := fun y hy =>
    adj_clique_le_one hr ht hQ hQS hL (hYS hy) (hdis y hy)
  have hLw := G.cross_ge_of_deg Q Y 1 h1
  have hUp := G.cross_le_of_deg Y Q 1 h2
  rw [G.cross_sym Q Y,hL] at hLw
  omega

end Restrict

section DeleteFull
variable {V : Type} [DecidableEq V] {G : Graph V} {r b : Nat} {S : List V} {piv : Fin b → V}

private theorem map_inj_nodup {A B : Type} {f : A → B} (hf : ∀ a d,f a=f d → a=d)
    {I : List A} (hn : I.Nodup) : (I.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {a d} _ _ hne hh => hne (hf a d hh))
    (List.nodup_iff_pairwise_ne.mp hn)

private theorem anti_rows_of (h : PivotCore G r b S piv) {I : List (Fin b)} {x : V}
    (hx : x∈rowsOf G S piv I++doubles G S piv) {k : Fin b} (hk : k∉I) : x≠piv k := by
  intro e
  subst x
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨j,hj,hjr⟩ := List.mem_flatMap.mp hx
    have hh : piv k∈row G S piv k := by simp [row,h.piv_mem]
    exact hk (row_disjoint h hjr hh ▸ hj)
  · have hh : (mask G piv (piv k)).length=2 := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [mask_piv h] at hh
    contradiction

private theorem score_max_exists {A : Type} (P : A → Prop) (score : A → Nat)
    (bound : Nat) (hbound : ∀ z,P z → score z≤bound) (z : A) (hz : P z) :
    ∃ w,P w ∧ ∀ u,P u → score u≤score w := by
  let F := fun d => ∃ a,P a ∧ bound-score a=d
  have min_nat (d : Nat) (hd : F d) : ∃ t,F t ∧ ∀ j,j<t → ¬ F j := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hh : ∃ j,j<d ∧ F j
      · obtain ⟨j,hjd,hj⟩ := hh
        exact ih j hjd hj
      · exact ⟨d,hd,fun j hj hF => hh ⟨j,hj,hF⟩⟩
  obtain ⟨_,⟨w,hw,he⟩,hm⟩ := min_nat (bound-score z) ⟨z,hz,rfl⟩
  refine ⟨w,hw,?_⟩
  intro u hu
  have hb := hbound u hu
  have hb' := hbound w hw
  by_cases hh : score u≤score w
  · exact hh
  · exact False.elim (hm (bound-score u) (by omega) ⟨u,hu,rfl⟩)

private theorem absent_pivot_two (h : PivotCore G r b S piv) {I : List (Fin b)}
    (_hIn : I.Nodup) {T J : List V} (hP : ∀ i∈I,piv i∈T)
    (hJ : G.Ind J) (hJT : J⊆T) (hJl : J.length=I.length+1)
    (hmax : ∀ U : List V, G.Ind U → U⊆T → U.length=I.length+1 →
      (U.filter (fun x => (I.map piv).contains x)).length≤
        (J.filter (fun x => (I.map piv).contains x)).length)
    {i : Fin b} (hi : i∈I) (hij : piv i∉J) : 2≤G.deg J (piv i) := by
  let P := I.map piv
  let f := fun x => P.contains x
  by_cases hh : 2≤G.deg J (piv i)
  · exact hh
  exfalso
  have hz : ∃ z∈J, z∉P ∧ ∀ y∈J,y≠z → G.adj (piv i) y=false := by
    by_cases h0 : G.deg J (piv i)=0
    · have hnot : ∃ z∈J,z∉P := by
        apply Classical.byContradiction
        intro hno
        have hsub : J⊆P := fun z hz => Classical.byContradiction (fun h => hno ⟨z,hz,h⟩)
        have hlen := hJ.1.length_le_of_subset hsub
        simp only [P,List.length_map] at hlen
        omega
      obtain ⟨z,hz,hzp⟩ := hnot
      exact ⟨z,hz,hzp,fun y hy _ => EG617Regular.deg_zero G h0 hy⟩
    · have h1 : (J.filter (G.adj (piv i))).length=1 := by
        change G.deg J (piv i)=1
        omega
      obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp h1
      have hzJ : z∈J.filter (G.adj (piv i)) := by rw [hz]; simp
      obtain ⟨hz0,haz⟩ := List.mem_filter.mp hzJ
      refine ⟨z,hz0,?_,?_⟩
      · intro hh
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
        rw [h.piv_ind] at haz
        contradiction
      · intro y hy hyn
        cases e : G.adj (piv i) y
        · rfl
        · have hm := List.mem_filter.mpr ⟨hy,e⟩
          rw [hz] at hm
          exact False.elim (hyn (List.mem_singleton.mp hm))
  obtain ⟨z,hz,hzp,hfree⟩ := hz
  let U := piv i::J.erase z
  have hsub : J.erase z⊆J := List.erase_sublist.subset
  have hn : (J.erase z).Nodup := List.erase_sublist.nodup hJ.1
  have hAnt : G.Ind (J.erase z) := ⟨hn,fun x hx y hy => hJ.2 _ (hsub hx) _ (hsub hy)⟩
  have hU : G.Ind U := G.ind_cons hAnt (fun hh => hij (hsub hh)) (fun y hy =>
    hfree y (hsub hy) (fun e => (List.Nodup.not_mem_erase hJ.1) (e ▸ hy)))
  have hUT : U⊆T := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hP i hi) (fun hx => hJT (hsub hx))
  have hUl : U.length=I.length+1 := by
    simp [U,List.length_erase_of_mem hz]
    omega
  have hp := ((List.perm_cons_erase hz).symm.filter f).length_eq
  change (List.filter f (z::J.erase z)).length=(J.filter f).length at hp
  have hfz : f z=false := by simpa [f] using hzp
  have hfi : f (piv i)=true := by
    have hh : piv i∈P := List.mem_map.mpr ⟨i,hi,rfl⟩
    simpa [f] using hh
  have hq := hmax U hU hUT hUl
  change (U.filter f).length≤(J.filter f).length at hq
  simp only [List.filter_cons,hfz,Bool.false_eq_true,ite_false] at hp
  simp only [U,List.filter_cons,hfi,ite_true,List.length_cons] at hq
  omega

private theorem degree_on_pivots (J : List (Fin b)) (hn : J.Nodup) (x : V) :
    G.deg (J.map piv) x ≤ (mask G piv x).length := by
  let A := J.filter (fun i => G.adj x (piv i))
  have he : (J.map piv).filter (G.adj x)=A.map piv := by
    simp [A,List.filter_map,Function.comp_def]
  have hsub : A⊆mask G piv x := fun _ hx => mem_mask.mpr (List.mem_filter.mp hx).2
  have h := ((List.filter_sublist ..).nodup hn).length_le_of_subset hsub
  change ((J.map piv).filter (G.adj x)).length≤_
  simpa [he] using h

private theorem full_rows_representatives (hr : 3≤r) (h : PivotCore G r b S piv)
    {J : List V} (hJ : G.Ind J) (hJS : J⊆S) (K : List (Fin b)) (hn : K.Nodup)
    (hL : J.length+K.length≤r)
    (hFull : ∀ i∈K,(row G S piv i).length=r)
    (hDis : ∀ i∈K,∀ x∈J,x∉row G S piv i) :
    ∃ U : List V, U.length=K.length ∧ G.Ind (U++J) ∧
      ∀ x∈U,∃ i∈K,x∈row G S piv i := by
  induction K with
  | nil => exact ⟨[],rfl,hJ,by simp⟩
  | cons i K ih =>
    obtain ⟨hi,hKn⟩ := List.nodup_cons.mp hn
    have hl := hL
    simp only [List.length_cons] at hl
    obtain ⟨U,hU,hInd,hWhich⟩ := ih hKn (by omega)
      (fun j hj => hFull j (by simp [hj])) (fun j hj x hx => hDis j (by simp [hj]) x hx)
    have hUS : U⊆S := fun x hx => by
      obtain ⟨j,_,hj⟩ := hWhich x hx
      exact row_sub j hj
    have hDis' (x : V) (hx : x∈U++J) : x∉row G S piv i := by
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨j,hj,hxr⟩ := hWhich x hx
        exact fun hh => hi (row_disjoint h hxr hh ▸ hj)
      · exact hDis i (by simp) x hx
    have hLt : (U++J).length<r := by rw [List.length_append,hU]; omega
    obtain ⟨x,hx,hfree⟩ := free_of_clique hr h.tur (row_clique h i) (row_sub i)
      (hFull i (by simp)) (List.append_subset.mpr ⟨hUS,hJS⟩) hDis' hLt
    refine ⟨x::U,by simp [hU],G.ind_cons (v:=x) hInd (fun hh => hDis' x hh hx) hfree,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨i,by simp,hx⟩
    · obtain ⟨j,hj,hyr⟩ := hWhich y hy
      exact ⟨j,by simp [hj],hyr⟩

private theorem shortened_bound {piv : Fin r → V} (hr : 3≤r) (h : PivotCore G r r S piv)
    {I : List (Fin r)} (hIn : I.Nodup) (hIl : I.length+3≤r)
    (hFull : ∀ i, i∉I → (row G S piv i).length=r) :
    G.Bound (rowsOf G S piv I++doubles G S piv) I.length := by
  let T := rowsOf G S piv I++doubles G S piv
  let P := I.map piv
  let f := fun x => P.contains x
  let K := (List.finRange r).filter (fun k => decide (k∉I))
  have hKn : K.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange _)
  have hK (k : Fin r) : k∈K ↔ k∉I := by simp [K]
  have hKl : K.length+I.length=r := by
    have hp := (Graph.subset_perm (List.finRange r) I (List.nodup_finRange _) hIn
      (fun _ _ => List.mem_finRange _)).length_eq
    simpa [K,List.length_append] using hp
  have hTS : T⊆S := List.append_subset.mpr ⟨rows_sub I,(List.filter_sublist ..).subset⟩
  have hP (i : Fin r) (hi : i∈I) : piv i∈T :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,by simp [row,h.piv_mem]⟩)
  have hTDis (k : Fin r) (hk : k∈K) (x : V) (hx : x∈T) : x∉row G S piv k := by
    intro hh
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨j,hj,hjr⟩ := List.mem_flatMap.mp hx
      exact (hK k).mp hk (row_disjoint h hjr hh ▸ hj)
    · exact row_not_double h hh hx
  intro Z hZT hZ
  by_cases hh : Z.length≤I.length
  · exact hh
  exfalso
  let J₀ := Z.take (I.length+1)
  have hJZ : J₀<+Z := List.take_sublist ..
  have hJ₀ : G.Ind J₀ := ⟨hJZ.nodup hZ.1,fun x hx y hy => hZ.2 _ (hJZ.subset hx) _ (hJZ.subset hy)⟩
  have hJL₀ : J₀.length=I.length+1 := by
    simp [J₀,List.length_take,Nat.min_eq_left (show I.length+1≤Z.length by omega)]
  let prop := fun J : List V => G.Ind J ∧ J⊆T ∧ J.length=I.length+1
  obtain ⟨J,⟨hJ,hJT,hJL⟩,hmax⟩ :=
    score_max_exists prop (fun J => (J.filter f).length) (I.length+1) (fun U hU => by
      have hh := List.length_filter_le f U
      rw [hU.2.2] at hh
      exact hh) J₀ ⟨hJ₀,fun _ hu => hZT (hJZ.subset hu),hJL₀⟩
  let Jp := J.filter f
  let Jn := J.filter (fun x => !f x)
  let A := I.filter (fun i => J.contains (piv i))
  let B := I.filter (fun i => !J.contains (piv i))
  have hAn : A.Nodup := (List.filter_sublist ..).nodup hIn
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hIn
  have hB (i : Fin r) (hi : i∈B) : i∈I ∧ piv i∉J := by simpa [B] using hi
  have hAB : A.length+B.length=I.length := by
    simpa [A,B,List.length_append] using (List.filter_append_perm (fun i => J.contains (piv i)) I).length_eq
  have hJJ : Jp.length+Jn.length=J.length := by
    simpa [Jp,Jn,List.length_append] using (List.filter_append_perm f J).length_eq
  have hAp : A.map piv~Jp := (List.perm_ext_iff_of_nodup (pivot_map_nodup h hAn)
    ((List.filter_sublist ..).nodup hJ.1)).mpr (by
      intro x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        have h1 : i∈I ∧ piv i∈J := by simpa [A] using hi
        have h2 : piv i∈P := List.mem_map.mpr ⟨i,h1.1,rfl⟩
        exact List.mem_filter.mpr ⟨h1.2,by simpa [f] using h2⟩
      · intro hx
        have h1 : x∈J ∧ x∈P := by simpa [Jp,f] using hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h1.2
        exact List.mem_map.mpr ⟨i,by simp [A,hi,h1.1],rfl⟩)
  have hApL : A.length=Jp.length := by simpa using hAp.length_eq
  have hRel : Jn.length=B.length+1 := by omega
  have hjS : J⊆S := fun _ hx => hTS (hJT hx)
  have hJnS : Jn⊆S := fun _ hx => hjS (List.mem_filter.mp hx).1
  have hJnnp (x : V) (hx : x∈Jn) (i : Fin r) : x≠piv i := by
    by_cases hi : i∈I
    · intro he
      have hno : x∉P := by simpa [Jn,f] using (List.mem_filter.mp hx).2
      exact hno (List.mem_map.mpr ⟨i,hi,he.symm⟩)
    · exact anti_rows_of h (hJT (List.mem_filter.mp hx).1) hi
  have hdegB (i : Fin r) (hi : i∈B) : 2≤G.deg Jn (piv i) := by
    have hd := absent_pivot_two h hIn hP hJ hJT hJL
      (fun U hU hUT hUl => hmax U ⟨hU,hUT,hUl⟩) (hB i hi).1 (hB i hi).2
    have hEq : Jn.filter (G.adj (piv i))=J.filter (G.adj (piv i)) := by
      simp only [Jn,List.filter_filter]
      apply List.filter_congr
      intro x hx
      cases ha : G.adj (piv i) x
      · simp
      · have hnot : x∉P := by
          intro hP'
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hP'
          rw [h.piv_ind] at ha
          contradiction
        simp [f,hnot]
    change 2≤(Jn.filter (G.adj (piv i))).length
    rw [hEq]
    exact hd
  have hxB := G.cross_ge_of_deg (B.map piv) Jn 2 (fun u hu => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact hdegB i hi)
  have hBKn : (B++K).Nodup := List.nodup_append.mpr ⟨hBn,hKn,fun a ha d hd he => by
    subst d
    exact (hK a).mp hd (hB a ha).1⟩
  have hxAll := G.cross_le_of_deg Jn ((B++K).map piv) 2 (fun u hu =>
    Nat.le_trans (degree_on_pivots (G:=G) (piv:=piv) (B++K) hBKn u) (h.mask_card u (hJnS hu) (hJnnp u hu)).2)
  rw [G.cross_sym Jn _,List.map_append,G.cross_append_left] at hxAll
  let Bad := K.filter (fun k => decide (0<G.deg Jn (piv k)))
  let Good := K.filter (fun k => !decide (0<G.deg Jn (piv k)))
  have hpKG : Bad++Good~K := List.filter_append_perm _ _
  have hxBad := G.cross_ge_of_deg (Bad.map piv) Jn 1 (fun u hu => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact of_decide_eq_true (List.mem_filter.mp hi).2)
  have hpKg := G.cross_perm_left (hpKG.map piv) Jn
  rw [List.map_append,G.cross_append_left] at hpKg
  have hng := G.cross_nonneg (Good.map piv) Jn
  simp only [List.length_map] at hxB hxBad
  have hBad : Bad.length≤2 := by omega
  obtain ⟨U,hUL,hUJ,hUW⟩ := full_rows_representatives hr h hJ hjS Bad
    ((List.filter_sublist ..).nodup hKn) (by omega)
    (fun k hk => hFull k ((hK k).mp (List.mem_filter.mp hk).1))
    (fun k hk x hx => hTDis k (List.mem_filter.mp hk).1 x (hJT hx))
  have hGn : Good.Nodup := (List.filter_sublist ..).nodup hKn
  have hG (i : Fin r) (hi : i∈Good) : i∈K ∧ G.deg Jn (piv i)=0 := by
    have hh := List.mem_filter.mp hi
    have hz : ¬0<G.deg Jn (piv i) := by simpa using hh.2
    exact ⟨hh.1,by omega⟩
  have hAnt (x : V) (hx : x∈U++J) (k : Fin r) (hk : k∈Good) :
      x≠piv k ∧ G.adj x (piv k)=false := by
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨i,hi,hxr⟩ := hUW x hx
      have hne : k≠i := by
        intro e
        subst k
        have hh : 0<G.deg Jn (piv i) := of_decide_eq_true (List.mem_filter.mp hi).2
        have hz := (hG i hk).2
        omega
      refine ⟨?_,row_other h hxr hne⟩
      intro e
      have hkr : x∈row G S piv k := by simp [row,e,h.piv_mem]
      exact hne (row_disjoint h hxr hkr).symm
    · refine ⟨anti_rows_of h (hJT hx) ((hK k).mp (hG k hk).1),?_⟩
      by_cases hxp : x∈P
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hxp
        exact h.piv_ind i k
      · have hxn : x∈Jn := by simp [Jn,f,hx,hxp]
        exact (G.symm _ _).trans (EG617Regular.deg_zero G (hG k hk).2 hxn)
  have hInd := G.ind_append hUJ (pivots_ind h hGn) (by
    intro x hx hx'
    obtain ⟨k,hk,hkx⟩ := List.mem_map.mp hx'
    exact (hAnt x hx k hk).1 hkx.symm) (by
      intro x hx y hy
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
      exact (hAnt x hx k hk).2)
  have hSub : (U++J)++Good.map piv⊆S := List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨fun x hx => by
      obtain ⟨i,_,hxi⟩ := hUW x hx
      exact row_sub i hxi, hjS⟩,fun x hx => by
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
        exact h.piv_mem k⟩
  have hb' := h.bound _ hSub hInd
  have hKG := hpKG.length_eq
  simp only [List.length_append,List.length_map,hUL,hJL] at hb' hKG
  omega

private theorem shortened_core {piv : Fin r → V} (hr : 3≤r) (h : PivotCore G r r S piv)
    {I : List (Fin r)} (hIn : I.Nodup) (hIl : I.length+3≤r)
    (hFull : ∀ i, i∉I → (row G S piv i).length=r) :
    PivotCore G r I.length (rowsOf G S piv I++doubles G S piv) (fun j => piv (I.get j)) := by
  let T := rowsOf G S piv I++doubles G S piv
  let K := (List.finRange r).filter (fun k => decide (k∉I))
  have hp : K++I~List.finRange r := by
    simpa [K] using Graph.subset_perm (List.finRange r) I (List.nodup_finRange _) hIn
      (fun _ _ => List.mem_finRange _)
  have hzero : (K.map (deficit G r S piv)).sum=0 := by
    have hz : ∀ i∈K,deficit G r S piv i=0 := by
      intro i hi
      have hh : i∉I := by simpa [K] using (List.mem_filter.mp hi).2
      simp [deficit,hFull i hh]
    have aux (A : List (Fin r)) (ha : ∀ i∈A,deficit G r S piv i=0) :
        (A.map (deficit G r S piv)).sum=0 := by
      induction A with
      | nil => rfl
      | cons a A ih =>
        simp [ha a (by simp),ih (fun _ hi => ha _ (by simp [hi]))]
    exact aux K hz
  have sum_perm {A B : List Nat} (h : A~B) : A.sum=B.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y T => simp [Nat.add_left_comm]
    | trans _ _ ih ih' => exact ih.trans ih'
  have hEq := sum_perm (hp.map (deficit G r S piv))
  rw [List.map_append,List.sum_append,hzero,Nat.zero_add] at hEq
  have hD := doubles_card hr h
  have hR := rows_deficit_sum hr h I
  have hSize : T.length=r*I.length+1 := by
    change (rowsOf G S piv I++doubles G S piv).length=_
    rw [List.length_append]
    omega
  have hTn : T.Nodup := List.nodup_append.mpr ⟨rows_nodup h hIn,
    (List.filter_sublist ..).nodup h.nodup,fun x hx y hy he => by
      subst y
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
      exact row_not_double h hj hy⟩
  have hTS : T⊆S := List.append_subset.mpr ⟨rows_sub I,(List.filter_sublist ..).subset⟩
  have hP (i : Fin r) (hi : i∈I) : piv i∈T :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,by simp [row,h.piv_mem]⟩)
  exact core_restrict h hTn hTS hIn hP hSize (shortened_bound hr h hIn hIl hFull)

private theorem full_row_reduction {piv : Fin r → V} (hr : 3≤r)
    (h : PivotCore G r r S piv)
    (hnear : ((List.finRange r).filter (fun i => decide (0<deficit G r S piv i))).length+3≤r) :
    ∃ (m : Nat) (T : List V) (q : Fin m → V),
      1≤m ∧ m≤r-3 ∧ T⊆S ∧ PivotCore G r m T q := by
  let I := (List.finRange r).filter (fun i => decide (0<deficit G r S piv i))
  have hIn : I.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange r)
  have hFull (i : Fin r) (hi : i∉I) : (row G S piv i).length=r := by
    have hn : ¬0<deficit G r S piv i := fun hh => hi (by simp [I,hh])
    have he := row_le hr h i
    unfold deficit at hn
    omega
  have hC := shortened_core hr h hIn hnear hFull
  have hm : 1≤I.length := by
    by_cases hm : 1≤I.length
    · exact hm
    · have hsize := hC.size
      have h0 : I.length=0 := by omega
      rw [h0,Nat.mul_zero,Nat.zero_add] at hsize
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hsize
      have hh := hC.bound [x] (by simp [hx]) (G.ind_single x)
      simp [h0] at hh
  exact ⟨I.length,_,_,hm,by change I.length+3≤r at hnear; omega,
    List.append_subset.mpr ⟨rows_sub I,(List.filter_sublist ..).subset⟩,hC⟩

end DeleteFull

section Reduction
/-- TUR w kazdej barwie: gotowe, z Etapu 19. -/
theorem tur_of_balanced {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced r c) (i : Fin r)
    (S : List (Fin (r*r+1))) : Tur (colorGraph c hs i) r S :=
  fun _ hT _ k => EG617Higher.color_tur_cap_general hs hb i hT k

variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}

section WM4
variable {V : Type} [DecidableEq V] (G : Graph V)

private theorem wm_sum_mono (A : List V) (f g : V → Int)
    (h : ∀ x∈A,f x≤g x) : sumOn f A≤sumOn g A := by
  induction A with
  | nil => exact Int.le_refl 0
  | cons a A ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    change f a+sumOn f A≤g a+sumOn g A
    omega

private theorem wm_sum_smul (A : List V) (t : Int) (f : V → Int) :
    sumOn (fun x => t*f x) A=t*sumOn f A := by
  induction A with
  | nil => simp [sumOn]
  | cons a A ih =>
    change t*f a+sumOn (fun x => t*f x) A=t*(f a+sumOn f A)
    rw [ih,Int.mul_add]

private theorem wm_sum_const (A : List V) (t : Int) :
    sumOn (fun _ => t) A=t*(A.length:Int) := by
  induction A with
  | nil => simp [sumOn]
  | cons a A ih =>
    change t+sumOn (fun _ => t) A=t*((A.length+1:Nat):Int)
    rw [ih,Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one]
    omega

private theorem wm_nat_sum_perm {A B : List V} (hp : A~B) (f : V → Nat) :
    (A.map f).sum=(B.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y T => simp [Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem wm_nat_sum_upper (A : List V) (f : V → Nat) (k : Nat)
    (h : ∀ x∈A,f x≤k) : (A.map f).sum≤k*A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem wm4_middle (S : List V) (hn : S.Nodup) {k s : Nat}
    (hK : ∀ A : List V,A⊆S → Clique G A → A.length≤k) (hS : G.Bound S s)
    (hlo : ∀ x∈S,k≤G.deg S x) (hhi : ∀ x∈S,G.deg S x≤2*k) :
    (3*(k:Int))*S.length-(s:Int)*k*(2*(k:Int)+1)≤G.edges2 S := by
  let q := fun x => G.deg S x+1
  let w := fun x => 2*k+1-q x
  let P := fun A : List V => G.Ind A ∧ A⊆S
  have Pnil : P [] := ⟨G.ind_nil,by simp⟩
  have hP (A : List V) (ha : P A) : A.length≤S.length := ha.1.1.length_le_of_subset ha.2
  obtain ⟨L,hL,hmax⟩ := score_max_exists P List.length S.length hP [] Pnil
  let P' := fun A : List V => P A ∧ A.length=L.length
  have hP' (A : List V) (ha : P' A) : (A.map w).sum≤(2*k+1)*S.length := by
    have hh := wm_nat_sum_upper A w (2*k+1) (fun x _ => Nat.sub_le ..)
    exact Nat.le_trans hh (Nat.mul_le_mul_left _ (hP A ha.1))
  obtain ⟨I,⟨⟨hI,hIS⟩,hIL⟩,hw⟩ := score_max_exists P' (fun A => (A.map w).sum)
    ((2*k+1)*S.length) hP' L ⟨hL,rfl⟩
  have hiMax (A : List V) (ha : G.Ind A) (haS : A⊆S) : A.length≤I.length := by
    rw [hIL]
    exact hmax A ⟨ha,haS⟩
  have hiWeight (A : List V) (ha : G.Ind A) (haS : A⊆S) (haL : A.length=I.length) :
      (A.map w).sum≤(I.map w).sum :=
    hw A ⟨⟨ha,haS⟩,haL.trans hIL⟩
  let e := fun i x : V => (x == i) || G.adj i x
  let C := fun x => I.filter (fun i => e i x)
  let priv := fun i x => decide (C x=[i])
  let U := fun i => S.filter (priv i)
  have hcSelf (x : V) : e x x=true := by simp [e]
  have hcAdj (i x : V) (hh : G.adj i x=true) : e i x=true := by simp [e,hh]
  have hCpos (x : V) (hx : x∈S) : 1≤(C x).length := by
    apply List.length_pos_iff.mpr
    intro he
    have hh : ∀ i∈I,e i x=false := by
      intro i hi
      cases ha : e i x
      · rfl
      · have hm : i∈C x := List.mem_filter.mpr ⟨hi,ha⟩
        rw [he] at hm
        contradiction
    have hxi : x∉I := by
      intro hi
      have hh' := hh x hi
      rw [hcSelf x] at hh'
      contradiction
    have hann (i : V) (hi : i∈I) : G.adj x i=false := by
      cases he : G.adj x i
      · rfl
      · have ha := hcAdj i x ((G.symm _ _).trans he)
        rw [hh i hi] at ha
        contradiction
    have hi' := G.ind_cons hI hxi hann
    have hs' : x::I⊆S := by
      intro y hy
      exact (List.mem_cons.mp hy).elim (fun h => h.symm ▸ hx) (fun h => hIS h)
    have hM := hiMax _ hi' hs'
    simp only [List.length_cons] at hM
    omega
  have hDrop (i : V) (hi : i∈I) : (I.erase i).length+1=I.length := by
    rw [List.length_erase_of_mem hi]
    have hl := List.length_pos_iff_exists_mem.mpr ⟨i,hi⟩
    omega
  have hEr (i : V) : I.erase i⊆I := List.erase_sublist.subset
  have hErInd (i : V) : G.Ind (I.erase i) :=
    ⟨List.erase_sublist.nodup hI.1,fun a ha b hb => hI.2 _ (hEr i ha) _ (hEr i hb)⟩
  have huAdj (i x : V) (hx : x∈U i) (j : V) (hj : j∈I.erase i) :
      x≠j ∧ G.adj x j=false := by
    have hxo : C x=[i] := of_decide_eq_true (List.mem_filter.mp hx).2
    have hne : j≠i := by
      intro he
      exact hI.1.not_mem_erase (he ▸ hj)
    have hjc : e j x=false := by
      cases hh : e j x
      · rfl
      · have hm : j∈C x := List.mem_filter.mpr ⟨hEr i hj,hh⟩
        rw [hxo] at hm
        exact False.elim (hne (List.mem_singleton.mp hm))
    refine ⟨?_,?_⟩
    · intro he
      subst j
      rw [hcSelf] at hjc
      contradiction
    · cases ha : G.adj x j
      · rfl
      · have hh := hcAdj j x ((G.symm _ _).trans ha)
        rw [hjc] at hh
        contradiction
  have huNot (i x : V) (hx : x∈U i) : x∉I.erase i := fun hh => (huAdj i x hx x hh).1 rfl
  have huS (i : V) : U i⊆S := (List.filter_sublist ..).subset
  have huCliq (i : V) (hi : i∈I) : Clique G (U i) := by
    refine ⟨(List.filter_sublist ..).nodup hn,?_⟩
    intro x hx y hy hne
    cases ha : G.adj x y
    · exfalso
      have hY := G.ind_cons (v:=y) (hErInd i) (huNot i y hy) (fun z hz => (huAdj i y hy z hz).2)
      have hX := G.ind_cons (v:=x) hY (fun hh => (List.mem_cons.mp hh).elim hne (huNot i x hx))
        (fun z hz => (List.mem_cons.mp hz).elim (fun hh => hh ▸ ha) (fun hh => (huAdj i x hx z hh).2))
      have hSub : x::y::I.erase i⊆S := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact huS i hx
        · rcases List.mem_cons.mp hz with rfl|hz
          · exact huS i hy
          · exact hIS (hEr i hz)
      have hLw := hiMax _ hX hSub
      simp only [List.length_cons] at hLw
      have hd := hDrop i hi
      omega
    · rfl
  have hPrivQ (i : V) (hi : i∈I) (x : V) (hx : x∈U i) : q i≤q x := by
    have hA := G.ind_cons (v:=x) (hErInd i) (huNot i x hx) (fun z hz => (huAdj i x hx z hz).2)
    have hSub : x::I.erase i⊆S := by
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ huS i hx) (fun hz => hIS (hEr i hz))
    have hD := hDrop i hi
    have hMax := hiWeight _ hA hSub (by simpa using hD)
    have hPerm := wm_nat_sum_perm (List.perm_cons_erase hi).symm w
    simp only [List.map_cons,List.sum_cons] at hMax hPerm
    have h1 : q i≤2*k+1 := by
      have hh := hhi i (hIS hi)
      change G.deg S i+1≤_
      omega
    have h2 : q x≤2*k+1 := by
      have hh := hhi x (huS i hx)
      change G.deg S x+1≤_
      omega
    change 2*k+1-q x+_≤_ at hMax
    change 2*k+1-q i+_=_ at hPerm
    omega
  let a := fun x i => (k:Int)*mark (e i x)+(w i:Int)*mark (priv i x)
  have contactCount (x : V) : sumOn (fun i => (k:Int)*mark (e i x)) I=(k:Int)*(C x).length := by
    rw [wm_sum_smul,sumOn_mark]
  have hChargeX (x : V) (hx : x∈S) :
      3*(k:Int)+1-(q x:Int)≤sumOn (a x) I := by
    change _≤sumOn (fun i => (k:Int)*mark (e i x)+(w i:Int)*mark (priv i x)) I
    rw [sumOn_add,contactCount]
    have hLo : k+1≤q x := by
      have hh := hlo x hx
      change _≤G.deg S x+1
      omega
    by_cases h1 : (C x).length=1
    · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp h1
      have hiI : i∈I := by
        have hh : i∈C x := by simp [hi]
        exact (List.mem_filter.mp hh).1
      have hxU : x∈U i := List.mem_filter.mpr ⟨hx,by simp [priv,hi]⟩
      have hQ := hPrivQ i hiI x hxU
      have hwI : (w i:Int)=2*(k:Int)+1-q i := by
        have hh := hhi i (hIS hiI)
        change ((2*k+1-(G.deg S i+1):Nat):Int)=2*(k:Int)+1-(G.deg S i+1:Nat)
        omega
      have hLow := wm_sum_mono I (fun j => (w i:Int)*mark (decide (j=i)))
        (fun j => (w j:Int)*mark (priv j x)) (by
          intro j hj
          by_cases hji : j=i
          · subst j
            simp [priv,hi]
          · simp [priv,hi,hji,mark,Ne.symm hji])
      rw [wm_sum_smul,countedOnce I i hI.1 hiI,Int.mul_one] at hLow
      rw [h1,Int.natCast_one,Int.mul_one]
      omega
    · have h2 : (2:Int)≤(C x).length := by
        have hh := hCpos x hx
        omega
      have hMul := Int.mul_le_mul_of_nonneg_left h2 (show 0≤(k:Int) from Int.natCast_nonneg k)
      have hn := sumOn_ge (fun j => (w j:Int)*mark (priv j x)) I 0 (by
        intro j hj
        cases priv j x <;> simp [mark])
      simp only [Int.mul_zero] at hn
      rw [Int.mul_comm _ (2:Int)] at hMul
      omega
  have hChargeI (i : V) (hi : i∈I) :
      sumOn (fun x => a x i) S≤(k:Int)*(2*(k:Int)+1) := by
    change sumOn (fun x => (k:Int)*mark (e i x)+(w i:Int)*mark (priv i x)) S≤_
    rw [sumOn_add,wm_sum_smul,wm_sum_smul,sumOn_mark,sumOn_mark]
    have hc : (S.filter (e i)).length=q i := G.closed_length hn (hIS hi)
    have hU : (U i).length≤k := hK _ (huS i) (huCliq i hi)
    have hmul := Int.mul_le_mul_of_nonneg_left (show ((U i).length:Int)≤k by omega)
      (Int.natCast_nonneg (w i))
    have hwI : (w i:Int)=2*(k:Int)+1-q i := by
      have hh := hhi i (hIS hi)
      change ((2*k+1-(G.deg S i+1):Nat):Int)=2*(k:Int)+1-(G.deg S i+1:Nat)
      omega
    rw [hc]
    change (k:Int)*(q i:Int)+(w i:Int)*((U i).length:Int)≤_
    have hAlgebra : (k:Int)*(q i:Int)+(w i:Int)*k=(k:Int)*(2*(k:Int)+1) := by
      rw [Int.mul_comm (w i:Int) (k:Int),← Int.mul_add,hwI]
      congr 1
      omega
    omega
  have hlo' := wm_sum_mono S (fun x => 3*(k:Int)+1-(q x:Int))
    (fun x => sumOn (a x) I) hChargeX
  rw [sumOn_comm a S I] at hlo'
  have hu' := wm_sum_mono I (fun i => sumOn (fun x => a x i) S)
    (fun _ => (k:Int)*(2*(k:Int)+1)) hChargeI
  rw [wm_sum_const] at hu'
  have hcount : (I.length:Int)≤s := by
    have hh := hS I hIS hI
    omega
  have hNon : 0≤(k:Int)*(2*(k:Int)+1) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hmu := Int.mul_le_mul_of_nonneg_left hcount hNon
  have he : sumOn (fun x => 3*(k:Int)+1-(q x:Int)) S=
      3*(k:Int)*S.length-G.edges2 S := by
    have hEq : (fun x => 3*(k:Int)+1-(q x:Int)) =
        (fun x => 3*(k:Int)+(-1)*(G.deg S x:Int)) := by
      funext x
      simp only [q,Int.natCast_add,Int.natCast_one]
      omega
    rw [hEq,sumOn_add,wm_sum_const,wm_sum_smul]
    change 3*(k:Int)*S.length+(-1)*G.edges2 S=_
    omega
  rw [he] at hlo'
  have hComm : (k:Int)*(2*(k:Int)+1)*s=(s:Int)*k*(2*(k:Int)+1) := by
    ac_rfl
  rw [hComm] at hmu
  omega

private theorem wm4 (S : List V) (hn : S.Nodup) {k s : Nat}
    (hK : ∀ A : List V,A⊆S → Clique G A → A.length≤k) (hS : G.Bound S s) :
    (3*(k:Int))*S.length-(s:Int)*k*(2*(k:Int)+1)≤G.edges2 S := by
  by_cases h0 : S=[]
  · subst S
    have hh := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg k))
      (show 0≤2*(k:Int)+1 by omega)
    simp only [List.length_nil,Int.natCast_zero,Int.mul_zero,Graph.edges2,Graph.cross_nil_left]
    omega
  obtain ⟨v,hv,hmin⟩ := Graph.argmin_list (G.deg S) S h0
  by_cases hSmall : G.deg S v<k
  · let C := G.closed S v
    let F := G.outside S [v]
    have hCF : C++F~S := G.closed_perm S v
    have hl := hCF.length_eq
    rw [List.length_append] at hl
    have hc : C.length=G.deg S v+1 := G.closed_length hn hv
    have hcl : C.length≤k := by omega
    have hcp : 0<C.length := by omega
    have hD : F.length<S.length := by omega
    have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
    have hFS : F⊆S := fun _ hx => (G.outside_mem.mp hx).1
    have hFB : G.Bound F (s-1) := G.outside_bound hS (G.ind_single v) (by simpa using hv)
    have hRec := wm4 F hFn (k:=k) (s:=s-1)
      (fun A hA hC => hK A (fun _ hx => hFS (hA hx)) hC) hFB
    have hRemove := G.removed_closed_bound S C F hCF
      (fun x hx => by
        have hSub : C⊆S := (List.filter_sublist ..).subset
        have he := hmin x (hSub hx)
        omega) hcp
    have hs' : 1≤s := hS [v] (by simpa using hv) (G.ind_single v)
    have hCast : ((s-1:Nat):Int)=(s:Int)-1 := by omega
    rw [hCast] at hRec
    have hprod := Int.mul_nonneg (show 0≤(k:Int)-C.length by omega)
      (show 0≤2*(k:Int)+1-C.length by omega)
    have hIdentity (K A : Int) :
        (K-A)*(2*K+1-A)=A*(A-1)-3*K*A+K*(2*K+1) := by grind
    rw [hIdentity] at hprod
    have hsum : (S.length:Int)=C.length+F.length := by omega
    have hAlg (K M A B : Int) :
        3*K*(A+B)-M*K*(2*K+1)
        = (3*K*B-(M-1)*K*(2*K+1))+(3*K*A-K*(2*K+1)) := by grind
    rw [hsum,hAlg]
    omega
  · by_cases hLarge : ∃ v∈S,2*k<G.deg S v
    · obtain ⟨u,hu,hdu⟩ := hLarge
      let F := S.erase u
      have hF : u::F~S := (List.perm_cons_erase hu).symm
      have hl := hF.length_eq
      simp only [List.length_cons] at hl
      have hD : F.length<S.length := by omega
      have hFn : F.Nodup := List.erase_sublist.nodup hn
      have hFS : F⊆S := List.erase_sublist.subset
      have hRec := wm4 F hFn (k:=k) (s:=s)
        (fun A hA hC => hK A (fun _ hx => hFS (hA hx)) hC) (G.bound_mono hS hFS)
      have hRem := G.removed_vertex S F u hF
      have hL : (S.length:Int)=(F.length:Int)+1 := by omega
      rw [hL,Int.mul_add,Int.mul_one]
      omega
    · exact wm4_middle G S hn hK hS
        (fun u hu => by have hh := hmin u hu; omega)
        (fun u hu => by
          by_cases h : G.deg S u≤2*k
          · exact h
          · exact False.elim (hLarge ⟨u,hu,by omega⟩))
termination_by S.length

end WM4

/-- T2. Najrzadsza barwa ma K_r (lemat WM4, `XN.md` §1.2-1.3). -/
theorem exists_clique_of_balanced (hr : 4 ≤ r) (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced r c) :
    ∃ (j : Fin r) (Q : List (Fin (r*r+1))), Clique (colorGraph c hs j) Q ∧ Q.length = r := by
  obtain ⟨j,hj⟩ := rare_color (by omega : 0<r) c hs
  let S := List.finRange (r*r+1)
  let G := colorGraph c hs j
  apply Classical.byContradiction
  intro hn
  have hK (A : List (Fin (r*r+1))) (_ : A⊆S) (hA : Clique G A) : A.length≤r-1 := by
    by_cases h : A.length≤r-1
    · exact h
    · let B := A.take r
      have hB : B<+A := List.take_sublist ..
      have hBn := hB.nodup hA.1
      have hBl : B.length=r := by
        simp [B,List.length_take,Nat.min_eq_left (show r≤A.length by omega)]
      exact False.elim (hn ⟨j,B,⟨hBn,fun x hx y hy => hA.2 x (hB.subset hx) y (hB.subset hy)⟩,hBl⟩)
  have he := wm4 G S (List.nodup_finRange _) (k:=r-1) (s:=r) hK (balanced_bounds hs hb j S)
  have hL : (S.length:Int)=(r:Int)*r+1 := by simp [S]
  have hR : ((r-1:Nat):Int)=(r:Int)-1 := by omega
  rw [hL,hR] at he
  have hAlgebra (R : Int) :
      3*(R-1)*(R*R+1)-R*(R-1)*(2*(R-1)+1) = R*(R*R+1)+R-3 := by grind
  rw [hAlgebra] at he
  change G.edges2 S≤(r:Int)*((r:Int)*r+1) at hj
  omega

private theorem flat_nodup {A B : Type} [DecidableEq A] (I : List A) (f : A → List B)
    (hI : I.Nodup) (hn : ∀ i∈I,(f i).Nodup)
    (hd : ∀ i∈I,∀ j∈I,∀ x∈f i, x∈f j → i=j) : (I.flatMap f).Nodup := by
  induction I with
  | nil => simp
  | cons i I ih =>
    obtain ⟨hi,hIn⟩ := List.nodup_cons.mp hI
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hn i (by simp),ih hIn (fun j hj => hn j (by simp [hj]))
      (fun a ha b hb x hx hy => hd a (by simp [ha]) b (by simp [hb]) x hx hy),?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨j,hj,hxj⟩ := List.mem_flatMap.mp hy
    exact hi ((hd i (by simp) j (by simp [hj]) x hx hxj).symm ▸ hj)

private theorem sum_base {A : Type} (I : List A) (f : A → Nat)
    (h : ∀ i∈I,1≤f i) : (I.map f).sum=I.length+(I.map (fun i => f i-1)).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem sum_lower {A : Type} (I : List A) (f : A → Nat) (k : Nat)
    (h : ∀ i∈I,k≤f i) : k*I.length≤(I.map f).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem sum_atom {A : Type} {I : List A} {f : A → Nat} {i : A}
    (hi : i∈I) : f i≤(I.map f).sum := by
  induction I with
  | nil => simp at hi
  | cons j I ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    · have h := ih hi
      omega

private theorem sum_two_atoms {A : Type} {I : List A} {f : A → Nat} {i j : A}
    (hi : i∈I) (hj : j∈I) (hne : i≠j) : f i+f j≤(I.map f).sum := by
  induction I with
  | nil => simp at hi
  | cons a I ih =>
    change f i+f j≤f a+(I.map f).sum
    rcases List.mem_cons.mp hi with hia|hi
    · have h := sum_atom (f:=f) ((List.mem_cons.mp hj).resolve_left (fun e => hne (hia.trans e.symm)))
      rw [hia]
      omega
    · rcases List.mem_cons.mp hj with hja|hj
      · have h := sum_atom (f:=f) hi
        rw [hja]
        omega
      · have h := ih hi hj
        omega

private theorem pivots_from_clique (hr : 4≤r) (hs : ∀ x y, c x y=c y x)
    (hb : EG617.Balanced r c) (j : Fin r) (Q : List (Fin (r*r+1)))
    (hQ : Clique (colorGraph c hs j) Q) (hL : Q.length=r) :
    ∃ (i : Fin r) (piv : Fin r → Fin (r*r+1)),
      PivotCore (colorGraph c hs i) r r (List.finRange (r*r+1)) piv := by
  let S := List.finRange (r*r+1)
  let W := S.filter (fun x => !Q.contains x)
  let I := (List.finRange r).filter (fun i => decide (i≠j))
  let p := fun a : Fin r => Q.get (Fin.cast hL.symm a)
  have hpQ (a : Fin r) : p a∈Q := List.get_mem ..
  have hQp (x : Fin (r*r+1)) (hx : x∈Q) : ∃ a,p a=x := by
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hx
    exact ⟨Fin.cast hL a,ha⟩
  have hpI (a b : Fin r) (he : p a=p b) : a=b := by
    apply Fin.ext
    have hh := index_inj (I:=Q) hQ.1 he
    exact congrArg (fun k : Fin Q.length => k.val) hh
  have hI (a : Fin r) : a∈I ↔ a≠j := by simp [I]
  have hIL : I.length+1=r := by
    have h := (Graph.subset_perm (List.finRange r) [j] (List.nodup_finRange _) (by simp) (by simp)).length_eq
    simpa [I,List.length_append] using h
  have hS : S.Nodup := List.nodup_finRange _
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hS
  have hWl : W.length+r=r*r+1 := by
    have hh := (Graph.subset_perm S Q hS hQ.1 (fun _ _ => List.mem_finRange _)).length_eq
    simpa [W,S,List.length_append,hL] using hh
  have houtside (x : Fin (r*r+1)) (hx : x∈W) : x∉Q := by simpa [W] using (List.mem_filter.mp hx).2
  have hbW (x : Fin (r*r+1)) (hx : x∈W) (a : Fin r) (ha : a∈I) :
      1≤(colorGraph c hs a).deg Q x := by
    let G := colorGraph c hs a
    by_cases h : 1≤G.deg Q x
    · exact h
    · have hno : G.deg Q x=0 := by omega
      have hqi := EG617Small.color_clique_independent hs (Ne.symm ((hI a).mp ha)) hQ
      have hI' := G.ind_cons (v:=x) hqi (houtside x hx)
        (fun y hy => EG617Regular.deg_zero G hno hy)
      have hh := balanced_bounds hs hb a S (x::Q) (fun _ _ => List.mem_finRange _) hI'
      simp only [List.length_cons,hL] at hh
      omega
  have hBudget (x : Fin (r*r+1)) (hx : x∈W) :
      (I.map (fun a => (colorGraph c hs a).deg Q x-1)).sum≤1 := by
    let F := fun a => Q.filter ((colorGraph c hs a).adj x)
    have hN : (I.flatMap F).Nodup := flat_nodup I F
      ((List.filter_sublist ..).nodup (List.nodup_finRange _))
      (fun _ _ => (List.filter_sublist ..).nodup hQ.1)
      (fun a _ b _ y hy hz => by
        have h1 := (List.mem_filter.mp hy).2
        have h2 := (List.mem_filter.mp hz).2
        simp [colorGraph] at h1 h2
        exact h1.2.symm.trans h2.2)
    have hsub : I.flatMap F⊆Q := by
      intro y hy
      obtain ⟨a,_,hh⟩ := List.mem_flatMap.mp hy
      exact (List.mem_filter.mp hh).1
    have he := hN.length_le_of_subset hsub
    rw [List.length_flatMap,hL] at he
    change (I.map (fun a => (colorGraph c hs a).deg Q x)).sum≤r at he
    have hsum := sum_base I (fun a => (colorGraph c hs a).deg Q x) (hbW x hx)
    omega
  let D := fun a => W.filter (fun x => decide ((colorGraph c hs a).deg Q x=2))
  have hDi : ∃ i∈I,(D i).length≤r := by
    apply Classical.byContradiction
    intro hn
    have hnod : (I.flatMap D).Nodup := flat_nodup I D
      ((List.filter_sublist ..).nodup (List.nodup_finRange _))
      (fun _ _ => (List.filter_sublist ..).nodup hWn) (by
        intro a ha b hb' x hxa hxb
        by_cases hab : a=b
        · exact hab
        · have hx : x∈W := (List.mem_filter.mp hxa).1
          have h1 : (colorGraph c hs a).deg Q x=2 := of_decide_eq_true (List.mem_filter.mp hxa).2
          have h2 : (colorGraph c hs b).deg Q x=2 := of_decide_eq_true (List.mem_filter.mp hxb).2
          have hh := sum_two_atoms (f:=fun a => (colorGraph c hs a).deg Q x-1) ha hb' hab
          have hbd := hBudget x hx
          omega)
    have hsub : I.flatMap D⊆W := by
      intro x hx
      obtain ⟨a,_,hh⟩ := List.mem_flatMap.mp hx
      exact (List.mem_filter.mp hh).1
    have h := hnod.length_le_of_subset hsub
    rw [List.length_flatMap] at h
    have hD (a : Fin r) (ha : a∈I) : r+1≤(D a).length := by
      by_cases hh : (D a).length≤r
      · exact False.elim (hn ⟨a,ha,hh⟩)
      · omega
    have hmul := sum_lower I (fun a => (D a).length) (r+1) hD
    have hir : r=I.length+1 := hIL.symm
    have hprod : (r+1)*I.length+(r+1)=r*r+r := by
      calc (r+1)*I.length+(r+1)=(r+1)*(I.length+1) := (Nat.mul_succ ..).symm
           _ = (r+1)*r := by rw [hIL]
           _ = r*r+r := by rw [Nat.add_mul,Nat.one_mul]
    omega
  obtain ⟨i,hi,hDr⟩ := hDi
  let G := colorGraph c hs i
  have hI' := EG617Small.color_clique_independent hs (Ne.symm ((hI i).mp hi)) hQ
  have hpi (a b : Fin r) : G.adj (p a) (p b)=false := hI'.2 _ (hpQ a) _ (hpQ b)
  have mask_deg (x : Fin (r*r+1)) : (mask G p x).length=G.deg Q x := by
    let A := mask G p x
    let B := Q.filter (G.adj x)
    have hAn : A.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange _)
    have hPn : (A.map p).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {a b} _ _ hne hh => hne (hpI a b hh))
        (List.nodup_iff_pairwise_ne.mp hAn)
    have hperm : A.map p~B := (List.perm_ext_iff_of_nodup hPn ((List.filter_sublist ..).nodup hQ.1)).mpr (by
      intro y
      constructor
      · intro hy
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
        exact List.mem_filter.mpr ⟨hpQ a,mem_mask.mp ha⟩
      · intro hy
        obtain ⟨a,rfl⟩ := hQp y (List.mem_filter.mp hy).1
        exact List.mem_map.mpr ⟨a,mem_mask.mpr (List.mem_filter.mp hy).2,rfl⟩)
    have hl := hperm.length_eq
    rw [List.length_map] at hl
    exact hl
  refine ⟨i,p,⟨hS,by simp,balanced_bounds hs hb i S,tur_of_balanced hs hb i S,
    fun _ => List.mem_finRange _,hpI,hpi,?_,?_⟩⟩
  · intro x hx hxp
    have hxQ : x∉Q := fun hh => by
      obtain ⟨a,ha⟩ := hQp x hh
      exact hxp a ha.symm
    have hxW : x∈W := by simp [W,S,hxQ]
    rw [mask_deg x]
    have h1 := hbW x hxW i hi
    have hh := sum_atom (f:=fun a => (colorGraph c hs a).deg Q x-1) hi
    have hbd := hBudget x hxW
    change 1≤G.deg Q x at h1
    change G.deg Q x-1≤_ at hh
    exact ⟨h1,by omega⟩
  · have hsub : doubles G S p⊆D i := by
      intro x hx
      have h2 : (mask G p x).length=2 := by simpa [doubles] using (List.mem_filter.mp hx).2
      have hxQ : x∉Q := by
        intro hx'
        have hd : G.deg Q x=0 := by
          change (Q.filter (G.adj x)).length=0
          rw [List.filter_eq_nil_iff.mpr (fun y hy hh => by
            rw [hI'.2 x hx' y hy] at hh
            contradiction)]
          rfl
        rw [mask_deg x,hd] at h2
        contradiction
      have hxW : x∈W := by simp [W,(List.mem_filter.mp hx).1,hxQ]
      exact List.mem_filter.mpr ⟨hxW,decide_eq_true ((mask_deg x).symm.trans h2)⟩
    exact Nat.le_trans (((List.filter_sublist ..).nodup hS).length_le_of_subset hsub) hDr


/-- T3. Wybor barwy i pivotow (`XN.md` §2). -/
theorem pivots_of_balanced (hr : 4 ≤ r) (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced r c) :
    ∃ (i : Fin r) (piv : Fin r → Fin (r*r+1)),
      PivotCore (colorGraph c hs i) r r (List.finRange (r*r+1)) piv := by
  obtain ⟨j,Q,hQ,hL⟩ := exists_clique_of_balanced hr hs hb
  exact pivots_from_clique hr hs hb j Q hQ hL

section SmallDeficits
variable {V : Type} [DecidableEq V] {G : Graph V} {r b : Nat} {S : List V} {piv : Fin b → V}

private theorem edge_lower_rectangle {A B U W : List V}
    (hAn : A.Nodup) (hUn : U.Nodup) (hWn : W.Nodup) (hUA : U⊆A) (hWB : W⊆B)
    (hE : ∀ x∈U,∀ y∈W,G.adj x y=true) :
    (U.length:Int)*W.length≤G.cross A B := by
  have hd (x : V) (hx : x∈U) : W.length≤G.deg B x :=
    hWn.length_le_of_subset (fun y hy => List.mem_filter.mpr ⟨hWB hy,hE x hx y hy⟩)
  have hlo := G.cross_ge_of_deg U B W.length hd
  let R := A.filter (fun x => !U.contains x)
  have hp := Graph.subset_perm A U hAn hUn hUA
  have h := G.cross_perm_left hp B
  rw [G.cross_append_left] at h
  have hn := G.cross_nonneg R B
  change G.cross R B+G.cross U B=G.cross A B at h
  omega

private theorem tur_missing_count (ht : Tur G r S)
    {A : List V} (hn : A.Nodup) (hAS : A⊆S) :
    G.edges2 A + 2*((r:Int)-1)*((A.length:Int)-r) ≤ (A.length:Int)*((A.length:Int)-1) := by
  have hh := ht A hn hAS 1
  have hl : ((r-1:Nat):Int)=(r:Int)-1 ∨ r=0 := by omega
  by_cases hr : r=0
  · subst r
    have hu := G.cross_self_bound A
    change G.edges2 A≤_ at hu
    omega
  have hh' := hl.resolve_right hr
  rw [hh'] at hh
  change G.edges2 A≤(A.length:Int)*((A.length:Int)-1)-
     ((r:Int)-1)*(2*(1:Int)*(A.length:Int)-1*(1+1)*(r:Int)) at hh
  have e : 2*(1:Int)*(A.length:Int)-1*(1+1)*(r:Int)=2*((A.length:Int)-r) := by omega
  rw [e,← Int.mul_assoc,Int.mul_comm ((r:Int)-1) 2] at hh
  omega

private theorem two_row_contact_bound (hr : 3≤r) (h : PivotCore G r b S piv)
    {x : V} (hx : x∈doubles G S piv) {i j : Fin b} (hij : i≠j)
    (hm : ∀ k∈mask G piv x,k∈[i,j])
    (hi : i∈mask G piv x) (hj : j∈mask G piv x)
    (hdi : deficit G r S piv i≤2) (hdj : deficit G r S piv j≤2) :
    ∃ k∈[i,j], ((row G S piv k).filter (fun y => !G.adj x y)).length≤2 := by
  let A := row G S piv i
  let B := row G S piv j
  let U := A.filter (fun y => !G.adj x y)
  let W := B.filter (fun y => !G.adj x y)
  have hAC := row_clique h i
  have hBC := row_clique h j
  have hAS : A⊆S := row_sub i
  have hBS : B⊆S := row_sub j
  have hxS : x∈S := (List.mem_filter.mp hx).1
  have hxA : x∉A := fun hh => row_not_double h hh hx
  have hxB : x∉B := fun hh => row_not_double h hh hx
  have hUA : U⊆A := (List.filter_sublist ..).subset
  have hWB : W⊆B := (List.filter_sublist ..).subset
  have hUA' : ∀ a∈U,G.adj x a=false := by
    intro a ha
    simpa using (List.mem_filter.mp ha).2
  have hWB' : ∀ b∈W,G.adj x b=false := by
    intro a ha
    simpa using (List.mem_filter.mp ha).2
  have hxP (k : Fin b) : x≠piv k := by
    intro e
    have hh : (mask G piv x).length=2 := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [e,mask_piv h] at hh
    contradiction
  have hRectangle : ∀ u∈U,∀ v∈W,G.adj u v=true := by
    intro u hu v hv
    cases hvu : G.adj u v
    · exfalso
      let y := fun k : Fin b => if k=i then u else v
      have hyi : y i=u := by simp [y]
      have hyj : y j=v := by simp [y,Ne.symm hij]
      have hnd : [i,j].Nodup := by simp [hij]
      have hCases (k : Fin b) (hk : k∈[i,j]) : k=i ∨ k=j := by simpa using hk
      have hy (k : Fin b) (hk : k∈[i,j]) : y k∈row G S piv k := by
        rcases hCases k hk with rfl|rfl
        · rw [hyi]; exact hUA hu
        · rw [hyj]; exact hWB hv
      have hyN (k : Fin b) (hk : k∈[i,j]) : y k∉[x] := by
        intro he
        exact row_not_double h (hy k hk) ((List.mem_singleton.mp he).symm ▸ hx)
      have hyX (k : Fin b) (hk : k∈[i,j]) (w : V) (hw : w∈[x]) :
          G.adj (y k) w=false := by
        rw [List.mem_singleton.mp hw]
        rw [G.symm]
        rcases hCases k hk with rfl|rfl
        · rw [hyi]; exact hUA' u hu
        · rw [hyj]; exact hWB' v hv
      have hyy (k : Fin b) (hk : k∈[i,j]) (l : Fin b) (hl : l∈[i,j]) (he : k≠l) :
          G.adj (y k) (y l)=false := by
        rcases hCases k hk with rfl|rfl <;> rcases hCases l hl with rfl|rfl
        · exact False.elim (he rfl)
        · rw [hyi,hyj]; exact hvu
        · rw [hyi,hyj,G.symm]; exact hvu
        · exact False.elim (he rfl)
      have hh := lemma_W h (G.ind_single x) (by simpa using hxS)
        (fun w hw k => List.mem_singleton.mp hw ▸ hxP k)
        (I:=[i,j]) (J:=[i,j]) hnd
        (fun w hw k hwk => by
          have he := List.mem_singleton.mp hw
          subst w
          exact hm k (mem_mask.mpr hwk))
        hnd (fun _ hw => hw) y hy hyN hyX hyy
      simp at hh
    · rfl
  by_cases hu : U.length≤2
  · exact ⟨i,by simp,hu⟩
  by_cases hv : W.length≤2
  · exact ⟨j,by simp,hv⟩
  exfalso
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hAC.1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hBC.1
  have hLo := edge_lower_rectangle hAC.1 hUn hWn hUA hWB hRectangle
  have hAB : (A++B).Nodup := List.nodup_append.mpr ⟨hAC.1,hBC.1,fun u hu v hv he => by
    subst v
    exact hij (row_disjoint h hu hv)⟩
  have hn : (x::(A++B)).Nodup := List.nodup_cons.mpr ⟨by simp [hxA,hxB],hAB⟩
  have hs : x::(A++B)⊆S := by
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hxS)
      (fun hh => (List.mem_append.mp hh).elim (fun hh => hAS hh) (fun hh => hBS hh))
  have hTur := tur_missing_count h.tur hn hs
  have hE := EG617Residues.edges2_partition G (A:=[x]) (B:=A++B) (List.Perm.refl (x::(A++B)))
  have hF := EG617Residues.edges2_partition G (A:=A) (B:=B) (List.Perm.refl (A++B))
  rw [EG617Critical.clique_edges2 G hAC,EG617Critical.clique_edges2 G hBC] at hF
  rw [hF,G.deg_self_single,G.cross_cons,G.cross_nil_left,Int.add_zero,G.deg_append] at hE
  have hAl := (List.filter_append_perm (G.adj x) A).length_eq
  have hBl := (List.filter_append_perm (G.adj x) B).length_eq
  rw [List.length_append] at hAl hBl
  change G.deg A x+U.length=A.length at hAl
  change G.deg B x+W.length=B.length at hBl
  have ha := row_le hr h i
  have hb := row_le hr h j
  change A.length≤r at ha
  change B.length≤r at hb
  change r-A.length≤2 at hdi
  change r-B.length≤2 at hdj
  have hprod : 3≤(U.length:Int)*W.length-U.length-W.length := by
    have hp := Int.mul_nonneg (show 0≤(U.length:Int)-3 by omega) (show 0≤(W.length:Int)-3 by omega)
    simp only [Int.sub_mul,Int.mul_sub] at hp
    omega
  have hsign : (r:Int)-A.length-1≤1 := by omega
  have hsign' : (r:Int)-B.length-1≤1 := by omega
  have hbil : ((r:Int)-A.length-1)*((r:Int)-B.length-1)≤1 := by
    have h1 : -1≤(r:Int)-A.length-1 := by omega
    have h2 : -1≤(r:Int)-B.length-1 := by omega
    have hA : (r:Int)-A.length-1 = -1 ∨ (r:Int)-A.length-1=0 ∨ (r:Int)-A.length-1=1 := by omega
    rcases hA with hh|hh|hh <;> rw [hh] <;> omega
  change (U.length:Int)*W.length≤G.cross A B at hLo
  change G.edges2 (x::(A++B))=0+((A.length:Int)*((A.length:Int)-1)+
    (B.length:Int)*((B.length:Int)-1)+2*G.cross A B)+2*((G.deg A x+G.deg B x : Nat):Int) at hE
  have algebra (R a b : Int) :
      (a+b+1)*(a+b)-2*(R-1)*(a+b+1-R)-a*(a-1)-b*(b-1)
        = 2*(a+b+(R-a-1)*(R-b-1)) := by grind
  have hA := algebra r A.length B.length
  have hlen : ((x::(A++B)).length:Int)=(A.length:Int)+B.length+1 := by simp
  rw [hlen,hE] at hTur
  rw [show (A.length:Int)+B.length+1-1=(A.length:Int)+B.length by omega] at hTur
  omega

private theorem too_many_close_clients (hr : 12≤r) (h : PivotCore G r b S piv)
    (i : Fin b) (hd : deficit G r S piv i≤2)
    {D : List V} (hn : D.Nodup) (hD : D⊆doubles G S piv)
    (hDC : ∀ x∈D,((row G S piv i).filter (fun y => !G.adj x y)).length≤2)
    (hLen : deficit G r S piv i+1≤D.length) : False := by
  let A := row G S piv i
  let d := deficit G r S piv i
  let B := D.take (d+1)
  have hc := row_clique h i
  have hb : B<+D := List.take_sublist ..
  have hBl : B.length=d+1 := by
    change d+1≤D.length at hLen
    simp [B,List.length_take,Nat.min_eq_left hLen]
  have hAS : A⊆S := row_sub i
  have hBS : B⊆S := fun _ hx => (List.mem_filter.mp (hD (hb.subset hx))).1
  have hbn := hb.nodup hn
  have hAB : (A++B).Nodup := List.nodup_append.mpr ⟨hc.1,hbn,fun u hu v hv e => by
    subst v
    exact row_not_double h hu (hD (hb.subset hv))⟩
  have hAl := row_le (by omega : 3≤r) h i
  change A.length≤r at hAl
  have hdl : d=r-A.length := rfl
  change d≤2 at hd
  have hsize : A.length+B.length=r+1 := by omega
  have hL : (A++B).length=r+1 := by simpa [List.length_append] using hsize
  have hlow (x : V) (hx : x∈B) : A.length-2≤G.deg A x := by
    have hh := hDC x (hb.subset hx)
    change (A.filter (fun y => !G.adj x y)).length≤2 at hh
    have he := (List.filter_append_perm (G.adj x) A).length_eq
    rw [List.length_append] at he
    change G.deg A x+(A.filter (fun y => !G.adj x y)).length=A.length at he
    omega
  have he := G.cross_ge_of_deg B A (A.length-2) hlow
  have h0 := G.cross_nonneg B B
  change 0≤G.edges2 B at h0
  have hpart := EG617Residues.edges2_partition G (A:=A) (B:=B) (List.Perm.refl (A++B))
  rw [EG617Critical.clique_edges2 G hc,G.cross_sym A B] at hpart
  change G.edges2 (A++B)=(A.length:Int)*((A.length:Int)-1)+G.edges2 B+2*G.cross B A at hpart
  have ht := tur_missing_count h.tur hAB (List.append_subset.mpr ⟨hAS,hBS⟩)
  rw [hL,hpart] at ht
  have h1 : (1:Int)≤B.length := by omega
  have h2 : (B.length:Int)≤3 := by omega
  have ht' : (A.length:Int)*((A.length:Int)-1)+2*(B.length:Int)*((A.length:Int)-2)≤
      (r:Int)*((r:Int)-1)+2 := by
    have hcast : ((A.length-2:Nat):Int)=(A.length:Int)-2 := by omega
    rw [hcast] at he
    have har : ((r+1:Nat):Int)=(r:Int)+1 := by omega
    rw [har,show (r:Int)+1-r=1 by omega,show (r:Int)+1-1=r by omega] at ht
    have hp : ((r:Int)+1)*(r:Int)-2*((r:Int)-1)=(r:Int)*((r:Int)-1)+2 := by grind
    have hmul : 2*(B.length:Int)*((A.length:Int)-2)=2*((B.length:Int)*((A.length:Int)-2)) := by
      rw [Int.mul_assoc]
    rw [hmul]
    omega
  have hsum : (A.length:Int)+(B.length:Int)=(r:Int)+1 := by omega
  have algebra (a b : Int) :
      a*(a-1)+2*b*(a-2)=(a+b)*(a+b-1)-(b*(b-1)+4*b) := by grind
  rw [algebra,hsum,show (r:Int)+1-1=r by omega] at ht'
  have hprod : ((r:Int)+1)*(r:Int)=(r:Int)*((r:Int)-1)+2*(r:Int) := by grind
  rw [hprod] at ht'
  have hcases : (B.length:Int)=1 ∨ (B.length:Int)=2 ∨ (B.length:Int)=3 := by omega
  rcases hcases with hB|hB|hB <;> rw [hB] at ht' <;> omega

private theorem small_deficits_excluded {piv : Fin r → V} (hr : 12≤r)
    (h : PivotCore G r r S piv) :
    ((List.finRange r).filter (fun i => decide (0<deficit G r S piv i))).length+3≤r := by
  let d := deficit G r S piv
  let I := (List.finRange r).filter (fun i => decide (0<d i))
  let D := doubles G S piv
  change I.length+3≤r
  by_cases hh : I.length+3≤r
  · exact hh
  exfalso
  have hI (i : Fin r) : i∈I ↔ 0<d i := by simp [I]
  have hIn : I.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange _)
  have hDn : D.Nodup := (List.filter_sublist ..).nodup h.nodup
  have hDsum := doubles_card (by omega : 3≤r) h
  change D.length=1+((List.finRange r).map d).sum at hDsum
  have hDl : D.length≤r := h.doubles_le
  have hFilt : (I.map d).sum=((List.finRange r).map d).sum := by
    change (((List.finRange r).filter (fun i => decide (0<d i))).map d).sum=((List.finRange r).map d).sum
    generalize (List.finRange r)=A
    induction A with
    | nil => rfl
    | cons i A ih =>
      by_cases hp : 0<d i
      · simp [hp,ih]
      · have hz : d i=0 := by omega
        simp [hz,ih]
  have hBase := sum_base I d (fun i hi => (hI i).mp hi)
  have hd2 (i : Fin r) : d i≤2 := by
    by_cases hz : 0<d i
    · have h' := sum_atom (f:=fun i => d i-1) ((hI i).mpr hz)
      omega
    · omega
  have hClose (x : V) (hx : x∈D) :
      ∃ i∈I,((row G S piv i).filter (fun y => !G.adj x y)).length≤2 := by
    have hL : (mask G piv x).length=2 := of_decide_eq_true (List.mem_filter.mp hx).2
    have hN : (mask G piv x).Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange r)
    obtain ⟨i,j,hij⟩ : ∃ i j,mask G piv x=[i,j] := by
      generalize mask G piv x = A at *
      rcases A with _|⟨i,_|⟨j,_|⟨k,K⟩⟩⟩ <;> simp_all <;> omega
    have hd' : i≠j := by simpa [hij] using hN
    obtain ⟨k,_,hc⟩ := two_row_contact_bound (by omega : 3≤r) h hx hd'
      (fun a ha => hij ▸ ha) (by simp [hij]) (by simp [hij]) (hd2 i) (hd2 j)
    refine ⟨k,(hI k).mpr ?_,hc⟩
    by_cases hpos : 0<d k
    · exact hpos
    exfalso
    have hrk := row_le (by omega : 3≤r) h k
    have hl : (row G S piv k).length=r := by
      change ¬0<r-(row G S piv k).length at hpos
      omega
    have hno : x∉row G S piv k := fun he => row_not_double h he hx
    have ht := adj_clique_le_one (by omega : 3≤r) h.tur (row_clique h k) (row_sub k) hl
      ((List.mem_filter.mp hx).1) hno
    have hC := (List.filter_append_perm (G.adj x) (row G S piv k)).length_eq
    simp only [List.length_append,hl] at hC
    change G.deg (row G S piv k) x+_=r at hC
    omega
  let alloc := fun x : V => if hx : x∈D then Classical.choose (hClose x hx) else ⟨0,by omega⟩
  have ha (x : V) (hx : x∈D) : alloc x∈I ∧
      ((row G S piv (alloc x)).filter (fun y => !G.adj x y)).length≤2 := by
    simpa [alloc,hx] using Classical.choose_spec (hClose x hx)
  let F := fun i => D.filter (fun x => decide (alloc x=i))
  have hFn : (I.flatMap F).Nodup := flat_nodup I F hIn
    (fun _ _ => (List.filter_sublist ..).nodup hDn) (fun i _ j _ x hx hy =>
      (of_decide_eq_true (List.mem_filter.mp hx).2).symm.trans (of_decide_eq_true (List.mem_filter.mp hy).2))
  have hp : I.flatMap F~D := (List.perm_ext_iff_of_nodup hFn hDn).mpr (by
    intro x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
      exact (List.mem_filter.mp hi).1
    · intro hx
      exact List.mem_flatMap.mpr ⟨alloc x,(ha x hx).1,by simp [F,hx]⟩)
  have hEach (i : Fin r) (hi : i∈I) : (F i).length≤d i := by
    by_cases hF : (F i).length≤d i
    · exact hF
    · exact False.elim (too_many_close_clients hr h i (hd2 i)
        ((List.filter_sublist ..).nodup hDn) (fun _ hx => (List.mem_filter.mp hx).1)
        (fun x hx => by
          obtain ⟨hxD,hxi⟩ := List.mem_filter.mp hx
          have hxi' : alloc x=i := of_decide_eq_true hxi
          simpa [hxi'] using (ha x hxD).2)
        (by change d i+1≤(F i).length; omega))
  have hle (A : List (Fin r)) (hA : A⊆I) : (A.map (fun i => (F i).length)).sum≤(A.map d).sum := by
    induction A with
    | nil => simp
    | cons i A ih =>
      have hi := hEach i (hA (by simp))
      have hh := ih (fun _ h => hA (by simp [h]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have hlen := hp.length_eq
  rw [List.length_flatMap] at hlen
  have hle' := hle I (fun _ h => h)
  omega

end SmallDeficits

private theorem proper_core_from_pivots (hr : 12≤r) (hs : ∀ x y, c x y=c y x)
    (ih : ∃ (i : Fin r) (piv : Fin r → Fin (r*r+1)),
      PivotCore (colorGraph c hs i) r r (List.finRange (r*r+1)) piv) :
    ∃ (i : Fin r) (b : Nat) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
      1≤b ∧ b≤r-3 ∧ PivotCore (colorGraph c hs i) r b S piv := by
  obtain ⟨i,p,h⟩ := ih
  obtain ⟨b,S,q,hb,hbr,_,hCore⟩ := full_row_reduction (by omega : 3≤r) h (small_deficits_excluded hr h)
  exact ⟨i,b,S,q,hb,hbr,hCore⟩

/-- T4. Usuniecie pelnych wierszy (`XN.md` §3). -/
theorem proper_core_of_balanced (hr : 12 ≤ r) (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced r c) :
    ∃ (i : Fin r) (b : Nat) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
      1 ≤ b ∧ b ≤ r-3 ∧ PivotCore (colorGraph c hs i) r b S piv := by
  exact proper_core_from_pivots hr hs (pivots_of_balanced (by omega) hs hb)

private theorem least_positive (F : Nat → Prop) (n : Nat) (hn : 1≤n) (hf : F n) :
    ∃ m,1≤m ∧ m≤n ∧ F m ∧ ∀ k,1≤k → k<m → ¬ F k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k,1≤k ∧ k<n ∧ F k
    · obtain ⟨k,hk,hkn,hf'⟩ := h
      obtain ⟨m,hm,hmk,hmF,hmin⟩ := ih k hkn hk hf'
      exact ⟨m,hm,by omega,hmF,hmin⟩
    · exact ⟨n,hn,Nat.le_refl _,hf,fun k h1 h2 h3 => h ⟨k,h1,h2,h3⟩⟩

private theorem min_core_from_proper (hr : 12≤r) (hs : ∀ x y, c x y=c y x)
    (h : ∃ (i : Fin r) (b : Nat) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
      1≤b ∧ b≤r-3 ∧ PivotCore (colorGraph c hs i) r b S piv) :
    ∃ (i : Fin r) (b : Nat) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
      2≤b ∧ b≤r-3 ∧ MinPivotCore c hs i b S piv := by
  let F := fun b => ∃ (i : Fin r) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
    PivotCore (colorGraph c hs i) r b S piv
  obtain ⟨i,n,S,piv,hn,hN,hc⟩ := h
  obtain ⟨b,hb,hbn,hF,hm⟩ := least_positive F n hn ⟨i,S,piv,hc⟩
  obtain ⟨j,T,p,hp⟩ := hF
  have hb2 : 2≤b := by
    by_cases hb2 : 2≤b
    · exact hb2
    · have h1 : b=1 := by omega
      subst b
      have hh := tur_no_large_clique (by omega : 3≤r) hp.tur
        (bound_one_clique _ hp.nodup hp.bound) (fun _ hx => hx)
      have hd := hp.size
      simp at hd
      omega
  exact ⟨j,b,T,p,hb2,by omega,hp,fun j' k U p' h1 hk hf => hm k h1 hk ⟨j',U,p',hf⟩⟩

/-- T5. Istnieje minimalny rdzen i ma 2 <= b <= r-3 (`XN.md` §4 i B1 dla b = 1). -/
theorem min_core_of_balanced (hr : 12 ≤ r) (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced r c) :
    ∃ (i : Fin r) (b : Nat) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
      2 ≤ b ∧ b ≤ r-3 ∧ MinPivotCore c hs i b S piv := by
  exact min_core_from_proper hr hs (proper_core_of_balanced hr hs hb)

variable {hs : ∀ x y, c x y = c y x} {i : Fin r} {b : Nat}
  {S : List (Fin (r*r+1))} {piv : Fin b → Fin (r*r+1)}

/-- T6a. B1: minimalny rdzen nie zawiera K_r. -/
theorem B1_no_clique (hr : 3 ≤ r) (h : MinPivotCore c hs i b S piv) (hb1 : 1 ≤ b) (hbr : b < r)
    {Q : List (Fin (r*r+1))} (hQ : Clique (colorGraph c hs i) Q) (hQS : Q ⊆ S) :
    Q.length < r := by
  let G := colorGraph c hs i
  have hc := h.1
  have hQr := tur_no_large_clique hr hc.tur hQ hQS
  by_cases hh : Q.length<r
  · exact hh
  exfalso
  have hL : Q.length=r := by omega
  have has : ∃ j,piv j∈Q := by
    apply Classical.byContradiction
    intro hn
    let P := (List.finRange b).map piv
    have hPS : P⊆S := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact hc.piv_mem j
    have hdis : ∀ x∈P,x∉Q := by
      intro x hx hh'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact hn ⟨j,hh'⟩
    have hpL : P.length=b := by simp [P]
    obtain ⟨x,hx,hfree⟩ := free_of_clique hr hc.tur hQ hQS hL hPS hdis (by omega)
    have hxp : ∀ j,x≠piv j := fun j e => hn ⟨j,e ▸ hx⟩
    have hM : mask G piv x=[] := List.filter_eq_nil_iff.mpr (fun k _ hh' => by
      have hno := hfree (piv k) (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)
      change G.adj x (piv k)=true at hh'
      rw [hno] at hh'
      contradiction)
    have hh' := (hc.mask_card x (hQS hx) hxp).1
    change 1≤(mask G piv x).length at hh'
    simp [hM] at hh'
  obtain ⟨j,hj⟩ := has
  let I := (List.finRange b).filter (fun k => decide (k≠j))
  let T := S.filter (fun x => !Q.contains x)
  obtain ⟨hTn,hTS,hTl,hTd⟩ := split_subset hc.nodup hQ.1 hQS
  have hIn : I.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange b)
  have hI : I.length+1=b := by
    have hp := (Graph.subset_perm (List.finRange b) [j] (List.nodup_finRange b)
      (by simp) (by simp)).length_eq
    simpa [I,List.length_append] using hp
  have hP (k : Fin b) (hk : k∈I) : piv k∈T := by
    have hne : k≠j := by simpa using (List.mem_filter.mp hk).2
    have hno : piv k∉Q := by
      intro hh
      have h' := hQ.2 (piv j) hj (piv k) hh (fun e => hne (hc.piv_inj _ _ e).symm)
      rw [hc.piv_ind] at h'
      contradiction
    simp [T,hc.piv_mem,hno]
  have hSize : T.length=r*I.length+1 := by
    have h := hc.size
    have hb' : b=I.length+1 := hI.symm
    rw [hb',Nat.mul_succ] at h
    change T.length+Q.length=S.length at hTl
    omega
  have hBound : G.Bound T I.length := by
    intro J hJT hJ
    by_cases hJ' : J.length≤I.length
    · exact hJ'
    let U := J.take b
    have hUJ : U<+J := List.take_sublist ..
    have hU : U.length=b := by
      simp [U,List.length_take,Nat.min_eq_left (show b≤J.length by omega)]
    have hUS : U⊆S := fun _ hx => hTS (hJT (hUJ.subset hx))
    have hUd (x : Fin (r*r+1)) (hx : x∈U) : x∉Q := hTd x (hJT (hUJ.subset hx))
    obtain ⟨x,hx,hfree⟩ := free_of_clique hr hc.tur hQ hQS hL hUS hUd (by omega)
    have hxU : x∉U := fun hh => hUd x hh hx
    have hind := G.ind_cons (v:=x) (show G.Ind U from ⟨hUJ.nodup hJ.1,fun u hu v hv => hJ.2 u (hUJ.subset hu) v (hUJ.subset hv)⟩) hxU hfree
    have hsub : x::U⊆S := by
      intro u hu
      exact (List.mem_cons.mp hu).elim (fun e => e.symm ▸ hQS hx) (fun hu => hUS hu)
    have hh := hc.bound _ hsub hind
    simp only [List.length_cons,hU] at hh
    omega
  by_cases hb2 : 2≤b
  · exact h.2 i I.length T (fun k => piv (I.get k)) (by omega) (by omega)
      (core_restrict hc hTn hTS hIn hP hSize hBound)
  · have hb' : b=1 := by omega
    have hcl := bound_one_clique G hc.nodup (by simpa [hb'] using hc.bound)
    have hsize := hc.size
    rw [hb',Nat.mul_one] at hsize
    have hcap := tur_no_large_clique hr hc.tur hcl (fun _ hx => hx)
    omega

/-- T6b. B1: wszystkie deficyty sa dodatnie. -/
theorem B1_deficit_pos (hr : 3 ≤ r) (h : MinPivotCore c hs i b S piv) (hb1 : 1 ≤ b) (hbr : b < r)
    (j : Fin b) : 1 ≤ deficit (colorGraph c hs i) r S piv j := by
  have hc := h.1
  have hh := B1_no_clique hr h hb1 hbr (row_clique hc j) (row_sub j)
  unfold deficit
  omega

-- B2 does not need the outer restriction b < r; the original interface is retained.
set_option linter.unusedVariables false in
/-- T7. B2: w kazdym wlasciwym niepustym zbiorze wierszy I. -/
theorem B2_inside (hr : 3 ≤ r) (h : MinPivotCore c hs i b S piv) (hbr : b < r)
    {I : List (Fin b)} (hIn : I.Nodup) (hI0 : I ≠ []) (hIb : I.length < b) :
    (doublesIn (colorGraph c hs i) S piv I).length ≤
      (I.map (deficit (colorGraph c hs i) r S piv)).sum := by
  let G := colorGraph c hs i
  have hc := h.1
  let X := doublesIn G S piv I
  let n := (I.map (deficit G r S piv)).sum
  change X.length≤n
  by_cases hh : X.length≤n
  · exact hh
  exfalso
  let R := rowsOf G S piv I
  let D := X.take (n+1)
  let T := R++D
  have hD : D<+X := List.take_sublist ..
  have hD2 : D⊆doubles G S piv := fun _ hx => (List.mem_filter.mp (hD.subset hx)).1
  have hDX : D⊆X := hD.subset
  have hR : R⊆S := rows_sub _
  have hDS : D⊆S := fun _ hx => (List.mem_filter.mp (hD2 hx)).1
  have hTS : T⊆S := List.append_subset.mpr ⟨hR,hDS⟩
  have hTn : T.Nodup := List.nodup_append.mpr ⟨rows_nodup hc hIn,
    hD.nodup ((List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup hc.nodup)),fun x hx y hy he => by
      subst y
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
      exact row_not_double hc hj (hD2 hy)⟩
  have hDl : D.length=n+1 := by simp [D,List.length_take,Nat.min_eq_left (show n+1≤X.length by omega)]
  have hTl : T.length=r*I.length+1 := by
    have hl := rows_deficit_sum hr hc I
    change R.length+n=r*I.length at hl
    change (R++D).length=_
    rw [List.length_append]
    omega
  have hP (j : Fin b) (hj : j∈I) : piv j∈T :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,hj,by simp [row,hc.piv_mem]⟩)
  let K := (List.finRange b).filter (fun j => decide (j∉I))
  have hKn : K.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange b)
  have hK (j : Fin b) (hj : j∈K) : j∉I := by simpa using (List.mem_filter.mp hj).2
  have hKl : K.length+I.length=b := by
    have hp := (Graph.subset_perm (List.finRange b) I (List.nodup_finRange b) hIn
      (fun _ _ => List.mem_finRange _)).length_eq
    simpa [K,List.length_append] using hp
  have hAnti (x : Fin (r*r+1)) (hx : x∈T) (k : Fin b) (hk : k∈K) :
      G.adj x (piv k)=false := by
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨j,hj,hxr⟩ := List.mem_flatMap.mp hx
      exact row_other hc hxr (fun he => hK k hk (he.symm ▸ hj))
    · have hM : ∀ j∈mask G piv x,j∈I := by
        have hh := (List.mem_filter.mp (hDX hx)).2
        simpa [doublesIn,List.all_eq_true] using hh
      cases ha : G.adj x (piv k)
      · rfl
      · exact False.elim (hK k hk (hM k (mem_mask.mpr ha)))
  have hNo (k : Fin b) (hk : k∈K) : piv k∉T := by
    intro hh'
    rcases List.mem_append.mp hh' with hx|hx
    · obtain ⟨j,hj,hxr⟩ := List.mem_flatMap.mp hx
      have hk' : piv k∈row G S piv k := by simp [row,hc.piv_mem]
      have hEq := row_disjoint hc hxr hk'
      exact hK k hk (hEq ▸ hj)
    · have hh' : (mask G piv (piv k)).length=2 := by
        simpa [doubles] using (List.mem_filter.mp (hD2 hx)).2
      rw [mask_piv hc] at hh'
      contradiction
  have hBound : G.Bound T I.length := by
    intro J hJT hJ
    have hIK := G.ind_append hJ (pivots_ind hc hKn) (by
      intro x hx hh
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
      exact hNo j hj (hJT hx)) (by
      intro x hx y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact hAnti x (hJT hx) j hj)
    have hJS : J++K.map piv⊆S := List.append_subset.mpr ⟨fun _ h => hTS (hJT h),by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact hc.piv_mem j⟩
    have hh := hc.bound _ hJS hIK
    simp only [List.length_append,List.length_map] at hh
    omega
  have hI1 : 1≤I.length := List.length_pos_iff.mpr hI0
  exact h.2 i I.length T (fun j => piv (I.get j)) hI1 hIb
    (core_restrict hc hTn hTS hIn hP hTl hBound)

/-- T8. B3: kazdy pivot widzi co najmniej d_i + 1 punktow podwojnych. -/
theorem B3_incidence (hr : 3 ≤ r) (h : MinPivotCore c hs i b S piv) (hb2 : 2 ≤ b) (hbr : b < r)
    (j : Fin b) : deficit (colorGraph c hs i) r S piv j + 1 ≤
      ((doubles (colorGraph c hs i) S piv).filter
        fun x => (colorGraph c hs i).adj x (piv j)).length := by
  let G := colorGraph c hs i
  have hc := h.1
  let I := (List.finRange b).filter (fun k => decide (k≠j))
  let D := doubles G S piv
  have hIn : I.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange b)
  have hp : I++[j]~List.finRange b := by
    simpa [I] using (Graph.subset_perm (List.finRange b) [j] (List.nodup_finRange b) (by simp) (by simp))
  have hpL := hp.length_eq
  simp only [List.length_append,List.length_finRange,List.length_cons,List.length_nil] at hpL
  have hpos : I≠[] := by intro hh; simp [hh] at hpL; omega
  have hh := B2_inside hr h hbr hIn hpos (by omega)
  have his : doublesIn G S piv I=D.filter (fun x => !G.adj x (piv j)) := by
    apply List.filter_congr
    intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro hM
      cases ha : G.adj x (piv j)
      · rfl
      · have hm := (mem_mask (G:=G)).mpr ha
        have hk := hM j hm
        simp [I] at hk
    · intro ha k hk
      have hne : k≠j := by
        intro e
        subst k
        have h' := (mem_mask (G:=G)).mp hk
        simp [h'] at ha
      simp [I,hne]
  change (doublesIn G S piv I).length≤(I.map (deficit G r S piv)).sum at hh
  rw [his] at hh
  have sum_perm {A B : List Nat} (h : A~B) : A.sum=B.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y T => simp [Nat.add_left_comm]
    | trans _ _ ih ih' => exact ih.trans ih'
  have hs' := sum_perm (hp.map (deficit G r S piv))
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at hs'
  have hTot := doubles_card hr hc
  change D.length=1+((List.finRange b).map (deficit G r S piv)).sum at hTot
  have hC := (List.filter_append_perm (fun x => G.adj x (piv j)) D).length_eq
  rw [List.length_append] at hC
  change deficit G r S piv j+1≤(D.filter (fun x => G.adj x (piv j))).length
  omega

end Reduction

/-- T9. Cel: wykluczenie minimalnych rdzeni z 2 <= b <= r-3 daje #617 dla r. -/
theorem conjecture_of_pivot_core_exclusion (r : Nat) (hr : 12 ≤ r)
    (exclude : ∀ (c : Fin (r*r+1) → Fin (r*r+1) → Fin r) (hs : ∀ x y, c x y = c y x),
      EG617.Balanced r c →
      ∀ (i : Fin r) (b : Nat) (S : List (Fin (r*r+1))) (piv : Fin b → Fin (r*r+1)),
        2 ≤ b → b ≤ r-3 → MinPivotCore c hs i b S piv → False) :
    EG617.P r := by
  apply (EG617.iff_no_balanced r).mpr
  intro c hs hb
  obtain ⟨i,b,S,piv,h2,h3,h⟩ := min_core_of_balanced hr hs hb
  exact exclude c hs hb i b S piv h2 h3 h

end EG617Pivot

#print axioms EG617Pivot.lemma_W
#print axioms EG617Pivot.tur_of_balanced
#print axioms EG617Pivot.conjecture_of_pivot_core_exclusion

#print axioms EG617Pivot.row_clique
#print axioms EG617Pivot.row_le
#print axioms EG617Pivot.doubles_card
#print axioms EG617Pivot.adj_clique_le_one
#print axioms EG617Pivot.exists_clique_of_balanced
#print axioms EG617Pivot.pivots_from_clique
#print axioms EG617Pivot.pivots_of_balanced
#print axioms EG617Pivot.proper_core_of_balanced
#print axioms EG617Pivot.min_core_from_proper
#print axioms EG617Pivot.min_core_of_balanced
#print axioms EG617Pivot.B1_no_clique
#print axioms EG617Pivot.B1_deficit_pos
#print axioms EG617Pivot.B2_inside
#print axioms EG617Pivot.B3_incidence

#print axioms EG617Pivot.shortened_bound
#print axioms EG617Pivot.full_row_reduction
#print axioms EG617Pivot.small_deficits_excluded
#print axioms EG617Pivot.proper_core_from_pivots

#print axioms EG617Pivot.wm4_middle
#print axioms EG617Pivot.wm4
