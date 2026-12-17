import Erdos617_R13_R16_Etap50

namespace EG617R12MaskCheck
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12Local EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Rank EG617R12Triples
set_option maxHeartbeats 0
set_option maxRecDepth 8192

section Marked
variable {V : Type} [Inhabited V] [DecidableEq V] (L : Graph V)

def orderedSix (v : Nat → V) : List V := (List.range 6).map v

structure Marking (L : Graph V) (S O : List V) (v : Nat → V) (shape : Bool) : Prop where
  distinct : (orderedSix v).Nodup
  outside : orderedSix v⊆O
  triples_independent : ∀ T∈triples shape,Ind3 L S (T.map v)
  empty_intersection : ∀ x∈orderedSix v,∃ T, T∈triples shape ∧ x∉T.map v
  internal_degree : ∀ j<6,L.deg (orderedSix v) (v j)≤(if shape && j<3 then 1 else 3)
  internal_edges : (if shape then (8 : Int) else 6)≤L.edges2 (orderedSix v)

omit [Inhabited V] [DecidableEq V] in
theorem marking_transfer {S O : List V} (hOS : O⊆S) (hBnd : L.Bound S 3)
    (hAvoid : ∀ x∈O,∃ T : List V, Ind3 L O T ∧ x∉T) (hne : O≠[]) :
    ∃ (v : Nat → V) (shape : Bool), Marking L S O v shape := by
  classical
  haveI : Inhabited V := ⟨O.head hne⟩
  have hB := L.bound_mono hBnd hOS
  have move {T : List V} (h : Ind3 L O T) : Ind3 L S T :=
    ⟨fun x hx=>hOS (h.1 hx),h.2⟩
  by_cases hd : ∃ A B : List V,Ind3 L O A ∧ Ind3 L O B ∧ ∀ x∈A,x∉B
  · obtain ⟨A,B,hA,hB',hdis⟩ := hd
    have name {T : List V} (h : T.length=3) : ∃ a b c, T=[a,b,c] := by
      cases T with
      | nil => simp at h
      | cons a t =>
        cases t with
        | nil => simp at h
        | cons b t =>
          have ht : t.length=1 := by simp at h; omega
          obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp ht
          exact ⟨a,b,c,by rw [hc]⟩
    obtain ⟨a,b,c,rfl⟩ := name hA.2.2
    obtain ⟨d,e,f,rfl⟩ := name hB'.2.2
    let v := fun (j : Nat) => ([a,b,c,d,e,f] : List V)[j]!
    have hv : orderedSix v=[a,b,c]++[d,e,f] := rfl
    have hdeg := c1_degrees L hB hA hB' hdis
    refine ⟨v,false,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · rw [hv]
      exact List.nodup_append.mpr ⟨hA.2.1.1,hB'.2.1.1,fun a ha b hb eq => hdis a ha (eq.symm ▸ hb)⟩
    · rw [hv]
      exact fun _ hx => (List.mem_append.mp hx).elim (fun h => hA.1 h) (fun h => hB'.1 h)
    · intro T hT
      simp only [triples,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hT
      rcases hT with rfl|rfl
      · exact move hA
      · exact move hB'
    · intro x hx
      rw [hv] at hx
      rcases List.mem_append.mp hx with ha|hb
      · exact ⟨[3,4,5],by decide,hdis x ha⟩
      · exact ⟨[0,1,2],by decide,fun ha => hdis x ha hb⟩
    · intro j hj
      change L.deg (orderedSix v) (v j)≤3
      rw [hv]
      apply hdeg.1
      rw [← hv]
      exact List.mem_map_of_mem (List.mem_range.mpr hj)
    · rw [hv]
      exact hdeg.2
  · rcases c1_or_c2 L hB hne hAvoid with h|h
    · exact False.elim (hd h)
    · obtain ⟨p,q,r,a,b,c,hn,ht,hc,hb,ha⟩ := h
      let v := fun (j : Nat) => ([p,q,r,c,b,a] : List V)[j]!
      have hv : orderedSix v=[p,q,r,c,b,a] := rfl
      have meet (A B : List V) (hA : Ind3 L O A) (hB : Ind3 L O B) : ∃ x∈A,x∈B := by
        apply Classical.byContradiction
        intro hf
        exact hd ⟨A,B,hA,hB,fun x hx hy => hf ⟨x,hx,hy⟩⟩
      have hdeg := c2_degrees L hB hn ht hc hb ha meet
      refine ⟨v,true,⟨hv ▸ hn,?_,?_,?_,?_,?_⟩⟩
      · rw [hv]
        intro x hx
        simp at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · exact ht.1 (by simp)
        · exact ht.1 (by simp)
        · exact ht.1 (by simp)
        · exact hc.1 (by simp)
        · exact hb.1 (by simp)
        · exact ha.1 (by simp)
      · intro T hT
        simp only [triples,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hT
        rcases hT with rfl|rfl|rfl|rfl
        · exact move ht
        · exact move hc
        · exact move hb
        · exact move ha
      · intro x hx
        rw [hv] at hx
        simp at hx hn
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
        · refine ⟨[1,2,3],by decide,?_⟩
          change x∉[q,r,c]; simp; grind
        · refine ⟨[0,2,4],by decide,?_⟩
          change x∉[p,r,b]; simp; grind
        · refine ⟨[0,1,5],by decide,?_⟩
          change x∉[p,q,a]; simp; grind
        · refine ⟨[0,1,2],by decide,?_⟩
          change x∉[p,q,r]; simp; grind
        · refine ⟨[0,1,2],by decide,?_⟩
          change x∉[p,q,r]; simp; grind
        · refine ⟨[0,1,2],by decide,?_⟩
          change x∉[p,q,r]; simp; grind
      · intro j hj
        rw [hv]
        rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.le_of_eq hdeg.1
        · exact Nat.le_of_eq hdeg.2.1
        · exact Nat.le_of_eq hdeg.2.2.1
        · exact hdeg.2.2.2.1
        · exact hdeg.2.2.2.2.1
        · exact hdeg.2.2.2.2.2.1
      · rw [hv]
        exact hdeg.2.2.2.2.2.2

end Marked
#print axioms marking_transfer

theorem ordered_row {V : Type} [Inhabited V] (L : Graph V) (v : Nat → V) (z : V) :
    ∃ m∈masks, (∀ j<6,m.testBit j=L.adj z (v j)) ∧ weight6 m=L.deg (orderedSix v) z := by
  obtain ⟨m,hm,hb,hw⟩ := graph_rowMask L z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  refine ⟨m,hm,?_,hw⟩
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact hb _ (by decide)

theorem validColumn_perm {Z Z' : List Nat} (h : Z~Z') (rows : List (Nat × Int))
    (i g : Nat) (E : Int) :
    validColumn rows Z i g E=validColumn rows Z' i g E := by
  unfold validColumn
  dsimp only
  rw [h.length_eq, sum_perm_nat (h.map _)]
  congr 1
  apply List.all_congr rfl
  intro t
  rw [sum_perm_nat (h.map _)]

theorem thresholdFilter_perm {Z Z' : List Nat} (h : Z~Z') (budget k : Nat) (ds U : List Nat)
    (shape : Bool) : thresholdFilter budget k ds U Z shape=thresholdFilter budget k ds U Z' shape := by
  unfold thresholdFilter
  dsimp only
  rw [h.length_eq,sum_perm_nat h]
  congr 1
  apply List.all_congr rfl
  intro j
  exact validColumn_perm h _ _ _ _

section Final
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem k11_surviving_threshold {S B O : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hBnd : (colorGraph c hs i).Bound S 3) (hK : K2 G S)
    (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B) (hBL : B.length=11)
    (hOP : O~diff S B)
    (budget h : Nat) (H : List Nat)
    (hH : (h : Int)=(colorGraph c hs i).cross B S-132)
    (hv : O.map ((colorGraph c hs i).deg B)=values 8 H)
    (hhSum : ((O.map ((colorGraph c hs i).deg B)).sum : Int)=22+h)
    (hlo : ∀ x∈O,stronger 11 h budget ((colorGraph c hs i).deg B x) (values 8 H)
         ≤(colorGraph c hs i).deg S x-12)
    (hcap : (O.map (fun x => (colorGraph c hs i).deg S x-12)).sum≤budget-h) :
    survivingThreshold budget h H = true := by
  classical
  let L := G
  let P := diff S B
  have hnP : P.Nodup := diff_nodup hn
  have hOn : O.Nodup := hOP.nodup_iff.mpr hnP
  have hl := diff_len hn hB.1 hBS
  change P.length+B.length=S.length at hl
  have hne : P≠[] := by intro hf; simp [hf,hBL,hS] at hl
  have hAvoid (x : Fin 145) (_ : x∈P) : ∃ T : List (Fin 145), Ind3 L P T ∧ x∉T := by
    obtain ⟨J,hJ,hI,hJL,_⟩ :=
      g35_triple_avoiding hs hb i hn hS hK hBnd hB hBS (by omega) x
    refine ⟨J,⟨fun _ hz => List.erase_sublist.subset (hJ hz),hI,hJL⟩,?_⟩
    exact fun hx => hnP.not_mem_erase (hJ hx)
  obtain ⟨v,shape,hM⟩ := marking_transfer L (show P⊆S from diff_sub) hBnd hAvoid hne
  let Q := orderedSix v
  let Z := diff O Q
  have hQO : Q⊆O := fun x hx => hOP.symm.subset (hM.outside hx)
  have hSplit : Q++Z~O := (List.perm_append_comm : Q++Z~Z++Q).trans (diff_perm hOn hM.distinct hQO)
  let m := fun z => Classical.choose (ordered_row L v z)
  have hm (z : Fin 145) := Classical.choose_spec (ordered_row L v z)
  have ht := indexed_threshold_sound hs hb i hn hS hBnd hK hB hBS hmax hBL hOn hOP hSplit
    v rfl shape hM.triples_independent hM.empty_intersection hM.internal_degree hM.internal_edges
    m (fun z _ => hm z) budget h hH hhSum (by simpa only [hv] using hlo) hcap
  have hp := (hSplit.symm.map (L.deg B))
  rw [List.map_append,hv] at hp
  obtain ⟨R,hR,hsR⟩ := select_complete hp
  rw [hv,← thresholdFilter_perm hR] at ht
  apply List.any_eq_true.mpr
  refine ⟨(Q.map (L.deg B),R),?_,?_⟩
  · have hq : (Q.map (L.deg B)).length=6 := by simp [Q,orderedSix]
    simpa only [hq] using hsR
  · simp only [Bool.or_eq_true]
    cases shape
    · exact Or.inl ht
    · exact Or.inr ht

end Final
#print axioms k11_surviving_threshold


end EG617R12MaskCheck
