import Erdos617_R13_R16_Etap49

namespace EG617R12MaskCheck
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12Local EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Rank EG617R12Triples
set_option maxHeartbeats 0

section Colour
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem shape_indices {shape : Bool} {T : List Nat} (hT : T∈triples shape) :
    T<+List.range 6 ∨ T=[0,2,4] := by
  cases shape <;> simp [triples] at hT
  · rcases hT with rfl|rfl <;> decide
  · rcases hT with rfl|rfl|rfl|rfl <;> decide

theorem shape_sublist {shape : Bool} {T : List Nat} (hT : T∈triples shape) :
    T<+List.range 6 := by
  rcases shape_indices hT with h|rfl
  · exact h
  · decide

include hb in
theorem indexed_threshold_sound {S B O Q Z : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hBnd : (colorGraph c hs i).Bound S 3) (hK : K2 G S)
    (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B) (hBL : B.length=11)
    (hOn : O.Nodup) (hOP : O~diff S B) (hSplit : Q++Z~O)
    (v : Nat → Fin 145) (hQ : Q=(List.range 6).map v) (shape : Bool)
    (hInd : ∀ T∈triples shape,Ind3 G S (T.map v))
    (hEmpty : ∀ x∈Q,∃ T∈triples shape,x∉T.map v)
    (hIn : ∀ j<6, (colorGraph c hs i).deg Q (v j) ≤ (if shape && j<3 then 1 else 3))
    (hE : (if shape then (8 : Int) else 6)≤(colorGraph c hs i).edges2 Q)
    (m : Fin 145 → Nat)
    (hm : ∀ z∈Z, m z∈masks ∧ (∀ j<6,(m z).testBit j=(colorGraph c hs i).adj z (v j)) ∧
      weight6 (m z)=(colorGraph c hs i).deg Q z)
    (budget h : Nat)
    (hH : (h : Int)=(colorGraph c hs i).cross B S-132)
    (hhSum : ((O.map ((colorGraph c hs i).deg B)).sum : Int)=22+h)
    (hlo : ∀ x∈O,stronger 11 h budget ((colorGraph c hs i).deg B x) (O.map ((colorGraph c hs i).deg B))
         ≤(colorGraph c hs i).deg S x-12)
    (hcap : (O.map (fun x => (colorGraph c hs i).deg S x-12)).sum≤budget-h) :
    thresholdFilter budget h (O.map ((colorGraph c hs i).deg B))
      (Q.map ((colorGraph c hs i).deg B)) (Z.map ((colorGraph c hs i).deg B)) shape=true := by
  let L := G
  let ds := O.map (L.deg B)
  let a := fun x => stronger 11 h budget x ds
  let base := fun x => a (L.deg B x)
  let A := Q.map (L.deg B)
  let slack := budget-h-(O.map base).sum
  let p := fun (j : Nat) => decide (2+a A[j]!+slack < A[j]!)
  let C := fun T : List Nat =>
    (((T.map (fun (j : Nat) => A[j]!)).sum : Nat) : Int) - (((T.filter p).length-1 : Nat) : Int)*(11-h : Nat)
  have hQL : Q.length=6 := by simp [hQ]
  have hQN := (List.nodup_append.mp (hSplit.nodup_iff.mpr hOn)).1
  have hSep := (List.nodup_append.mp (hSplit.nodup_iff.mpr hOn)).2.2
  have hQO : Q⊆O := fun x hx => hSplit.subset (List.mem_append_left _ hx)
  have hZO : Z⊆O := fun x hx => hSplit.subset (List.mem_append_right _ hx)
  have hQSub : Q⊆diff S B := fun x hx => hOP.subset (hQO hx)
  have hZSub : Z⊆diff S B := fun x hx => hOP.subset (hZO hx)
  have hhp := ((hSplit.append_right B).trans ((hOP.append_right B).trans (diff_perm hn hB.1 hBS)))
  have hOL := (hOP.append_right B |>.trans (diff_perm hn hB.1 hBS)).length_eq
  have hZL : Z.length=18 := by
    have hh := hSplit.length_eq
    simp only [List.length_append,hBL,hS,hQL] at hOL hh
    omega
  have hmap (T : List Nat) (hT : T<+List.range 6) : T.map v<+Q := hQ ▸ hT.map v
  have hvA (j : Nat) (hj : j<6) : A[j]! = L.deg B (v j) := by
    apply List.getElem!_of_getElem?
    change (Q.map (L.deg B))[j]?=some (L.deg B (v j))
    rw [hQ,List.map_map,List.getElem?_map]
    simp [hj]
  have hCov (P : List Nat) (hP : P<+List.range 6) :
      ((touch L (P.map v) B).length : Int)≤C P := by
    have sub := hmap P hP
    have hC := g35_numeric_overlap hs hb i hn hS hBnd hK hB hBS hmax hBL hOn hOP.subset
      (sub.nodup hQN) (fun x hx => hQO (sub.subset hx)) base budget h hH hlo hcap
    change ((touch L (P.map v) B).length : Int)+
      ((((P.map v).filter (fun x => decide (2+base x+slack<L.deg B x))).length-1 : Nat) : Int)*(11-h : Nat)
        ≤L.cross (P.map v) B at hC
    have hf : (((P.map v).filter (fun x => decide (2+base x+slack<L.deg B x))).length)=(P.filter p).length := by
      rw [List.filter_map,List.length_map]
      congr 1
      apply List.filter_congr
      intro j hj
      have hh := hvA j (List.mem_range.mp (hP.subset hj))
      change decide (2+a (L.deg B (v j))+slack<L.deg B (v j)) =
        decide (2+a A[j]!+slack<A[j]!)
      rw [hh]
    have hco : L.cross (P.map v) B=(((P.map (fun (j : Nat) => A[j]!)).sum : Nat) : Int) := by
      rw [← cross_contact_sum,List.map_map]
      apply congrArg (fun l : List Nat => (l.sum : Int))
      apply List.map_congr_left
      intro j hj
      exact (hvA j (List.mem_range.mp (hP.subset hj))).symm
    rw [hf,hco] at hC
    change ((touch L (P.map v) B).length : Int)≤
      (((P.map (fun (j : Nat) => A[j]!)).sum : Nat) : Int)-(((P.filter p).length-1 : Nat) : Int)*(11-h : Nat)
    omega
  have hCtri (T : List Nat) (hT : T∈triples shape) : 11≤C T := by
    have hcov := hCov T (shape_sublist hT)
    rw [triple_touches_all L hBnd (hInd T hT) hBS (fun b hb hx =>
      (mem_diff.mp (hQSub ((hmap T (shape_sublist hT)).subset hx))).2 hb),hBL] at hcov
    exact hcov
  have hEligible (z : Fin 145) (hz : z∈Z) : m z∈choices (triples shape) C (L.deg B z) := by
    obtain ⟨hzS,hzB⟩ := mem_diff.mp (hZSub hz)
    exact graph_choices_of_coverage L hBnd hB.1 hBS hBL z hzS hzB v _ C _ (hm z hz).1 hInd
      (fun T hT hzT => hSep z ((hmap T (shape_sublist hT)).subset hzT) z hz rfl)
      (fun T hT x hx => (mem_diff.mp (hQSub ((hmap T (shape_sublist hT)).subset hx))).2)
      (fun T hT j hj => (hm z hz).2.1 j (List.mem_range.mp ((shape_sublist hT).subset hj)))
      (fun T hT P hPT => hCov P (hPT.trans (shape_sublist hT)))
  have h22 : 22≤A.sum := by
    have hh := L.cross_ge_of_deg B Q 2 (fun z hz =>
      two_contacts L hBnd ((triples shape).map (List.map v)) (by cases shape <;> simp [triples])
        (fun T hT => by
          obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hT
          exact ⟨hInd J hJ,(hmap J (shape_sublist hJ)).subset⟩)
        (fun x hx => by
          obtain ⟨T,hT,hxT⟩ := hEmpty x hx
          exact ⟨T.map v,List.mem_map_of_mem hT,hxT⟩)
        (hBS hz) (fun hh => (mem_diff.mp (hQSub hh)).2 hz))
    rw [hBL,L.cross_sym B Q,← cross_contact_sum] at hh
    change (11 : Int)*2≤(A.sum : Int) at hh
    omega
  have hsumQZ := sum_perm_nat (hSplit.map (L.deg B))
  simp only [List.map_append,List.sum_append] at hsumQZ
  change A.sum+(Z.map (L.deg B)).sum=ds.sum at hsumQZ
  have hZSum : (Z.map (L.deg B)).sum≤h := by
    change (ds.sum : Int)=22+h at hhSum
    omega
  have hloO := sum_map_le_of_mem (L:=O) hlo
  change (O.map base).sum≤(O.map (fun x => L.deg S x-12)).sum at hloO
  have hbase : (O.map base).sum≤budget-h := Nat.le_trans hloO hcap
  have h12 (x : Fin 145) (hx : x∈S) : 12≤L.deg S x := by
    have hh := k2_bound_three_min_degree hs hb i hn hK hBnd hx
    change S.length≤L.deg S x+23 at hh
    omega
  let eU : Nat := if shape then 4 else 3
  let E : Int := 72+(A.map a).sum+slack-(A.sum : Int)-2*(eU : Int)
  have he2 : 2*(eU : Int)≤L.edges2 Q := by cases shape <;> simpa [eU] using hE
  have hEtotal := graph_total_charge L hhp hOn hQN hQO hQL base (budget-h) eU
    (fun x hx => h12 x (mem_diff.mp (hQSub hx)).1) hlo hcap he2
  have hc : ((Z.map (fun z => weight6 (m z))).sum : Int)≤E := by
    rw [indexed_row_weight L m (fun z hz => (hm z hz).2.2)]
    rw [← cross_contact_sum L Q B] at hEtotal
    change L.cross Q Z≤72+((Q.map base).sum : Nat)+slack-(A.sum : Int)-2*(eU : Int) at hEtotal
    have eq : (Q.map base).sum=(A.map a).sum := by simp only [A,base,List.map_map,Function.comp_def]
    rw [eq] at hEtotal
    exact hEtotal
  have hCols (j : Nat) (hj : j<6) :
      validColumn (menu (triples shape) C) (Z.map (L.deg B)) j
      (12+a A[j]!-(A[j]!+(if shape && j<3 then 1 else 3))) E=true := by
    apply validColumn_of_rows Z m (L.deg B) _ _ _ _ _ hEligible _ hc
    rw [indexed_row_count L Z v m j (fun z hz => (hm z hz).2.1 _ hj),hvA j hj]
    have hx : v j∈Q := hQ ▸ List.mem_map_of_mem (List.mem_range.mpr hj)
    exact degree_column_charge L hhp _ (hlo _ (hQO hx)) (h12 _ (mem_diff.mp (hQSub hx)).1) (hIn _ hj)
  have hbase' : (ds.map a).sum=(O.map base).sum := by simp only [ds,base,List.map_map,Function.comp_def]
  have hLengths : A.length=6 ∧ (Z.map (L.deg B)).length=18 := by simp [A,hQL,hZL]
  have heU : (eU : Int) = if shape then 4 else 3 := by cases shape <;> rfl
  change thresholdFilter budget h ds A (Z.map (L.deg B)) shape=true
  unfold thresholdFilter
  dsimp only
  rw [hbase',← heU]
  change (decide (A.length=6 ∧ (Z.map (L.deg B)).length=18 ∧ 22≤A.sum ∧
      (Z.map (L.deg B)).sum≤h ∧ (O.map base).sum≤budget-h) &&
    (triples shape).all (fun t => decide (11≤C t)) &&
    (List.range 6).all (fun j => validColumn (menu (triples shape) C) (Z.map (L.deg B)) j
      (12+a A[j]!-(A[j]!+(if shape && j<3 then 1 else 3))) E))=true
  have hOk : (triples shape).all (fun t => decide (11≤C t))=true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hCtri x hx))
  have hCo : (List.range 6).all (fun j => validColumn (menu (triples shape) C)
      (Z.map (L.deg B)) j (12+a A[j]!-(A[j]!+(if shape && j<3 then 1 else 3))) E)=true :=
    List.all_eq_true.mpr (fun x hx => hCols x (List.mem_range.mp hx))
  rw [hOk,hCo]
  simp [hLengths,h22,hZSum,hbase]

end Colour
#print axioms indexed_threshold_sound
end EG617R12MaskCheck
