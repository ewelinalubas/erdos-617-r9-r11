import Erdos617_R13_R16_Etap48
namespace EG617R12MaskCheck
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12Local EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Rank EG617R12Triples
set_option maxHeartbeats 0

section Sums
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem slack_sum {base act : V → Nat} {O : List V} (h : ∀ x∈O,base x≤act x) :
    (O.map base).sum+(O.map (fun x => act x-base x)).sum=(O.map act).sum := by
  induction O with
  | nil => rfl
  | cons x O ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

omit [DecidableEq V] in
theorem sum_perm_nat {A B : List Nat} (h : A~B) : A.sum=B.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

theorem slack_for_sublist {base act : V → Nat} {O P : List V} {cap : Nat}
    (hO : O.Nodup) (hP : P.Nodup) (hPO : P⊆O)
    (hlo : ∀ x∈O,base x≤act x) (hcap : (O.map act).sum≤cap) :
    (P.map act).sum≤(P.map base).sum+(cap-(O.map base).sum) := by
  let d := fun x => act x-base x
  have hd := sum_perm_nat ((diff_perm hO hP hPO).map d)
  simp only [List.map_append,List.sum_append] at hd
  have hp := slack_sum (fun x hx => hlo x (hPO hx))
  have ho := slack_sum hlo
  change (P.map base).sum+(P.map d).sum=(P.map act).sum at hp
  change (O.map base).sum+(O.map d).sum=(O.map act).sum at ho
  omega

theorem point_slack {base act : V → Nat} {O : List V} {cap : Nat}
    (hO : O.Nodup) (hlo : ∀ x∈O,base x≤act x)
    (hcap : (O.map act).sum≤cap) {x : V} (hx : x∈O) :
    act x≤base x+(cap-(O.map base).sum) := by
  simpa using slack_for_sublist (P:=[x]) hO (by simp) (by simpa using hx) hlo hcap

end Sums

section Colour
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem g35_numeric_overlap {S B O P : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hBnd : (colorGraph c hs i).Bound S 3) (hK : K2 G S)
    (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B) (hBL : B.length=11)
    (hOn : O.Nodup) (hOS : O⊆diff S B) (hPn : P.Nodup) (hPO : P⊆O)
    (base : Fin 145 → Nat) (budget h : Nat)
    (hH : (h : Int)=(colorGraph c hs i).cross B S-132)
    (hlo : ∀ x∈O,base x≤(colorGraph c hs i).deg S x-12)
    (hcap : (O.map (fun x => (colorGraph c hs i).deg S x-12)).sum≤budget-h) :
    let L := G
    let slack := budget-h-(O.map base).sum
    let F := P.filter (fun x => decide (2+base x+slack<L.deg B x))
    ((touch L P B).length : Int)+((F.length-1 : Nat) : Int)*(11-h : Nat)≤L.cross P B := by
  let L := G
  let slack := budget-h-(O.map base).sum
  let T := P.filter (fun x => decide (L.deg S x<L.deg B x+10))
  let F := P.filter (fun x => decide (2+base x+slack<L.deg B x))
  have sub : F⊆T := by
    intro x hx
    have ⟨hxP,hxF⟩ := List.mem_filter.mp hx
    have hf : 2+base x+slack<L.deg B x := of_decide_eq_true hxF
    have hu := point_slack hOn hlo hcap (hPO hxP)
    change L.deg S x-12≤base x+slack at hu
    exact List.mem_filter.mpr ⟨hxP,decide_eq_true (by omega)⟩
  have hlen := ((List.filter_sublist ..).nodup hPn : F.Nodup).length_le_of_subset sub
  change F.length≤T.length at hlen
  have hov := g35_overlap_bound hs hb i hn hS hBnd hK hB hBS hmax hBL hPn
    (fun x hx => hOS (hPO hx))
  change ((touch L P B).length : Int)+((T.length-1 : Nat) : Int)*max 0 (11-(L.cross B S-132))≤L.cross P B at hov
  rw [← hH] at hov
  have heq : max (0 : Int) (11-h) = ((11-h : Nat) : Int) := by omega
  rw [heq] at hov
  have hle : ((F.length-1 : Nat) : Int)≤((T.length-1 : Nat) : Int) := by omega
  have hm := Int.mul_le_mul_of_nonneg_right hle (show 0≤((11-h : Nat) : Int) by omega)
  change ((touch L P B).length : Int)+((F.length-1 : Nat) : Int)*(11-h : Nat)≤L.cross P B
  omega

end Colour
section GraphCharges
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem deg_cut {S U Z B : List V} (hp : U++Z++B~S) (x : V) :
    L.deg S x=L.deg U x+L.deg Z x+L.deg B x := by
  have hh := L.cross_perm_left hp [x]
  rw [L.deg_singleton,L.deg_singleton,L.deg_append,L.deg_append] at hh
  omega

omit [DecidableEq V] in
theorem degree_column_charge {S U Z B : List V} (hp : U++Z++B~S) (x : V) {a dmax : Nat}
    (hlo : a≤L.deg S x-12) (h12 : 12≤L.deg S x) (hi : L.deg U x≤dmax) :
    12+a-(L.deg B x+dmax)≤L.deg Z x := by
  have hc := deg_cut L hp x
  omega

omit [DecidableEq V] in
theorem cross_excess_charge {S U : List V} (h12 : ∀ x∈U,12≤L.deg S x) :
    L.cross U S=12*(U.length : Int)+((U.map (fun x => L.deg S x-12)).sum : Nat) := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    have hx := h12 x (by simp)
    have ht := ih (fun y hy => h12 y (by simp [hy]))
    simp only [Graph.cross_cons,List.length_cons,List.map_cons,List.sum_cons,Int.natCast_add]
    omega

theorem graph_total_charge {S O U Z B : List V} (hp : U++Z++B~S)
    (hOn : O.Nodup) (hUn : U.Nodup) (hUO : U⊆O) (hUL : U.length=6)
    (base : V → Nat) (cap eU : Nat)
    (h12 : ∀ x∈U,12≤L.deg S x)
    (hlo : ∀ x∈O,base x≤L.deg S x-12)
    (hcap : (O.map (fun x => L.deg S x-12)).sum≤cap)
    (hEdges : 2*(eU : Int)≤L.edges2 U) :
    L.cross U Z ≤ 72+((U.map base).sum : Nat)+(cap-(O.map base).sum : Nat)
        -L.cross U B-2*(eU : Int) := by
  have htotal := exterior_cut_balance L hp
  have hSum := cross_excess_charge L h12
  have hSlack := slack_for_sublist hOn hUn hUO hlo hcap
  rw [hUL] at hSum
  omega

end GraphCharges
#print axioms degree_column_charge
#print axioms graph_total_charge
section Indexed
variable {V : Type} [DecidableEq V] (L : Graph V)

/-- An actual adjacency mask passes the option filter if the coverage majorant
bounds the number of clique vertices seen by every missed pair. -/
theorem graph_choices_of_coverage {S B : List V} (hBnd : L.Bound S 3)
    (hBn : B.Nodup) (hBS : B⊆S) (hBL : B.length=11) (z : V) (hz : z∈S) (hzB : z∉B)
    (v : Nat → V) (ts : List (List Nat)) (C : List Nat → Int) (m : Nat) (hm : m∈masks)
    (ht : ∀ T∈ts,Ind3 L S (T.map v))
    (hzT : ∀ T∈ts,z∉T.map v)
    (hTB : ∀ T∈ts,∀ x∈T.map v,x∉B)
    (hbits : ∀ T∈ts,∀ j∈T,m.testBit j=L.adj z (v j))
    (hC : ∀ T∈ts,∀ P : List Nat, P<+T → ((touch L (P.map v) B).length : Int)≤C P) :
    m∈choices ts C (L.deg B z) := by
  apply choices_of_hits hm
  · intro T hT
    obtain ⟨x,hx,he⟩ := triple_hits L hBnd (ht T hT) hz (hzT T hT)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact ⟨j,hj,(hbits T hT j hj).trans he⟩
  · intro T hT hhit
    let P := T.filter (fun j => !m.testBit j)
    have hPT : P<+T := List.filter_sublist ..
    have hP := (List.filter_append_perm m.testBit T).length_eq
    have hTL := (ht T hT).2.2
    rw [List.length_map] at hTL
    simp only [List.length_append,hhit] at hP
    change 1+P.length=T.length at hP
    have hp2 : (P.map v).length=2 := by rw [List.length_map]; omega
    obtain ⟨a,b,hab⟩ : ∃ a b, P.map v=[a,b] := by
      generalize P.map v = R at hp2 ⊢
      cases R with
      | nil => simp at hp2
      | cons a t =>
        have ht : t.length=1 := by simp at hp2; omega
        obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp ht
        exact ⟨a,b,by rw [hb]⟩
    have hpMap : [a,b]<+T.map v := hab ▸ hPT.map v
    have ha := hpMap.subset (by simp : a∈[a,b])
    have hb := hpMap.subset (by simp : b∈[a,b])
    have hab' : a≠b := by
      have hh := hpMap.nodup (ht T hT).2.1.1
      simpa using hh
    have hmiss {x : V} (hx : x∈P.map v) : L.adj x z=false := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hjT,hjm⟩ := List.mem_filter.mp hj
      have hj' : m.testBit j=false := by cases he : m.testBit j <;> simp_all
      exact (L.symm _ _).trans ((hbits T hT j hjT).symm.trans hj')
    have haz := hmiss (show a∈P.map v by simp [hab])
    have hbz := hmiss (show b∈P.map v by simp [hab])
    have hI : Ind3 L S [a,b,z] := ⟨by
          simp only [List.mem_cons,List.not_mem_nil,or_false,List.subset_def]
          intro x hx
          rcases hx with rfl|rfl|rfl
          · exact (ht T hT).1 ha
          · exact (ht T hT).1 hb
          · exact hz,
        ind_triple L hab' (fun h => hzT T hT (h ▸ ha)) (fun h => hzT T hT (h ▸ hb))
          ((ht T hT).2.1.2 _ ha _ hb) haz hbz,rfl⟩
    have hdis : ∀ x∈B,x∉[a,b,z] := by
      intro x hxB hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact hTB T hT _ ha hxB
      · exact hTB T hT _ hb hxB
      · exact hzB hxB
    have hh := missing_contacts L hBnd hI hBS hBn hdis
    have hcov := hC T hT P hPT
    rw [hab] at hcov
    change 11-C P≤(L.deg B z : Int)
    omega

end Indexed
section IndexedCover
variable {V : Type} (L : Graph V)

theorem triple_touches_all {S B T : List V} (hBnd : L.Bound S 3)
    (ht : Ind3 L S T) (hBS : B⊆S) (hdis : ∀ x∈B,x∉T) : touch L T B=B := by
  apply List.filter_eq_self.mpr
  intro b hb
  obtain ⟨x,hx,he⟩ := triple_hits L hBnd ht (hBS hb) (hdis b hb)
  exact List.any_eq_true.mpr ⟨x,hx,(L.symm _ _).trans he⟩

theorem indexed_row_count (Z : List V) (w : Nat → V) (m : V → Nat) (i : Nat)
    (he : ∀ z∈Z, (m z).testBit i = L.adj z (w i)) :
    (Z.filter (fun z => (m z).testBit i)).length=L.deg Z (w i) := by
  unfold Graph.deg
  congr 1
  apply List.filter_congr
  intro z hz
  exact (he z hz).trans (L.symm ..)

theorem indexed_row_weight {U Z : List V} (m : V → Nat)
    (he : ∀ z∈Z, weight6 (m z)=L.deg U z) :
    ((Z.map (fun z => weight6 (m z))).sum : Int)=L.cross U Z := by
  rw [L.cross_sym]
  induction Z with
  | nil => rfl
  | cons z Z ih =>
    have hh := he z (by simp)
    have ht := ih (fun x hx => he x (by simp [hx]))
    simp only [Graph.cross_cons,List.map_cons,List.sum_cons,Int.natCast_add,hh,ht]

end IndexedCover
#print axioms indexed_row_weight
#print axioms graph_choices_of_coverage
#print axioms slack_for_sublist
#print axioms g35_numeric_overlap
end EG617R12MaskCheck
