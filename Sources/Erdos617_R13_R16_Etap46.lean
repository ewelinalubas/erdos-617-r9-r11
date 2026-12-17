import Erdos617_R13_R16_Etap44
namespace EG617R12Rank
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Local
set_option maxHeartbeats 0
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)
include hb in
theorem g35_numeric_budget_witness {S O B : List (Fin 145)} (hn : S.Nodup) (hS : S.length=35)
    (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3) (hB : Clique G B) (hBS : B⊆S)
    (hmax : isMaximum G S B) (hkB : 9≤B.length)
    (hO : O.Nodup) (hp : O++B~S) (hO' : O⊆diff S B)
    (hSort : (O.map ((colorGraph c hs i).deg B)).Pairwise (fun a b => b≤a))
    {budget : Nat} (hE : (colorGraph c hs i).edges2 S≤420+budget) :
    let L := G
    let ds := O.map (L.deg B)
    let k := B.length
    let h := (L.cross B S-12*(k : Int)).toNat
    (ds.map (lower k h)).sum≤budget-h ∧
    (ds.map (fun d => stronger k h budget d ds)).sum≤budget-h ∧
    (∀ x∈O, stronger k h budget (L.deg B x) ds≤L.deg S x-12) ∧
    (O.map (fun x => L.deg S x-12)).sum≤budget-h := by
  let L := G
  let ds := O.map (L.deg B)
  let k := B.length
  let h := (L.cross B S-12*(k : Int)).toNat
  have hd : ∀ z∈S,12≤L.deg S z := fun z hz => by
    have h := k2_bound_three_min_degree hs hb i hn hK hBnd hz
    change S.length≤L.deg S z+23 at h
    omega
  have hlo := L.cross_ge_of_deg B S 12 (fun z hz => hd z (hBS hz))
  have heq : (h : Int)=L.cross B S-12*(k : Int) := by dsimp [h,k]; omega
  have hcross := L.cross_perm_left hp S
  rw [Graph.cross_append_left] at hcross
  change L.cross O S+L.cross B S=L.edges2 S at hcross
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change O.length+k=S.length at hlen
  have hsum : ∀ T : List (Fin 145), T⊆S →
      (((T.map (fun z => L.deg S z-12)).sum : Nat) : Int)=L.cross T S-12*(T.length : Int) := by
    intro T
    induction T with
    | nil => intro _; rfl
    | cons x T ih =>
      intro hT
      have hh := ih (fun _ hz => hT (by simp [hz]))
      have hx := hd x (hT (by simp))
      simp only [List.map_cons,List.sum_cons,Int.natCast_add,Graph.cross_cons,List.length_cons]
      omega
  have hOS : O⊆S := fun _ hz => (mem_diff.mp (hO' hz)).1
  have hOSum := hsum O hOS
  change L.edges2 S≤420+budget at hE
  have cap : (O.map (fun z => L.deg S z-12)).sum≤budget-h := by omega
  have hxLo (x : Fin 145) (hx : x∈O) : lower k h (L.deg B x)≤L.deg S x-12 :=
    g35_point_lower hs hb i hn hS hK hBnd hB hBS hmax hkB (hOS hx) (mem_diff.mp (hO' hx)).2
  have hxHi (x : Fin 145) (hx : x∈O) : stronger k h budget (L.deg B x) ds≤L.deg S x-12 := by
    have hIndividual : L.deg S x-12≤(O.map (fun z => L.deg S z-12)).sum :=
      elem_le_sum (List.mem_map_of_mem hx)
    have hext := g35_max_external hs i hB hBS hmax (hOS hx) (mem_diff.mp (hO' hx)).2
    have hOK := actual_localOK hs hb i hn hS hK hBnd hmax hBS hO hp hO' hSort hx hext
    have hEr := sorted_erase_contacts hs i hO hSort hx
    rw [hEr] at hOK
    have hlenDs : ds.length=O.length := by simp [ds]
    rw [← hlenDs] at hOK
    change localOK k (L.deg B x) ds.length (L.deg S x-12) (ds.erase (L.deg B x))=true at hOK
    exact stronger_le_of_witness (hxLo x hx) (Nat.le_trans hIndividual cap) hOK
  have h1 := sum_map_le_of_mem (L:=O) hxLo
  have h2 := sum_map_le_of_mem (L:=O) hxHi
  change (ds.map (lower k h)).sum≤budget-h ∧
    (ds.map (fun d => stronger k h budget d ds)).sum≤budget-h ∧
    (∀ x∈O, stronger k h budget (L.deg B x) ds≤L.deg S x-12) ∧
    (O.map (fun x => L.deg S x-12)).sum≤budget-h
  simp only [ds,List.map_map]
  exact ⟨Nat.le_trans h1 cap,Nat.le_trans h2 cap,hxHi,cap⟩

include hb in
theorem g35_surviving_histogram_witness {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    {budget : Nat} (h16 : budget≤16) (he : (colorGraph c hs i).edges2 S≤420+budget) :
    ∃ (B : List (Fin 145)) (h : Nat) (H : List Nat) (O : List (Fin 145)),
      B⊆S ∧ Clique G B ∧ isMaximum G S B ∧ h≤budget ∧
      (budget≤12 → B.length=11) ∧
      let L := G
      let k := B.length
      let m := if k=10 then 9 else 8
      (k=10 ∨ k=11) ∧ H.length=m+1 ∧ H.sum=35-k ∧ weight m H=k*(13-k)+h ∧
        survives k m budget h H=true ∧ O~diff S B ∧
        O.map (L.deg B)=values m H ∧
        (h : Int)=L.cross B S-12*(k : Int) ∧
        (∀ x∈O, stronger k h budget (L.deg B x) (values m H)≤L.deg S x-12) ∧
        (O.map (fun x => L.deg S x-12)).sum≤budget-h := by
  let L := G
  change L.edges2 S≤420+budget at he
  obtain ⟨B,hBS,hB,hBl,hBh,hSmall,hMax⟩ := g35_max_clique hs hb i hn hS hK hBnd (by change L.edges2 S≤436; omega)
  let k := B.length
  let O₀ := diff S B
  let O := O₀.mergeSort (fun a b => decide (L.deg B b≤L.deg B a))
  let ds := O.map (L.deg B)
  let m := if k=10 then 9 else 8
  let H := encode m ds
  let h := (L.cross B S-12*(k : Int)).toNat
  have hk : k=10 ∨ k=11 := by dsimp [k]; omega
  have hOP : O~O₀ := List.mergeSort_perm _ _
  have hO : O.Nodup := hOP.nodup_iff.mpr (diff_nodup hn)
  have hO' : O⊆diff S B := hOP.subset
  have hp := (hOP.append_right B).trans (diff_perm hn hB.1 hBS)
  have hsort : O.Pairwise (fun a b => L.deg B b≤L.deg B a) := by
    have hh := List.pairwise_mergeSort (le:=fun a b => decide (L.deg B b≤L.deg B a))
      (fun a b c ha hb' => by simp at ha hb' ⊢; omega)
      (fun a b => by simp; omega) O₀
    simpa [O] using hh
  have hSort : ds.Pairwise (fun a b => b≤a) := List.pairwise_map.mpr hsort
  have hmax : isMaximum L S B := hMax
  have hbmax : ∀ z∈ds,z≤m := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hzS,hzB⟩ := mem_diff.mp (hO' hz)
    rcases hk with h10|h11
    · have h' := g35_max_external hs i hB hBS hmax hzS hzB
      change L.deg B z<k at h'
      have hm : m=9 := by simp [m,h10]
      rw [hm]
      omega
    · have h' := g35_k11_external hs i hK hB hBS h11 hzS hzB
      simpa [m,h11] using h'
  have hv : ds=values m H :=
    (List.Perm.eq_of_pairwise (fun a b _ _ h h' => Nat.le_antisymm h' h)
      (values_sorted m H) hSort (encode_values_perm hbmax)).symm
  have hh := g35_profile_accounting hs hb i hn hS hK hBnd hB hBS
  change 0≤L.cross B S-12*(k : Int) ∧ L.cross B S-12*(k : Int)≤L.edges2 S-420 ∧
    L.cross O₀ B=(k : Int)*(13-(k : Int))+(L.cross B S-12*(k : Int)) ∧ _ at hh
  have heq : (h : Int)=L.cross B S-12*(k : Int) := by dsimp [h]; omega
  have hLen := hp.length_eq
  simp only [List.length_append,hS] at hLen
  have hDS : ds.length=35-k := by
    change (O.map (L.deg B)).length=35-k
    rw [List.length_map]
    omega
  have hds := cross_contact_sum L O B
  have hp' := L.cross_perm_left hOP B
  change (ds.sum : Int)=L.cross O B at hds
  rw [hp'] at hds
  have hsum : ds.sum=k*(13-k)+h := by
    rcases hk with h10|h11
    · rw [h10] at hh heq ⊢
      omega
    · rw [h11] at hh heq ⊢
      omega
  obtain ⟨hf,hw⟩ := encode_counts hbmax
  have hbase := g35_numeric_budget_witness hs hb i hn hS hK hBnd hB hBS hmax (by dsimp [k] at hk; omega)
    hO hp hO' hSort he
  have htop := second_third_fourth hs hb i hn hS hK hBnd hB hBS hBh hO hOP hSort
  have hcp := cap_sound hs hb i hS hB hO hp hO'
  refine ⟨B,h,H,O,hBS,hB,hmax,by omega,?_,hk,encode_length _ _,hf.trans hDS,hw.trans hsum,?_,hOP,hv,heq,?_,hbase.2.2.2⟩
  · intro h
    exact hSmall (by change L.edges2 S≤432; omega)
  · exact survives_of_filters hv hbmax htop hcp hbase.1 hbase.2.1
  · change ∀ x∈O, stronger k h budget (L.deg B x) (values m H)≤L.deg S x-12
    rw [← hv]
    exact hbase.2.2.1

#print axioms g35_surviving_histogram_witness
end EG617R12Rank
