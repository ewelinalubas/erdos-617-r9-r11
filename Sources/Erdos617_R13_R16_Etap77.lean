import Erdos617_R13_R16_Etap76
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section DVNeighbours
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing12_contact_reverse {S R I : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hQ : Packing12 G S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=13)
    {A : List (Fin 145)} (hA : A∈Q) :
    ∀ x∈A,(colorGraph c hs i).deg I x≤1 := by
  let L := G
  let W := A.filter (fun x=>I.any (fun y=>L.adj y x))
  let Z := L.outside A I
  have hn' := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have hdis : ∀ x∈A,x∉I := fun x hx hxI=>hn'.2.2 x (hIR hxI) x (List.mem_flatten_of_mem hA hx) rfl
  have ⟨hl,ha⟩:=hQ.2 A hA
  have hEq : A.filter (fun x=> !I.any (fun y=>L.adj y x))=Z := by
    apply List.filter_congr
    intro x hx
    simp [hdis x hx]
  have hP : W++Z~A := by rw [←hEq]; exact List.filter_append_perm _ _
  have hWn := (List.nodup_append.mp (hP.nodup_iff.mpr ha.1)).1
  have hWL := hP.length_eq
  rw [List.length_append] at hWL
  have hZ := packing12_lists_exact hs hb i hn hQ hIR hI hIL A hA
  change Z.length=Q.length-1 at hZ
  have hp := List.length_pos_of_mem hA
  have hWLe : W.length=I.length := by omega
  have hsum' := (packing12_contacts_exact hs hb i hn hQ hIR hI hIL hA).1
  change L.cross I A=(I.length : Int) at hsum'
  have hsum := L.cross_perm_left hP I
  rw [L.cross_append_left,L.cross_sym A I] at hsum
  have hpos (x : Fin 145) (hx : x∈W) : 1≤L.deg I x := by
    obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,(L.symm x y).trans hxy⟩)
  intro x hx
  by_cases hxW : x∈W
  · let T := W.erase x
    have hT := L.cross_ge_of_deg T I 1 (fun y hy=>hpos y (List.erase_sublist.subset hy))
    have htLen : T.length=W.length-1 := List.length_erase_of_mem hxW
    have ht := L.cross_perm_left (List.perm_cons_erase hxW) I
    rw [L.cross_cons] at ht
    change L.cross W I=(L.deg I x : Int)+L.cross T I at ht
    have hzn := L.cross_nonneg Z I
    have hWpos : 0<W.length := List.length_pos_of_mem hxW
    change L.deg I x≤1
    omega
  · have hnot (y : Fin 145) (hy : y∈I) : L.adj x y=false := by
      cases hxy : L.adj x y
      · rfl
      · exact False.elim (hxW (List.mem_filter.mpr ⟨hx,List.any_eq_true.mpr ⟨y,hy,(L.symm y x).trans hxy⟩⟩))
    have h0 : L.deg I x=0 := by
      unfold Graph.deg
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro y hy
      simp [hnot y hy]
    exact Nat.le_trans (Nat.le_of_eq h0) (by decide)

end DVNeighbours
#print axioms packing12_contact_reverse

section DVLarge
theorem ind_extend_within {V : Type} [DecidableEq V] (L : Graph V)
    {I J : List V} (hi : L.Ind I) (hn : J.Nodup) (hs : J⊆I)
    {k : Nat} (hj : J.length≤k) (hk : k≤I.length) :
    ∃ B : List V, L.Ind B ∧ B⊆I ∧ J⊆B ∧ B.length=k := by
  let T := (diff I J).take (k-J.length)
  let B := T++J
  have hTS : T⊆diff I J := (List.take_sublist ..).subset
  have hTn : T.Nodup := (List.take_sublist ..).nodup (diff_nodup hi.1)
  have hlen := diff_len hi.1 hn hs
  have hTL : T.length=k-J.length := by
    change ((diff I J).take _).length=_
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have hB : B⊆I := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h=>(mem_diff.mp (hTS h)).1) (fun h=>hs h)
  have hBn : B.Nodup := List.nodup_append.mpr ⟨hTn,hn,fun x hx y hy he=>(mem_diff.mp (hTS hx)).2 (he ▸ hy)⟩
  have hBL : B.length=k := by simp only [B,List.length_append,hTL]; omega
  exact ⟨B,ind_restrict L hi hBn hB,hB,List.subset_append_right _ _,hBL⟩

variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing12_full_cross {S R I : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hQ : Packing12 G S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : 14≤I.length+Q.length)
    (hp : Q.length≤11) :
    ∀ A∈Q,∀ B∈Q,A≠B → ∀ x∈A,(colorGraph c hs i).deg B x=1 := by
  let L := G
  let k := 13-Q.length
  have hk2 : 2≤k := by dsimp [k]; omega
  have hkI : k+1≤I.length := by dsimp [k]; omega
  have hRDis := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  intro A hA B hB hAB x hx
  have hRev : L.deg I x≤1 := by
    by_cases h : L.deg I x≤1
    · exact h
    · exfalso
      let F := I.filter (L.adj x)
      have hF : 2≤F.length := by change 2≤L.deg I x; omega
      let J := F.take 2
      have hJ : J.length=2 := by simp [J,List.length_take,Nat.min_eq_left hF]
      have hJS : J⊆I := fun _ hz=>(List.mem_filter.mp ((List.take_sublist ..).subset hz)).1
      have hJN : J.Nodup := (List.take_sublist ..).nodup ((List.filter_sublist ..).nodup hI.1)
      obtain ⟨D,hDi,hDI,hJD,hDL⟩ := ind_extend_within L hI hJN hJS
        (show J.length≤k by omega) (show k≤I.length by omega)
      have hOne := packing12_contact_reverse hs hb i hn hQ (fun _ hz=>hIR (hDI hz)) hDi
        (by dsimp [k] at hDL; omega) hA x hx
      have hh : J⊆D.filter (L.adj x) := fun _ hz=>List.mem_filter.mpr
        ⟨hJD hz,(List.mem_filter.mp ((List.take_sublist ..).subset hz)).2⟩
      have hTwo := hJN.length_le_of_subset hh
      change J.length≤L.deg D x at hTwo
      change L.deg D x≤1 at hOne
      omega
  let Z := I.filter (fun y=> !L.adj x y)
  have hZlen : k≤Z.length := by
    have hh := (List.filter_append_perm (L.adj x) I).length_eq
    rw [List.length_append] at hh
    change L.deg I x+Z.length=I.length at hh
    omega
  let J := Z.take k
  have hJL : J.length=k := by simp [J,List.length_take,Nat.min_eq_left hZlen]
  have hJZ : J⊆Z := (List.take_sublist ..).subset
  have hJI : J⊆I := fun _ hz=>(List.mem_filter.mp (hJZ hz)).1
  have hJn : J.Nodup := (List.take_sublist ..).nodup ((List.filter_sublist ..).nodup hI.1)
  have hJin := ind_restrict L hI hJn hJI
  have hJA : x∈L.outside A J := by
    apply L.outside_mem.mpr
    refine ⟨hx,fun hxJ=>hRDis.2.2 x (hIR (hJI hxJ)) x (List.mem_flatten_of_mem hA hx) rfl,?_⟩
    intro y hy
    have hxy : L.adj x y=false := by simpa using (List.mem_filter.mp (hJZ hy)).2
    exact (L.symm y x).trans hxy
  have hEdge := packing12_lists_cross_exact hs hb i hn hQ (fun _ hz=>hIR (hJI hz)) hJin
    (by dsimp [k] at hJL; omega) A hA B hB hAB x hJA
  have hsub : L.outside B J⊆B := fun _ h=>(L.outside_mem.mp h).1
  obtain ⟨hBL,hBc⟩:=hQ.2 B hB
  have hZBn : (L.outside B J).Nodup := (List.filter_sublist ..).nodup hBc.1
  have hLower := EG617Regular.deg_mono L hZBn hsub (x:=x)
  have hxB : x∉B := fun hz=>distinct_flatten_shores hRDis.2.1 hA hB hAB hx hz
  have hUpper := clique12_external_at_most_one hs hb i hBc hBL hxB
  change L.deg (L.outside B J) x=1 at hEdge
  change L.deg B x≤1 at hUpper
  change L.deg B x=1
  omega

end DVLarge
#print axioms packing12_full_cross

section DVCliqueBudget
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem packing12_internal_cross_budget {Q : List (List V)} (hn : Q.flatten.Nodup)
    (hQ : ∀ A∈Q,A.length=12 ∧ Clique L A) {m : Int}
    (hM : ∀ A∈Q,∀ B∈Q,A≠B → m≤L.cross A B) :
    132*(Q.length : Int)+m*Q.length*((Q.length : Int)-1)≤L.edges2 Q.flatten := by
  induction Q with
  | nil => simp [Graph.edges2,Graph.cross]
  | cons A Q ih =>
    have hsplit := List.nodup_append.mp (show (A++Q.flatten).Nodup from hn)
    obtain ⟨hAL,hAc⟩:=hQ A (by simp)
    have hBe := ih hsplit.2.1 (fun B hB=>hQ B (List.mem_cons_of_mem _ hB))
      (fun B hb D hd=>hM B (List.mem_cons_of_mem _ hb) D (List.mem_cons_of_mem _ hd))
    have hAn : A≠[] := by intro h; simp [h] at hAL
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A hAn
    have hc (B : List V) (hb : B∈Q) : m≤L.cross A B := hM A (by simp) B (List.mem_cons_of_mem _ hb)
      (fun he=>hsplit.2.2 a ha a (List.mem_flatten_of_mem hb (he ▸ ha)) rfl)
    have hcross : ∀ T : List (List V), (∀ B∈T,m≤L.cross A B) → m*T.length≤L.cross A T.flatten := by
      intro T ht
      induction T with
      | nil => rw [L.cross_sym]; simp [Graph.cross]
      | cons B T ih =>
        have hb := ht B (by simp)
        have htail := ih (fun U hu=>ht U (List.mem_cons_of_mem _ hu))
        simp only [List.flatten_cons,List.length_cons,Int.natCast_succ]
        rw [L.cross_sym A (B++T.flatten),L.cross_append_left,L.cross_sym B A,L.cross_sym T.flatten A,Int.mul_add]
        omega
    have hce := hcross Q hc
    have he := edges2_partition L (List.Perm.refl (A++Q.flatten))
    have hA := clique_edge_formula L hAc
    rw [hAL] at hA
    change 132*(Q.length : Int)+m*Q.length*((Q.length : Int)-1)≤L.edges2 Q.flatten at hBe
    simp only [List.length_cons,Int.natCast_succ,List.flatten_cons]
    have halg : 132*((Q.length : Int)+1)+m*((Q.length : Int)+1)*((Q.length : Int)+1-1) =
        (132*(Q.length : Int)+m*Q.length*((Q.length : Int)-1))+132+2*(m*Q.length) := by grind
    rw [halg,he]
    omega

end DVCliqueBudget
#print axioms packing12_internal_cross_budget
end EG617R12Parent
