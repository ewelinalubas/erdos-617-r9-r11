import Erdos617_R13_R16_Etap82
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher EG617Critical EG617H66
set_option maxHeartbeats 0

section FDCharges
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem fd_three_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) {q : Nat}
    (hmin : ∀ x∈C,13≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.edges2 R-L.edges2 F≥164+6*((F.length : Int)-q) := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  let U := A++B++D
  have hUC : U⊆C := hU
  have hUn : U.Nodup := hN
  have hAB : A++B⊆U := List.subset_append_left _ _
  have hAD : A++D⊆U := by simp [U,A,B,D]
  have hBD : B++D⊆U := by simp [U,A,B,D]
  have hAs : A⊆C := fun _ hz => hUC (hAB (List.mem_append_left _ hz))
  have hBs : B⊆C := fun _ hz => hUC (hAB (List.mem_append_right _ hz))
  have hDs : D⊆C := fun _ hz => hUC (List.mem_append_right _ hz)
  have nad : a≠b ∧ c≠d ∧ e≠f := by simp at hN; grind
  have hAb := hout a (hAs (by simp [A])) b (hAs (by simp [A])) nad.1 hab
  have hBb := hout c (hBs (by simp [B])) d (hBs (by simp [B])) nad.2.1 hcd
  have hDb := hout e (hDs (by simp [D])) f (hDs (by simp [D])) nad.2.2 hef
  have hCS : C⊆R := fun _ hz => hCF.subset (List.mem_append_left _ hz)
  have hnCF := hCF.nodup_iff.mpr hR
  have hnC := (List.nodup_append.mp hnCF).1
  have hnUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,(List.nodup_append.mp hnCF).2.1,
      fun x hx y hy => (List.nodup_append.mp hnCF).2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun x hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hdis (I : List V) (hs : I⊆C) : ∀ x∈F,x∉I := fun x hx hI =>
    (List.nodup_append.mp hnCF).2.2 x (hs hI) x hx rfl
  have hA := outside_charge_general L hnUF hUFS (hdis A hAs) hAb
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  have hD := outside_charge_general L hnUF hUFS (hdis D hDs) hDb
  have hABm : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U))
  have hADm : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U))
  have hBDm : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U))
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  change ((F.length : Int)-q)+(L.outside U D).length≤L.cross D F at hD
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB hD
  have hE := EG617Critical.edges2_three_parts L A B D
  change L.edges2 U=_ at hE
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2.1 hcd),
      edges2_ind L (ind_pair L nad.2.2 hef)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-30≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B++D)=_ at hE
  omega

end FDCharges

section FD12
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem fd_closed_easy_num {q e f : Int}
    (he : q*(q-1)≤e-f)
    (hu : q*(q-1)+22*(q-12)≤e-f) (hq : q≤11 ∨ 16≤q) :
    42*q-352≤e-f := by
  rcases hq with h|h
  · have hh : 0≤(q-11)*(q-32) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hrew : (q-11)*(q-32)=q*(q-1)-42*q+352 := by grind
    omega
  · have hh : 0≤(q-16)*(q-5) := Int.mul_nonneg (by omega) (by omega)
    have hrew : (q-16)*(q-5)=q*(q-1)+22*(q-12)-42*q+352-8 := by grind
    omega

include hb in
theorem fd_closed_easy {S C F : List (Fin 145)} (hp : C++F~S)
    (hCn : C.Nodup) (hc : 0<C.length)
    (hm : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x)
    (hq : C.length≤11 ∨ 16≤C.length) :
    42*(C.length : Int)-352≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F := by
  let L := G
  have h1 := L.removed_closed_bound S C F hp hm (by omega)
  have h2 := deletion_min_degree_lower L hp hm
  have h3 := color_tur_cap_general hs hb i hCn 1
  change _≤L.edges2 S-L.edges2 F at h1 h2
  change L.edges2 C≤_ at h3
  have hsub : ((C.length-1 : Nat) : Int)=(C.length : Int)-1 := by omega
  rw [hsub] at h2
  have hu : (C.length : Int)*((C.length : Int)-1)+22*((C.length : Int)-12)≤L.edges2 S-L.edges2 F := by
    have he : 2*(C.length : Int)*((C.length : Int)-1)-
        ((C.length : Int)*((C.length : Int)-1)-
        ((12-1 : Nat) : Int)*(2*(1 : Int)*C.length-(1 : Int)*(1+1)*12)) =
        (C.length : Int)*((C.length : Int)-1)+22*((C.length : Int)-12) := by grind
    omega
  exact fd_closed_easy_num h1 hu (by omega)

theorem fd_q12 {S C F : List (Fin 145)} (hn : S.Nodup) (hp : C++F~S)
    (hL : C.length=12) (hm : ∀ x∈C,11≤(colorGraph c hs i).deg S x)
    (hK : NoRed12 G C) :
    152≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F ∨ ShortPair G S C 22 := by
  let L := G
  by_cases h : ShortPair L S C 22
  · exact Or.inr h
  · apply Or.inl
    have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
    obtain ⟨a,ha,b,hb',hne,hf⟩:=no_red12_nonedge hs i hN.1 hK hL
    let U := [a,b]
    have hUC : U⊆C := by simp [U,ha,hb']
    have hUn : U.Nodup := (ind_pair L hne hf).1
    have hUF : (U++F).Nodup := List.nodup_append.mpr
      ⟨hUn,hN.2.1,fun x hx y hy => hN.2.2 x (hUC hx) y hy⟩
    have hUFS : U++F⊆S := fun _ hx => hp.subset ((List.mem_append.mp hx).elim
      (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
    have hd : ∀ z∈F,z∉U := fun z hz hu=>hN.2.2 z (hUC hu) z hz rfl
    have hc := outside_charge_general L hUF hUFS hd (pack35_no_short_pair_bound hs i h a ha b hb' hne hf)
    change ((F.length : Int)-(S.length-23 : Nat))+(L.outside U U).length≤L.cross U F at hc
    have hlen := hp.length_eq
    simp only [List.length_append,hL] at hlen
    have hS : 23≤S.length := by
      have hh : ¬S.length≤(L.outside S U).length+22 := fun he=>h ⟨a,ha,b,hb',hne,hf,he⟩
      omega
    have hh := cut_cost L hp hN.1 hUn hUC (by simpa [hL] using hm) (by omega)
    rw [edges2_ind L (ind_pair L hne hf),hL] at hh
    change 2*L.cross U F+0-2≤L.edges2 S-L.edges2 F-132 at hh
    change 152≤L.edges2 S-L.edges2 F
    omega

include hb in
include hb in
theorem fd_matching_14 {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hK : NoRed12 G ((colorGraph c hs i).closed R v)) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=13) :
    matching3_on (opposite G) ((colorGraph c hs i).closed R v) := by
  let L := G
  let C := L.closed R v
  have hc : C.length=14 := by
    change L.deg R v=13 at hvdeg
    change (L.closed R v).length=14
    rw [L.closed_length hn hv,hvdeg]
  have hcN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hvC : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  have hIso (x : Fin 145) (hx : x∈C) : (opposite L).adj v x=false := by
    by_cases h : v=x
    · simp [h,(opposite L).loopless]
    · have h' : x≠v := Ne.symm h
      have hh := (List.mem_filter.mp hx).2
      have ha : L.adj v x=true := by simpa [h'] using hh
      simp [opposite,h,ha]
  have hBC : (opposite L).Bound C 11 := by
    intro I hIC hi
    by_cases h : I.length≤11
    · exact h
    · exfalso
      let S := I.take 12
      have hs' : S⊆I := (List.take_sublist ..).subset
      have hSL : S.length=12 := by simp [S,List.length_take,Nat.min_eq_left (show 12≤I.length by omega)]
      have hInd := ind_restrict (opposite L) hi ((List.take_sublist ..).nodup hi.1) hs'
      exact hK S (fun x hx=>hIC (hs' hx)) (red_clique_of_opposite L hInd) hSL
  have hCap := color_tur_cap_general hs hb i hcN 1
  rw [hc] at hCap
  change L.edges2 C≤138 at hCap
  have hComp := complement_edges L hcN
  rw [hc] at hComp
  have hE : 44≤(opposite L).edges2 C := by omega
  exact matching3_of_14 (opposite L) hcN hc hBC hvC hIso hE


include hb in
theorem fd_q14 {S : List (Fin 145)} (hn : S.Nodup)
    {v : Fin 145} (hv : v∈S) (hvD : (colorGraph c hs i).deg S v=13)
    (hm : ∀ x∈S,13≤(colorGraph c hs i).deg S x)
    (hK : NoRed12 G S) :
    let C := (colorGraph c hs i).closed S v
    let F := (colorGraph c hs i).outside S [v]
    236≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F ∨ ShortPair G S C 25 := by
  let L := G
  let C := L.closed S v
  let F := L.outside S [v]
  have hCF : C++F~S := L.closed_perm S v
  have hL : C.length=14 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCS : C⊆S := (List.filter_sublist ..).subset
  by_cases h : ShortPair L S C 25
  · exact Or.inr h
  · apply Or.inl
    obtain ⟨a,b,d,e,f,g,hu,huC,hab,hde,hfg⟩ :=
      fd_matching_14 hs hb i hn (fun T hs' ht hl=>hK T (fun _ hz=>hCS (hs' hz)) ht hl) hv hvD
    have hne := (opp_split L hab).1
    have ha : a∈C := huC (by simp)
    have hb' : b∈C := huC (by simp)
    have hS : 26≤S.length := by
      have hh : ¬S.length≤(L.outside S [a,b]).length+25 :=
        fun he=>h ⟨a,ha,b,hb',hne,(opp_split L hab).2,he⟩
      omega
    have he := fd_three_pairs_charge L hn hCF hL (fun x hx=>hm x (hCS hx)) hu huC
      (opp_split L hab).2 (opp_split L hde).2 (opp_split L hfg).2
      (pack35_no_short_pair_bound hs i h)
    have hlen := hCF.length_eq
    simp only [List.length_append,hL] at hlen
    change 236≤L.edges2 S-L.edges2 F
    omega

end FD12
#print axioms fd_closed_easy
#print axioms fd_q12
#print axioms fd_q14

section FDRemaining
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem fd_q13_hard_equality {S C F : List (Fin 145)} (hn : S.Nodup) (hp : C++F~S)
    (hL : C.length=13) (hm : ∀ x∈C,12≤(colorGraph c hs i).deg S x)
    (hK : NoRed12 G C)
    (hbad : (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F<194)
    (hshort : ¬ShortPair G S C 23) :
    (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F=192 := by
  let L := G
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  obtain ⟨a,b,d,e,hu,huC,hab,hde⟩:=no_red12_two_nonedge_pairs hs hb i hN.1 hK hL
  have hn' := hu
  simp at hn'
  have hne : a≠b := by grind
  have ha : a∈C := huC (by simp)
  have hb' : b∈C := huC (by simp)
  have hS : 24≤S.length := by
    have hh : ¬S.length≤(L.outside S [a,b]).length+23 := fun he=>hshort ⟨a,ha,b,hb',hne,hab,he⟩
    omega
  have he := r61_two_pairs_charge L hn hp hL hm hu huC hab hde (pack35_no_short_pair_bound hs i hshort)
  have hlen := hp.length_eq
  simp only [List.length_append,hL] at hlen
  have hE := L.edges2_even S
  have hF := L.edges2_even F
  change L.edges2 S-L.edges2 F<194 at hbad
  change L.edges2 S-L.edges2 F=192
  omega

def fdPairCap (q : Nat) : Int :=
  let n : Int := q
  if q≤12 then n*(n-1)
  else if q≤24 then n*(n-1)-22*(n-12)
  else n*(n-1)-11*(4*n-72)

theorem fdPairTable :
    ((List.range 28).all fun q=>decide
      ((q≤22 → 20*(q : Int)+fdPairCap q≤704) ∧
       (q≤23 → 18*(q : Int)+fdPairCap q≤704) ∧
       (q≤25 → 16*(q : Int)+fdPairCap q≤704) ∧
       14*(q : Int)+fdPairCap q≤704))=true := by
  decide +kernel

include hb in
theorem fd_pair_cost {S C F : List (Fin 145)} (hp : C++F~S) (hn : C.Nodup)
    (hh : (C.length≤22 ∧ (∀ x∈C,11≤(colorGraph c hs i).deg S x)) ∨
      (C.length≤23 ∧ (∀ x∈C,12≤(colorGraph c hs i).deg S x)) ∨
      (C.length≤25 ∧ (∀ x∈C,13≤(colorGraph c hs i).deg S x)) ∨
      (C.length≤27 ∧ (∀ x∈C,14≤(colorGraph c hs i).deg S x))) :
    42*(C.length : Int)-704≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F := by
  let L := G
  have hc : C.length<28 := by rcases hh with h|h|h|h <;> omega
  have hTab := of_decide_eq_true (List.all_eq_true.mp fdPairTable _ (List.mem_range.mpr hc))
  have hCap : L.edges2 C≤fdPairCap C.length := by
    unfold fdPairCap
    split
    · have h := color_tur_cap_general hs hb i hn 0
      change L.edges2 C≤_ at h
      change L.edges2 C≤(C.length : Int)*((C.length : Int)-1)
      omega
    · split
      · have h := color_tur_cap_general hs hb i hn 1
        change L.edges2 C≤_ at h
        change L.edges2 C≤(C.length : Int)*((C.length : Int)-1)-22*((C.length : Int)-12)
        omega
      · have h := color_tur_cap_general hs hb i hn 2
        change L.edges2 C≤_ at h
        change L.edges2 C≤(C.length : Int)*((C.length : Int)-1)-11*(4*(C.length : Int)-72)
        omega
  change 42*(C.length : Int)-704≤L.edges2 S-L.edges2 F
  rcases hh with ⟨hLen,hmin⟩|⟨hLen,hmin⟩|⟨hLen,hmin⟩|⟨hLen,hmin⟩
  · have hD := deletion_min_degree_lower L hp hmin
    have h := hTab.1 hLen
    omega
  · have hD := deletion_min_degree_lower L hp hmin
    have h := hTab.2.1 hLen
    omega
  · have hD := deletion_min_degree_lower L hp hmin
    have h := hTab.2.2.1 hLen
    omega
  · have hD := deletion_min_degree_lower L hp hmin
    have h := hTab.2.2.2
    omega

end FDRemaining
#print axioms fd_q13_hard_equality
#print axioms fd_pair_cost
end EG617R12Parent
