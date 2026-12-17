import Erdos617_R13_R16_Etap79
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section PackDeletion
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem deletion_min_degree_lower {S C F : List V} (hp : C++F~S)
    {d : Nat} (hd : ∀ x∈C,d≤L.deg S x) :
    2*(C.length : Int)*d-L.edges2 C≤L.edges2 S-L.edges2 F := by
  have he := edges2_partition L hp
  have her := L.cross_perm_left hp C
  rw [L.cross_append_left,L.cross_sym F C,L.cross_sym S C] at her
  change L.edges2 C+L.cross C F=L.cross C S at her
  have hD := L.cross_ge_of_deg C S d hd
  rw [Int.mul_assoc]
  omega

theorem deletion_indep_part {S J : List V} (hn : S.Nodup) (hJS : J⊆S) :
    let F := L.outside S J
    let C := diff S F
    C++F~S ∧ C.Nodup ∧ F.Nodup ∧ C⊆S ∧ F⊆S ∧
      ∀ x∈J,x∈C := by
  let F := L.outside S J
  let C := diff S F
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFS : F⊆S := fun _ h=>(L.outside_mem.mp h).1
  refine ⟨diff_perm hn hFn hFS,diff_nodup hn,hFn,diff_sub,hFS,?_⟩
  intro x hx
  exact mem_diff.mpr ⟨hJS hx,fun hz=>(L.outside_mem.mp hz).2.1 hx⟩

end PackDeletion

section PackCosts
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem pack35_closed_no_bonus {q e f : Int}
    (he : q*(q-1)≤e-f)
    (hu : q*(q-1)+22*(q-12)≤e-f) (hq : q≤11 ∨ 14≤q) :
    35*q-275≤e-f := by
  rcases hq with h|h
  · have hh : 0≤(q-11)*(q-25) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hrew : (q-11)*(q-25)=q*(q-1)-35*q+275 := by grind
    omega
  · have hh : 0≤(q-14)*q := Int.mul_nonneg (by omega) (by omega)
    have hrew : (q-14)*q=q*(q-1)+22*(q-12)-35*q+275-11 := by grind
    omega

include hb in
theorem pack35_closed_cost {S C F : List (Fin 145)} (hp : C++F~S)
    (hCn : C.Nodup) (hc : 0<C.length)
    (hm : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x)
    (hq : C.length≤11 ∨ 14≤C.length) :
    35*(C.length : Int)-275≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F := by
  let L := G
  have h1 := L.removed_closed_bound S C F hp hm (by omega)
  have h2 := deletion_min_degree_lower L hp hm
  have h3 := color_tur_cap_general hs hb i hCn 1
  change _≤L.edges2 S-L.edges2 F at h1 h2
  change L.edges2 C≤_ at h3
  have hsub : ((C.length-1 : Nat) : Int)=(C.length : Int)-1 := by omega
  rw [hsub] at h2
  have he : 2*(C.length : Int)*((C.length : Int)-1)-
      ((C.length : Int)*((C.length : Int)-1)-
      ((12-1 : Nat) : Int)*(2*(1 : Int)*C.length-(1 : Int)*(1+1)*12)) =
      (C.length : Int)*((C.length : Int)-1)+22*((C.length : Int)-12) := by grind
  have hu : (C.length : Int)*((C.length : Int)-1)+22*((C.length : Int)-12)≤L.edges2 S-L.edges2 F := by
    omega
  exact pack35_closed_no_bonus h1 hu (by omega)

def pack35PairCap (q : Nat) : Int :=
  let n : Int := q
  if q≤12 then n*(n-1) else n*(n-1)-22*(n-12)

theorem pack35PairTable :
    ((List.range 21).all fun q=>decide
      ((q≤19 → 13*(q : Int)+pack35PairCap q≤550) ∧
        11*(q : Int)+pack35PairCap q≤550))=true := by
  decide +kernel

include hb in
theorem pack35_pair_cost {S C F : List (Fin 145)} (hp : C++F~S) (hn : C.Nodup)
    (hh : (C.length≤19 ∧ (∀ x∈C,11≤(colorGraph c hs i).deg S x)) ∨
      (C.length≤20 ∧ (∀ x∈C,12≤(colorGraph c hs i).deg S x))) :
    35*(C.length : Int)-550≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F := by
  let L := G
  have hc : C.length<21 := by rcases hh with h|h <;> omega
  have hTab := of_decide_eq_true (List.all_eq_true.mp pack35PairTable _ (List.mem_range.mpr hc))
  have hCap : L.edges2 C≤pack35PairCap C.length := by
    unfold pack35PairCap
    split
    · have h := color_tur_cap_general hs hb i hn 0
      change L.edges2 C≤_ at h
      change L.edges2 C≤(C.length : Int)*((C.length : Int)-1)
      omega
    · have h := color_tur_cap_general hs hb i hn 1
      change L.edges2 C≤_ at h
      change L.edges2 C≤(C.length : Int)*((C.length : Int)-1)-22*((C.length : Int)-12)
      omega
  change 35*(C.length : Int)-550≤L.edges2 S-L.edges2 F
  rcases hh with ⟨hLen,hmin⟩|⟨hLen,hmin⟩
  · have hD := deletion_min_degree_lower L hp hmin
    have h := hTab.1 hLen
    omega
  · have hD := deletion_min_degree_lower L hp hmin
    have h := hTab.2
    omega

end PackCosts
#print axioms pack35_closed_cost
#print axioms pack35_pair_cost

section PackSteps
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem no_red12_nonedge {C : List (Fin 145)} (hn : C.Nodup)
    (hK : NoRed12 G C) (hC : C.length=12) :
    ∃ x∈C, ∃ y∈C, x≠y ∧ (colorGraph c hs i).adj x y=false := by
  let L := G
  apply Classical.byContradiction
  intro h
  apply hK C (fun _ hx=>hx) _ hC
  refine ⟨hn,?_⟩
  intro x hx y hy hne
  cases hxy : L.adj x y
  · exact False.elim (h ⟨x,hx,y,hy,hne,hxy⟩)
  · rfl

include hb in
theorem no_red12_two_nonedge_pairs {C : List (Fin 145)} (hn : C.Nodup)
    (hK : NoRed12 G C) (hC : C.length=13) :
    ∃ a b d e : Fin 145, [a,b,d,e].Nodup ∧ [a,b,d,e]⊆C ∧
      (colorGraph c hs i).adj a b=false ∧ (colorGraph c hs i).adj d e=false := by
  let L := G
  have h := color_tur_cap_general hs hb i hn 1
  rw [hC] at h
  change L.edges2 C≤134 at h
  have hc := complement_edges L hn
  rw [hC] at hc
  have hE : 6<(opposite L).edges2 C := by omega
  have hI : ∀ I : List (Fin 145), I⊆C → (opposite L).Ind I → I.length=C.length-1 → False := by
    intro I hIC hi hIL
    exact hK I hIC (red_clique_of_opposite L hi) (by omega)
  obtain ⟨a,b,d,e,hN,hS,he1,he2⟩ :=
    disjoint_edges_if_no_large_independent (opposite L) hn (by omega) hI hE
  exact ⟨a,b,d,e,hN,hS,(opp_split L he1).2,(opp_split L he2).2⟩

def ShortPair (L : Graph (Fin 145)) (S C : List (Fin 145)) (q : Nat) : Prop :=
  ∃ x∈C,∃ y∈C,x≠y ∧ L.adj x y=false ∧ S.length≤(L.outside S [x,y]).length+q

theorem pack35_no_short_pair_bound {S C : List (Fin 145)} {q : Nat}
    (h : ¬ShortPair G S C q) :
    ∀ x∈C,∀ y∈C,x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside S [x,y]).length≤S.length-(q+1) := by
  intro x hx y hy hne hxy
  have he : ¬ S.length≤((colorGraph c hs i).outside S [x,y]).length+q :=
    fun he=>h ⟨x,hx,y,hy,hne,hxy,he⟩
  omega

theorem pack35_q12 {S C F : List (Fin 145)} (hn : S.Nodup) (hp : C++F~S)
    (hL : C.length=12) (hm : ∀ x∈C,11≤(colorGraph c hs i).deg S x)
    (hK : NoRed12 G C) :
    145≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F ∨ ShortPair G S C 19 := by
  let L := G
  by_cases h : ShortPair L S C 19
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
    change ((F.length : Int)-(S.length-20 : Nat))+(L.outside U U).length≤L.cross U F at hc
    have hlen := hp.length_eq
    simp only [List.length_append,hL] at hlen
    have hS : 20≤S.length := by
      have hh : ¬S.length≤(L.outside S U).length+19 := fun he=>h ⟨a,ha,b,hb',hne,hf,he⟩
      omega
    have hh := cut_cost L hp hN.1 hUn hUC (by simpa [hL] using hm) (by omega)
    rw [edges2_ind L (ind_pair L hne hf),hL] at hh
    change 2*L.cross U F+0-2≤L.edges2 S-L.edges2 F-132 at hh
    change 145≤L.edges2 S-L.edges2 F
    omega

include hb in
theorem pack35_q13 {S C F : List (Fin 145)} (hn : S.Nodup) (hp : C++F~S)
    (hL : C.length=13) (hm : ∀ x∈C,12≤(colorGraph c hs i).deg S x)
    (hK : NoRed12 G C) :
    180≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F ∨ ShortPair G S C 20 := by
  let L := G
  by_cases h : ShortPair L S C 20
  · exact Or.inr h
  · apply Or.inl
    have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
    obtain ⟨a,b,d,e,hu,huC,hab,hde⟩:=no_red12_two_nonedge_pairs hs hb i hN.1 hK hL
    have hn' := hu
    simp at hn'
    have hne : a≠b := by grind
    have ha : a∈C := huC (by simp)
    have hb' : b∈C := huC (by simp)
    have hS : 21≤S.length := by
      have hh : ¬S.length≤(L.outside S [a,b]).length+20 := fun he=>h ⟨a,ha,b,hb',hne,hab,he⟩
      omega
    have he := r61_two_pairs_charge L hn hp hL hm hu huC hab hde (pack35_no_short_pair_bound hs i h)
    have hlen := hp.length_eq
    simp only [List.length_append,hL] at hlen
    change 180≤L.edges2 S-L.edges2 F
    omega

end PackSteps
#print axioms pack35_q12
#print axioms pack35_q13
end EG617R12Parent
