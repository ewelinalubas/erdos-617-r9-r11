import Erdos617_R13_R16_Etap57
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher
open EG617R14F41 EG617R14F27 EG617Residues EG617H66
set_option maxHeartbeats 0

section ThreePairs
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem outside_append_pair (A B I : List V) :
    L.outside (A++B) I = L.outside A I ++ L.outside B I := by
  simp [Graph.outside]

theorem outside_same_empty (A : List V) : L.outside A A=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hxA,hxN,_⟩ := L.outside_mem.mp hx
  exact hxN hxA

theorem pair_matrix_bound {a b c d : V} (hn : [a,b,c,d].Nodup) :
    2≤L.cross [a,b] [c,d] + (L.outside [a,b] [c,d]).length +
          (L.outside [c,d] [a,b]).length := by
  have hh := hn
  simp at hh
  have ac : a≠c := by grind
  have ad : a≠d := by grind
  have bc : b≠c := by grind
  have bd : b≠d := by grind
  have sym {x y : V} (s : Bool) (h : L.adj x y=s) : L.adj y x=s :=
    (L.symm y x).trans h
  cases hac : L.adj a c <;> cases had : L.adj a d <;>
      cases hbc : L.adj b c <;> cases hbd : L.adj b d <;>
    simp [Graph.cross,Graph.deg,Graph.outside,ac,ad,bc,bd,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,
      hac,had,hbc,hbd,sym _ hac,sym _ had,sym _ hbc,sym _ hbd]

theorem outside_length_mono {A B I : List V} (hn : A.Nodup) (hs : A⊆B) :
    (L.outside A I).length≤(L.outside B I).length := by
  apply ((List.filter_sublist ..).nodup hn : (L.outside A I).Nodup).length_le_of_subset
  intro x hx
  obtain ⟨hxA,hxI,hnx⟩ := L.outside_mem.mp hx
  exact L.outside_mem.mpr ⟨hs hxA,hxI,hnx⟩

theorem pair_outside_charge {R F U I : List V}
    (hN : (U++F).Nodup) (hRS : U++F⊆R)
    (hdis : ∀ z∈F,z∉I) (hFL : F.length=35) (hr : (L.outside R I).length≤22) :
    (13 : Int)+(L.outside U I).length≤L.cross I F := by
  have h := outside_length_mono L hN (I:=I) hRS
  rw [outside_append_pair, List.length_append] at h
  have hz := EG617R14F41.outside_shore_lower L hdis
  rw [hFL] at hz
  omega

theorem three_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) (hFL : F.length=35)
    (hmin : ∀ x∈C,13≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22) :
    L.edges2 R-L.edges2 F≥242 := by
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
  have hA := pair_outside_charge L hnUF hUFS (hdis A hAs) hFL hAb
  have hB := pair_outside_charge L hnUF hUFS (hdis B hBs) hFL hBb
  have hD := pair_outside_charge L hnUF hUFS (hdis D hDs) hFL hDb
  have hABm : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U))
  have hADm : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U))
  have hBDm : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U))
  change (13 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (13 : Int)+(L.outside U B).length≤L.cross B F at hB
  change (13 : Int)+(L.outside U D).length≤L.cross D F at hD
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

theorem pair_matrix_eq {a b c d : V} (hn : [a,b,c,d].Nodup)
    (he : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2) :
    L.cross [a,b] [c,d]=2 ∧ L.outside [a,b] [c,d]=[] ∧ L.outside [c,d] [a,b]=[] := by
  have hh := hn
  simp at hh
  have ac : a≠c := by grind
  have ad : a≠d := by grind
  have bc : b≠c := by grind
  have bd : b≠d := by grind
  have sym {x y : V} (s : Bool) (h : L.adj x y=s) : L.adj y x=s :=
    (L.symm y x).trans h
  cases hac : L.adj a c <;> cases had : L.adj a d <;>
      cases hbc : L.adj b c <;> cases hbd : L.adj b d <;>
    simp [Graph.cross,Graph.deg,Graph.outside,ac,ad,bc,bd,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,
      hac,had,hbc,hbd,sym _ hac,sym _ had,sym _ hbc,sym _ hbd] at he ⊢

theorem pair_matrix_opposite_matching {a b c d : V} (hn : [a,b,c,d].Nodup)
    (he : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2) :
    (L.adj a c=false ∧ L.adj b d=false) ∨ (L.adj a d=false ∧ L.adj b c=false) := by
  have hh := hn
  simp at hh
  have ac : a≠c := by grind
  have ad : a≠d := by grind
  have bc : b≠c := by grind
  have bd : b≠d := by grind
  have sym {x y : V} (s : Bool) (h : L.adj x y=s) : L.adj y x=s :=
    (L.symm y x).trans h
  cases hac : L.adj a c <;> cases had : L.adj a d <;>
      cases hbc : L.adj b c <;> cases hbd : L.adj b d <;>
    simp [Graph.cross,Graph.deg,Graph.outside,ac,ad,bc,bd,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,
      hac,had,hbc,hbd,sym _ hac,sym _ had,sym _ hbc,sym _ hbd] at he ⊢

theorem three_pairs_saturated {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) (hFL : F.length=35)
    (hmin : ∀ x∈C,13≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22)
    (hEQ : L.edges2 R-L.edges2 F=242) :
    let U := [a,b,c,d,e,f]
    let W := diff C U
    L.cross [a,b] [c,d]=2 ∧ L.cross [a,b] [e,f]=2 ∧ L.cross [c,d] [e,f]=2 ∧
    L.cross [a,b] F=13 ∧ L.cross [c,d] F=13 ∧ L.cross [e,f] F=13 ∧
    (L.outside U [a,b]).length=0 ∧ (L.outside U [c,d]).length=0 ∧
    (L.outside U [e,f]).length=0 ∧ (∀ x∈W,L.deg R x=13) ∧ Clique L W := by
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
  have hA := pair_outside_charge L hnUF hUFS (hdis A hAs) hFL hAb
  have hB := pair_outside_charge L hnUF hUFS (hdis B hBs) hFL hBb
  have hD := pair_outside_charge L hnUF hUFS (hdis D hDs) hFL hDb
  have hABm : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U))
  have hADm : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U))
  have hBDm : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U))
  change (13 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (13 : Int)+(L.outside U B).length≤L.cross B F at hB
  change (13 : Int)+(L.outside U D).length≤L.cross D F at hD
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
  have hABeq : L.cross A B+(L.outside A B).length+(L.outside B A).length=2 := by omega
  have hADeq : L.cross A D+(L.outside A D).length+(L.outside D A).length=2 := by omega
  have hBDeq : L.cross B D+(L.outside B D).length+(L.outside D B).length=2 := by omega
  have hABd := pair_matrix_eq L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U)) hABeq
  have hADd := pair_matrix_eq L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U)) hADeq
  have hBDd := pair_matrix_eq L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U)) hBDeq
  change L.cross A B=2 ∧ L.outside A B=[] ∧ L.outside B A=[] at hABd
  change L.cross A D=2 ∧ L.outside A D=[] ∧ L.outside D A=[] at hADd
  change L.cross B D=2 ∧ L.outside B D=[] ∧ L.outside D B=[] at hBDd
  have hAp : L.cross A F=13 := by omega
  have hBp : L.cross B F=13 := by omega
  have hDp : L.cross D F=13 := by omega
  have hO1 : (L.outside U A).length=0 := by
    simp [U,outside_append_pair,outside_same_empty,hABd.2.2,hADd.2.2]
  have hO2 : (L.outside U B).length=0 := by
    simp [U,outside_append_pair,outside_same_empty,hABd.2.1,hBDd.2.2]
  have hO3 : (L.outside U D).length=0 := by
    simp [U,outside_append_pair,outside_same_empty,hADd.2.1,hBDd.2.1]
  let W := diff C U
  have hWn : W.Nodup := diff_nodup hnC
  have hWC : W⊆C := diff_sub
  have hSlack := cut_slack_exact L hCF hnC hUn hUC
  change L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1)-
      (2*L.cross U F+L.edges2 U-30)=
      2*(L.cross W R-(W.length : Int)*((C.length : Int)-1))+
      ((W.length : Int)*((W.length : Int)-1)-L.edges2 W) at hSlack
  rw [hCL,hEQ] at hSlack
  simp only [U,Graph.cross_append_left] at hSlack
  have hWd := L.cross_ge_of_deg W R 13 (fun z hz => hmin z (hWC hz))
  have hWmax := L.cross_self_bound W
  have hWde : L.cross W R=(W.length : Int)*13 := by omega
  have hWe : L.edges2 W=(W.length : Int)*((W.length : Int)-1) := by omega
  have hWcl : Clique L W := by
    by_cases h : Clique L W
    · exact h
    · have h' := missing_one_ordered L h hWn
      omega
  exact ⟨hABd.1,hADd.1,hBDd.1,hAp,hBp,hDp,hO1,hO2,hO3,
    degree_sum_exact L hWn 13 (fun x hx => hmin x (hWC hx)) hWde,hWcl⟩

end ThreePairs
#print axioms three_pairs_charge
#print axioms three_pairs_saturated

section R49Case
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r49_saturation_of_matching {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hR : R.length=49) (hBnd : (colorGraph c hs i).Bound R 4)
    (hK : NoRed12 G R) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=13)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S)
    {a b d e f g : Fin 145}
    (hN : [a,b,d,e,f,g].Nodup) (hU : [a,b,d,e,f,g]⊆(colorGraph c hs i).closed R v)
    (h1 : (colorGraph c hs i).adj a b=false) (h2 : (colorGraph c hs i).adj d e=false)
    (h3 : (colorGraph c hs i).adj f g=false) :
    (colorGraph c hs i).edges2 R=680 ∧
      (colorGraph c hs i).edges2 ((colorGraph c hs i).outside R [v])=438 ∧
      localCentreCost G R v=30 := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hc : C.length=14 := by
    change L.deg R v=13 at hvdeg
    change (L.closed R v).length=14
    rw [L.closed_length hn hv,hvdeg]
  have hF : F.length=35 := by
    have hh := hCF.length_eq
    simp only [List.length_append,hc,hR] at hh
    omega
  obtain ⟨hK2,hmin,_,hout⟩ := r49_reduce_centres hs hb i hn hR hBnd hK
  have hCs : C⊆R := fun _ hx => hCF.subset (List.mem_append_left _ hx)
  have he := three_pairs_charge L hn hCF hc hF
    (fun x hx => hmin x (hCs hx)) hN hU h1 h2 h3
    (fun x hx y hy => hout x (hCs hx) y (hCs hy))
  have hid := local_centre_identity hs i (R:=R) v
  change L.edges2 R-L.edges2 F=182+2*localCentreCost L R v at hid
  exact r49_saturation hs hb i hn hR hBnd hK2 hv hvdeg g35 (by
    change 30≤localCentreCost L R v
    omega)

end R49Case
#print axioms r49_saturation_of_matching

section PairMatching
variable {V : Type} (L : Graph V)

/-- If two vertices cannot be matched to distinct points of W, either
one has no contacts, or both see only their one common contact. -/
theorem fork_no_distinct {W : List V} (hn : W.Nodup) {a b : V}
    (h : ∀ x∈W,∀ y∈W,L.adj a x=true → L.adj b y=true → x=y)
    (ha : 0<L.deg W a) (hb : 0<L.deg W b) :
    L.deg W a=1 ∧ L.deg W b=1 := by
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp ha
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp hb
  obtain ⟨hxW,hax⟩ := List.mem_filter.mp hx
  obtain ⟨hyW,hby⟩ := List.mem_filter.mp hy
  have haUp : W.filter (L.adj a)⊆[x] := by
    intro z hz
    obtain ⟨hzW,haz⟩ := List.mem_filter.mp hz
    have hh := (h z hzW y hyW haz hby).trans (h x hxW y hyW hax hby).symm
    simpa using hh
  have hbUp : W.filter (L.adj b)⊆[y] := by
    intro z hz
    obtain ⟨hzW,hbz⟩ := List.mem_filter.mp hz
    have hh := (h x hxW z hzW hax hbz).symm.trans (h x hxW y hyW hax hby)
    simpa using hh
  have h1 := ((List.filter_sublist ..).nodup hn : (W.filter (L.adj a)).Nodup).length_le_of_subset haUp
  have h2 := ((List.filter_sublist ..).nodup hn : (W.filter (L.adj b)).Nodup).length_le_of_subset hbUp
  change L.deg W a≤1 at h1
  change L.deg W b≤1 at h2
  omega

theorem fork_active {W : List V} (hn : W.Nodup) {a b : V}
    (h : ∀ x∈W,∀ y∈W,L.adj a x=true → L.adj b y=true → x=y)
    (hc : 3≤L.cross [a,b] W) :
    (3≤L.deg W a ∧ L.deg W b=0) ∨ (3≤L.deg W b ∧ L.deg W a=0) := by
  rw [L.cross_cons,L.cross_cons,L.cross_nil_left] at hc
  by_cases ha : L.deg W a=0
  · exact Or.inr ⟨by omega,ha⟩
  · by_cases hb : L.deg W b=0
    · exact Or.inl ⟨by omega,hb⟩
    · obtain ⟨h1,h2⟩ := fork_no_distinct L hn h (by omega) (by omega)
      omega

theorem fork_upper_bound {W : List V} (hn : W.Nodup)
    {a b v : V} (hv : v∈W) (hav : L.adj a v=false) (hbv : L.adj b v=false)
    (h : ∀ x∈W,∀ y∈W,L.adj a x=true → L.adj b y=true → x=y) :
    L.cross [a,b] W≤max 2 ((W.length : Int)-1) := by
  by_cases hc : 3≤L.cross [a,b] W
  · have hbnd (x : V) (hxv : L.adj x v=false) : L.deg W x<W.length := by
      exact List.length_filter_lt_length_iff_exists.mpr ⟨v,hv,by simp [hxv]⟩
    have ha := hbnd a hav
    have hb := hbnd b hbv
    rcases fork_active L hn h hc with ⟨ha',hb'⟩|⟨hb',ha'⟩ <;>
      rw [L.cross_cons,L.cross_cons,L.cross_nil_left] <;> omega
  · omega

end PairMatching
#print axioms fork_active
#print axioms fork_upper_bound


section Matching14
variable {V : Type} [DecidableEq V] (L : Graph V)

def matching3_on (S : List V) : Prop :=
  ∃ a b c d e f : V, [a,b,c,d,e,f].Nodup ∧ [a,b,c,d,e,f]⊆S ∧
    L.adj a b=true ∧ L.adj c d=true ∧ L.adj e f=true

omit [DecidableEq V] in
theorem deg_zero_adj {W : List V} {a x : V} (hd : L.deg W a=0) (hx : x∈W) :
    L.adj a x=false := by
  cases h : L.adj a x
  · rfl
  · have hh := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,h⟩)
    change 0<L.deg W a at hh
    omega

theorem matching3_of_14 {C : List V} (hn : C.Nodup) (hL : C.length=14) (hb : L.Bound C 11)
    {v : V} (hv : v∈C) (hIso : ∀ x∈C,L.adj v x=false)
    (hE : 44≤L.edges2 C) : matching3_on L C := by
  apply Classical.byContradiction
  intro hn3
  have no13 : NoInd13 L C := fun T ht hind hlen => by
    have hh := hb T ht hind
    omega
  obtain ⟨a,b,c,d,hnU,hUC,hab,hcd⟩ := disjoint_edges_14 L hn hL no13 (by omega)
  let U := [a,b,c,d]
  let W := diff C U
  have hUn : U.Nodup := hnU
  have hUsub : U⊆C := hUC
  have hWC : W⊆C := diff_sub
  have hWn : W.Nodup := diff_nodup hn
  have hWdis (x : V) (hx : x∈W) : x∉U := (mem_diff.mp hx).2
  have hp := diff_perm hn hUn hUsub
  have hh := hp.length_eq
  have hWL : W.length=10 := by
    simp only [List.length_append,hL] at hh
    change W.length+4=14 at hh
    omega
  have ha : a∈C := hUsub (by simp [U])
  have hb' : b∈C := hUsub (by simp [U])
  have hc : c∈C := hUsub (by simp [U])
  have hd : d∈C := hUsub (by simp [U])
  have hneh := hnU
  simp at hneh
  have hvW : v∈W := by
    refine mem_diff.mpr ⟨hv,?_⟩
    intro ht
    simp [U] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simp [hIso b hb'] at hab
    · have ha' := hIso a ha
      rw [L.symm] at ha'
      simp [ha'] at hab
    · simp [hIso d hd] at hcd
    · have hc' := hIso c hc
      rw [L.symm] at hc'
      simp [hc'] at hcd
  have notA : ∀ x∈W,∀ y∈W,L.adj a x=true → L.adj b y=true → x=y := by
    intro x hx y hy hax hby
    by_cases hxy : x=y
    · exact hxy
    · exfalso
      have hx' := hWdis x hx
      have hy' := hWdis y hy
      simp [U] at hx' hy'
      refine hn3 ⟨a,x,b,y,c,d,by simp; grind,?_,hax,hby,hcd⟩
      simp [ha,hb',hc,hd,hWC hx,hWC hy]
  have notB : ∀ x∈W,∀ y∈W,L.adj c x=true → L.adj d y=true → x=y := by
    intro x hx y hy hcx hdy
    by_cases hxy : x=y
    · exact hxy
    · exfalso
      have hx' := hWdis x hx
      have hy' := hWdis y hy
      simp [U] at hx' hy'
      refine hn3 ⟨a,b,c,x,d,y,by simp; grind,?_,hab,hcx,hdy⟩
      simp [ha,hb',hc,hd,hWC hx,hWC hy]
  have hIW : L.Ind W := by
    refine ⟨hWn,?_⟩
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hx' := hWdis x hx
      have hy' := hWdis y hy
      have hne : x≠y := fun e => by simp [e,L.loopless] at hxy
      simp [U] at hx' hy'
      exact False.elim (hn3 ⟨a,b,c,d,x,y,by simp; grind,by simp [ha,hb',hc,hd,hWC hx,hWC hy],hab,hcd,hxy⟩)
  have no_two_high : ¬(3≤L.cross [a,b] W ∧ 3≤L.cross [c,d] W) := by
    intro hhigh
    have orient' {p q : V} (hpq : 3≤L.cross [p,q] W)
        (hcond : ∀ x∈W,∀ y∈W,L.adj p x=true → L.adj q y=true → x=y) :
        ∃ x y, ([x,y] : List V)~[p,q] ∧ 3≤L.deg W x ∧ L.deg W y=0 := by
      rcases fork_active L hWn hcond hpq with h|h
      · exact ⟨p,q,List.Perm.refl _,h⟩
      · exact ⟨q,p,List.Perm.swap ..,h⟩
    obtain ⟨p,q,hpq,hp3,hq0⟩ := orient' hhigh.1 notA
    obtain ⟨r,s,hrs,hr3,hs0⟩ := orient' hhigh.2 notB
    have hpU : [p,q,r,s]~U := hpq.append hrs
    have hn' := hpU.nodup_iff.mpr hUn
    have hUs : [p,q,r,s]⊆C := fun _ hz => hUsub (hpU.subset hz)
    have hqn : q∉W := fun h => hWdis q h (hpU.subset (by simp))
    have hsn : s∉W := fun h => hWdis s h (hpU.subset (by simp))
    cases hqs : L.adj q s
    · have hI := L.ind_cons (v:=s) hIW hsn (fun x hx => deg_zero_adj L hs0 hx)
      have hI' := L.ind_cons (v:=q) hI (by simp at hn' ⊢; grind)
        (fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hqs) (deg_zero_adj L hq0))
      have hle := hb _ (by simp [hUs (show q∈[p,q,r,s] by simp),
        hUs (show s∈[p,q,r,s] by simp), List.subset_def] ; grind) hI'
      simp [hWL] at hle
    · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<L.deg W p)
      obtain ⟨hxW,hpx⟩ := List.mem_filter.mp hx
      have hExists : ∃ y∈W.filter (L.adj r), y≠x := by
        apply Classical.byContradiction
        intro hnone
        have hsub : W.filter (L.adj r)⊆[x] := by
          intro z hz
          by_cases h : z=x
          · simp [h]
          · exact False.elim (hnone ⟨z,hz,h⟩)
        have hle := ((List.filter_sublist ..).nodup hWn : (W.filter (L.adj r)).Nodup).length_le_of_subset hsub
        change L.deg W r≤1 at hle
        omega
      obtain ⟨y,hy,hyx⟩ := hExists
      obtain ⟨hyW,hry⟩ := List.mem_filter.mp hy
      have hx' : x∉[p,q,r,s] := fun hx' => hWdis x hxW (hpU.subset hx')
      have hy' : y∉[p,q,r,s] := fun hy' => hWdis y hyW (hpU.subset hy')
      simp at hx' hy' hn'
      have hn6 : [p,x,r,y,q,s].Nodup := by simp; grind
      have hSix : [p,x,r,y,q,s]⊆C := by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
        · exact hUs (by simp)
        · exact hWC hxW
        · exact hUs (by simp)
        · exact hWC hyW
        · exact hUs (by simp)
        · exact hUs (by simp)
      exact hn3 ⟨p,x,r,y,q,s,hn6,hSix,hpx,hry,hqs⟩
  have ux : (L.cross [a,b] W≤9) ∧ (L.cross [c,d] W≤9) := by
    have h (x : V) (hx : x∈C) : L.adj x v=false := (L.symm _ _).trans (hIso x hx)
    have h1 := fork_upper_bound L hWn hvW (h a ha) (h b hb') notA
    have h2 := fork_upper_bound L hWn hvW (h c hc) (h d hd) notB
    rw [hWL] at h1 h2
    exact ⟨by omega,by omega⟩
  have hcross : L.cross U W≤11 := by
    change L.cross ([a,b]++[c,d]) W≤11
    rw [L.cross_append_left]
    by_cases hc : 3≤L.cross [a,b] W
    · have nh : ¬3≤L.cross [c,d] W := fun hc' => no_two_high ⟨hc,hc'⟩
      omega
    · omega
  have hUmax := L.cross_self_bound U
  change L.edges2 U≤4*(4-1) at hUmax
  have hpart := edges2_partition L (List.perm_append_comm.trans hp : U++W~C)
  rw [edges2_ind L hIW] at hpart
  omega

end Matching14
#print axioms matching3_of_14


section R49AllCentres
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r49_centre_matching {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hK : NoRed12 G R) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=13) :
    matching3_on (opposite G) ((colorGraph c hs i).closed R v) := by
  let L := G
  let C := L.closed R v
  have hc : C.length=14 := by
    change L.deg R v=13 at hvdeg
    change (L.closed R v).length=14
    rw [L.closed_length hn hv,hvdeg]
  have hcN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hcR : C⊆R := (List.filter_sublist ..).subset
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
      exact hK S (fun x hx=>hcR (hIC (hs' hx))) (red_clique_of_opposite L hInd) hSL
  have hCap := color_tur_cap_general hs hb i hcN 1
  rw [hc] at hCap
  change L.edges2 C≤138 at hCap
  have hComp := complement_edges L hcN
  rw [hc] at hComp
  have hE : 44≤(opposite L).edges2 C := by omega
  exact matching3_of_14 (opposite L) hcN hc hBC hvC hIso hE

include hb in
theorem r49_all_centres_saturate {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hR : R.length=49) (hBnd : (colorGraph c hs i).Bound R 4)
    (hK : NoRed12 G R) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=13)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) :
    (colorGraph c hs i).edges2 R=680 ∧
      (colorGraph c hs i).edges2 ((colorGraph c hs i).outside R [v])=438 ∧
      localCentreCost G R v=30 := by
  obtain ⟨a,b,d,e,f,g,hN,hU,h1,h2,h3⟩ := r49_centre_matching hs hb i hn hK hv hvdeg
  exact r49_saturation_of_matching hs hb i hn hR hBnd hK hv hvdeg g35 hN hU
    (opp_split G h1).2 (opp_split G h2).2 (opp_split G h3).2

end R49AllCentres
#print axioms r49_all_centres_saturate

end EG617R12Parent
