import Erdos617_R13_R16_Etap68
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R14F41 EG617R14F27 EG617Residues
set_option maxHeartbeats 0
section R61Charges
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem outside_charge_general {R F U I : List V} {q : Nat}
    (hN : (U++F).Nodup) (hRS : U++F⊆R)
    (hdis : ∀ z∈F,z∉I) (hr : (L.outside R I).length≤q) :
    ((F.length : Int)-q)+(L.outside U I).length≤L.cross I F := by
  have h := outside_length_mono L hN (I:=I) hRS
  rw [outside_append_pair, List.length_append] at h
  have hz := outside_shore_lower L hdis
  omega

theorem disjoint_edges_if_no_large_independent {C : List V} (hn : C.Nodup) (hL : 0<C.length)
    (hI : ∀ I : List V, I⊆C → L.Ind I → I.length=C.length-1 → False) (he : 6 < L.edges2 C) :
    ∃ a b c d : V, [a,b,c,d].Nodup ∧ [a,b,c,d] ⊆ C ∧
      L.adj a b = true ∧ L.adj c d = true := by
  classical
  have off (x : V) (hx : x ∈ C) :
      ∃ u ∈ C, ∃ v ∈ C, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ L.adj u v = true := by
    let T := C.erase x
    have hT : T.Nodup := List.erase_sublist.nodup hn
    have hTC : T ⊆ C := List.erase_sublist.subset
    have hTL : T.length=C.length-1 := by rw [show T=C.erase x by rfl,List.length_erase_of_mem hx]
    apply Classical.byContradiction
    intro ht
    apply hI T hTC ⟨hT,?_⟩ hTL
    intro u hu v hv
    by_cases h : u=v
    · subst v; exact L.loopless u
    · cases h' : L.adj u v
      · rfl
      · exact False.elim (ht ⟨u,hTC hu,v,hTC hv,
          fun h => hn.not_mem_erase (h ▸ hu),
          fun h => hn.not_mem_erase (h ▸ hv),h,h'⟩)
  have hc : ∃ a, a ∈ C := List.length_pos_iff_exists_mem.mp (by omega)
  obtain ⟨a,ha⟩ := hc
  obtain ⟨x,hx,y,hy,_,_,hxy,hXY⟩ := off a ha
  apply Classical.byContradiction
  intro hno
  have meet {a b c d : V} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
      (hab : a ≠ b) (hcd : c ≠ d) (he1 : L.adj a b = true) (he2 : L.adj c d = true) :
      c=a ∨ c=b ∨ d=a ∨ d=b := by
    apply Classical.byContradiction
    intro h
    apply hno
    refine ⟨a,b,c,d,?_,by simpa using And.intro ha (And.intro hb (And.intro hc hd)),he1,he2⟩
    simp at h
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    grind
  have incident {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
      (he : L.adj x y = true) :
      ∃ z ∈ C, z ≠ x ∧ z ≠ y ∧ L.adj y z = true := by
    obtain ⟨u,hu,v,hv,hux,hvx,huv,hed⟩ := off x hx
    have hh := meet hx hy hu hv hxy huv he hed
    rcases hh with h|h|h|h
    · exact False.elim (hux h)
    · exact ⟨v,hv,hvx,fun hh => huv (h.trans hh.symm),h ▸ hed⟩
    · exact False.elim (hvx h)
    · exact ⟨u,hu,hux,fun hh => huv (hh.trans h.symm),(L.symm _ _).trans (h ▸ hed)⟩
  obtain ⟨z,hz,hzx,hzy,hYZ⟩ := incident hx hy hxy hXY
  obtain ⟨w,hw,hwy,hwx,hXW⟩ := incident hy hx (Ne.symm hxy) ((L.symm _ _).trans hXY)
  have hwz := meet hy hz hx hw (Ne.symm hzy) (Ne.symm hwx) hYZ hXW
  have hwz' : w=z := by grind
  have hXZ : L.adj x z = true := hwz' ▸ hXW
  let Q := [x,y,z]
  have hQN : Q.Nodup := by simp [Q,hxy,Ne.symm hzx,Ne.symm hzy]
  have hQC : Q ⊆ C := by simpa [Q] using And.intro hx (And.intro hy hz)
  let T := diff C Q
  have hp := diff_perm hn hQN hQC
  have hsub : ∀ a ∈ T, ∀ b ∈ C, L.adj a b = false := by
    intro a ha b hb
    obtain ⟨haC,haQ⟩ := mem_diff.mp ha
    have hax : a≠x := fun h => haQ (by simp [Q,h])
    have hay : a≠y := fun h => haQ (by simp [Q,h])
    have haz : a≠z := fun h => haQ (by simp [Q,h])
    cases h : L.adj a b
    · rfl
    · have hne : a ≠ b := fun he => by subst b; rw [L.loopless] at h; contradiction
      have h1 := meet hx hy haC hb hxy hne hXY h
      have h2 := meet hy hz haC hb (Ne.symm hzy) hne hYZ h
      have h3 := meet hx hz haC hb (Ne.symm hzx) hne hXZ h
      exfalso
      grind
  have hT := cross_zero_of_no_edges L hsub
  have heq := L.cross_perm_left hp C
  rw [L.cross_append_left,hT] at heq
  change _ = L.edges2 C at heq
  have hq : ∀ a ∈ Q, L.deg C a ≤ 2 := by
    intro a ha
    have haC := hQC ha
    have hA := deg_split L hp a
    have hT : L.deg T a=0 := by
      unfold Graph.deg
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro b hb
      simp [(L.symm a b).trans (hsub b hb a haC)]
    change L.deg (diff C Q) a=0 at hT
    change L.deg C a = L.deg (diff C Q) a+L.deg Q a at hA
    have hh := L.deg_lt_size ha
    change L.deg Q a < 3 at hh
    omega
  have hb := L.cross_le_of_deg Q C 2 hq
  change L.cross Q C ≤ (3:Int)*2 at hb
  omega

theorem r61_three_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) (hFL : F.length=47)
    (hmin : ∀ x∈C,13≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤35) :
    L.edges2 R-L.edges2 F≥236 := by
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
  rw [hFL] at hA hB hD
  change (12 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (12 : Int)+(L.outside U B).length≤L.cross B F at hB
  change (12 : Int)+(L.outside U D).length≤L.cross D F at hD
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

theorem r61_two_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=13) {q : Nat}
    (hmin : ∀ x∈C,12≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.edges2 R-L.edges2 F≥148+4*((F.length : Int)-q) := by
  let A := [a,b]
  let B := [c,d]
  let U := A++B
  have hUC : U⊆C := hU
  have hUn : U.Nodup := hN
  have hAs : A⊆C := fun _ hz => hUC (List.mem_append_left _ hz)
  have hBs : B⊆C := fun _ hz => hUC (List.mem_append_right _ hz)
  have nad : a≠b ∧ c≠d := by simp at hN; grind
  have hAb := hout a (hAs (by simp [A])) b (hAs (by simp [A])) nad.1 hab
  have hBb := hout c (hBs (by simp [B])) d (hBs (by simp [B])) nad.2 hcd
  have hnCF := hCF.nodup_iff.mpr hR
  have hnC := (List.nodup_append.mp hnCF).1
  have hnUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,(List.nodup_append.mp hnCF).2.1,
      fun x hx y hy => (List.nodup_append.mp hnCF).2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun _ hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hdis (I : List V) (hs : I⊆C) : ∀ x∈F,x∉I := fun x hx hI =>
    (List.nodup_append.mp hnCF).2.2 x (hs hI) x hx rfl
  have hA := outside_charge_general L hnUF hUFS (hdis A hAs) hAb
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L hN
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB
  have hE := edges2_partition L (List.Perm.refl (A++B))
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2 hcd)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-12≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B)=_ at hE
  omega

end R61Charges
#print axioms disjoint_edges_if_no_large_independent
#print axioms r61_three_pairs_charge
#print axioms r61_two_pairs_charge

section R61LocalCentres
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r12_centre_two_pairs {R : List (Fin 145)} (hn : R.Nodup)
    (hK : K2 G R) {v : Fin 145} (hv : v∈R) (hvD : (colorGraph c hs i).deg R v=12) :
    ∃ a b d e : Fin 145, [a,b,d,e].Nodup ∧ [a,b,d,e]⊆(colorGraph c hs i).closed R v ∧
      (colorGraph c hs i).adj a b=false ∧ (colorGraph c hs i).adj d e=false := by
  let L := G
  let C := L.closed R v
  have hC : C.length=13 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
  have hCS : C⊆R := (List.filter_sublist ..).subset
  have h := color_tur_cap_general hs hb i hCn 1
  rw [hC] at h
  change L.edges2 C≤134 at h
  have hc := complement_edges L hCn
  rw [hC] at hc
  have hE : 6<(opposite L).edges2 C := by omega
  have hI : ∀ I : List (Fin 145), I⊆C → (opposite L).Ind I → I.length=C.length-1 → False := by
    intro I hIC hi hIL
    exact no_clique12_of_K2 hK (fun _ hx=>hCS (hIC hx)) (red_clique_of_opposite L hi) (by omega)
  obtain ⟨a,b,d,e,hN,hS,he1,he2⟩ :=
    disjoint_edges_if_no_large_independent (opposite L) hCn (by omega) hI hE
  exact ⟨a,b,d,e,hN,hS,(opp_split L he1).2,(opp_split L he2).2⟩

include hb in
theorem r12_centre_deg12_charge {R : List (Fin 145)} (hn : R.Nodup)
    (hK : K2 G R) {v : Fin 145} (hv : v∈R)
    (hvD : (colorGraph c hs i).deg R v=12) (hmin : ∀ x∈R,12≤(colorGraph c hs i).deg R x)
    {q : Nat}
    (hout : ∀ x∈R,∀ y∈R,x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside R [x,y]).length≤q) :
    let F := (colorGraph c hs i).outside R [v]
    (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F≥148+4*((F.length : Int)-q) := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hC : C.length=13 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCS : C⊆R := (List.filter_sublist ..).subset
  obtain ⟨a,b,d,e,hN,hU,hab,hde⟩ := r12_centre_two_pairs hs hb i hn hK hv hvD
  exact r61_two_pairs_charge L hn (L.closed_perm R v) hC (fun x hx=>hmin x (hCS hx))
    hN hU hab hde (fun x hx y hy=>hout x (hCS hx) y (hCS hy))

theorem r12_centre_deg11_charge {R : List (Fin 145)} (hn : R.Nodup)
    (hK : K2 G R) {v : Fin 145} (hv : v∈R)
    (hvD : (colorGraph c hs i).deg R v=11) (hmin : ∀ x∈R,11≤(colorGraph c hs i).deg R x)
    {q : Nat}
    (hout : ∀ x∈R,∀ y∈R,x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside R [x,y]).length≤q) :
    let F := (colorGraph c hs i).outside R [v]
    (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F≥130+2*((F.length : Int)-q) := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hC : C.length=12 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCS : C⊆R := (List.filter_sublist ..).subset
  have hCF : C++F~R := L.closed_perm R v
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have he : ∃ a∈C, ∃ b∈C, a≠b ∧ L.adj a b=false := by
    apply Classical.byContradiction
    intro h
    apply no_clique12_of_K2 hK hCS _ hC
    refine ⟨hN.1,?_⟩
    intro a ha b hb' hne
    cases hef : L.adj a b
    · exact False.elim (h ⟨a,ha,b,hb',hne,hef⟩)
    · rfl
  obtain ⟨a,ha,b,hb',hab,hf⟩ := he
  let U := [a,b]
  have hUC : U⊆C := by simp [U,ha,hb']
  have hUn : U.Nodup := (ind_pair L hab hf).1
  have hUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,hN.2.1,fun x hx y hy => hN.2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun _ hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hd : ∀ z∈F,z∉U := fun z hz hu=>hN.2.2 z (hUC hu) z hz rfl
  have hc := outside_charge_general L hUF hUFS hd (hout a (hCS ha) b (hCS hb') hab hf)
  change ((F.length : Int)-q)+(L.outside U U).length≤L.cross U F at hc
  have hh := cut_cost L hCF hN.1 hUn hUC (by simpa [hC] using fun x hx=>hmin x (hCS hx)) (by omega)
  have hu0 : L.edges2 U=0 := edges2_ind L (ind_pair L hab hf)
  rw [hu0,hC] at hh
  change 2*L.cross U F+0-2≤L.edges2 R-L.edges2 F-132 at hh
  change L.edges2 R-L.edges2 F≥130+2*((F.length : Int)-q)
  omega

end R61LocalCentres
#print axioms r12_centre_deg12_charge
#print axioms r12_centre_deg11_charge
end EG617R12Parent
