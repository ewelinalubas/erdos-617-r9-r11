import Erdos617_R13_R16_Etap58
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617Critical
open EG617R12Local EG617Higher
set_option maxHeartbeats 0

section MatchingDominates
variable {V : Type} [DecidableEq V] (L : Graph V)

def matching_domination (L : Graph V) (U : List V) : Prop :=
  ∀ a b c d e f : V, [a,b,c,d,e,f]~U →
    L.adj a b=false → L.adj c d=false → L.adj e f=false →
    (L.outside U [a,b]).length=0

theorem outside_perm_length {A B I : List V} (hp : A~B) :
    (L.outside A I).length=(L.outside B I).length := by
  unfold Graph.outside
  exact (hp.filter _).length_eq

theorem outside_pair_symm (U : List V) (a b : V) :
    L.outside U [a,b]=L.outside U [b,a] := by
  unfold Graph.outside
  apply List.filter_congr
  intro z _
  simp [or_comm, Bool.or_comm]

theorem matrix_pattern {a b c d : V} (hn : [a,b,c,d].Nodup)
    (h : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2) :
    (L.adj a c=false ∧ L.adj b d=false ∧ L.adj a d=true ∧ L.adj b c=true) ∨
    (L.adj a d=false ∧ L.adj b c=false ∧ L.adj a c=true ∧ L.adj b d=true) := by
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
      hac,had,hbc,hbd,sym _ hac,sym _ had,sym _ hbc,sym _ hbd] at h ⊢

theorem two_pairs_dominate {U : List V} {a b c d e f : V}
    (hn : U.Nodup) (hP : [a,b,c,d,e,f]~U) (hDom : matching_domination L U)
    (hef : L.adj e f=false)
    (hM : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2) :
    ∀ x∈[a,b],∀ y∈[c,d], L.adj x y=false → (L.outside U [x,y]).length=0 := by
  have hN := hP.nodup_iff.mpr hn
  have hN' := hN
  simp at hN'
  have hCo : [a,b,c,d].Nodup := by simp; grind
  rcases matrix_pattern L hCo hM with ⟨hac,hbd,had,hbc⟩|⟨had,hbc,hac,hbd⟩
  · have hP1 : [a,c,b,d,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have hP2 : [b,d,a,c,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have h1 := hDom a c b d e f hP1 hac hbd hef
    have h2 := hDom b d a c e f hP2 hbd hac hef
    intro x hx y hy hxy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all
  · have hP1 : [a,d,b,c,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have hP2 : [b,c,a,d,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have h1 := hDom a d b c e f hP1 had hbc hef
    have h2 := hDom b c a d e f hP2 hbc had hef
    intro x hx y hy hxy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all

theorem same_pair_dominate {U : List V} {a b c d e f : V}
    (hP : [a,b,c,d,e,f]~U) (hDom : matching_domination L U)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false) :
    ∀ x∈[a,b],∀ y∈[a,b], x≠y → (L.outside U [x,y]).length=0 := by
  have h1 := hDom a b c d e f hP hab hcd hef
  intro x hx y hy hne
  simp at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · contradiction
  · exact h1
  · rw [outside_pair_symm L]
    exact h1
  · contradiction


theorem three_pairs_dominate_every_gap {U : List V} {a b c d e f : V}
    (hn : U.Nodup) (hU : U=[a,b,c,d,e,f]) (hDom : matching_domination L U)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hAB : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2)
    (hAD : L.cross [a,b] [e,f]+(L.outside [a,b] [e,f]).length+(L.outside [e,f] [a,b]).length=2)
    (hBD : L.cross [c,d] [e,f]+(L.outside [c,d] [e,f]).length+(L.outside [e,f] [c,d]).length=2) :
    ∀ x∈U,∀ y∈U,x≠y → L.adj x y=false → (L.outside U [x,y]).length=0 := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  have hP : A++B++D~U := by rw [hU]; exact List.Perm.refl _
  have hP0 : [a,b,c,d,e,f]~U := hP
  have hQ : [a,b,e,f,c,d]~U := by
    have hh : D++B~B++D := List.perm_append_comm
    exact (hh.append_left A).trans hP
  have hT : [c,d,e,f,a,b]~U := by
    have hh : B++D++A~A++(B++D) := List.perm_append_comm
    exact hh.trans hP
  have hW : [e,f,a,b,c,d]~U := by
    have hh : D++(A++B)~A++B++D := List.perm_append_comm
    exact hh.trans hP
  have AA := same_pair_dominate L hP0 hDom hab hcd hef
  have BB := same_pair_dominate L hT hDom hcd hef hab
  have DD := same_pair_dominate L hW hDom hef hab hcd
  have AB := two_pairs_dominate L hn hP0 hDom hef hAB
  have AD := two_pairs_dominate L hn hQ hDom hcd hAD
  have BD := two_pairs_dominate L hn hT hDom hab hBD
  intro x hx y hy hne hgap
  have spl (z : V) (hz : z∈U) : z∈A∨z∈B∨z∈D := by
    have hh := hP.symm.subset hz
    simpa only [List.mem_append,or_assoc] using hh
  rcases spl x hx with hx|hx|hx <;> rcases spl y hy with hy|hy|hy
  · exact AA x hx y hy hne
  · exact AB x hx y hy hgap
  · exact AD x hx y hy hgap
  · rw [outside_pair_symm L]
    exact AB y hy x hx ((L.symm _ _).trans hgap)
  · exact BB x hx y hy hne
  · exact BD x hx y hy hgap
  · rw [outside_pair_symm L]
    exact AD y hy x hx ((L.symm _ _).trans hgap)
  · rw [outside_pair_symm L]
    exact BD y hy x hx ((L.symm _ _).trans hgap)
  · exact DD x hx y hy hne

def matching_property (L : Graph V) (U : List V) (P : V → V → Prop) : Prop :=
  ∀ a b c d e f : V, [a,b,c,d,e,f]~U →
    L.adj a b=false → L.adj c d=false → L.adj e f=false →
    P a b

theorem two_pairs_property {U : List V} {a b c d e f : V}
    (hn : U.Nodup) (hP : [a,b,c,d,e,f]~U) (P : V → V → Prop) (hDom : matching_property L U P)
    (hef : L.adj e f=false)
    (hM : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2) :
    ∀ x∈[a,b],∀ y∈[c,d], L.adj x y=false → P x y := by
  have hN := hP.nodup_iff.mpr hn
  have hN' := hN
  simp at hN'
  have hCo : [a,b,c,d].Nodup := by simp; grind
  rcases matrix_pattern L hCo hM with ⟨hac,hbd,had,hbc⟩|⟨had,hbc,hac,hbd⟩
  · have hP1 : [a,c,b,d,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have hP2 : [b,d,a,c,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have h1 := hDom a c b d e f hP1 hac hbd hef
    have h2 := hDom b d a c e f hP2 hbd hac hef
    intro x hx y hy hxy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all
  · have hP1 : [a,d,b,c,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have hP2 : [b,c,a,d,e,f]~U := by
      apply List.Perm.trans _ hP
      apply (List.perm_ext_iff_of_nodup (by simp; grind) hN).mpr
      intro z
      simp
      grind
    have h1 := hDom a d b c e f hP1 had hbc hef
    have h2 := hDom b c a d e f hP2 hbc had hef
    intro x hx y hy hxy
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all

omit [DecidableEq V] in
theorem same_pair_property {U : List V} {a b c d e f : V}
    (hP : [a,b,c,d,e,f]~U) (P : V → V → Prop) (hSym : ∀ x y, P x y → P y x) (hDom : matching_property L U P)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false) :
    ∀ x∈[a,b],∀ y∈[a,b], x≠y → P x y := by
  have h1 := hDom a b c d e f hP hab hcd hef
  intro x hx y hy hne
  simp at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · contradiction
  · exact h1
  · exact hSym _ _ h1
  · contradiction


theorem three_pairs_property_every_gap {U : List V} {a b c d e f : V}
    (hn : U.Nodup) (hU : U=[a,b,c,d,e,f]) (P : V → V → Prop) (hSym : ∀ x y, P x y → P y x) (hDom : matching_property L U P)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hAB : L.cross [a,b] [c,d]+(L.outside [a,b] [c,d]).length+(L.outside [c,d] [a,b]).length=2)
    (hAD : L.cross [a,b] [e,f]+(L.outside [a,b] [e,f]).length+(L.outside [e,f] [a,b]).length=2)
    (hBD : L.cross [c,d] [e,f]+(L.outside [c,d] [e,f]).length+(L.outside [e,f] [c,d]).length=2) :
    ∀ x∈U,∀ y∈U,x≠y → L.adj x y=false → P x y := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  have hP : A++B++D~U := by rw [hU]; exact List.Perm.refl _
  have hP0 : [a,b,c,d,e,f]~U := hP
  have hQ : [a,b,e,f,c,d]~U := by
    have hh : D++B~B++D := List.perm_append_comm
    exact (hh.append_left A).trans hP
  have hT : [c,d,e,f,a,b]~U := by
    have hh : B++D++A~A++(B++D) := List.perm_append_comm
    exact hh.trans hP
  have hW : [e,f,a,b,c,d]~U := by
    have hh : D++(A++B)~A++B++D := List.perm_append_comm
    exact hh.trans hP
  have AA := same_pair_property L hP0 P hSym hDom hab hcd hef
  have BB := same_pair_property L hT P hSym hDom hcd hef hab
  have DD := same_pair_property L hW P hSym hDom hef hab hcd
  have AB := two_pairs_property L hn hP0 P hDom hef hAB
  have AD := two_pairs_property L hn hQ P hDom hcd hAD
  have BD := two_pairs_property L hn hT P hDom hab hBD
  intro x hx y hy hne hgap
  have spl (z : V) (hz : z∈U) : z∈A∨z∈B∨z∈D := by
    have hh := hP.symm.subset hz
    simpa only [List.mem_append,or_assoc] using hh
  rcases spl x hx with hx|hx|hx <;> rcases spl y hy with hy|hy|hy
  · exact AA x hx y hy hne
  · exact AB x hx y hy hgap
  · exact AD x hx y hy hgap
  · exact hSym _ _ (AB y hy x hx ((L.symm _ _).trans hgap))
  · exact BB x hx y hy hne
  · exact BD x hx y hy hgap
  · exact hSym _ _ (AD y hy x hx ((L.symm _ _).trans hgap))
  · exact hSym _ _ (BD y hy x hx ((L.symm _ _).trans hgap))
  · exact DD x hx y hy hne

theorem gaps_domination_trianglefree {U : List V}
    (h : ∀ x∈U,∀ y∈U,x≠y → L.adj x y=false → (L.outside U [x,y]).length=0) :
    TriangleFreeOn (opposite L) U := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨hne,hgap⟩ := opp_split L hxy
  obtain ⟨hnxz,hgapxz⟩ := opp_split L hxz
  obtain ⟨hnyz,hgapyz⟩ := opp_split L hyz
  have hmem : z∈L.outside U [x,y] := by
    apply L.outside_mem.mpr
    refine ⟨hz,?_,?_⟩
    · simp [Ne.symm hnxz,Ne.symm hnyz]
    · intro w hw
      rcases (show w=x ∨ w=y by simpa using hw) with rfl|rfl
      · exact hgapxz
      · exact hgapyz
  have hp := List.length_pos_of_mem hmem
  rw [h x hx y hy hne hgap] at hp
  omega

end MatchingDominates
#print axioms gaps_domination_trianglefree
#print axioms two_pairs_dominate
#print axioms three_pairs_property_every_gap

section SaturatedSix
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem saturated_matching_domination {R C F U : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) (hFL : F.length=35)
    (hmin : ∀ x∈C,13≤L.deg R x) (hN : U.Nodup) (hU : U⊆C)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22)
    (hEQ : L.edges2 R-L.edges2 F=242) :
    matching_domination L U := by
  intro a b c d e f hP hab hcd hef
  have hh := three_pairs_saturated L hR hCF hCL hFL hmin (hP.nodup_iff.mpr hN)
    (fun x hx => hU (hP.subset hx)) hab hcd hef hout hEQ
  rw [← outside_perm_length L hP]
  exact hh.2.2.2.2.2.2.1


theorem saturated_matching_weight {R C F U : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) (hFL : F.length=35)
    (hmin : ∀ x∈C,13≤L.deg R x) (hN : U.Nodup) (hU : U⊆C)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22)
    (hEQ : L.edges2 R-L.edges2 F=242) :
    matching_property L U (fun x y => L.cross [x,y] F=13 ∧ (L.outside C [x,y]).length=0) := by
  intro a b c d e f hP hab hcd hef
  have hh := three_pairs_saturated L hR hCF hCL hFL hmin (hP.nodup_iff.mpr hN)
    (fun x hx => hU (hP.subset hx)) hab hcd hef hout hEQ
  have hW : L.cross [a,b] F=13 := hh.2.2.2.1
  refine ⟨hW,?_⟩
  have hAn := hP.nodup_iff.mpr hN
  have hne : a≠b := by simp at hAn; grind
  have haC : a∈C := hU (hP.subset (by simp))
  have hbC : b∈C := hU (hP.subset (by simp))
  have hdis : ∀ z∈F,z∉[a,b] := by
    intro z hz hza
    have hzC : z∈C := by
      rcases (show z=a ∨ z=b by simpa using hza) with rfl|rfl
      · exact haC
      · exact hbC
    exact (List.nodup_append.mp (hCF.nodup_iff.mpr hR)).2.2 z hzC z hz rfl
  have hlo := EG617R14F41.outside_shore_lower L hdis
  rw [hFL,hW] at hlo
  have hOut := outside_perm_length L (I:=[a,b]) hCF
  rw [outside_append_pair,List.length_append] at hOut
  have hhi := hout a haC b hbC hne hab
  omega

theorem saturated_six_bipartite {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=14) (hFL : F.length=35)
    (hmin : ∀ x∈C,13≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22)
    (hEQ : L.edges2 R-L.edges2 F=242) :
    let U := [a,b,c,d,e,f]
    let W := diff C U
    (∀ z∈U,(opposite L).deg U z=3) ∧ Clique L W ∧ (∀ z∈W,L.deg R z=13) ∧
    (∀ x∈U,∀ y∈U,x≠y → L.adj x y=false → L.cross [x,y] F=13 ∧ (L.outside C [x,y]).length=0) ∧
    ∃ P Q : List V, P++Q~U ∧ P.length=3 ∧ Q.length=3 ∧ Clique L P ∧ Clique L Q ∧
      ∀ p∈P,∀ q∈Q,L.adj p q=false := by
  let U := [a,b,c,d,e,f]
  let W := diff C U
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  obtain ⟨hAB,hAD,hBD,_,_,_,hOA,hOB,hOD,hdeg,hW⟩ :=
    three_pairs_saturated L hR hCF hCL hFL hmin hN hU hab hcd hef hout hEQ
  have hDom := saturated_matching_domination L hR hCF hCL hFL hmin hN hU hout hEQ
  have sh (I J : List V) (hs : I⊆U) (hn : I.Nodup) (hj : (L.outside U J).length=0) :
      (L.outside I J).length=0 := by
    have hh := outside_length_mono L (I:=J) hn hs
    omega
  have hAs : A⊆U := by simp [U,A]
  have hBs : B⊆U := by simp [U,B]
  have hDs : D⊆U := by simp [U,D]
  have hNN := hN
  simp at hNN
  have hAn : A.Nodup := by simp [A]; grind
  have hBn : B.Nodup := by simp [B]; grind
  have hDn : D.Nodup := by simp [D]; grind
  have hAB' : L.cross A B+(L.outside A B).length+(L.outside B A).length=2 := by
    change L.cross A B=2 at hAB
    rw [hAB,sh _ _ hAs hAn hOB,sh _ _ hBs hBn hOA]
    decide
  have hAD' : L.cross A D+(L.outside A D).length+(L.outside D A).length=2 := by
    change L.cross A D=2 at hAD
    rw [hAD,sh _ _ hAs hAn hOD,sh _ _ hDs hDn hOA]
    decide
  have hBD' : L.cross B D+(L.outside B D).length+(L.outside D B).length=2 := by
    change L.cross B D=2 at hBD
    rw [hBD,sh _ _ hBs hBn hOD,sh _ _ hDs hDn hOB]
    decide
  have hAll := three_pairs_dominate_every_gap L hN (show U=[a,b,c,d,e,f] from rfl)
    hDom hab hcd hef hAB' hAD' hBD'
  have htri := gaps_domination_trianglefree L hAll
  have hE := EG617Critical.edges2_three_parts L A B D
  change L.edges2 U=L.edges2 A+L.edges2 B+L.edges2 D+2*(L.cross A B+L.cross A D+L.cross B D) at hE
  have hnab : a≠b := by grind
  have hncd : c≠d := by grind
  have hnef : e≠f := by grind
  rw [edges2_ind L (ind_pair L hnab hab),edges2_ind L (ind_pair L hncd hcd),
      edges2_ind L (ind_pair L hnef hef),hAB,hAD,hBD] at hE
  have hcomp := complement_edges L hN
  change L.edges2 U+(opposite L).edges2 U=30 at hcomp
  have h18 : (opposite L).edges2 U=18 := by omega
  have opp {x y : V} (hn : x≠y) (h : L.adj x y=false) : (opposite L).adj x y=true := by simp [opposite,hn,h]
  obtain ⟨hr,P,Q,hPQ,hP,hQ,hiP,hiQ,hcross⟩ :=
    EG617F51Eq.trianglefree_matching_k33 (opposite L) hN rfl htri h18
      (show U=[a,b,c,d,e,f] from rfl) (opp hnab hab) (opp hncd hcd) (opp hnef hef)
  have hwDom := saturated_matching_weight L hR hCF hCL hFL hmin hN hU hout hEQ
  let prop := fun x y => L.cross [x,y] F=13 ∧ (L.outside C [x,y]).length=0
  have hsym (x y : V) (hp : prop x y) : prop y x := by
    have hc : L.cross [y,x] F=L.cross [x,y] F := L.cross_perm_left (List.Perm.swap ..) F
    exact ⟨hc.trans hp.1,by rw [outside_pair_symm L]; exact hp.2⟩
  have hweight := three_pairs_property_every_gap L hN (show U=[a,b,c,d,e,f] from rfl)
    prop hsym hwDom hab hcd hef hAB' hAD' hBD'
  exact ⟨hr,hW,hdeg,hweight,P,Q,hPQ,hP,hQ,red_clique_of_opposite L hiP,red_clique_of_opposite L hiQ,
    fun p hp q hq => (opp_split L (hcross p hp q hq)).2⟩

end SaturatedSix
#print axioms saturated_six_bipartite


section CentreDegrees
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem deg_cut_two {R C F : List V} (hp : C++F~R) (x : V) :
    L.deg R x=L.deg C x+L.deg F x := by
  have hh := L.cross_perm_left hp [x]
  rw [L.deg_singleton,L.deg_singleton,L.deg_append] at hh
  omega

theorem degree_above_pair {R C F : List V} (hR : R.Nodup) (hCF : C++F~R) (hFL : F.length=35)
    {x y : V} (hx : x∈C) (hy : y∈C) (hout : (L.outside R [x,y]).length≤22) :
    13≤L.deg F x+L.deg F y := by
  have hn := List.nodup_append.mp (hCF.nodup_iff.mpr hR)
  have hdis : ∀ z∈F,z∉[x,y] := by
    intro z hz hmem
    rcases (show z=x ∨ z=y by simpa using hmem) with rfl|rfl
    · exact hn.2.2 z hx z hz rfl
    · exact hn.2.2 z hy z hz rfl
  have hFS : F⊆R := fun _ hz => hCF.subset (List.mem_append_right C hz)
  have h := pair_outside_charge L (U:=[]) (I:=[x,y]) (by simpa using hn.2.1)
    (by simpa using hFS) hdis hFL hout
  simp only [Graph.outside,List.filter_nil,List.length_nil,Int.natCast_zero,Int.add_zero,
    Graph.cross_cons,Graph.cross_nil_left] at h
  omega

theorem low_shore_seen {C U P Q : List V} {w : V} (hPQ : P++Q~U)
    (hpL : P.length=3) (hqL : Q.length=3) (hw : w∈C) (hwU : w∉U)
    (hHit : ∀ p∈P,∀ q∈Q,(L.outside C [p,q]).length=0) :
    3≤L.deg U w := by
  have hcomp := L.cross_perm_left hPQ [w]
  rw [L.deg_singleton,L.deg_singleton,L.deg_append] at hcomp
  have allP (h : ∀ p∈P,L.adj w p=true) : L.deg P w=3 := by
    unfold Graph.deg
    rw [List.filter_eq_self.mpr h,hpL]
  have allQ (h : ∀ q∈Q,L.adj w q=true) : L.deg Q w=3 := by
    unfold Graph.deg
    rw [List.filter_eq_self.mpr h,hqL]
  by_cases hp : ∀ p∈P,L.adj w p=true
  · have hh := allP hp
    omega
  · have hh : ∃ p∈P,L.adj w p=false := by
      apply Classical.byContradiction
      intro nh
      apply hp
      intro p hP
      cases he : L.adj w p
      · exact False.elim (nh ⟨p,hP,he⟩)
      · rfl
    obtain ⟨p,hpP,he⟩ := hh
    have hq : ∀ q∈Q,L.adj w q=true := by
      intro q hqQ
      cases hqw : L.adj w q
      · have hh : w∈L.outside C [p,q] := by
          apply L.outside_mem.mpr
          refine ⟨hw,?_,?_⟩
          · intro hi
            rcases (show w=p ∨ w=q by simpa using hi) with rfl|rfl
            · exact hwU (hPQ.subset (List.mem_append_left _ hpP))
            · exact hwU (hPQ.subset (List.mem_append_right _ hqQ))
          · intro x hx
            rcases (show x=p ∨ x=q by simpa using hx) with rfl|rfl
            · exact (L.symm _ _).trans he
            · exact (L.symm _ _).trans hqw
        have hsz := List.length_pos_of_mem hh
        rw [hHit p hpP q hqQ] at hsz
        omega
      · rfl
    have hq3 := allQ hq
    omega

theorem six_high_low_of_gap {R C F U W P Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hFL : F.length=35)
    (hCL : C.length=14) (hWU : W++U~C) (hPQ : P++Q~U)
    (hPL : P.length=3) (hQL : Q.length=3) (hW : Clique L W)
    (hmin : ∀ x∈C,13≤L.deg R x) (hWdeg : ∀ x∈W,L.deg R x=13)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3)
    (hPcross : ∀ p∈P,∀ q∈Q,L.cross [p,q] F=13 ∧ (L.outside C [p,q]).length=0)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22)
    {p w : V} (hp : p∈P) (hw : w∈W) (hpw : L.adj p w=false) :
    (∀ x∈P,L.deg F x=10) ∧ (∀ x∈Q,L.deg F x=3) ∧ (∀ x∈W,L.deg F x≤3) := by
  have hnC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hnWU := List.nodup_append.mp (hWU.nodup_iff.mpr hnC)
  have hWC : W⊆C := fun _ hz => hWU.subset (List.mem_append_left _ hz)
  have hUC : U⊆C := fun _ hz => hWU.subset (List.mem_append_right _ hz)
  have hPC : P⊆C := fun _ hz => hUC (hPQ.subset (List.mem_append_left _ hz))
  have hUL : U.length=6 := by have h := hPQ.length_eq; simp [hPL,hQL] at h; omega
  have hWL : W.length=8 := by have h := hWU.length_eq; simp [hCL,hUL] at h; omega
  have lowU (x : V) (hx : x∈U) : 3≤L.deg F x := by
    have ho := deg_mono (opposite L) (x:=x) hnWU.2.1 hUC
    have hcomp := complement_degree L hnC (hUC hx)
    have hcut := deg_cut_two L hCF x
    have h1 := hUdeg x hx
    have h2 := hmin x (hUC hx)
    omega
  have lowW : ∀ x∈W,L.deg F x≤3 := by
    intro x hx
    have h1 := deg_cut_two L hCF x
    have h2 := deg_cut_two L hWU x
    have h3 := clique_deg_eq L hW hx
    have hxU : x∉U := fun hu => hnWU.2.2 x hx x hu rfl
    have h4 := low_shore_seen L hPQ hPL hQL (hWC hx) hxU (fun p hp q hq=>(hPcross p hp q hq).2)
    have h5 := hWdeg x hx
    omega
  have hpUne : p∈U := hPQ.subset (List.mem_append_left _ hp)
  have hne : p≠w := fun he => hnWU.2.2 w hw p hpUne he.symm
  have h13 := degree_above_pair L hn hCF hFL (hPC hp) (hWC hw) (hout p (hPC hp) w (hWC hw) hne hpw)
  have hp10 : 10≤L.deg F p := by have h := lowW w hw; omega
  have Q3 (x : V) (hx : x∈Q) : L.deg F x=3 := by
    have h1 := lowU x (hPQ.subset (List.mem_append_right _ hx))
    have h2 := (hPcross p hp x hx).1
    rw [L.cross_cons,L.cross_cons,L.cross_nil_left] at h2
    omega
  have hQne : 0<Q.length := by omega
  obtain ⟨q,hq⟩ := List.length_pos_iff_exists_mem.mp hQne
  refine ⟨?_,Q3,lowW⟩
  intro x hx
  have h3 := Q3 q hq
  have he := (hPcross x hx q hq).1
  rw [L.cross_cons,L.cross_cons,L.cross_nil_left] at he
  omega

theorem six_high_low {R C F U W P Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hFL : F.length=35)
    (hCL : C.length=14) (hWU : W++U~C) (hPQ : P++Q~U)
    (hPL : P.length=3) (hQL : Q.length=3) (hW : Clique L W)
    (hmin : ∀ x∈C,13≤L.deg R x) (hWdeg : ∀ x∈W,L.deg R x=13)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3)
    (hPcross : ∀ p∈P,∀ q∈Q,L.cross [p,q] F=13 ∧ (L.outside C [p,q]).length=0)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22)
    (hcap : L.edges2 C≤138) :
    ((∀ x∈P,L.deg F x=10) ∧ (∀ x∈Q,L.deg F x=3) ∧ (∀ x∈W,L.deg F x≤3)) ∨
    ((∀ x∈Q,L.deg F x=10) ∧ (∀ x∈P,L.deg F x=3) ∧ (∀ x∈W,L.deg F x≤3)) := by
  have hUL : U.length=6 := by have h := hPQ.length_eq; simp [hPL,hQL] at h; omega
  have hWL : W.length=8 := by have h := hWU.length_eq; simp [hCL,hUL] at h; omega
  have hgap : ∃ x∈U,∃ w∈W,L.adj x w=false := by
    apply Classical.byContradiction
    intro hno
    have hh := L.cross_ge_of_deg U W 8 (fun x hx => by
      have hf : W.filter (L.adj x)=W := by
        apply List.filter_eq_self.mpr
        intro w hw
        cases he : L.adj x w
        · exact False.elim (hno ⟨x,hx,w,hw,he⟩)
        · rfl
      unfold Graph.deg
      rw [hf,hWL]
      decide)
    have he := EG617Critical.clique_edges2 L hW
    have hpart := edges2_partition L hWU
    have hnE : 0≤L.edges2 U := L.cross_nonneg U U
    rw [hUL] at hh
    rw [hWL] at he
    rw [L.cross_sym W U] at hpart
    omega
  obtain ⟨x,hx,w,hw,hgap⟩ := hgap
  rcases List.mem_append.mp (hPQ.symm.subset hx) with hx|hx
  · exact Or.inl (six_high_low_of_gap L hn hCF hFL hCL hWU hPQ hPL hQL hW
      hmin hWdeg hUdeg hPcross hout hx hw hgap)
  · have hs : Q++P~U := List.perm_append_comm.trans hPQ
    have ht (q : V) (hq : q∈Q) (p : V) (hp : p∈P) :
        L.cross [q,p] F=13 ∧ (L.outside C [q,p]).length=0 := by
      rw [L.cross_perm_left (List.Perm.swap ..),outside_pair_symm L]
      exact hPcross p hp q hq
    exact Or.inr (six_high_low_of_gap L hn hCF hFL hCL hWU hs hQL hPL hW
      hmin hWdeg hUdeg ht hout hx hw hgap)


theorem low_shore_complete_to_W {R C F U W Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hWU : W++U~C) (hUL : U.length=6) (hWL : W.length=8)
    (hmin : ∀ x∈C,13≤L.deg R x) (hQU : Q⊆U)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3) (hQlo : ∀ x∈Q,L.deg F x=3) :
    (∀ x∈Q,L.deg R x=13) ∧ (∀ q∈Q,∀ w∈W,L.adj q w=true) := by
  have hnC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hnWU := List.nodup_append.mp (hWU.nodup_iff.mpr hnC)
  have hc : ∀ q∈Q,L.deg U q=2 ∧ L.deg W q=8 := by
    intro q hq
    have hu := hQU hq
    have hd := complement_degree L hnWU.2.1 hu
    have ho := hUdeg q hu
    have hcut := deg_cut_two L hWU q
    have hr := deg_cut_two L hCF q
    have hmin' := hmin q (hWU.subset (List.mem_append_right _ hu))
    have hlo := hQlo q hq
    have hmax : L.deg W q≤8 := by unfold Graph.deg; rw [← hWL]; exact List.length_filter_le ..
    omega
  constructor
  · intro q hq
    have ⟨hU,hW⟩ := hc q hq
    have h1 := deg_cut_two L hWU q
    have h2 := deg_cut_two L hCF q
    have h3 := hQlo q hq
    omega
  · intro q hq w hw
    have hwdeg := (hc q hq).2
    cases he : L.adj q w
    · exfalso
      have hh : (W.filter (L.adj q)).length<W.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨w,hw,by simp [he]⟩
      change L.deg W q<W.length at hh
      omega
    · rfl


theorem W_high_contacts_uniform {R C F U W P Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hFL : F.length=35)
    (hWU : W++U~C) (hPQ : P++Q~U) (hQL : Q.length=3) (hWL : W.length=8)
    (hW : Clique L W) (hWdeg : ∀ w∈W,L.deg R w=13)
    (hPdeg : ∀ p∈P,L.deg F p=10)
    (hQW : ∀ q∈Q,∀ w∈W,L.adj q w=true)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤22) :
    ∀ w∈W,(∀ p∈P,L.adj p w=true) ∨ (∀ p∈P,L.adj p w=false) := by
  intro w hw
  by_cases ha : ∀ p∈P,L.adj p w=true
  · exact Or.inl ha
  right
  have hex : ∃ p∈P,L.adj p w=false := by
    apply Classical.byContradiction
    intro hn
    apply ha
    intro p hp
    cases he : L.adj p w
    · exact False.elim (hn ⟨p,hp,he⟩)
    · rfl
  obtain ⟨p,hp,hgap⟩ := hex
  have hpu := hPQ.subset (List.mem_append_left _ hp)
  have hcN := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hne : p≠w := fun he => (List.nodup_append.mp (hWU.nodup_iff.mpr hcN)).2.2 w hw p hpu he.symm
  have hpc := hWU.subset (List.mem_append_right _ hpu)
  have hwc := hWU.subset (List.mem_append_left _ hw)
  have h13 := degree_above_pair L hn hCF hFL hpc hwc (hout _ hpc _ hwc hne hgap)
  have hp10 := hPdeg p hp
  have hrw := hWdeg w hw
  have hcut := deg_cut_two L hCF w
  have hcut' := deg_cut_two L hWU w
  have heW := clique_deg_eq L hW hw
  have heQ : L.deg Q w=3 := by
    unfold Graph.deg
    rw [List.filter_eq_self.mpr (fun z hz => (L.symm _ _).trans (hQW z hz w hw)),hQL]
  have hsum := deg_cut_two L hPQ w
  have hp0 : L.deg P w=0 := by omega
  intro y hy
  exact (L.symm _ _).trans (deg_zero_adj L hp0 hy)

#print axioms W_high_contacts_uniform


theorem tight_pair_no_shared {R F : List V} (hFn : F.Nodup) (hFS : F⊆R) (hFL : F.length=35)
    {x y : V} (hne : x≠y) (hx : x∉F) (hy : y∉F)
    (hOut : (L.outside R [x,y]).length≤22) (hT : L.cross [x,y] F=13) :
    ∀ z∈F, L.adj x z=true → L.adj y z=false := by
  intro z hz hzx
  cases hzy : L.adj y z
  · rfl
  · exfalso
    have hc := EG617R12Masks.covered_overlap L hFn (F:=[x,y]) (P:=[x,y]) (Z:=[z])
      (by simp [hne]) (fun _ hx => hx) (by simp) (by simpa using hz)
      (by
        intro w hw a ha
        obtain rfl := List.mem_singleton.mp hw
        rcases (show a=x ∨ a=y by simpa using ha) with rfl|rfl
        · exact (L.symm _ _).trans hzx
        · exact (L.symm _ _).trans hzy)
    have hdis : ∀ a∈F,a∉[x,y] := by
      intro a ha h
      rcases (show a=x ∨ a=y by simpa using h) with rfl|rfl
      · exact hx ha
      · exact hy ha
    have he : L.outside F [x,y] = F.filter (fun z => !([x,y].any (fun w => L.adj w z))) := by
      unfold Graph.outside
      apply List.filter_congr
      intro a ha
      simp [hdis a ha]
    have hpart := (List.filter_append_perm (fun z => [x,y].any (fun w => L.adj w z)) F).length_eq
    simp only [List.length_append,← he,hFL] at hpart
    change (touch L [x,y] F).length+(L.outside F [x,y]).length=35 at hpart
    have hlo := outside_length_mono L (I:=[x,y]) hFn hFS
    change ((touch L [x,y] F).length : Int)+1≤L.cross [x,y] F at hc
    omega

#print axioms tight_pair_no_shared

end CentreDegrees
#print axioms six_high_low_of_gap
#print axioms six_high_low
#print axioms low_shore_complete_to_W

end EG617R12Parent
