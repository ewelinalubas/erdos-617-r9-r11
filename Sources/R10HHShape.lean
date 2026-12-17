import R10HHMatching

namespace EG617R10
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher
open EG617R14F41 EG617R14F27 EG617Residues EG617H66 EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (L : Graph V)

/- Numeric r=10 ports of the local charge, K3,3 and shore arguments
from Etap59–60. Generic ranking, partition and rematching lemmas imported. -/
theorem hh_saturated_matching_domination {R C F U : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=29)
    (hmin : ∀ x∈C,11≤L.deg R x) (hN : U.Nodup) (hU : U⊆C)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18)
    (hEQ : L.edges2 R-L.edges2 F=180) :
    matching_domination L U := by
  intro a b c d e f hP hab hcd hef
  have hh := hh_three_pairs_saturated L hR hCF hCL hFL hmin (hP.nodup_iff.mpr hN)
    (fun x hx => hU (hP.subset hx)) hab hcd hef hout hEQ
  rw [← outside_perm_length L hP]
  exact hh.2.2.2.2.2.2.1

theorem hh_saturated_matching_weight {R C F U : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=29)
    (hmin : ∀ x∈C,11≤L.deg R x) (hN : U.Nodup) (hU : U⊆C)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18)
    (hEQ : L.edges2 R-L.edges2 F=180) :
    matching_property L U (fun x y => L.cross [x,y] F=11 ∧ (L.outside C [x,y]).length=0) := by
  intro a b c d e f hP hab hcd hef
  have hh := hh_three_pairs_saturated L hR hCF hCL hFL hmin (hP.nodup_iff.mpr hN)
    (fun x hx => hU (hP.subset hx)) hab hcd hef hout hEQ
  have hW : L.cross [a,b] F=11 := hh.2.2.2.1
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

theorem hh_saturated_six_bipartite {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=29)
    (hmin : ∀ x∈C,11≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18)
    (hEQ : L.edges2 R-L.edges2 F=180) :
    let U := [a,b,c,d,e,f]
    let W := diff C U
    (∀ z∈U,(opposite L).deg U z=3) ∧ Clique L W ∧ (∀ z∈W,L.deg R z=11) ∧
    (∀ x∈U,∀ y∈U,x≠y → L.adj x y=false → L.cross [x,y] F=11 ∧ (L.outside C [x,y]).length=0) ∧
    ∃ P Q : List V, P++Q~U ∧ P.length=3 ∧ Q.length=3 ∧ Clique L P ∧ Clique L Q ∧
      ∀ p∈P,∀ q∈Q,L.adj p q=false := by
  let U := [a,b,c,d,e,f]
  let W := diff C U
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  obtain ⟨hAB,hAD,hBD,_,_,_,hOA,hOB,hOD,hdeg,hW⟩ :=
    hh_three_pairs_saturated L hR hCF hCL hFL hmin hN hU hab hcd hef hout hEQ
  have hDom := hh_saturated_matching_domination L hR hCF hCL hFL hmin hN hU hout hEQ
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
  have hwDom := hh_saturated_matching_weight L hR hCF hCL hFL hmin hN hU hout hEQ
  let prop := fun x y => L.cross [x,y] F=11 ∧ (L.outside C [x,y]).length=0
  have hsym (x y : V) (hp : prop x y) : prop y x := by
    have hc : L.cross [y,x] F=L.cross [x,y] F := L.cross_perm_left (List.Perm.swap ..) F
    exact ⟨hc.trans hp.1,by rw [outside_pair_symm L]; exact hp.2⟩
  have hweight := three_pairs_property_every_gap L hN (show U=[a,b,c,d,e,f] from rfl)
    prop hsym hwDom hab hcd hef hAB' hAD' hBD'
  exact ⟨hr,hW,hdeg,hweight,P,Q,hPQ,hP,hQ,red_clique_of_opposite L hiP,red_clique_of_opposite L hiQ,
    fun p hp q hq => (opp_split L (hcross p hp q hq)).2⟩

theorem hh_degree_above_pair {R C F : List V} (hR : R.Nodup) (hCF : C++F~R) (hFL : F.length=29)
    {x y : V} (hx : x∈C) (hy : y∈C) (hout : (L.outside R [x,y]).length≤18) :
    11≤L.deg F x+L.deg F y := by
  have hn := List.nodup_append.mp (hCF.nodup_iff.mpr hR)
  have hdis : ∀ z∈F,z∉[x,y] := by
    intro z hz hmem
    rcases (show z=x ∨ z=y by simpa using hmem) with rfl|rfl
    · exact hn.2.2 z hx z hz rfl
    · exact hn.2.2 z hy z hz rfl
  have hFS : F⊆R := fun _ hz => hCF.subset (List.mem_append_right C hz)
  have h := outside_charge_general L (U:=[]) (I:=[x,y]) (by simpa using hn.2.1)
    (by simpa using hFS) hdis hout
  rw [hFL] at h
  simp only [Graph.outside,List.filter_nil,List.length_nil,Int.natCast_zero,Int.add_zero,
    Graph.cross_cons,Graph.cross_nil_left] at h
  omega

theorem hh_six_high_low_of_gap {R C F U W P Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hFL : F.length=29)
    (hCL : C.length=12) (hWU : W++U~C) (hPQ : P++Q~U)
    (hPL : P.length=3) (hQL : Q.length=3) (hW : Clique L W)
    (hmin : ∀ x∈C,11≤L.deg R x) (hWdeg : ∀ x∈W,L.deg R x=11)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3)
    (hPcross : ∀ p∈P,∀ q∈Q,L.cross [p,q] F=11 ∧ (L.outside C [p,q]).length=0)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18)
    {p w : V} (hp : p∈P) (hw : w∈W) (hpw : L.adj p w=false) :
    (∀ x∈P,L.deg F x=8) ∧ (∀ x∈Q,L.deg F x=3) ∧ (∀ x∈W,L.deg F x≤3) := by
  have hnC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hnWU := List.nodup_append.mp (hWU.nodup_iff.mpr hnC)
  have hWC : W⊆C := fun _ hz => hWU.subset (List.mem_append_left _ hz)
  have hUC : U⊆C := fun _ hz => hWU.subset (List.mem_append_right _ hz)
  have hPC : P⊆C := fun _ hz => hUC (hPQ.subset (List.mem_append_left _ hz))
  have hUL : U.length=6 := by have h := hPQ.length_eq; simp [hPL,hQL] at h; omega
  have hWL : W.length=6 := by have h := hWU.length_eq; simp [hCL,hUL] at h; omega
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
  have h13 := hh_degree_above_pair L hn hCF hFL (hPC hp) (hWC hw) (hout p (hPC hp) w (hWC hw) hne hpw)
  have hp10 : 8≤L.deg F p := by have h := lowW w hw; omega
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

theorem hh_six_high_low {R C F U W P Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hFL : F.length=29)
    (hCL : C.length=12) (hWU : W++U~C) (hPQ : P++Q~U)
    (hPL : P.length=3) (hQL : Q.length=3) (hW : Clique L W)
    (hmin : ∀ x∈C,11≤L.deg R x) (hWdeg : ∀ x∈W,L.deg R x=11)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3)
    (hPcross : ∀ p∈P,∀ q∈Q,L.cross [p,q] F=11 ∧ (L.outside C [p,q]).length=0)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18)
    (hcap : L.edges2 C≤96) :
    ((∀ x∈P,L.deg F x=8) ∧ (∀ x∈Q,L.deg F x=3) ∧ (∀ x∈W,L.deg F x≤3)) ∨
    ((∀ x∈Q,L.deg F x=8) ∧ (∀ x∈P,L.deg F x=3) ∧ (∀ x∈W,L.deg F x≤3)) := by
  have hUL : U.length=6 := by have h := hPQ.length_eq; simp [hPL,hQL] at h; omega
  have hWL : W.length=6 := by have h := hWU.length_eq; simp [hCL,hUL] at h; omega
  have hgap : ∃ x∈U,∃ w∈W,L.adj x w=false := by
    apply Classical.byContradiction
    intro hno
    have hh := L.cross_ge_of_deg U W 6 (fun x hx => by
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
  · exact Or.inl (hh_six_high_low_of_gap L hn hCF hFL hCL hWU hPQ hPL hQL hW
      hmin hWdeg hUdeg hPcross hout hx hw hgap)
  · have hs : Q++P~U := List.perm_append_comm.trans hPQ
    have ht (q : V) (hq : q∈Q) (p : V) (hp : p∈P) :
        L.cross [q,p] F=11 ∧ (L.outside C [q,p]).length=0 := by
      rw [L.cross_perm_left (List.Perm.swap ..),outside_pair_symm L]
      exact hPcross p hp q hq
    exact Or.inr (hh_six_high_low_of_gap L hn hCF hFL hCL hWU hs hQL hPL hW
      hmin hWdeg hUdeg ht hout hx hw hgap)

theorem hh_low_shore_complete_to_W {R C F U W Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hWU : W++U~C) (hUL : U.length=6) (hWL : W.length=6)
    (hmin : ∀ x∈C,11≤L.deg R x) (hQU : Q⊆U)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3) (hQlo : ∀ x∈Q,L.deg F x=3) :
    (∀ x∈Q,L.deg R x=11) ∧ (∀ q∈Q,∀ w∈W,L.adj q w=true) := by
  have hnC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hnWU := List.nodup_append.mp (hWU.nodup_iff.mpr hnC)
  have hc : ∀ q∈Q,L.deg U q=2 ∧ L.deg W q=6 := by
    intro q hq
    have hu := hQU hq
    have hd := complement_degree L hnWU.2.1 hu
    have ho := hUdeg q hu
    have hcut := deg_cut_two L hWU q
    have hr := deg_cut_two L hCF q
    have hmin' := hmin q (hWU.subset (List.mem_append_right _ hu))
    have hlo := hQlo q hq
    have hmax : L.deg W q≤6 := by unfold Graph.deg; rw [← hWL]; exact List.length_filter_le ..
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

theorem hh_W_high_contacts_uniform {R C F U W P Q : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hFL : F.length=29)
    (hWU : W++U~C) (hPQ : P++Q~U) (hQL : Q.length=3) (hWL : W.length=6)
    (hW : Clique L W) (hWdeg : ∀ w∈W,L.deg R w=11)
    (hPdeg : ∀ p∈P,L.deg F p=8)
    (hQW : ∀ q∈Q,∀ w∈W,L.adj q w=true)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18) :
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
  have h13 := hh_degree_above_pair L hn hCF hFL hpc hwc (hout _ hpc _ hwc hne hgap)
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

theorem hh_tight_pair_no_shared {R F : List V} (hFn : F.Nodup) (hFS : F⊆R) (hFL : F.length=29)
    {x y : V} (hne : x≠y) (hx : x∉F) (hy : y∉F)
    (hOut : (L.outside R [x,y]).length≤18) (hT : L.cross [x,y] F=11) :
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
    change (touch L [x,y] F).length+(L.outside F [x,y]).length=29 at hpart
    have hlo := outside_length_mono L (I:=[x,y]) hFn hFS
    change ((touch L [x,y] F).length : Int)+1≤L.cross [x,y] F at hc
    omega

structure hh_CentreShape (L : Graph V) (R : List V) (v : V) (B X : List V) : Prop where
  split : B++X~L.closed R v
  baseClique : Clique L B
  highClique : Clique L X
  baseSize : B.length=9
  highSize : X.length=3
  centreInBase : v∈B
  baseDegree : ∀ b∈B,L.deg R b=11
  uniform : ∀ b∈B,(∀ x∈X,L.adj x b=true) ∨ (∀ x∈X,L.adj x b=false)
  maxAttachment : ∀ x∈X,L.deg B x≤3
  highExternalDegree : ∀ x∈X,L.deg (L.outside R [v]) x=8
  outsideSeparation : ∀ x∈X,∀ z∈L.outside R [v],L.adj x z=true →
    ∀ b∈B,L.adj b z=false

theorem hh_build_centre_shape {R U W P Q : List V} {v : V} (hn : R.Nodup) (hv : v∈R)
    (hCL : (L.closed R v).length=12) (hFL : (L.outside R [v]).length=29)
    (hWU : W++U~L.closed R v) (hPQ : P++Q~U)
    (hPL : P.length=3) (hQL : Q.length=3)
    (hW : Clique L W) (hP : Clique L P) (hQ : Clique L Q)
    (hAnt : ∀ p∈P,∀ q∈Q,L.adj p q=false)
    (hmin : ∀ x∈L.closed R v,11≤L.deg R x) (hWdeg : ∀ x∈W,L.deg R x=11)
    (hUdeg : ∀ x∈U,(opposite L).deg U x=3)
    (hPdeg : ∀ p∈P,L.deg (L.outside R [v]) p=8)
    (hQdeg : ∀ q∈Q,L.deg (L.outside R [v]) q=3)
    (hout : ∀ x∈L.closed R v,∀ y∈L.closed R v,x≠y →
      L.adj x y=false → (L.outside R [x,y]).length≤18)
    (hcap : L.edges2 (L.closed R v)≤96) :
    hh_CentreShape L R v (W++Q) P := by
  let C := L.closed R v
  let F := L.outside R [v]
  let B := W++Q
  let X := P
  have hCF : C++F~R := L.closed_perm R v
  have hCN := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hFn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).2.1
  have hdis := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).2.2
  have hFS : F⊆R := fun _ hz => hCF.subset (List.mem_append_right _ hz)
  have hsplit : B++X~C := by
    change (W++Q)++P~C
    rw [List.append_assoc]
    exact ((List.perm_append_comm.trans hPQ : Q++P~U).append_left W).trans hWU
  have hnBX := List.nodup_append.mp (hsplit.nodup_iff.mpr hCN)
  have hBC : B⊆C := fun _ hb => hsplit.subset (List.mem_append_left _ hb)
  have hXC : X⊆C := fun _ hx => hsplit.subset (List.mem_append_right _ hx)
  have hUL : U.length=6 := by have hh := hPQ.length_eq; simp [hPL,hQL] at hh; omega
  have hWL : W.length=6 := by have hh := hWU.length_eq; simp [hCL,hUL] at hh; omega
  have hBL : B.length=9 := by simp [B,hWL,hQL]
  have hQU : Q⊆U := fun _ hq => hPQ.subset (List.mem_append_right _ hq)
  have ⟨hQreg,hQW⟩ := hh_low_shore_complete_to_W L hn hCF hWU hUL hWL hmin hQU hUdeg hQdeg
  have hBU : Clique L B := clique_append_full L hW hQ hnBX.1
    (fun w hw q hq => (L.symm _ _).trans (hQW q hq w hw))
  have hreg : ∀ x∈B,L.deg R x=11 := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hWdeg x hx
    · exact hQreg x hx
  have huni : ∀ b∈B,(∀ x∈X,L.adj x b=true) ∨ (∀ x∈X,L.adj x b=false) := by
    intro b hb
    rcases List.mem_append.mp hb with hw|hq
    · exact hh_W_high_contacts_uniform L hn hCF hFL hWU hPQ hQL hWL hW hWdeg hPdeg hQW hout b hw
    · exact Or.inr (fun x hx=>hAnt x hx b hq)
  have hsame (x y : V) (hx : x∈X) (hy : y∈X) : L.deg B x=L.deg B y := by
    unfold Graph.deg
    congr 1
    apply List.filter_congr
    intro b hb
    rcases huni b hb with h|h
    · rw [h x hx,h y hy]
    · rw [h x hx,h y hy]
  have hEdges := edges2_partition L hsplit
  rw [EG617Critical.clique_edges2 L hBU,EG617Critical.clique_edges2 L hP,hBL,hPL] at hEdges
  have hAtt : ∀ x∈X,L.deg B x≤3 := by
    intro x hx
    have hh := L.cross_ge_of_deg X B (L.deg B x) (fun y hy => Nat.le_of_eq (hsame x y hx hy))
    rw [L.cross_sym X B] at hh
    rw [show X.length=3 from hPL] at hh
    change L.edges2 C≤96 at hcap
    omega
  have hvC : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  have center_adj (b : V) (hb : b∈C) (hbn : b≠v) : L.adj v b=true := by
    simpa [hbn] using (List.mem_filter.mp hb).2
  have hvB : v∈B := by
    rcases List.mem_append.mp (hsplit.symm.subset hvC) with h|h
    · exact h
    · exfalso
      have hvNB : v∉B := fun hz => hnBX.2.2 v hz v h rfl
      have he : B.filter (L.adj v)=B := by
        apply List.filter_eq_self.mpr
        intro b hb
        exact center_adj b (hBC hb) (fun he => hvNB (he ▸ hb))
      have hlast := hAtt v h
      change (B.filter (L.adj v)).length≤3 at hlast
      rw [he,hBL] at hlast
      omega
  refine ⟨hsplit,hBU,hP,hBL,hPL,hvB,hreg,huni,hAtt,hPdeg,?_⟩
  intro x hx z hz hxz b hb
  by_cases hab : L.adj x b=false
  · have hno : ∀ a∈X,L.adj a b=false := by
      rcases huni b hb with h|h
      · exact Bool.noConfusion (hab.symm.trans (h x hx))
      · exact h
    have hX0 : L.deg X b=0 := by
      unfold Graph.deg
      have hh : X.filter (L.adj b)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        rw [L.symm b a,hno a ha]
        decide
      rw [hh]
      rfl
    have hne : x≠b := fun he => hnBX.2.2 b hb x hx he.symm
    have h13 := hh_degree_above_pair L hn hCF hFL (hXC hx) (hBC hb) (hout _ (hXC hx) _ (hBC hb) hne hab)
    have hbd : L.deg F b=3 := by
      have hh := deg_cut_two L hCF b
      have hh' := deg_cut_two L hsplit b
      have hc := clique_deg_eq L hBU hb
      have h13' := hreg b hb
      have h10 := hPdeg x hx
      omega
    have hsum : L.cross [x,b] F=11 := by
      rw [L.cross_cons,L.cross_cons,L.cross_nil_left,hbd]
      have h10 : L.deg F x=8 := hPdeg x hx
      rw [h10]
      decide
    exact hh_tight_pair_no_shared L hFn hFS hFL hne
      (fun hf=>hdis x (hXC hx) x hf rfl) (fun hf=>hdis b (hBC hb) b hf rfl)
      (hout _ (hXC hx) _ (hBC hb) hne hab) hsum z hz hxz
  · have hAll : ∀ a∈X,L.adj a b=true := by
      rcases huni b hb with h|h
      · exact h
      · exact False.elim (hab (h x hx))
    have hbx : X.filter (L.adj b)=X := by
      apply List.filter_eq_self.mpr
      exact fun a ha => (L.symm _ _).trans (hAll a ha)
    have hbd : L.deg X b=3 := by
      change (X.filter (L.adj b)).length=3
      rw [hbx,hPL]
    have hb0 : L.deg F b=0 := by
      have hh := deg_cut_two L hCF b
      have hh' := deg_cut_two L hsplit b
      have hc := clique_deg_eq L hBU hb
      have h13 := hreg b hb
      omega
    exact deg_zero_adj L hb0 hz

theorem hh_fixed_base {R B B' X' : List V} {v : V}
    (hB : Clique L B) (hBL : B.length=9) (hBR : B⊆R) (hv : v∈B)
    (hS : hh_CentreShape L R v B' X') :
    B~B' := by
  have hBC := clique_subset_closed L hB hBR hv
  have no (x : V) (hx : x∈B) : x∉X' := by
    intro hx'
    have hdeg := deg_mono L (x:=x) hB.1 hBC
    rw [clique_deg_eq L hB hx,hBL] at hdeg
    have hc := deg_cut_two L hS.split x
    have hd := hS.maxAttachment x hx'
    have hhigh := L.deg_lt_size hx'
    rw [hS.highSize] at hhigh
    omega
  have hBB : B⊆B' := fun x hx => (List.mem_append.mp (hS.split.symm.subset (hBC hx))).resolve_right (no x hx)
  apply (List.perm_ext_iff_of_nodup hB.1 hS.baseClique.1).mpr
  intro x
  constructor
  · exact fun hz => hBB hz
  · intro hx
    by_cases h : x∈B
    · exact h
    · have hsub : x::B⊆B' := fun y hy => (List.mem_cons.mp hy).elim (fun he => he.symm ▸ hx) (fun hz => hBB hz)
      have hlen := (List.nodup_cons.mpr ⟨h,hB.1⟩).length_le_of_subset hsub
      simp only [List.length_cons,hBL,hS.baseSize] at hlen
      omega

theorem hh_canonical_base_shape {R B B' X' : List V} {v : V} (hn : R.Nodup)
    (hB : Clique L B) (hBL : B.length=9) (hBR : B⊆R) (hv : v∈B)
    (hS : hh_CentreShape L R v B' X') : hh_CentreShape L R v B (tailAt L R B v) := by
  let C := L.closed R v
  let X := tailAt L R B v
  have hBC := clique_subset_closed L hB hBR hv
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hp := hh_fixed_base L hB hBL hBR hv hS
  have hsplit : B++X~C := (List.perm_append_comm : B++X~X++B).trans (diff_perm hCN hB.1 hBC)
  have hNX : X.Nodup := diff_nodup hCN
  have hXp : X~X' :=
    (List.perm_append_left_iff B').mp ((hp.append_right X).symm.trans (hsplit.trans hS.split.symm))
  have hCliqueX : Clique L X :=
    ⟨hNX,fun a ha b hb hne => hS.highClique.2 a (hXp.subset ha) b (hXp.subset hb) hne⟩
  refine ⟨hsplit,hB,hCliqueX,hBL,hXp.length_eq.trans hS.highSize,hv,
    fun z hz => hS.baseDegree _ (hp.subset hz),?_,?_,?_,?_⟩
  · intro b hb
    rcases hS.uniform _ (hp.subset hb) with h|h
    · exact Or.inl (fun x hx=>h x (hXp.subset hx))
    · exact Or.inr (fun x hx=>h x (hXp.subset hx))
  · intro x hx
    have hh := hS.maxAttachment x (hXp.subset hx)
    have hdeg := (hp.filter (L.adj x)).length_eq
    change L.deg B x=L.deg B' x at hdeg
    omega
  · exact fun x hx => hS.highExternalDegree x (hXp.subset hx)
  · exact fun x hx z hz he b hb=>hS.outsideSeparation x (hXp.subset hx) z hz he b (hp.subset hb)

theorem hh_tailAt_subset_of_meet {R B : List V} {b d : V} (hb : b∈B) (hd : d∈B)
    (hS : hh_CentreShape L R b B (tailAt L R B b))
    {x : V} (hxb : x∈tailAt L R B b) (hxd : x∈tailAt L R B d) :
    tailAt L R B b⊆tailAt L R B d := by
  have he := (mem_tailAt L hd).mp hxd
  have hall : ∀ y∈tailAt L R B b,L.adj y d=true := by
    rcases hS.uniform d hd with hh|hh
    · exact hh
    · exact Bool.noConfusion ((hh x hxb).symm.trans ((L.symm _ _).trans he.2.2))
  intro y hy
  have hy' := (mem_tailAt L hb).mp hy
  exact (mem_tailAt L hd).mpr ⟨hy'.1,hy'.2.1,(L.symm _ _).trans (hall y hy)⟩

theorem hh_tailAt_eq_of_meet {R B : List V} {b d : V} (hb : b∈B) (hd : d∈B)
    (hS : hh_CentreShape L R b B (tailAt L R B b))
    (hT : hh_CentreShape L R d B (tailAt L R B d))
    {x : V} (hx : x∈tailAt L R B b) (hy : x∈tailAt L R B d) :
    tailAt L R B b=tailAt L R B d := by
  have h1 := hh_tailAt_subset_of_meet L hb hd hS hx hy
  have h2 := hh_tailAt_subset_of_meet L hd hb hT hy hx
  exact tailAt_eq_of_membership L (fun _ => ⟨fun h=>h1 h,fun h=>h2 h⟩)

theorem hh_distinct_tails_anticomplete {R B : List V} {b d : V}
    (hb : b∈B) (hd : d∈B)
    (hS : hh_CentreShape L R b B (tailAt L R B b))
    (hT : hh_CentreShape L R d B (tailAt L R B d))
    (hne : tailAt L R B b≠tailAt L R B d) :
    (∀ x∈tailAt L R B b,x∉tailAt L R B d) ∧
      ∀ x∈tailAt L R B b,∀ y∈tailAt L R B d,L.adj x y=false := by
  have hdis : ∀ x∈tailAt L R B b,x∉tailAt L R B d :=
    fun x hx hy => hne (hh_tailAt_eq_of_meet L hb hd hS hT hx hy)
  refine ⟨hdis,?_⟩
  intro x hx y hy
  obtain ⟨hyR,hynB,hdAdj⟩ := (mem_tailAt L hd).mp hy
  have heny : y≠b := fun he => hynB (he.symm ▸ hb)
  have he : L.adj b y=false := by
    cases he : L.adj b y
    · rfl
    · exact False.elim (hdis y ((mem_tailAt L hb).mpr ⟨hyR,hynB,he⟩) hy)
  have hyout : y∈L.outside R [b] := by
    exact L.outside_mem.mpr ⟨hyR,by simpa using heny,by simpa using he⟩
  cases hxy : L.adj x y
  · rfl
  · exact Bool.noConfusion (hdAdj.symm.trans (hS.outsideSeparation x hx y hyout hxy d hd))

end EG617R10
#print axioms EG617R10.hh_saturated_six_bipartite
#print axioms EG617R10.hh_build_centre_shape
#print axioms EG617R10.hh_canonical_base_shape
#print axioms EG617R10.hh_distinct_tails_anticomplete
