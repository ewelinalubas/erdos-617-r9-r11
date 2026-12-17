import R10HHCenter
import Erdos617_R13_R16_Etap69

namespace EG617R10
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher
open EG617R14F41 EG617R14F27 EG617Residues EG617H66 EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (L : Graph V)

/- Numeric specializations of the graph charging and matching arguments
developed in Etap58 and the generic separator API in Etap69. -/
theorem hh_two_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=11) (hFL : F.length=30)
    (hmin : ∀ x∈C,10≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18) :
    L.edges2 R-L.edges2 F≥150 := by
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
  rw [hFL] at hA
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  rw [hFL] at hB
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L hN
  change (12 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (12 : Int)+(L.outside U B).length≤L.cross B F at hB
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB
  have hE := edges2_partition L (List.Perm.refl (A++B))
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2 hcd)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-12≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B)=_ at hE
  omega

theorem hh_three_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=29)
    (hmin : ∀ x∈C,11≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18) :
    L.edges2 R-L.edges2 F≥180 := by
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
  rw [hFL] at hA
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  rw [hFL] at hB
  have hD := outside_charge_general L hnUF hUFS (hdis D hDs) hDb
  rw [hFL] at hD
  have hABm : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U))
  have hADm : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U))
  have hBDm : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U))
  change (11 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (11 : Int)+(L.outside U B).length≤L.cross B F at hB
  change (11 : Int)+(L.outside U D).length≤L.cross D F at hD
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

theorem hh_three_pairs_saturated {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=29)
    (hmin : ∀ x∈C,11≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤18)
    (hEQ : L.edges2 R-L.edges2 F=180) :
    let U := [a,b,c,d,e,f]
    let W := diff C U
    L.cross [a,b] [c,d]=2 ∧ L.cross [a,b] [e,f]=2 ∧ L.cross [c,d] [e,f]=2 ∧
    L.cross [a,b] F=11 ∧ L.cross [c,d] F=11 ∧ L.cross [e,f] F=11 ∧
    (L.outside U [a,b]).length=0 ∧ (L.outside U [c,d]).length=0 ∧
    (L.outside U [e,f]).length=0 ∧ (∀ x∈W,L.deg R x=11) ∧ Clique L W := by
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
  rw [hFL] at hA
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  rw [hFL] at hB
  have hD := outside_charge_general L hnUF hUFS (hdis D hDs) hDb
  rw [hFL] at hD
  have hABm : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U))
  have hADm : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U))
  have hBDm : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U))
  change (11 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (11 : Int)+(L.outside U B).length≤L.cross B F at hB
  change (11 : Int)+(L.outside U D).length≤L.cross D F at hD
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
  have hAp : L.cross A F=11 := by omega
  have hBp : L.cross B F=11 := by omega
  have hDp : L.cross D F=11 := by omega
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
  have hWd := L.cross_ge_of_deg W R 11 (fun z hz => hmin z (hWC hz))
  have hWmax := L.cross_self_bound W
  have hWde : L.cross W R=(W.length : Int)*11 := by omega
  have hWe : L.edges2 W=(W.length : Int)*((W.length : Int)-1) := by omega
  have hWcl : Clique L W := by
    by_cases h : Clique L W
    · exact h
    · have h' := missing_one_ordered L h hWn
      omega
  exact ⟨hABd.1,hADd.1,hBDd.1,hAp,hBp,hDp,hO1,hO2,hO3,
    degree_sum_exact L hWn 11 (fun x hx => hmin x (hWC hx)) hWde,hWcl⟩

theorem hh_matching3_of_12 {C : List V} (hn : C.Nodup) (hL : C.length=12) (hb : L.Bound C 9)
    {v : V} (hv : v∈C) (hIso : ∀ x∈C,L.adj v x=false)
    (hE : 36≤L.edges2 C) : matching3_on L C := by
  apply Classical.byContradiction
  intro hn3
  have no11 (T : List V) (ht : T⊆C) (hind : L.Ind T)
      (hlen : T.length=C.length-1) : False := by
    have hh := hb T ht hind
    omega
  obtain ⟨a,b,c,d,hnU,hUC,hab,hcd⟩ :=
    disjoint_edges_if_no_large_independent L hn (by omega) no11 (by omega)
  let U := [a,b,c,d]
  let W := diff C U
  have hUn : U.Nodup := hnU
  have hUsub : U⊆C := hUC
  have hWC : W⊆C := diff_sub
  have hWn : W.Nodup := diff_nodup hn
  have hWdis (x : V) (hx : x∈W) : x∉U := (mem_diff.mp hx).2
  have hp := diff_perm hn hUn hUsub
  have hh := hp.length_eq
  have hWL : W.length=8 := by
    simp only [List.length_append,hL] at hh
    change W.length+4=12 at hh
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
  have ux : (L.cross [a,b] W≤7) ∧ (L.cross [c,d] W≤7) := by
    have h (x : V) (hx : x∈C) : L.adj x v=false := (L.symm _ _).trans (hIso x hx)
    have h1 := fork_upper_bound L hWn hvW (h a ha) (h b hb') notA
    have h2 := fork_upper_bound L hWn hvW (h c hc) (h d hd) notB
    rw [hWL] at h1 h2
    exact ⟨by omega,by omega⟩
  have hcross : L.cross U W≤9 := by
    change L.cross ([a,b]++[c,d]) W≤9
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

end EG617R10
#print axioms EG617R10.hh_two_pairs_charge
#print axioms EG617R10.hh_three_pairs_charge
#print axioms EG617R10.hh_three_pairs_saturated
#print axioms EG617R10.hh_matching3_of_12
