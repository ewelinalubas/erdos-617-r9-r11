import Erdos617_R13_R16_Etap83
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section FourMatching
variable {V : Type} [DecidableEq V] (L : Graph V)

def matching4_on (C : List V) : Prop :=
  ∃ a b d e f g x y : V, [a,b,d,e,f,g,x,y].Nodup ∧ [a,b,d,e,f,g,x,y]⊆C ∧
    L.adj a b=true ∧ L.adj d e=true ∧ L.adj f g=true ∧ L.adj x y=true

theorem matching3_of_15 {C : List V} (hn : C.Nodup) (hL : C.length=15) (hb : L.Bound C 11)
    {v : V} (hv : v∈C) (hIso : ∀ x∈C,L.adj v x=false)
    (hE : 66≤L.edges2 C) : matching3_on L C := by
  let T := C.erase v
  have hTS : T⊆C := List.erase_sublist.subset
  have hTL : T.length=14 := by rw [show T=C.erase v by rfl,List.length_erase_of_mem hv,hL]
  have hTn : T.Nodup := List.erase_sublist.nodup hn
  obtain ⟨w,hw,hm⟩ := Graph.argmin_list (L.deg C) T (by intro h; simp [h] at hTL)
  have hwC := hTS hw
  have hwv : w≠v := fun h=>hn.not_mem_erase (h ▸ hw)
  let A := C.erase w
  have hAS : A⊆C := List.erase_sublist.subset
  have hAn : A.Nodup := List.erase_sublist.nodup hn
  have hvA : v∈A := List.mem_erase_of_ne (Ne.symm hwv) |>.mpr hv
  have hAL : A.length=14 := by rw [show A=C.erase w by rfl,List.length_erase_of_mem hwC,hL]
  have hh := L.cross_ge_of_deg T C (L.deg C w) hm
  rw [hTL] at hh
  have hCross := L.cross_perm_left (List.perm_cons_erase hv) C
  rw [L.cross_cons] at hCross
  change L.edges2 C=(L.deg C v : Int)+L.cross T C at hCross
  have hd0 : L.deg C v=0 := by
    unfold Graph.deg
    rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro x hx
    simp [hIso x hx]
  have hloss := L.removed_vertex C A w (List.perm_cons_erase hwC).symm
  have hAE : 44≤L.edges2 A := by omega
  obtain ⟨a,b,d,e,f,g,hN,hS,hab,hde,hfg⟩ := matching3_of_14 L hAn hAL (L.bound_mono hb hAS)
    hvA (fun x hx=>hIso x (hAS hx)) hAE
  exact ⟨a,b,d,e,f,g,hN,fun _ hz=>hAS (hS hz),hab,hde,hfg⟩

theorem no_four_rich_pair_passive {C W : List V} {a b d e f g : V}
    (hN : [a,b,d,e,f,g].Nodup) (hU : [a,b,d,e,f,g]⊆C)
    (hWn : W.Nodup) (hW : W⊆C) (hWd : ∀ x∈W,x∉[a,b,d,e,f,g])
    (hng : ¬matching4_on L C) (hfg : L.adj f g=true)
    (ha : 3≤L.deg W a) (hd : 3≤L.deg W d) :
    L.adj b e=false := by
  cases hbe : L.adj b e
  · rfl
  · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<L.deg W a)
    obtain ⟨hxW,hax⟩:=List.mem_filter.mp hx
    have hex : ∃ y∈W.filter (L.adj d), y≠x := by
      apply Classical.byContradiction
      intro hno
      have hsub : W.filter (L.adj d)⊆[x] := by
        intro z hz
        by_cases he : z=x
        · simp [he]
        · exact False.elim (hno ⟨z,hz,he⟩)
      have hle := ((List.filter_sublist ..).nodup hWn : (W.filter (L.adj d)).Nodup).length_le_of_subset hsub
      change L.deg W d≤1 at hle
      omega
    obtain ⟨y,hy,hne⟩ := hex
    obtain ⟨hyW,hdy⟩:=List.mem_filter.mp hy
    have hx' := hWd x hxW
    have hy' := hWd y hyW
    simp at hN hx' hy'
    have hN8 : [a,x,d,y,b,e,f,g].Nodup := by simp; grind
    exact False.elim (hng ⟨a,x,d,y,b,e,f,g,hN8,
      by simp [hU (by simp : a∈[a,b,d,e,f,g]),hU (by simp : b∈[a,b,d,e,f,g]),
        hU (by simp : d∈[a,b,d,e,f,g]),hU (by simp : e∈[a,b,d,e,f,g]),
        hU (by simp : f∈[a,b,d,e,f,g]),hU (by simp : g∈[a,b,d,e,f,g]),hW hxW,hW hyW],
      hax,hdy,hbe,hfg⟩)

end FourMatching
#print axioms matching3_of_15
#print axioms no_four_rich_pair_passive

section FourMatchingProof
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem matching4_of_15 {C : List V} (hn : C.Nodup) (hL : C.length=15) (hb : L.Bound C 11)
    {v : V} (hv : v∈C) (hIso : ∀ x∈C,L.adj v x=false)
    (hE : 66≤L.edges2 C) : matching4_on L C := by
  apply Classical.byContradiction
  intro hNo
  obtain ⟨a,b,d,e,f,g,hN,hUC,hab,hde,hfg⟩:=matching3_of_15 L hn hL hb hv hIso hE
  let U := [a,b,d,e,f,g]
  let W := diff C U
  have hnU : U.Nodup := hN
  have hUS : U⊆C := hUC
  have hWn : W.Nodup := diff_nodup hn
  have hWC : W⊆C := diff_sub
  have hWd (x : V) (hx : x∈W) : x∉U := (mem_diff.mp hx).2
  have hPW := diff_perm hn hnU hUS
  have hWL := hPW.length_eq
  have hW9 : W.length=9 := by
    simp only [List.length_append,hL] at hWL
    change W.length+6=15 at hWL
    omega
  have hvW : v∈W := by
    refine mem_diff.mpr ⟨hv,?_⟩
    intro ht
    simp [U] at ht
    have old {x y : V} (hx : x∈U) (hy : y∈U) (hxy : L.adj x y=true) : v≠x ∧ v≠y := by
      exact ⟨fun h=>by subst x; rw [hIso y (hUS hy)] at hxy; contradiction,
        fun h=>by subst y; rw [L.symm,hIso x (hUS hx)] at hxy; contradiction⟩
    have h1 := old (by simp [U]) (by simp [U]) hab
    have h2 := old (by simp [U]) (by simp [U]) hde
    have h3 := old (by simp [U]) (by simp [U]) hfg
    grind
  have hN0 := hN
  simp at hN0
  have noFork {a b d e f g : V}
      (hP : [a,b,d,e,f,g]~U) (hde : L.adj d e=true) (hfg : L.adj f g=true) :
      ∀ x∈W,∀ y∈W,L.adj a x=true → L.adj b y=true → x=y := by
    intro x hx y hy hax hby
    by_cases hxy : x=y
    · exact hxy
    · exfalso
      have hh := hP.nodup_iff.mpr hnU
      have hx' : x∉[a,b,d,e,f,g] := fun hz=>hWd x hx (hP.subset hz)
      have hy' : y∉[a,b,d,e,f,g] := fun hz=>hWd y hy (hP.subset hz)
      let H := [a,x,b,y,d,e,f,g]
      have hHN : H.Nodup := by simp [H] at *; grind
      have hHS : H⊆C := by
        have hSub : [a,b,d,e,f,g]⊆C := fun _ hz=>hUS (hP.subset hz)
        intro z hz
        simp [H] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact hSub (by simp)
        · exact hWC hx
        · exact hSub (by simp)
        · exact hWC hy
        · exact hSub (by simp)
        · exact hSub (by simp)
        · exact hSub (by simp)
        · exact hSub (by simp)
      exact hNo ⟨a,x,b,y,d,e,f,g,hHN,hHS,hax,hby,hde,hfg⟩
  have hIW : L.Ind W := by
    refine ⟨hWn,?_⟩
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hx' := hWd x hx
      have hy' := hWd y hy
      have hne : x≠y := fun h=>by subst y; rw [L.loopless] at hxy; contradiction
      simp [U] at hx' hy'
      exact False.elim (hNo ⟨a,b,d,e,f,g,x,y,by simp; grind,
        by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact hUS (by simp [U])
        · exact hUS (by simp [U])
        · exact hUS (by simp [U])
        · exact hUS (by simp [U])
        · exact hUS (by simp [U])
        · exact hUS (by simp [U])
        · exact hWC hx
        · exact hWC hy,
        hab,hde,hfg,hxy⟩)
  have orient {p q : V} (h : L.adj p q=true)
      (hc : ∀ x∈W,∀ y∈W,L.adj p x=true → L.adj q y=true → x=y) :
      ∃ x y, ([x,y] : List V)~[p,q] ∧ L.adj x y=true ∧
        (3≤L.cross [x,y] W → 3≤L.deg W x ∧ L.deg W y=0) := by
    by_cases hr : 3≤L.cross [p,q] W
    · rcases fork_active L hWn hc hr with hh|hh
      · exact ⟨p,q,List.Perm.refl _,h,fun _=>hh⟩
      · exact ⟨q,p,List.Perm.swap ..,(L.symm _ _).trans h,fun _=>hh⟩
    · exact ⟨p,q,List.Perm.refl _,h,fun h=>False.elim (hr h)⟩
  have reorder {A : List V} (hA : A.Nodup) (he : ∀ x, x∈A ↔ x∈U) : A~U :=
    (List.perm_ext_iff_of_nodup hA hnU).mpr he
  have h1 := noFork (List.Perm.refl U) hde hfg
  have h2 := noFork (reorder (A:=[d,e,a,b,f,g]) (by simp; grind) (by intro x; simp [U]; grind)) hab hfg
  have h3 := noFork (reorder (A:=[f,g,a,b,d,e]) (by simp; grind) (by intro x; simp [U]; grind)) hab hde
  obtain ⟨p,q,hpq,hpqE,hr1⟩ := orient hab h1
  obtain ⟨j,k,hjk,hjkE,hr2⟩ := orient hde h2
  obtain ⟨m,n,hmn,hmnE,hr3⟩ := orient hfg h3
  have hP : [p,q,j,k,m,n]~U := (hpq.append hjk).append hmn
  have hPn := hP.nodup_iff.mpr hnU
  have hPsub : [p,q,j,k,m,n]⊆C := fun _ hz=>hUS (hP.subset hz)
  have hPnd := hPn
  simp at hPnd
  have low {x y : V} (hX : x∈U) (hY : y∈U)
      (hc : ∀ u∈W,∀ z∈W,L.adj x u=true → L.adj y z=true → u=z) :
      L.cross [x,y] W≤8 := by
    have hh := fork_upper_bound L hWn hvW ((L.symm _ _).trans (hIso x (hUS hX)))
      ((L.symm _ _).trans (hIso y (hUS hY))) hc
    rw [hW9] at hh
    omega
  have l1 := low (by simp [U] : a∈U) (by simp [U] : b∈U) h1
  have l2 := low (by simp [U] : d∈U) (by simp [U] : e∈U) h2
  have l3 := low (by simp [U] : f∈U) (by simp [U] : g∈U) h3
  rw [←L.cross_perm_left hpq W] at l1
  rw [←L.cross_perm_left hjk W] at l2
  rw [←L.cross_perm_left hmn W] at l3
  have d1 (h : 3≤L.cross [p,q] W) := hr1 h
  have d2 (h : 3≤L.cross [j,k] W) := hr2 h
  have d3 (h : 3≤L.cross [m,n] W) := hr3 h
  have p12 (h1 : 3≤L.cross [p,q] W) (h2 : 3≤L.cross [j,k] W) : L.adj q k=false :=
    no_four_rich_pair_passive L hPn hPsub hWn hWC (fun x hx hz=>hWd x hx (hP.subset hz)) hNo hmnE
      (d1 h1).1 (d2 h2).1
  have p13 (h1 : 3≤L.cross [p,q] W) (h3 : 3≤L.cross [m,n] W) : L.adj q n=false := by
    have hp' : [p,q,m,n,j,k]~U := reorder (by simp; grind)
      (fun x=>by rw [←hP.mem_iff]; simp; grind)
    exact no_four_rich_pair_passive L (hp'.nodup_iff.mpr hnU) (fun _ hx=>hUS (hp'.subset hx))
      hWn hWC (fun x hx hz=>hWd x hx (hp'.subset hz)) hNo hjkE (d1 h1).1 (d3 h3).1
  have p23 (h2 : 3≤L.cross [j,k] W) (h3 : 3≤L.cross [m,n] W) : L.adj k n=false := by
    have hp' : [j,k,m,n,p,q]~U := reorder (by simp; grind)
      (fun x=>by rw [←hP.mem_iff]; simp; grind)
    exact no_four_rich_pair_passive L (hp'.nodup_iff.mpr hnU) (fun _ hx=>hUS (hp'.subset hx))
      hWn hWC (fun x hx hz=>hWd x hx (hp'.subset hz)) hNo hpqE (d2 h2).1 (d3 h3).1
  have hAll : ¬(3≤L.cross [p,q] W ∧ 3≤L.cross [j,k] W ∧ 3≤L.cross [m,n] W) := by
    intro ⟨h1,h2,h3⟩
    have hql : q∉W := fun h=>hWd q h (hP.subset (by simp))
    have hkl : k∉W := fun h=>hWd k h (hP.subset (by simp))
    have hnl : n∉W := fun h=>hWd n h (hP.subset (by simp))
    have hI0 := L.ind_cons (v:=n) hIW hnl (fun x hx=>deg_zero_adj L (d3 h3).2 hx)
    have hI1 := L.ind_cons (v:=k) hI0 (by simp [hkl]; grind)
      (fun x hx=>(List.mem_cons.mp hx).elim (fun h=>h.symm ▸ p23 h2 h3) (deg_zero_adj L (d2 h2).2))
    have hI2 := L.ind_cons (v:=q) hI1 (by simp [hql]; grind)
      (fun x hx=>(List.mem_cons.mp hx).elim (fun h=>h.symm ▸ p12 h1 h2) (fun hx=>
        (List.mem_cons.mp hx).elim (fun h=>h.symm ▸ p13 h1 h3) (deg_zero_adj L (d1 h1).2)))
    have hh := hb _ (by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl|hx
      · exact hPsub (by simp)
      · exact hPsub (by simp)
      · exact hPsub (by simp)
      · exact hWC hx) hI2
    simp [hW9] at hh
  have hcross := L.cross_perm_left hP W
  change L.cross ([p,q]++[j,k]++[m,n]) W=L.cross U W at hcross
  simp only [L.cross_append_left] at hcross
  have hW0 := edges2_ind L hIW
  have hpart := edges2_partition L (List.perm_append_comm.trans hPW : U++W~C)
  rw [hW0] at hpart
  have hUhi := L.cross_self_bound U
  change L.edges2 U≤30 at hUhi
  have hrich : (3≤L.cross [p,q] W ∧ 3≤L.cross [j,k] W) ∨
      (3≤L.cross [p,q] W ∧ 3≤L.cross [m,n] W) ∨
      (3≤L.cross [j,k] W ∧ 3≤L.cross [m,n] W) := by omega
  have hmiss {x y : V} (hx : x∈U) (hy : y∈U) (hne : x≠y) (hf : L.adj x y=false) : L.edges2 U≤28 := by
    let B := [x,y]
    have hnB := (ind_pair L hne hf).1
    have hBU : B⊆U := by simp [B,hx,hy]
    have hOppMin := EG617Critical.edges2_mono (opposite L) hnB hnU hBU
    have hOppE : (opposite L).edges2 B=2 := by simp [B,Graph.edges2,Graph.cross,Graph.deg,opposite,hne,hf,
      Ne.symm hne,(L.symm y x).trans hf]
    have hC := complement_edges L hnU
    change L.edges2 U+(opposite L).edges2 U=30 at hC
    change (opposite L).edges2 B≤(opposite L).edges2 U at hOppMin
    omega
  have h28 : L.edges2 U≤28 := by
    rcases hrich with ⟨h1,h2⟩|⟨h1,h3⟩|⟨h2,h3⟩
    · exact hmiss (hP.subset (by simp)) (hP.subset (by simp)) (by grind) (p12 h1 h2)
    · exact hmiss (hP.subset (by simp)) (hP.subset (by simp)) (by grind) (p13 h1 h3)
    · exact hmiss (hP.subset (by simp)) (hP.subset (by simp)) (by grind) (p23 h2 h3)
  have hhi : L.cross U W≤18 := by omega
  omega

end FourMatchingProof
#print axioms matching4_of_15

section FDChargeFour
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem fd_four_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=15) {q : Nat}
    (hmin : ∀ x∈C,14≤L.deg R x)
    {a b c d e f g h : V} (hN : [a,b,c,d,e,f,g,h].Nodup) (hU : [a,b,c,d,e,f,g,h]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false) (hgh : L.adj g h=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.edges2 R-L.edges2 F≥178+8*((F.length : Int)-q) := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  let E := [g,h]
  let U := A++B++D++E
  have hUC : U⊆C := hU
  have hUn : U.Nodup := hN
  have hneq := hN
  simp at hneq
  have hNCF := List.nodup_append.mp (hCF.nodup_iff.mpr hR)
  have hnUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,hNCF.2.1,fun x hx y hy => hNCF.2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun _ hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hsA : A⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnA : a≠b := by grind
  have hnAf : ∀ z∈F,z∉A := fun z hz hz'=>hNCF.2.2 z (hsA hz') z hz rfl
  have hA := outside_charge_general L hnUF hUFS hnAf
    (hout a (hsA (by simp [A])) b (hsA (by simp [A])) hnA hab)
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  have hsB : B⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnB : c≠d := by grind
  have hnBf : ∀ z∈F,z∉B := fun z hz hz'=>hNCF.2.2 z (hsB hz') z hz rfl
  have hB := outside_charge_general L hnUF hUFS hnBf
    (hout c (hsB (by simp [B])) d (hsB (by simp [B])) hnB hcd)
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  have hsD : D⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnD : e≠f := by grind
  have hnDf : ∀ z∈F,z∉D := fun z hz hz'=>hNCF.2.2 z (hsD hz') z hz rfl
  have hD := outside_charge_general L hnUF hUFS hnDf
    (hout e (hsD (by simp [D])) f (hsD (by simp [D])) hnD hef)
  change ((F.length : Int)-q)+(L.outside U D).length≤L.cross D F at hD
  have hsE : E⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnE : g≠h := by grind
  have hnEf : ∀ z∈F,z∉E := fun z hz hz'=>hNCF.2.2 z (hsE hz') z hz rfl
  have hE := outside_charge_general L hnUF hUFS hnEf
    (hout g (hsE (by simp [E])) h (hsE (by simp [E])) hnE hgh)
  change ((F.length : Int)-q)+(L.outside U E).length≤L.cross E F at hE
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.cons h (List.Sublist.slnil)))))))) : [a,b,c,d]<+U))
  have hAD : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons_cons e (List.Sublist.cons_cons f (List.Sublist.cons g (List.Sublist.cons h (List.Sublist.slnil)))))))) : [a,b,e,f]<+U))
  have hAE : 2≤L.cross A E+(L.outside A E).length+(L.outside E A).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons_cons g (List.Sublist.cons_cons h (List.Sublist.slnil)))))))) : [a,b,g,h]<+U))
  have hBD : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons_cons e (List.Sublist.cons_cons f (List.Sublist.cons g (List.Sublist.cons h (List.Sublist.slnil)))))))) : [c,d,e,f]<+U))
  have hBE : 2≤L.cross B E+(L.outside B E).length+(L.outside E B).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons_cons g (List.Sublist.cons_cons h (List.Sublist.slnil)))))))) : [c,d,g,h]<+U))
  have hDE : 2≤L.cross D E+(L.outside D E).length+(L.outside E D).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons_cons e (List.Sublist.cons_cons f (List.Sublist.cons_cons g (List.Sublist.cons_cons h (List.Sublist.slnil)))))))) : [e,f,g,h]<+U))
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB hD hE
  have hABDE := edges2_partition L (List.Perm.refl U)
  change L.edges2 U=L.edges2 (A++B++D)+L.edges2 E+2*L.cross (A++B++D) E at hABDE
  have hABD := EG617Critical.edges2_three_parts L A B D
  rw [edges2_ind L (ind_pair L hnE hgh)] at hABDE
  rw [edges2_ind L (ind_pair L hnA hab),edges2_ind L (ind_pair L hnB hcd),edges2_ind L (ind_pair L hnD hef)] at hABD
  simp only [Graph.cross_append_left] at hABDE
  have hcut := cut_cost L hCF hNCF.1 hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-56≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B++D)=_ at hABD
  change L.edges2 (A++B++D++E)=_ at hABDE
  omega

end FDChargeFour
#print axioms fd_four_pairs_charge

section FD15
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem fd_matching_15 {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hK : NoRed12 G ((colorGraph c hs i).closed R v)) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=14) :
    matching4_on (opposite G) ((colorGraph c hs i).closed R v) := by
  let L := G
  let C := L.closed R v
  have hc : C.length=15 := by
    change L.deg R v=14 at hvdeg
    change (L.closed R v).length=15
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
  change L.edges2 C≤144 at hCap
  have hComp := complement_edges L hcN
  rw [hc] at hComp
  have hE : 66≤(opposite L).edges2 C := by omega
  exact matching4_of_15 (opposite L) hcN hc hBC hvC hIso hE



include hb in
theorem fd_q15 {S : List (Fin 145)} (hn : S.Nodup)
    {v : Fin 145} (hv : v∈S) (hvD : (colorGraph c hs i).deg S v=14)
    (hm : ∀ x∈S,14≤(colorGraph c hs i).deg S x)
    (hK : NoRed12 G S) :
    let C := (colorGraph c hs i).closed S v
    let F := (colorGraph c hs i).outside S [v]
    278≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F ∨ ShortPair G S C 27 := by
  let L := G
  let C := L.closed S v
  let F := L.outside S [v]
  have hCF : C++F~S := L.closed_perm S v
  have hL : C.length=15 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCS : C⊆S := (List.filter_sublist ..).subset
  by_cases h : ShortPair L S C 27
  · exact Or.inr h
  · apply Or.inl
    obtain ⟨a,b,d,e,f,g,x,y,hu,huC,hab,hde,hfg,hxy⟩ :=
      fd_matching_15 hs hb i hn (fun T hs' ht hl=>hK T (fun _ hz=>hCS (hs' hz)) ht hl) hv hvD
    have hne := (opp_split L hab).1
    have ha : a∈C := huC (by simp)
    have hb' : b∈C := huC (by simp)
    have hS : 28≤S.length := by
      have hh : ¬S.length≤(L.outside S [a,b]).length+27 :=
        fun he=>h ⟨a,ha,b,hb',hne,(opp_split L hab).2,he⟩
      omega
    have he := fd_four_pairs_charge L hn hCF hL (fun x hx=>hm x (hCS hx)) hu huC
      (opp_split L hab).2 (opp_split L hde).2 (opp_split L hfg).2 (opp_split L hxy).2
      (pack35_no_short_pair_bound hs i h)
    have hlen := hCF.length_eq
    simp only [List.length_append,hL] at hlen
    change 278≤L.edges2 S-L.edges2 F
    omega

end FD15
#print axioms fd_q15
end EG617R12Parent
