import LeanR56Shape

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues
open EG617SmallShared EG617R12Parent EG617R15Sharp
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section Change
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}
theorem r56_fdone_change_centre {R C F X B P : List V} (hn : R.Nodup) (hCF : C++F~R)
    (hShape : r56_FDOneShape L r R C F X B P) {y : V} (hy : y∈P) :
    let T := F.filter (L.adj y)
    T.length=2 ∧ L.deg R y=r ∧ L.closed R y~B++T := by
  let T := F.filter (L.adj y)
  obtain ⟨hXB,_,_,_,hBcl,hPS,_,_,hLink,_,hBdeg⟩:=hShape
  have hyB := hPS hy
  have hP : (X++B)++F~R := (hXB.append_right _).trans hCF
  have hN := List.nodup_append.mp (hP.nodup_iff.mpr hn)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
  have hNd : (B++T).Nodup := List.nodup_append.mpr
    ⟨hBcl.1,hTn,fun x hx z hz=>hN.2.2 x (List.mem_append_right _ hx) z (List.mem_filter.mp hz).1⟩
  have hC : L.closed R y~B++T := by
    apply (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn) hNd).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxR,hxadj⟩ := List.mem_filter.mp hx
      rcases List.mem_append.mp (hP.symm.subset hxR) with hx|hx
      · rcases List.mem_append.mp hx with hxX|hxB
        · exfalso
          have hnx : x≠y := (List.nodup_append.mp hN.1).2.2 x hxX y hyB
          have he : L.adj y x=false := (L.symm _ _).trans ((hLink x hxX y hyB).mpr hy)
          simp [hnx,he] at hxadj
        · exact List.mem_append_left _ hxB
      · have hnx : x≠y := fun e=>hN.2.2 y (List.mem_append_right _ hyB) x hx e.symm
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,by simpa [hnx] using hxadj⟩)
    · intro hx
      apply List.mem_filter.mpr
      rcases List.mem_append.mp hx with hxB|hxT
      · refine ⟨hP.subset (List.mem_append_left _ (List.mem_append_right _ hxB)),?_⟩
        by_cases e : x=y
        · simp [e]
        · simp [hBcl.2 y hyB x hxB (Ne.symm e)]
      · obtain ⟨hxF,hxy⟩:=List.mem_filter.mp hxT
        exact ⟨hP.subset (List.mem_append_right _ hxF),by simp [hxy]⟩
  have hDeg := hBdeg y hyB
  have hTF : T.length=2 := by change L.deg F y=2; simpa [hy] using hDeg.2
  exact ⟨hTF,hDeg.1,hC⟩

theorem r56_fdone_new_high_side {R C F X B P B₀ T : List V} (hn : R.Nodup) (hCF : C++F~R)
    (hShape : r56_FDOneShape L r R C F X B P) (hC : C~B₀++T)
    (hB₀ : Clique L B₀) (hT2 : T.length=2) :
    X~T ∧ B~B₀ := by
  obtain ⟨hXB,hX2,hB11',_,hB,hPB,hPn,hP6,hLink,_,_⟩:=hShape
  have hCn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hN := List.nodup_append.mp (hXB.nodup_iff.mpr hCn)
  have hN' := List.nodup_append.mp (hC.nodup_iff.mp hCn)
  have hXT : X⊆T := by
    intro x hxX
    have hxC := hXB.subset (List.mem_append_left _ hxX)
    rcases List.mem_append.mp (hC.subset hxC) with hxB₀|hxT
    · exfalso
      have hPT : P⊆T := by
        intro z hz
        have hzB := hPB hz
        have hzC := hXB.subset (List.mem_append_right _ hzB)
        rcases List.mem_append.mp (hC.subset hzC) with hzB₀|hzT
        · have hzN : x≠z := hN.2.2 x hxX z hzB
          have hf := (hLink x hxX z hzB).mpr hz
          rw [hB₀.2 x hxB₀ z hzB₀ hzN] at hf
          contradiction
        · exact hzT
      have hh := hPn.length_le_of_subset hPT
      omega
    · exact hxT
  have hTX := subset_of_equal_size hN.1 hN'.2.1 hXT (by omega)
  have hp := (List.perm_ext_iff_of_nodup hN.1 hN'.2.1).mpr (fun _=>⟨fun h=>hXT h,fun h=>hTX h⟩)
  have hperm := (hp.symm.append_right B).trans (hXB.trans hC)
  have hh : T++B~T++B₀ := hperm.trans List.perm_append_comm
  exact ⟨hp,List.perm_append_left_iff _ |>.mp hh⟩


theorem r56_fdone_cross_block (hr : 10≤r) {R C F X B P : List V} (h : r56_FDOneShape L r R C F X B P) :
    L.cross X B=2*((r : Int)-1-(P.length : Int)) := by
  obtain ⟨_,hXL,hBL,hXc,hBc,hPB,hPn,_,hLink,_,_⟩:=h
  have hdeg (x : V) (hx : x∈X) : L.deg B x=B.length-P.length := by
    have eq : B.filter (fun y=> !L.adj x y)=B.filter P.contains := by
      apply List.filter_congr
      intro y hy
      have hh := hLink x hx y hy
      cases he : L.adj x y <;> simp [he] at hh ⊢
      · exact hh
      · exact hh
    have hlen : (B.filter P.contains).length=P.length := by
      have hp := List.perm_ext_iff_of_nodup (show (B.filter P.contains).Nodup from (List.filter_sublist ..).nodup hBc.1) hPn
      exact (hp.mpr (by intro x; simp; exact fun h=>hPB h)).length_eq
    have hpart := (List.filter_append_perm (L.adj x) B).length_eq
    rw [List.length_append,eq,hlen] at hpart
    change L.deg B x+P.length=B.length at hpart
    omega
  have h1 := L.cross_ge_of_deg X B (B.length-P.length) (fun x hx=>Nat.le_of_eq (hdeg x hx).symm)
  have h2 := L.cross_le_of_deg X B (B.length-P.length) (fun x hx=>Nat.le_of_eq (hdeg x hx))
  have hh := hPn.length_le_of_subset hPB
  rw [hXL] at h1 h2
  rw [hBL] at hh h1 h2
  omega



end Change

section PairCost
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem r56_fdone_second_shape_pair_cost {r : Nat} (hr : r=11) {R C F X B P C' F' X' B' P' : List V}
    (hn : R.Nodup) (order : R.length=56) (ht : Tur L r R) (hCF : C++F~R)
    (_hmin : ∀ x∈R,r≤L.deg R x)
    (h : r56_FDOneShape L r R C F X B P) (h' : r56_FDOneShape L r R C' F' X' B' P')
    {x y : V} (hx : x∈X) (hy : y∈P)
    (hX' : X'~F.filter (L.adj y)) (hB' : B'~B)
    (houtside : ∀ a∈C,∀ b∈C,a≠b → L.adj a b=false → (L.outside R [a,b]).length≤R.length-(2*r+1))
    (hmore : ∀ z∈F, L.adj x z=true → r+1≤L.deg R z) :
    let Z := L.outside R [x,y]
    let D := diff R Z
    fdU r*(D.length : Int)-2*fdW r+16≤L.edges2 R-L.edges2 Z := by
  let Z := L.outside R [x,y]
  let D := diff R Z
  let U := F.filter (L.adj x)
  let T := F.filter (L.adj y)
  let Vv := X++U++T
  let W := B++Vv
  have hr' : 10≤r := by omega
  have hc := r56_fdone_cross_block L hr' h
  have hc' := r56_fdone_cross_block L hr' h'
  obtain ⟨hXB,hXL,hBL,hXc,hBc,hPB,hPN,hP6,hLink,hXdeg,hBdeg⟩:=h
  obtain ⟨_,hXL',hBL',_,_,hPB',hPN',hP6',_,hXdeg',_⟩:=h'
  have hP := (hXB.append_right F).trans hCF
  have hnP := List.nodup_append.mp (hP.nodup_iff.mpr hn)
  have hnXB := List.nodup_append.mp hnP.1
  have hFn := hnP.2.1
  have hFS : F⊆R := fun _ hz=>hP.subset (List.mem_append_right _ hz)
  have hXS : X⊆C := fun _ hz=>hXB.subset (List.mem_append_left _ hz)
  have hBS : B⊆C := fun _ hz=>hXB.subset (List.mem_append_right _ hz)
  have hyB := hPB hy
  have hxC := hXS hx
  have hxy : x≠y := hnXB.2.2 x hx y hyB
  have hxF : x∉F := fun hz=>hnP.2.2 x (List.mem_append_left _ hx) x hz rfl
  have hyF : y∉F := fun hz=>hnP.2.2 y (List.mem_append_right _ hyB) y hz rfl
  have hUL : U.length=r-2 := (hXdeg x hx).1
  have hTL : T.length=2 := by change L.deg F y=2; simpa [hy] using (hBdeg y hyB).2
  have hxOut : L.adj x y=false := (hLink x hx y hyB).mpr hy
  have hC13 := hXB.length_eq
  simp only [List.length_append,hXL,hBL] at hC13
  have hLen := hCF.length_eq
  simp only [List.length_append] at hLen
  have hR24 : 2*r+1≤R.length := by omega
  have hFL : F.length=(R.length-(2*r+1))+r := by omega
  have hNone (z : V) (hz : z∈B) (w : V) (hw : w∈U) : L.adj z w=false := by
    have ⟨hwF,hxw⟩:=List.mem_filter.mp hw
    by_cases hzp : z∈P
    · have hxz : x≠z := hnXB.2.2 x hx z hz
      have hzF : z∉F := fun ht=>hnP.2.2 z (List.mem_append_right _ hz) z ht rfl
      have hxz' : L.adj x z=false := (hLink x hx z hz).mpr hzp
      have hout : (L.outside R [x,z]).length≤R.length-(2*r+1) := houtside x hxC z (hBS hz) hxz hxz'
      have hCross : L.cross [x,z] F=(r : Int) := by
        have h1 := (hXdeg x hx).1
        have h2 := (hBdeg z hz).2
        simp [hzp] at h2
        change L.deg F x=r-2 at h1
        change L.deg F z=2 at h2
        simp only [L.cross_cons,L.cross_nil_left]
        omega
      exact fdone_pair_no_shared L hFn hFS hFL hxz hxF hzF hout hCross w hwF hxw
    · have h0 := (hBdeg z hz).2
      simp [hzp] at h0
      exact deg_zero L h0 hwF
  have hUS : U⊆F := (List.filter_sublist ..).subset
  have hTS : T⊆F := (List.filter_sublist ..).subset
  have hUTn : (U++T).Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup hFn,(List.filter_sublist ..).nodup hFn,?_⟩
    intro w hw z hz he
    subst z
    have hF := hNone y hyB w hw
    rw [(List.mem_filter.mp hz).2] at hF
    contradiction
  have hCV : (B++X)++F~R := (List.perm_append_comm.append_right _).trans hP
  have hCB : (B++X).Nodup := (List.nodup_append.mp (hCV.nodup_iff.mpr hn)).1
  have hWn : W.Nodup := by
    have hNF := List.nodup_append.mp (hCV.nodup_iff.mpr hn)
    have h' : ((B++X)++(U++T)).Nodup := List.nodup_append.mpr
      ⟨hCB,hUTn,fun z hz w hw=>hNF.2.2 z hz w ((List.mem_append.mp hw).elim (fun h=>hUS h) (fun h=>hTS h))⟩
    simpa [W,Vv,List.append_assoc] using h'
  have hZR : Z⊆R := fun _ hz=>(L.outside_mem.mp hz).1
  have hZn : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hZD : D++Z~R := diff_perm hn hZn hZR
  have hDn : D.Nodup := diff_nodup hn
  have hDC : ∀ z, z∈D ↔ z∈W := by
    intro z
    have hmiss : z∈Z ↔ z∈R ∧ z≠x ∧ z≠y ∧ L.adj x z=false ∧ L.adj y z=false := by
      unfold Z Graph.outside
      simp only [List.mem_filter,List.contains_eq_mem,List.mem_cons,List.mem_nil_iff,or_false,
        List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true]
      grind
    have hMemR : z∈R ↔ z∈X ∨ z∈B ∨ z∈F := by
      rw [←hP.mem_iff]
      simp only [List.mem_append]
      grind
    have hMemW : z∈W ↔ z∈B ∨ z∈X ∨ z∈U ∨ z∈T := by
      simp only [W,Vv,List.mem_append]
      grind
    have wC : z∈X ∨ z∈B → z∉Z := by
      intro hz
      rcases hz with hz|hz
      · intro hZ
        have hZ' := hmiss.mp hZ
        have ha := hXc.2 x hx z hz (Ne.symm hZ'.2.1)
        rw [ha] at hZ'
        exact Bool.noConfusion hZ'.2.2.2.1
      · intro hZ
        have hZ' := hmiss.mp hZ
        have ha := hBc.2 y hyB z hz (Ne.symm hZ'.2.2.1)
        rw [ha] at hZ'
        exact Bool.noConfusion hZ'.2.2.2.2
    have fNo (hz : z∈F) : z≠x ∧ z≠y := ⟨fun h=>hxF (h ▸ hz),fun h=>hyF (h ▸ hz)⟩
    rw [mem_diff,hMemW]
    constructor
    · intro ⟨hr,hz⟩
      rcases hMemR.mp hr with hx'|hb'|hf'
      · exact Or.inr (Or.inl hx')
      · exact Or.inl hb'
      · have hd := fNo hf'
        cases h1 : L.adj x z <;> cases h2 : L.adj y z
        · exact False.elim (hz (hmiss.mpr ⟨hr,hd.1,hd.2,h1,h2⟩))
        · exact Or.inr (Or.inr (Or.inr (List.mem_filter.mpr ⟨hf',h2⟩)))
        · exact Or.inr (Or.inr (Or.inl (List.mem_filter.mpr ⟨hf',h1⟩)))
        · exact Or.inr (Or.inr (Or.inl (List.mem_filter.mpr ⟨hf',h1⟩)))
    · intro he
      rcases he with hb'|hx'|hu|ht
      · exact ⟨hMemR.mpr (Or.inr (Or.inl hb')),wC (Or.inr hb')⟩
      · exact ⟨hMemR.mpr (Or.inl hx'),wC (Or.inl hx')⟩
      · obtain ⟨hf,ha⟩ := List.mem_filter.mp hu
        exact ⟨hFS hf,fun hz=>by have hh:=(hmiss.mp hz).2.2.2.1; rw [ha] at hh; contradiction⟩
      · obtain ⟨hf,ha⟩ := List.mem_filter.mp ht
        exact ⟨hFS hf,fun hz=>by have hh:=(hmiss.mp hz).2.2.2.2; rw [ha] at hh; contradiction⟩
  have hDW : D~W := (List.perm_ext_iff_of_nodup hDn hWn).mpr hDC
  have hWV : B++Vv~D := hDW.symm
  have hWL : W.length=2*r+1 := by simp [W,Vv,hBL,hXL,hUL,hTL]; omega
  have hDL := hDW.length_eq.trans hWL
  have hVn : Vv.Nodup := (List.nodup_append.mp hWn).2.1
  have hVL : Vv.length=r+2 := by simp [Vv,hXL,hUL,hTL]; omega
  have hDR : D⊆R := diff_sub
  have hWS : W⊆R := fun _ hz=>hDR (hDW.symm.subset hz)
  have hVS : Vv⊆R := fun _ hz=>hWS (List.mem_append_right _ hz)
  have hCap := ht Vv hVS hVn 1
  rw [hVL] at hCap
  have hVcap : L.edges2 Vv≤(r : Int)*(r-1)+6 := by
    rw [hr] at hCap ⊢ <;> omega
  have hBeq := clique_edge_formula L hBc
  rw [hBL] at hBeq
  have hBT := L.cross_perm_left hX' B
  change L.cross X' B=L.cross T B at hBT
  have hBB := L.cross_perm_left hB' X'
  rw [L.cross_sym B' X',L.cross_sym B X'] at hBB
  have hcT : L.cross T B=2*((r : Int)-1-(P'.length : Int)) := by
    change L.cross X' B'=2*((r : Int)-1-(P'.length : Int)) at hc'
    omega
  have hcU : L.cross B U=0 := cross_zero_of_no_edges L hNone
  have hWVcount := edges2_partition L hWV
  have hBv : L.cross B Vv=L.cross X B+L.cross B U+L.cross T B := by
    change L.cross B (X++U++T)=_
    rw [L.cross_sym B (X++U++T)]
    simp only [L.cross_append_left,L.cross_sym U B]
  have hDcap : L.edges2 D≤ ((r : Int)-1)*((r : Int)-2)+((r : Int)*(r-1)+6)+
      4*((r : Int)-1-(P.length : Int))+4*((r : Int)-1-(P'.length : Int)) := by
    have hcst : ((r-1 : Nat) : Int)= (r : Int)-1 := by omega
    rw [hcst] at hBeq
    have he : ((r : Int)-1)*((r : Int)-1-1)=((r : Int)-1)*((r : Int)-2) := by grind
    rw [he] at hBeq
    omega
  have hDsum := L.cross_perm_left hDW R
  change L.cross D R=L.cross (B++(X++U++T)) R at hDsum
  simp only [L.cross_append_left] at hDsum
  have hUR : U⊆R := fun _ hz=>hFS (hUS hz)
  have hBsum := L.cross_ge_of_deg B R r (fun z hz=>Nat.le_of_eq (hBdeg z hz).1.symm)
  have hXsum := L.cross_ge_of_deg X R (2*r-2-P.length) (fun z hz=>Nat.le_of_eq (hXdeg z hz).2.symm)
  have hTsum := L.cross_ge_of_deg T R (2*r-2-P'.length) (fun z hz=>Nat.le_of_eq (hXdeg' z (hX'.symm.subset hz)).2.symm)
  have hUsum := L.cross_ge_of_deg U R (r+1) (fun z hz=>hmore z (hUS hz) (List.mem_filter.mp hz).2)
  rw [hBL] at hBsum
  rw [hXL] at hXsum
  rw [hTL] at hTsum
  rw [hUL] at hUsum
  have hDsumLo : (2*(r : Int)+1)*r+2*((r : Int)-2-(P.length : Int))+2*((r : Int)-2-(P'.length : Int))+(r : Int)-2≤
      L.cross D R := by
    have hPcap := hPN.length_le_of_subset hPB
    have hPcap' := hPN'.length_le_of_subset hPB'
    rw [hr] at hBL hBL' hBsum hXsum hTsum hUsum ⊢ <;> omega
  have hFloss := edges2_partition L hZD
  have hDCross := L.cross_perm_left hZD D
  rw [L.cross_append_left,L.cross_sym R D,L.cross_sym Z D] at hDCross
  change L.edges2 D+L.cross D Z=L.cross D R at hDCross
  change fdU r*(D.length : Int)-2*fdW r+16≤L.edges2 R-L.edges2 Z
  rw [hDL]
  rw [hr] at hDcap hDsumLo ⊢ <;> unfold fdU fdW <;> omega



end PairCost
end EG617R11
#print axioms EG617R11.r56_fdone_second_shape_pair_cost

