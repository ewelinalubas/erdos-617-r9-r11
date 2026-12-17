import Erdos617_R13_R16_Etap88
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617Higher EG617R14F41 EG617R14F27 EG617R15Sharp
set_option maxHeartbeats 0

section FD13LastMove
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem fd13_second_shape_pair_cost {R C F X B P C' F' X' B' P' : List (Fin 145)}
    (hn : R.Nodup) (hCF : C++F~R)
    (hmin : ∀ x∈R,12≤(colorGraph c hs i).deg R x)
    (h : FD13Shape G R C F X B P) (h' : FD13Shape G R C' F' X' B' P')
    {x y : Fin 145} (hx : x∈X) (hy : y∈P)
    (hX' : X'~F.filter ((colorGraph c hs i).adj y)) (hB' : B'~B)
    (hshort : ¬ShortPair G R C 23) :
    let Z := (colorGraph c hs i).outside R [x,y]
    let D := diff R Z
    42*(D.length : Int)-704≤(colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 Z := by
  let L := G
  let Z := L.outside R [x,y]
  let D := diff R Z
  let U := F.filter (L.adj x)
  let T := F.filter (L.adj y)
  let Vv := X++U++T
  let W := B++Vv
  have hc := fd13_cross_block L h
  have hc' := fd13_cross_block L h'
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
  have hUL : U.length=9 := (hXdeg x hx).1
  have hTL : T.length=2 := by change L.deg F y=2; simpa [hy] using (hBdeg y hyB).2
  have hxOut : L.adj x y=false := (hLink x hx y hyB).mpr hy
  have hC13 := hXB.length_eq
  simp only [List.length_append,hXL,hBL] at hC13
  have hLen := hCF.length_eq
  simp only [List.length_append] at hLen
  have hR24 : 24≤R.length := by
    have hh : ¬R.length≤(L.outside R [x,y]).length+23 :=
      fun he=>hshort ⟨x,hxC,y,hBS hyB,hxy,hxOut,he⟩
    omega
  have hFL : F.length=(R.length-24)+11 := by omega
  have hNone (z : Fin 145) (hz : z∈B) (w : Fin 145) (hw : w∈U) : L.adj z w=false := by
    have ⟨hwF,hxw⟩:=List.mem_filter.mp hw
    by_cases hzp : z∈P
    · have hxz : x≠z := hnXB.2.2 x hx z hz
      have hzF : z∉F := fun ht=>hnP.2.2 z (List.mem_append_right _ hz) z ht rfl
      have hxz' : L.adj x z=false := (hLink x hx z hz).mpr hzp
      have hout := pack35_no_short_pair_bound hs i hshort x hxC z (hBS hz) hxz hxz'
      have hCross : L.cross [x,z] F=11 := by
        have h1 := (hXdeg x hx).1
        have h2 := (hBdeg z hz).2
        simp [hzp] at h2
        change L.deg F x=9 at h1
        change L.deg F z=2 at h2
        simp only [L.cross_cons,L.cross_nil_left]
        omega
      exact fd13_pair_no_shared L hFn hFS hFL hxz hxF hzF hout hCross w hwF hxw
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
  have hWL : W.length=24 := by simp [W,Vv,hBL,hXL,hUL,hTL]
  have hDL := hDW.length_eq.trans hWL
  have hVn : Vv.Nodup := (List.nodup_append.mp hWn).2.1
  have hVL : Vv.length=13 := by simp [Vv,hXL,hUL,hTL]
  have hVcap := color_tur_cap_general hs hb i hVn 1
  rw [hVL] at hVcap
  change L.edges2 Vv≤134 at hVcap
  have hBeq := clique_edge_formula L hBc
  rw [hBL] at hBeq
  have hBT := L.cross_perm_left hX' B
  change L.cross X' B=L.cross T B at hBT
  have hBB := L.cross_perm_left hB' X'
  rw [L.cross_sym B' X',L.cross_sym B X'] at hBB
  have hcT : L.cross T B=2*(11-(P'.length : Int)) := by
    change L.cross X' B'=2*(11-(P'.length : Int)) at hc'
    omega
  have hcU : L.cross B U=0 := cross_zero_of_no_edges L hNone
  have hWVcount := edges2_partition L hWV
  have hBv : L.cross B Vv=L.cross X B+L.cross B U+L.cross T B := by
    change L.cross B (X++U++T)=_
    rw [L.cross_sym B (X++U++T)]
    simp only [L.cross_append_left,L.cross_sym U B]
  have hDcap : L.edges2 D≤110+134+4*(11-(P.length : Int))+4*(11-(P'.length : Int)) := by omega
  have hDsum := L.cross_perm_left hDW R
  change L.cross D R=L.cross (B++(X++U++T)) R at hDsum
  simp only [L.cross_append_left] at hDsum
  have hDR : D⊆R := diff_sub
  have hWS : W⊆R := fun _ h=>hDR (hDW.symm.subset h)
  have hUR : U⊆R := fun _ hz=>hFS (hUS hz)
  have hBsum := L.cross_ge_of_deg B R 12 (fun z hz=>Nat.le_of_eq (hBdeg z hz).1.symm)
  have hXsum := L.cross_ge_of_deg X R (21-P.length) (fun z hz=>Nat.le_of_eq (hXdeg z hz).2.symm)
  have hTsum := L.cross_ge_of_deg T R (21-P'.length) (fun z hz=>Nat.le_of_eq (hXdeg' z (hX'.symm.subset hz)).2.symm)
  have hUsum := L.cross_ge_of_deg U R 12 (fun z hz=>hmin z (hUR hz))
  rw [hBL] at hBsum
  rw [hXL] at hXsum
  rw [hTL] at hTsum
  rw [hUL] at hUsum
  have hDsumLo : 12*24+2*(9-(P.length : Int))+2*(9-(P'.length : Int))≤L.cross D R := by
    have hPcap := hPN.length_le_of_subset hPB
    have hPcap' := hPN'.length_le_of_subset hPB'
    omega
  have hFloss := edges2_partition L hZD
  have hDCross := L.cross_perm_left hZD D
  rw [L.cross_append_left,L.cross_sym R D,L.cross_sym Z D] at hDCross
  change L.edges2 D+L.cross D Z=L.cross D R at hDCross
  change 42*(D.length : Int)-704≤L.edges2 R-L.edges2 Z
  omega

end FD13LastMove
#print axioms fd13_second_shape_pair_cost

section FDTrichotomyFinish
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

def FDProgress {V : Type} [DecidableEq V] (L : Graph V) (R : List V) : Prop :=
  ∃ I : List V, I⊆R ∧ L.Ind I ∧ 0<I.length ∧
    42*((R.length : Int)-(L.outside R I).length)-352*(I.length : Int)≤
      L.edges2 R-L.edges2 (L.outside R I)

theorem fd_move_single {R : List (Fin 145)} {v : Fin 145} (hv : v∈R)
    (hcost : 42*(((colorGraph c hs i).closed R v).length : Int)-352≤
      (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 ((colorGraph c hs i).outside R [v])) :
    FDProgress G R := by
  let L := G
  have h := (L.closed_perm R v).length_eq
  rw [List.length_append] at h
  refine ⟨[v],by simpa using hv,L.ind_single v,by simp,?_⟩
  change 42*((L.closed R v).length : Int)-352≤L.edges2 R-L.edges2 (L.outside R [v]) at hcost
  change 42*((R.length : Int)-(L.outside R [v]).length)-352*1≤L.edges2 R-L.edges2 (L.outside R [v])
  omega

include hb in
theorem fd_move_short {R C : List (Fin 145)} (hn : R.Nodup) (hCS : C⊆R) {q d : Nat}
    (hShort : ShortPair G R C q)
    (hSmall : (q≤22 ∧ 11≤d) ∨ (q≤23 ∧ 12≤d) ∨ (q≤25 ∧ 13≤d) ∨ (q≤27 ∧ 14≤d))
    (hD : ∀ x∈R,d≤(colorGraph c hs i).deg R x) : FDProgress G R := by
  let L := G
  obtain ⟨x,hx,y,hy,hne,hxy,hq⟩ := hShort
  let J := [x,y]
  have hJ := ind_pair L hne hxy
  have hJS : J⊆R := by simp [J,hCS hx,hCS hy]
  let Z := L.outside R J
  let W := diff R Z
  obtain ⟨hWZ,hWn,_,hWS,_,_⟩ := deletion_indep_part L hn hJS
  change W++Z~R at hWZ
  have hWlen := hWZ.length_eq
  rw [List.length_append] at hWlen
  change R.length≤Z.length+q at hq
  have hcost : 42*(W.length : Int)-704≤L.edges2 R-L.edges2 Z := by
    apply fd_pair_cost hs hb i hWZ hWn
    rcases hSmall with h|h|h|h
    · exact Or.inl ⟨by omega,fun x hx=>Nat.le_trans h.2 (hD x (hWS hx))⟩
    · exact Or.inr (Or.inl ⟨by omega,fun x hx=>Nat.le_trans h.2 (hD x (hWS hx))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,fun x hx=>Nat.le_trans h.2 (hD x (hWS hx))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,fun x hx=>Nat.le_trans h.2 (hD x (hWS hx))⟩))
  refine ⟨J,hJS,hJ,by simp [J],?_⟩
  change 42*((R.length : Int)-Z.length)-352*2≤L.edges2 R-L.edges2 Z
  omega

include hb in
theorem fd_move_deg12 {R : List (Fin 145)} (hn : R.Nodup) {v : Fin 145} (hv : v∈R)
    (hvD : (colorGraph c hs i).deg R v=12)
    (hmin : ∀ x∈R,12≤(colorGraph c hs i).deg R x) (hK : NoRed12 G R) :
    FDProgress G R := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hC : C.length=13 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hCS : C⊆R := (List.filter_sublist ..).subset
  have first := fd13_trichotomy hs hb i hn hv hvD hmin hK
  change 194≤L.edges2 R-L.edges2 F ∨ ShortPair L R C 23 ∨ ∃ X B P,FD13Shape L R C F X B P at first
  rcases first with he|hShort|⟨X,B,P,h⟩
  · exact fd_move_single hs i hv (by change 42*(C.length : Int)-352≤L.edges2 R-L.edges2 F; omega)
  · exact fd_move_short hs hb i hn hCS hShort (d:=12) (Or.inr (Or.inl ⟨by decide,by decide⟩)) hmin
  · by_cases hShort : ShortPair L R C 23
    · exact fd_move_short hs hb i hn hCS hShort (d:=12) (Or.inr (Or.inl ⟨by decide,by decide⟩)) hmin
    have hc := h
    obtain ⟨hXB,hXL,hBL,hXc,hBc,hPB,hPN,hP6,hLink,hXdeg,hBdeg⟩:=hc
    have hPne : P≠[] := by intro h; simp [h] at hP6
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil P hPne
    have hyR := hCF.subset (List.mem_append_left _ (hXB.subset (List.mem_append_right _ (hPB hy))))
    let T := F.filter (L.adj y)
    let C' := L.closed R y
    let F' := L.outside R [y]
    obtain ⟨hT2,hyD,hCB⟩ := fd13_change_centre L hn hCF h hy
    have hCF' : C'++F'~R := L.closed_perm R y
    have hC' : C'.length=13 := by rw [L.closed_length hn hyR,hyD]
    have hC'S : C'⊆R := (List.filter_sublist ..).subset
    have second := fd13_trichotomy hs hb i hn hyR hyD hmin hK
    change 194≤L.edges2 R-L.edges2 F' ∨ ShortPair L R C' 23 ∨ ∃ X' B' P',FD13Shape L R C' F' X' B' P' at second
    rcases second with he|hu|⟨X',B',P',h'⟩
    · exact fd_move_single hs i hyR (by change 42*(C'.length : Int)-352≤L.edges2 R-L.edges2 F'; omega)
    · exact fd_move_short hs hb i hn hC'S hu (d:=12) (Or.inr (Or.inl ⟨by decide,by decide⟩)) hmin
    · obtain ⟨hX',hB'⟩ := fd13_new_high_side L hn hCF' h' hCB hBc hT2
      have hXne : X≠[] := by intro he; simp [he] at hXL
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil X hXne
      have hxy : x≠y := (List.nodup_append.mp (hXB.nodup_iff.mpr (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1)).2.2 x hx y (hPB hy)
      let J := [x,y]
      have hJ := ind_pair L hxy ((hLink x hx y (hPB hy)).mpr hy)
      have hxR := hCF.subset (List.mem_append_left _ (hXB.subset (List.mem_append_left _ hx)))
      have hJS : J⊆R := by simp [J,hxR,hyR]
      let Z := L.outside R J
      let D := diff R Z
      have hZS : Z⊆R := fun _ hz=>(L.outside_mem.mp hz).1
      have hLen := diff_len (I:=Z) hn ((List.filter_sublist ..).nodup hn) hZS
      have he := fd13_second_shape_pair_cost hs hb i hn hCF hmin h h' hx hy hX' hB' hShort
      change 42*(D.length : Int)-704≤L.edges2 R-L.edges2 Z at he
      change D.length+Z.length=R.length at hLen
      refine ⟨J,hJS,hJ,by simp [J],?_⟩
      change 42*((R.length : Int)-Z.length)-352*2≤L.edges2 R-L.edges2 Z
      omega

end FDTrichotomyFinish
#print axioms fd_move_deg12
end EG617R12Parent
