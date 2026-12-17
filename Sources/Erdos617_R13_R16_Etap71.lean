import Erdos617_R13_R16_Etap70
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R14F41 EG617R14F27 EG617Residues
set_option maxHeartbeats 0

section R61Unconditional
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r49_edges_lower_weak {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=49)
    (hBnd : (colorGraph c hs i).Bound R 4) (hK : NoRed12 G R) :
    676≤(colorGraph c hs i).edges2 R := by
  let L := G
  obtain ⟨hK2,hmin,⟨v,hv,hvD⟩,hout⟩ := r49_reduce_centres hs hb i hn hR hBnd hK
  let F := L.outside R [v]
  let C := L.closed R v
  have hC : C.length=14 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hFL := centre_remainder_length hs i hn hv
  change F.length+(L.deg R v+1)=R.length at hFL
  change L.deg R v=13 at hvD
  have h35 : F.length=35 := by omega
  have hCF : C++F~R := L.closed_perm R v
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hFR : F⊆R := fun _ h=>(L.outside_mem.mp h).1
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFB : L.Bound F 3 := L.outside_bound hBnd (L.ind_single v) (by simpa using hv)
  have hLo := EG617R12Rank.g35_degree_excess_at_least14 hs hb i hN.2.1 h35 (k2_mono hK2 hFR) hFB
  obtain ⟨a,b,d,e,f,g,hN',hU,hab,hde,hfg⟩ := r49_centre_matching hs hb i hn hK hv hvD
  have hcut := three_pairs_charge L hn hCF hC h35 (fun x hx=>hmin x (hCR hx))
    hN' hU (opp_split L hab).2 (opp_split L hde).2 (opp_split L hfg).2
    (fun x hx y hy => hout x (hCR hx) y (hCR hy))
  change 434≤L.edges2 F at hLo
  change 676≤L.edges2 R
  omega

include hb in
theorem r50_no_red12_impossible {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=50)
    (hBnd : (colorGraph c hs i).Bound R 4) (hK : NoRed12 G R) : False := by
  let L := G
  have hK2 : K2 G R := by
    intro U hu hUR hUL
    have hEven := L.edges2_even U
    apply Classical.byContradiction
    intro hlow
    have he : 128≤L.edges2 U := by change ¬L.edges2 U≤126 at hlow; omega
    let F := diff R U
    let T := F.take 37
    have hFB := dense12_remainder hs hb i hu hUR hUL he (show 4≤5 by decide) hBnd
    have hFL := diff_len hn hu hUR
    change F.length+U.length=R.length at hFL
    have hTS : T⊆F := (List.take_sublist ..).subset
    exact no_red37 hs hb i ((List.take_sublist ..).nodup (diff_nodup hn))
      (by change (F.take 37).length=37; rw [List.length_take,Nat.min_eq_left (show 37≤F.length by omega)])
      (L.bound_mono hFB hTS) (fun I hi=>hK I (fun _ hx=>(mem_diff.mp (hTS (hi hx))).1))
  have hmin (v : Fin 145) (hv : v∈R) : 14≤L.deg R v := by
    let F := L.outside R [v]
    have hFR : F⊆R := fun _ h=>(L.outside_mem.mp h).1
    have hFB : L.Bound F 3 := L.outside_bound hBnd (L.ind_single v) (by simpa using hv)
    have hCap := k2_bound_three hs hb i ((List.filter_sublist ..).nodup hn) (k2_mono hK2 hFR) hFB
    change F.length≤35 at hCap
    have hFL := centre_remainder_length hs i hn hv
    change F.length+(L.deg R v+1)=R.length at hFL
    omega
  have hlo := L.cross_ge_of_deg R R 14 hmin
  have hhi := color_tur_cap_general hs hb i hn 4
  change (R.length : Int)*14≤L.edges2 R at hlo
  change L.edges2 R≤_ at hhi
  rw [hR] at hlo hhi
  omega

include hb in
theorem r61_no_red12_excluded {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=61)
    (hB : (colorGraph c hs i).Bound R 5) (hK : NoRed12 G R)
    (hE : (colorGraph c hs i).edges2 R≤816) : False := by
  let L := G
  by_cases hM : L.MinCore 12 R 5
  · exact r61_min_core_excluded hs hb i hM hE
  have hNo (T : List (Fin 145)) (hTn : T.Nodup) (hTR : T⊆R) (hTL : 12<T.length)
    (hTb : L.Bound T 1) : False := by
    let U := T.take 12
    have hUT : U⊆T := (List.take_sublist ..).subset
    exact hK U (fun _ h=>hTR (hUT h))
      (bound_one_clique L ((List.take_sublist ..).nodup hTn) (L.bound_mono hTb hUT))
      (by simp [U,List.length_take,Nat.min_eq_left (show 12≤T.length by omega)])
  have hWitness : ∃ S : List (Fin 145), S.Nodup ∧ S⊆R ∧ S.length=49 ∧ L.Bound S 4 := by
    by_cases hA : L.Alpha R 5
    · have hEx : ∃ T : List (Fin 145), T.Nodup ∧ T⊆R ∧ T.length<R.length ∧ L.Excess 12 T := by
        apply Classical.byContradiction
        intro h
        exact hM ⟨hn,hA,by omega,fun T hn hS hL hE => h ⟨T,hn,hS,hL,hE⟩⟩
      obtain ⟨T,hTn,hTR,hTL,a,hTa,hEx⟩ := hEx
      have haCase : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
      rcases haCase with rfl|rfl|rfl|rfl|rfl
      · have hne : T≠[] := by intro h; simp [h] at hEx
        obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil T hne
        have hh := hTa.1 [v] (by simpa using hv) (L.ind_single v)
        simp at hh
      · exact False.elim (hNo T hTn hTR (by omega) hTa.1)
      · exfalso
        let U := T.take 24
        have hUT : U⊆T := (List.take_sublist ..).subset
        exact no24_of_balanced hs hb i ((List.take_sublist ..).nodup hTn)
          (by simp [List.length_take,Nat.min_eq_left (show 24≤T.length by omega)])
          (L.bound_mono hTa.1 hUT) (fun I hi=>hK I (fun _ hx=>hTR (hUT (hi hx))))
      · exfalso
        let U := T.take 37
        have hUT : U⊆T := (List.take_sublist ..).subset
        exact no_red37 hs hb i ((List.take_sublist ..).nodup hTn)
          (by simp [List.length_take,Nat.min_eq_left (show 37≤T.length by omega)])
          (L.bound_mono hTa.1 hUT) (fun I hi=>hK I (fun _ hx=>hTR (hUT (hi hx))))
      · let S := T.take 49
        have hST : S⊆T := (List.take_sublist ..).subset
        exact ⟨S,(List.take_sublist ..).nodup hTn,fun _ h=>hTR (hST h),
          by simp [S,List.length_take,Nat.min_eq_left (show 49≤T.length by omega)],
          L.bound_mono hTa.1 hST⟩
    · obtain ⟨a,hal,ha⟩ := L.alpha_exists_of_bound R 5 hB
      have he : a≠5 := fun h=>hA (h ▸ ha)
      let S := R.take 49
      have hSR : S⊆R := (List.take_sublist ..).subset
      exact ⟨S,(List.take_sublist ..).nodup hn,hSR,by simp [S,hR],
        fun I hI hi=>Nat.le_trans (ha.1 I (fun _ hx=>hSR (hI hx)) hi) (by omega)⟩
  obtain ⟨S,hSn,hSR,hSL,hSB⟩ := hWitness
  have hSK : NoRed12 G S := fun I hi=>hK I (fun _ hx=>hSR (hi hx))
  have hSlo := r49_edges_lower_weak hs hb i hSn hSL hSB hSK
  have hS2 := r49_k2 hs hb i hSn hSL hSB hSK
  have hmin (x : Fin 145) (hx : x∈R) : 11≤L.deg R x := by
    by_cases h : 11≤L.deg R x
    · exact h
    · exfalso
      let F := L.outside R [x]
      let T := F.take 50
      have hFR : F⊆R := fun _ h=>(L.outside_mem.mp h).1
      have hTF : T⊆F := (List.take_sublist ..).subset
      have hFB : L.Bound F 4 := L.outside_bound hB (L.ind_single x) (by simpa using hx)
      have hFL := centre_remainder_length hs i hn hx
      change F.length+(L.deg R x+1)=R.length at hFL
      exact r50_no_red12_impossible hs hb i ((List.take_sublist ..).nodup ((List.filter_sublist ..).nodup hn))
        (by change (F.take 50).length=50; rw [List.length_take,Nat.min_eq_left (show 50≤F.length by omega)])
        (L.bound_mono hFB hTF) (fun I hi=>hK I (fun _ hx=>hFR (hTF (hi hx))))
  let D := diff R S
  have hDS : D⊆R := diff_sub
  have hDn : D.Nodup := diff_nodup hn
  have hDL := diff_len hn hSn hSR
  change D.length+S.length=R.length at hDL
  have hD12 : D.length=12 := by omega
  have hDS' : D++S~R := diff_perm hn hSn hSR
  have hEd := edges2_partition L hDS'
  have hdeg := L.cross_ge_of_deg D R 11 (fun x hx=>hmin x (hDS hx))
  rw [hD12] at hdeg
  have hdc := L.cross_perm_left hDS' D
  rw [L.cross_append_left,L.cross_sym S D] at hdc
  rw [L.cross_sym R D] at hdc
  change L.edges2 D+L.cross D S=L.cross D R at hdc
  have hHi : L.cross D S≤8 := by
    change 676≤L.edges2 S at hSlo
    change L.edges2 R≤816 at hE
    omega
  have hpair : ∃ x∈D, ∃ y∈D, x≠y ∧ L.adj x y=false := by
    apply Classical.byContradiction
    intro h
    apply hK D hDS _ hD12
    refine ⟨hDn,?_⟩
    intro x hx y hy hne
    cases he : L.adj x y
    · exact False.elim (h ⟨x,hx,y,hy,hne,he⟩)
    · rfl
  obtain ⟨x,hx,y,hy,hne,he⟩:=hpair
  let P := [x,y]
  have hPR : P⊆R := by simp [P,hDS hx,hDS hy]
  let T := L.outside S P
  have hTS : T⊆S := fun _ h=>(L.outside_mem.mp h).1
  have hTO : T⊆L.outside R P := fun _ h=>by
    obtain ⟨ha,hb',hc⟩ := L.outside_mem.mp h
    exact L.outside_mem.mpr ⟨hSR ha,hb',hc⟩
  have hTB : L.Bound T 3 := L.bound_mono (L.outside_bound hB (ind_pair L hne he) hPR) hTO
  have hTL := k2_bound_three hs hb i ((List.filter_sublist ..).nodup hSn) (k2_mono hS2 hTS) hTB
  change T.length≤35 at hTL
  have hdis : ∀ x∈S,x∉P := by
    intro z hz hP
    have hd : P⊆D := by simp [P,hx,hy]
    exact (mem_diff.mp (hd hP)).2 hz
  have hlo := outside_shore_lower L hdis
  change (S.length : Int)-L.cross P S≤T.length at hlo
  have hPS : P⊆D := by simp [P,hx,hy]
  have hPu := Graph.subset_perm D P hDn (ind_pair L hne he).1 hPS
  have hPc := L.cross_perm_left hPu S
  rw [L.cross_append_left] at hPc
  have hnon := L.cross_nonneg (D.filter (fun x=> !P.contains x)) S
  change L.cross (diff D P) S+L.cross P S=L.cross D S at hPc
  change 0≤L.cross (diff D P) S at hnon
  omega

end R61Unconditional
#print axioms r61_no_red12_excluded
end EG617R12Parent
