import Erdos617_R13_R16_Etap11
namespace EG617Min14
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical
variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
include hb in
theorem core79_min14_pair {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hp : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x)
    {x y : Fin 170} (hx : x∈H) (hy : y∈H) (hxy : x≠y)
    (h0 : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    let T := G.outside H [x,y]
    T.length≤51 ∧
    ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-26 := by
  let G := colorGraph c hs i
  let T := G.outside H [x,y]
  let U := diff H T
  have hi := ind_pair G hxy h0
  have hI : [x,y]⊆H := by simpa using And.intro hx hy
  have hT := G.min_outside hc hc.1 (fun _ hz => hz) hc.2.1.1 hi hI (show x∈[x,y] by simp)
  change T.length≤52 at hT
  have hHL : H.length=79 := G.min_length hc
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hc.1
  have hTS : T⊆H := fun _ h => (G.outside_mem.mp h).1
  have hUS : U⊆H := (List.filter_sublist ..).subset
  have hUN : U.Nodup := (List.filter_sublist ..).nodup hc.1
  have hUT : U++T~H := diff_perm hc.1 hTN hTS
  have hUL := diff_len hc.1 hTN hTS
  change U.length+T.length=H.length at hUL
  have hBT : G.Bound T 4 := G.outside_bound hc.2.1.1 hi hI
  have hTK : ∀ K : List (Fin 170), K⊆T → Clique G K → K.length=13 → False :=
    fun K hKT hK hL => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hz => hTS (hKT hz)) hL
  have hcap := color_tur_cap hs hb i hUN 2
  change G.edges2 U ≤ (U.length : Int)*((U.length : Int)-1) -
      12*(4*(U.length : Int)-78) at hcap
  have hE : G.edges2 H≤1118 := by
    change G.pot 13 H 6≤157 at hp
    unfold Graph.pot at hp
    omega
  have hcut := G.removed_exact H U T hUT
  have hM := G.cross_ge_of_deg U H 14 (fun z hz => hm z (hUS hz))
  have hDom : T.length≤51 := by
    by_cases h : T.length=52
    · exfalso
      have hh := (residue52_lower hs hb i hTN h hBT hTK).1
      change 104≤G.pot 13 T 4 at hh
      have hR := hh
      unfold Graph.pot at hR
      rw [h] at hR
      have hU27 : U.length=27 := by omega
      rw [hU27] at hcap hM
      omega
    · omega
  have hPair := outside_pair_common G hc.1 hx hy hxy h0
  change T.length+2+G.deg H x+G.deg H y =
    H.length+(H.filter (fun z => G.adj x z && G.adj y z)).length at hPair
  have hC : ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-26 := by omega
  exact ⟨hDom,hC⟩


include hb in
theorem residue50_lower_detail {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=50)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    {v : Fin 170} (hv : v∈S) (hm : ∀ x∈S, (colorGraph c hs i).deg S v≤(colorGraph c hs i).deg S x) :
    let G := colorGraph c hs i
    46≤G.pot 13 S 4 ∧ (G.pot 13 S 4≤48 → G.deg S v=12) := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F~S := G.closed_perm S v
  have hlen := closed_residue_size G hn hv
  change F.length+G.deg S v+1=S.length at hlen
  have hl := degree51_52 hs hb i hB hv hn
  change S.length≤G.deg S v+40 at hl
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFS : F⊆S := fun _ h => (G.outside_mem.mp h).1
  have hFK : ∀ I : List (Fin 170), I⊆F → Clique G I → I.length=13 → False :=
    fun I hIF => hK I (fun _ hz => hFS (hIF hz))
  have hDrop := drop_closed G 13 4 S hn hv hm (by decide)
  change G.pot 13 F 3+((G.deg S v : Int)+1-13)*((G.deg S v : Int)+1-13)≤G.pot 13 S 4 at hDrop
  have main : 46≤G.pot 13 S 4 ∧ (G.deg S v≠12 → 62≤G.pot 13 S 4) := by
    by_cases h10 : G.deg S v=10
    · have hF39 : F.length=39 := by omega
      have hh := residue38_39_basic hs hb i hFn (Or.inr hF39) hBF hFK
      rw [hF39] at hh
      simp at hh
      change 78≤G.pot 13 F 3 at hh
      rw [h10] at hDrop
      exact ⟨by omega,fun _ => by omega⟩
    by_cases h11 : G.deg S v=11
    · have hF38 : F.length=38 := by omega
      have hh := residue38_lower hs hb i hFn hF38 hBF hFK
      change 61≤G.pot 13 F 3 at hh
      rw [h11] at hDrop
      exact ⟨by omega,fun _ => by omega⟩
    by_cases h12 : G.deg S v=12
    · have hF37 : F.length=37 := by omega
      have hR := residue37_lower hs hb i hFn hF37 hBF hFK
      change 24≤G.pot 13 F 3 at hR
      have hCL : C.length=13 := (G.closed_length hn hv).trans (by rw [h12])
      have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
      have hCS : C⊆S := (List.filter_sublist ..).subset
      obtain ⟨x,hx,y,hy,hxy,he⟩ := has_gap G (fun h => hK C hCS h hCL) hCn
      let I := [x,y]
      have hI := ind_pair G hxy he
      have hIC : I⊆C := by simpa [I] using And.intro hx hy
      let T := G.outside F I
      have hTN : T.Nodup := (List.filter_sublist ..).nodup hFn
      have hTS : T⊆S := fun _ h => hFS (G.outside_mem.mp h).1
      have hsub : T⊆G.outside S I := fun _ h => by
        obtain ⟨h1,h2,h3⟩ := G.outside_mem.mp h
        exact G.outside_mem.mpr ⟨hFS h1,h2,h3⟩
      have hBT : G.Bound T 2 :=
        G.bound_mono (G.outside_bound hB hI (fun _ h => hCS (hIC h))) hsub
      have h25 : T.length≤25 := by
        by_cases h : T.length≤25
        · exact h
        · exfalso
          let Q := T.take 26
          have hQT : Q⊆T := List.take_subset ..
          have hQN : Q.Nodup := (List.take_sublist ..).nodup hTN
          have hQL : Q.length=26 := by simp [Q,Nat.min_eq_left (show 26≤T.length by omega)]
          exact no26_of_balanced hs hb i hQN hQL (G.bound_mono hBT hQT)
            (fun K hKQ => hK K (fun _ hz => hTS (hQT (hKQ hz))))
      have hDis := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2
      have hCross := cut_domination_simple G (fun z hz hzi => hDis z (hIC hzi) z hz rfl) h25
      rw [hF37] at hCross
      have hh := cut_cost G hp hCn hI.1 hIC
        (fun z hz => by rw [hCL]; exact Nat.le_trans (Nat.le_of_eq h12.symm) (hm z (hCS hz))) (by omega)
      rw [hCL,edges2_ind G hI] at hh
      change 2*G.cross I F+0-2≤G.edges2 S-G.edges2 F-156 at hh
      change 12≤G.cross I F at hCross
      refine ⟨?_,fun h => False.elim (h h12)⟩
      unfold Graph.pot at hR ⊢
      omega
    · have hS13 : ∀ x∈S, 13≤G.deg S x := fun x hx => by
        have hmin := hm x hx
        change G.deg S v≤G.deg S x at hmin
        omega
      have hh := G.cross_ge_of_deg S S 13 hS13
      change (S.length : Int)*13≤G.edges2 S at hh
      have h76 : 76≤G.pot 13 S 4 := by unfold Graph.pot; omega
      exact ⟨by omega,fun _ => by omega⟩
  change 46≤G.pot 13 S 4 ∧ (G.pot 13 S 4≤48 → G.deg S v=12)
  refine ⟨main.1,fun h => ?_⟩
  by_cases he : G.deg S v=12
  · exact he
  · have hh := main.2 he
    omega

include hb in
theorem residue50_lower {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=50)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False) :
    46≤(colorGraph c hs i).pot 13 S 4 := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S
    (by intro h; simp [h] at hL)
  exact (residue50_lower_detail hs hb i hn hL hB hK hv hm).1

include hb in
theorem core79_min14_residue64 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x)
    {v : Fin 170} (hv : v∈H) (h14 : (colorGraph c hs i).deg H v=14) :
    let G := colorGraph c hs i
    let F := G.outside H [v]
    F.length=64 ∧ G.Bound F 5 ∧ G.pot 13 F 5≤105 ∧
    (∃ z∈F, (G.deg F z=12 ∨ G.deg F z=13) ∧ ∀ x∈F, G.deg F z≤G.deg F x) ∧
    (∀ z∈F, G.deg F z=12 → 95≤G.pot 13 F 5) ∧
    (∀ z∈F, G.deg F z=13 → (∀ x∈F, 13≤G.deg F x) → 83≤G.pot 13 F 5) := by
  let G := colorGraph c hs i
  let F := G.outside H [v]
  let C := G.closed H v
  have hp := G.closed_perm H v
  change C++F~H at hp
  have hL : H.length=79 := G.min_length hc
  change G.deg H v=14 at h14
  have hCL : C.length=15 := (G.closed_length hc.1 hv).trans (by rw [h14])
  have hFL : F.length=64 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    omega
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFS : F⊆H := fun _ h => (G.outside_mem.mp h).1
  have hCS : C⊆H := (List.filter_sublist ..).subset
  have hBF : G.Bound F 5 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hFK : ∀ K : List (Fin 170), K⊆F → Clique G K → K.length=13 → False :=
    fun K hKT hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hz => hFS (hKT hz)) hKl
  have hCap := color_tur_cap hs hb i hCn 1
  change G.edges2 C ≤ _ at hCap
  rw [hCL] at hCap
  have hCross := G.cross_ge_of_deg C H 14 (fun x hx => hm x (hCS hx))
  rw [hCL] at hCross
  have hCut := G.removed_exact H C F hp
  have hE : G.edges2 H≤1118 := by
    change G.pot 13 H 6≤157 at hP
    unfold Graph.pot at hP
    omega
  have hFP : G.pot 13 F 5≤105 := by unfold Graph.pot; rw [hFL]; omega
  have hmF : ∀ z∈F, 12≤G.deg F z := by
    intro z hz
    obtain ⟨hzH,hzv,hvz⟩ := G.outside_mem.mp hz
    have hne : v≠z := by
      intro h
      exact hzv (by simp [h])
    have hh := (core79_min14_pair hs hb i hc hP hm hv hzH hne (hvz v (by simp))).1
    change (G.outside H [v,z]).length≤51 at hh
    have heq : G.outside F [z] = G.outside H [v,z] := by
      unfold F Graph.outside
      rw [List.filter_filter]
      apply List.filter_congr
      intro a _
      cases G.adj v a <;> cases G.adj z a <;> simp <;> grind
    have hnum := closed_residue_size G hFn hz
    rw [heq] at hnum
    omega
  obtain ⟨z,hz,hzm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
  have hd : G.deg F z=12 ∨ G.deg F z=13 := by
    have hmin := hmF z hz
    by_cases h : G.deg F z≤13
    · omega
    · have hEdges := G.cross_ge_of_deg F F 14 (fun w hw => by
        have hzw := hzm w hw
        omega)
      change (F.length : Int)*14 ≤ G.edges2 F at hEdges
      unfold Graph.pot at hFP
      rw [hFL] at hFP hEdges
      omega

  refine ⟨hFL,hBF,hFP,⟨z,hz,hd,hzm⟩,?_,?_⟩
  · intro u hu h12
    change u∈F at hu
    change G.deg F u=12 at h12
    let R := G.outside F [u]
    have hn : R.Nodup := (List.filter_sublist ..).nodup hFn
    have hh := closed_residue_size G hFn hu
    change R.length+G.deg F u+1=F.length at hh
    have hR : R.length=51 := by omega
    have hBR : G.Bound R 4 := G.outside_bound hBF (G.ind_single u) (by simpa using hu)
    have hRS : R⊆F := fun _ h => (G.outside_mem.mp h).1
    have hr := critical51_lower_73 hs hb i hn hR hBR
      (fun K hKR => hFK K (fun _ hz => hRS (hKR hz)))
    change 73≤G.pot 13 R 4 at hr
    have no13 : ∀ K : List (Fin 170), K⊆H → Clique G K → K.length=13 → False :=
      fun K hKH hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK hKH hKl
    have hC := cost_zero_from_no13 G hc no13 hFn hFS
      (b := 5) (d := 1) (by omega) hBF hu
      (fun x hx => Nat.le_trans (Nat.le_of_eq h12) (hmF x hx)) h12
    change 22+G.pot 13 R 4≤G.pot 13 F 5 at hC
    change 95≤G.pot 13 F 5
    omega
  · intro u hu h13 hMin
    change u∈F at hu
    change G.deg F u=13 at h13
    change (∀ x∈F, 13≤G.deg F x) at hMin
    let R := G.outside F [u]
    have hn : R.Nodup := (List.filter_sublist ..).nodup hFn
    have hh := closed_residue_size G hFn hu
    change R.length+G.deg F u+1=F.length at hh
    have hR : R.length=50 := by omega
    have hBR : G.Bound R 4 := G.outside_bound hBF (G.ind_single u) (by simpa using hu)
    have hRS : R⊆F := fun _ h => (G.outside_mem.mp h).1
    have hr := residue50_lower hs hb i hn hR hBR
      (fun K hKR => hFK K (fun _ hz => hRS (hKR hz)))
    change 46≤G.pot 13 R 4 at hr
    have no13 : ∀ K : List (Fin 170), K⊆H → Clique G K → K.length=13 → False :=
      fun K hKH hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK hKH hKl
    have hC := cost_one_from_no13 G hc no13 hFn hFS
      (b := 5) (d := 1) (by omega) hBF hu
      (fun x hx => Nat.le_trans (Nat.le_of_eq h13) (hMin x hx)) h13 (by decide)
    change 37+G.pot 13 R 4≤G.pot 13 F 5 at hC
    change 83≤G.pot 13 F 5
    omega

include hb in
theorem residue64_bad_center {H S : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hL : S.length=64)
    (hB : (colorGraph c hs i).Bound S 5)
    (hmin : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    (hP : (colorGraph c hs i).pot 13 S 5≤85)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    let G := colorGraph c hs i
    let C := G.closed S v
    let F := G.outside S [v]
    F.length=50 ∧ G.pot 13 F 4≤48 ∧
    (∃ w∈F, G.deg F w=12 ∧ ∀ x∈F, 12≤G.deg F x) ∧
    TriangleFreeOn (opposite G) C ∧ NoThreeGaps (opposite G) C := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let F := G.outside S [v]
  let L := opposite G
  have hp : C++F~S := G.closed_perm S v
  have hCL : C.length=14 := (G.closed_length hn hv).trans (by rw [hd])
  have hFL : F.length=50 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    omega
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 4 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have no13 : ∀ K : List (Fin 170), K⊆H → Clique G K → K.length=13 → False :=
    fun K hKH hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK hKH hKl
  have hFK : ∀ K : List (Fin 170), K⊆F → Clique G K → K.length=13 → False :=
    fun K hKF => no13 K (fun _ hz => hSH (hFS (hKF hz)))
  have hcost := cost_one_from_no13 G hc no13 hn hSH (b := 5) (d := 1) (by omega)
    hB hv (fun x hx => Nat.le_trans (Nat.le_of_eq hd) (hmin x hx)) hd (by decide)
  change 37+G.pot 13 F 4≤G.pot 13 S 5 at hcost
  change G.pot 13 S 5≤85 at hP
  have h48 : G.pot 13 F 4≤48 := by omega
  obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
  have hF := residue50_lower_detail hs hb i hN.2.1 hFL hBF hFK hw hwm
  change 46≤G.pot 13 F 4 ∧ (G.pot 13 F 4≤48 → G.deg F w=12) at hF
  have hW := hF.2 h48
  have hcut (I : List (Fin 170)) (hI : I.Nodup) (hIC : I⊆C) :
      2*G.cross I F+G.edges2 I-(I.length : Int)*((I.length : Int)-1)≤38 := by
    have hh := cut_cost G hp hN.1 hI hIC
      (fun z hz => by rw [hCL]; exact hmin z (hCS hz)) (by omega)
    rw [hCL] at hh
    have hLo := hF.1
    unfold Graph.pot at hLo hP
    omega
  have htri : ¬∃ I : List (Fin 170), I⊆C ∧ I.length=3 ∧ G.Ind I := by
    rintro ⟨I,hIC,hIL,hI⟩
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
    have hTF : T⊆F := fun _ h => (G.outside_mem.mp h).1
    have hT : T⊆G.outside S I := fun _ h => by
      obtain ⟨h1,h2,h3⟩ := G.outside_mem.mp h
      exact G.outside_mem.mpr ⟨hFS h1,h2,h3⟩
    have hBT := G.bound_mono (G.outside_bound hB hI (fun _ hx => hCS (hIC hx))) hT
    have hB2 : G.Bound T 2 := by rw [hIL] at hBT; exact hBT
    have h25 : T.length≤25 := by
      by_cases h : T.length≤25
      · exact h
      · exfalso
        let Q := T.take 26
        have hQT : Q⊆T := List.take_subset ..
        have hQN : Q.Nodup := (List.take_sublist ..).nodup hTN
        have hQL : Q.length=26 := by simp [Q,Nat.min_eq_left (show 26≤T.length by omega)]
        exact no26_of_balanced hs hb i hQN hQL (G.bound_mono hB2 hQT)
          (fun K hK => hFK K (fun _ hz => hTF (hQT (hK hz))))
    have hdom := cut_domination_simple G (fun z hz hh => hN.2.2 z (hIC hh) z hz rfl) h25
    rw [hFL] at hdom
    have hh := hcut I hI.1 hIC
    rw [hIL,edges2_ind G hI] at hh
    omega
  refine ⟨hFL,h48,⟨w,hw,hW,fun x hx => Nat.le_trans (Nat.le_of_eq hW.symm) (hwm x hx)⟩,?_,?_⟩
  · intro x hx y hy z hz hxy hxz hyz
    have h1 := opp_split G hxy
    have h2 := opp_split G hxz
    have h3 := opp_split G hyz
    exact htri ⟨[x,y,z],by simpa using And.intro hx (And.intro hy hz),rfl,
      ind_triple G h1.1 h2.1 h3.1 h1.2 h2.2 h3.2⟩
  · intro a b p q x y hn6 hC6 he1 he2 he3
    let A := [a,b]
    let B := [p,q]
    let D := [x,y]
    let U := A++B++D
    have hUn : U.Nodup := hn6
    have hUC : U⊆C := hC6
    have hAB : A++B⊆U := List.subset_append_left _ _
    have hAD : A++D⊆U := by simp [A,B,D,U]
    have hBD : B++D⊆U := by simp [A,B,D,U]
    have hAU : A⊆C := fun _ hz => hUC (hAB (List.mem_append.mpr (Or.inl hz)))
    have hBU : B⊆C := fun _ hz => hUC (hAB (List.mem_append.mpr (Or.inr hz)))
    have hDU : D⊆C := fun _ hz => hUC (List.mem_append.mpr (Or.inr hz))
    have hABne := opp_split G he1
    have hPQne := opp_split G he2
    have hXYne := opp_split G he3
    have hIA := ind_pair G hABne.1 hABne.2
    have hIB := ind_pair G hPQne.1 hPQne.2
    have hID := ind_pair G hXYne.1 hXYne.2
    have gap (I : List (Fin 170)) (hI : G.Ind I) (hIC : I⊆C) (hLen : I.length=2) : 11≤G.cross I F := by
      have hh := cut_domination G hc hn hSH hB hp hIC hI (by intro h; simp [h] at hLen)
      rw [hFL,hLen] at hh
      exact hh
    have hXA := gap A hIA hAU rfl
    have hXB := gap B hIB hBU rfl
    have hXD := gap D hID hDU rfl
    have h4 : (A++B).Nodup ∧ (A++D).Nodup ∧ (B++D).Nodup := by
      change [a,b,p,q].Nodup ∧ [a,b,x,y].Nodup ∧ [p,q,x,y].Nodup
      simp at hn6 ⊢
      grind
    have h12 := pair_cross_of_no_triple G h4.1 (fun _ hz => hUC (hAB hz)) hABne.2 hPQne.2 htri
    have h13 := pair_cross_of_no_triple G h4.2.1 (fun _ hz => hUC (hAD hz)) hABne.2 hXYne.2 htri
    have h23 := pair_cross_of_no_triple G h4.2.2 (fun _ hz => hUC (hBD hz)) hPQne.2 hXYne.2 htri
    change 2≤G.cross A B at h12
    change 2≤G.cross A D at h13
    change 2≤G.cross B D at h23
    have hE := edges2_three_parts G A B D
    change G.edges2 U=_ at hE
    rw [show G.edges2 A=0 from edges2_ind G hIA,show G.edges2 B=0 from edges2_ind G hIB,
      show G.edges2 D=0 from edges2_ind G hID] at hE
    have hcu := hcut U hUn hUC
    change 2*G.cross (A++B++D) F+G.edges2 U-30≤38 at hcu
    rw [G.cross_append_left,G.cross_append_left] at hcu
    omega
#print axioms residue64_bad_center

include hb in
theorem residue64_bad_k12 {H S : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hnS : S.Nodup) (hSH : S⊆H) (hL : S.length=64)
    (hB : (colorGraph c hs i).Bound S 5)
    (hmin : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    (hP : (colorGraph c hs i).pot 13 S 5≤85)
    {v : Fin 170} (hv : v∈S) (hd : (colorGraph c hs i).deg S v=13) :
    ∃ K : List (Fin 170), K⊆(colorGraph c hs i).closed S v ∧
      K.length=12 ∧ Clique (colorGraph c hs i) K ∧ v∈K := by
  let G := colorGraph c hs i
  let C := G.closed S v
  let L := opposite G
  have hn : C.Nodup := (List.filter_sublist ..).nodup hnS
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCL : C.length=14 := (G.closed_length hnS hv).trans (by rw [hd])
  have no13 : ∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False :=
    fun K hKS hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hz => hSH (hKS hz)) hKl
  obtain ⟨_,_,_,ht,h3⟩ := residue64_bad_center hs hb i hc hnS hSH hL hB hmin hP hv hd
  have hcap := color_tur_cap hs hb i hn 1
  change G.edges2 C ≤ _ at hcap
  rw [hCL] at hcap
  have hc := complement_edges G hn
  change G.edges2 C+L.edges2 C=_ at hc
  rw [hCL] at hc
  have hE : 24≤L.edges2 C := by omega
  have hNo : NoInd13 L C := noInd13_of_noClique G hCS no13
  obtain ⟨a,b,p,q,hN,hC,hab,hpq⟩ := disjoint_edges_14 L hn hCL hNo (by omega)
  obtain ⟨w,hw,hdeg⟩ := trianglefree_high_degree_of_gaps L hn ht h3 hE hN hC hab hpq
  obtain ⟨Q,hQ,hCov⟩ := cover_two_of_high_degree L hn ht h3 hw hdeg
  let T := C.filter (fun x => !Q.contains x || x==v)
  have hTS : T⊆C := (List.filter_sublist ..).subset
  have hvC : v∈C := by simp [C,Graph.closed,hv]
  have hvT : v∈T := List.mem_filter.mpr ⟨hvC,by simp⟩
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
  have hT : L.Ind T := by
    refine ⟨hTn,?_⟩
    intro x hx y hy
    have hV (z : Fin 170) (hz : z∈C) : L.adj v z=false := by
      by_cases h : v=z
      · subst z; exact L.loopless v
      · have hh := (List.mem_filter.mp hz).2
        have ha : G.adj v z=true := by simpa [C,Graph.closed,Ne.symm h] using hh
        simp [L,opposite,ha]
    cases he : L.adj x y
    · rfl
    · exfalso
      have hh := hCov x (hTS hx) y (hTS hy) he
      rcases hh with hh|hh
      · have h := (List.mem_filter.mp hx).2
        have hEq : x=v := by simpa [List.contains_iff_mem,hh] using h
        subst x
        rw [hV y (hTS hy)] at he
        contradiction
      · have h := (List.mem_filter.mp hy).2
        have hEq : y=v := by simpa [List.contains_iff_mem,hh] using h
        subst y
        rw [L.symm x v,hV x (hTS hx)] at he
        contradiction
  have hK := red_clique_of_opposite G hT
  let W := C.filter Q.contains
  have hWL : W.length≤Q.length :=
    ((List.filter_sublist ..).nodup hn).length_le_of_subset
      (fun _ hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2)
  have hSplit := (List.filter_append_perm Q.contains C).length_eq
  simp only [List.length_append] at hSplit
  have hsub : C.filter (fun z => !Q.contains z) ⊆ T := fun _ hz => by
    obtain ⟨hm,hz'⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hm,by
      change (!Q.contains _ || _==v)=true
      rw [hz']
      rfl⟩
  have hll := ((List.filter_sublist ..).nodup hn).length_le_of_subset hsub
  change W.length+(C.filter (fun z => !Q.contains z)).length=C.length at hSplit
  have hTk := clique_len_le12 G hK (fun _ hx => hCS (hTS hx)) no13
  exact ⟨T,hTS,by omega,hK,hvT⟩

#print axioms residue64_bad_k12

#print axioms core79_min14_pair
#print axioms residue50_lower_detail
#print axioms core79_min14_residue64
end EG617Min14
