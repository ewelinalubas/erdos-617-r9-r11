import Erdos617_R13_R16_Etap7

namespace EG617R13Finish
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

theorem closed_residue_size {V : Type} [DecidableEq V] (G : Graph V)
    {S : List V} (hn : S.Nodup) {v : V} (hv : v∈S) :
    (G.outside S [v]).length + G.deg S v + 1 = S.length := by
  have hp := (G.closed_perm S v).length_eq
  simp only [List.length_append,G.closed_length hn hv] at hp
  omega

include hb in
theorem core79_degree13_forces_critical51 {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6 ≤ 157)
    {v : Fin 170} (hv : v∈H) (hd : (colorGraph c hs i).deg H v=13) :
    let G := colorGraph c hs i
    let F := G.outside H [v]
    ∃ w∈F, G.deg F w=13 ∧ (∀ x∈F, 13≤G.deg F x) ∧
      let S := G.outside F [w]
      S.Nodup ∧ S.length=51 ∧ G.Bound S 4 ∧
        (∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False) ∧
        G.pot 13 S 4 ≤ 71 ∧ (∃ z∈S, G.deg S z=13 ∧ ∀ x∈S, 13≤G.deg S x) := by
  let G := colorGraph c hs i
  let F := G.outside H [v]
  have no13 : ∀ C : List (Fin 170), C⊆H → Clique G C → C.length=13 → False :=
    fun C hC hK hL => no_core_clique hs hb hc (by decide) (by decide) hK hC hL
  have hH : H.length=79 := G.min_length hc
  have hFnum := closed_residue_size G hc.1 hv
  change F.length+G.deg H v+1=H.length at hFnum
  change G.deg H v=13 at hd
  have hF : F.length=65 := by omega
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFH : F⊆H := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 5 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hcH := cost_one_from_no13 G hc no13 hc.1 (fun _ hx => hx)
    (b := 6) (d := -1) (by omega) hc.2.1.1 hv
    (fun x hx => by rw [hd]; exact G.min_degree hc hx) hd (by decide)
  change 45 + G.pot 13 F 5 ≤ G.pot 13 H 6 at hcH
  change G.pot 13 H 6≤157 at hP
  have hPF : G.pot 13 F 5≤112 := by omega
  obtain ⟨w,hw,hm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hF)
  have hsmall := G.min_outside hc hFn hFH hBF (G.ind_single w) (by simpa using hw)
    (show w∈[w] by simp)
  let S := G.outside F [w]
  change S.length≤52 at hsmall
  have hSnum := closed_residue_size G hFn hw
  change S.length+G.deg F w+1=F.length at hSnum
  have hmin12 : 12≤G.deg F w := by omega
  have hSn : S.Nodup := (List.filter_sublist ..).nodup hFn
  have hSF : S⊆F := fun _ h => (G.outside_mem.mp h).1
  have hBS : G.Bound S 4 := G.outside_bound hBF (G.ind_single w) (by simpa using hw)
  have no13S : ∀ K : List (Fin 170), K⊆S → Clique G K → K.length=13 → False :=
    fun K hK => no13 K (fun _ hx => hFH (hSF (hK hx)))
  have hF13 : G.deg F w=13 := by
    by_cases h12 : G.deg F w=12
    · have hS52 : S.length=52 := by omega
      have hpc := cost_zero_from_no13 G hc no13 hFn hFH
        (b := 5) (d := 0) (by omega) hBF hw hm h12
      change 24 + G.pot 13 S 4 ≤ G.pot 13 F 5 at hpc
      have hres := (residue52_lower hs hb i hSn hS52 hBS no13S).1
      change 104 ≤ G.pot 13 S 4 at hres
      omega
    · by_cases h13 : G.deg F w=13
      · exact h13
      · exfalso
        have hh := G.cross_ge_of_deg F F 14 (fun x hx => by
          have hn := hm x hx
          omega)
        change (F.length : Int)*14 ≤ G.edges2 F at hh
        unfold Graph.pot at hPF
        rw [hF] at hh hPF
        omega
  have hS51 : S.length=51 := by omega
  have hpc := cost_one_from_no13 G hc no13 hFn hFH
    (b := 5) (d := 0) (by omega) hBF hw hm hF13 (by decide)
  change 41 + G.pot 13 S 4 ≤ G.pot 13 F 5 at hpc
  have hPS : G.pot 13 S 4≤71 := by omega
  obtain ⟨z,hz,hzm⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at hS51)
  have hz13 : G.deg S z=13 := by
    by_cases hn : G.deg S z=13
    · exact hn
    · exfalso
      have hh := residue51_lower_except13 hs hb i hSn hS51 hBS no13S hz hn hzm
      change 79≤G.pot 13 S 4 at hh
      omega
  exact ⟨w,hw,hF13,(fun x hx => Nat.le_trans (Nat.le_of_eq hF13.symm) (hm x hx)),hSn,hS51,hBS,no13S,hPS,
    z,hz,hz13,fun x hx => Nat.le_trans (Nat.le_of_eq hz13.symm) (hzm x hx)⟩

#print axioms core79_degree13_forces_critical51

section Pair
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem outside_pair_common {S : List V} (hn : S.Nodup)
    {x y : V} (hx : x∈S) (hy : y∈S) (hxy : x≠y) (h0 : G.adj x y=false) :
    (G.outside S [x,y]).length + 2 + G.deg S x + G.deg S y =
      S.length + (S.filter (fun z => G.adj x z && G.adj y z)).length := by
  let I := [x,y]
  let T := G.outside S I
  let N := S.filter (fun z => !(G.adj x z || G.adj y z))
  have hi := ind_pair G hxy h0
  have hIN : I⊆N := by
    intro w hw
    simp [I] at hw
    rcases hw with rfl|rfl
    · exact List.mem_filter.mpr ⟨hx,by simp [G.loopless,(G.symm _ _).trans h0]⟩
    · exact List.mem_filter.mpr ⟨hy,by simp [G.loopless,h0]⟩
  have hEq : T = diff N I := by
    unfold T Graph.outside diff N
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    simp [I]
  have hcount := diff_len ((List.filter_sublist ..).nodup hn) hi.1 hIN
  rw [← hEq] at hcount
  change T.length+2=N.length at hcount
  have hsplit := (List.filter_append_perm (fun z => G.adj x z || G.adj y z) S).length_eq
  simp only [List.length_append] at hsplit
  change (S.filter (fun z => G.adj x z || G.adj y z)).length+N.length=S.length at hsplit
  have h := filter_or_and S (G.adj x) (G.adj y)
  change G.deg S x+G.deg S y = _ at h
  change T.length+2+G.deg S x+G.deg S y=_
  omega
end Pair

include hb in
theorem critical51_pair_common {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    {x y : Fin 170} (hx : x∈S) (hy : y∈S) (hxy : x≠y) (h0 : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    ((S.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg S x : Int) + G.deg S y - 24 := by
  let G := colorGraph c hs i
  let T := G.outside S [x,y]
  have hi := ind_pair G hxy h0
  have hI : [x,y]⊆S := by simpa using And.intro hx hy
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hTS : T⊆S := fun _ h => (G.outside_mem.mp h).1
  have hBT : G.Bound T 2 := G.outside_bound hB hi hI
  have hl : T.length≤25 := by
    by_cases h : T.length≤25
    · exact h
    · exfalso
      let Q := T.take 26
      have hQT : Q⊆T := List.take_subset ..
      have hQN : Q.Nodup := (List.take_sublist ..).nodup hTN
      have hQL : Q.length=26 := by simp [Q,Nat.min_eq_left (show 26≤T.length by omega)]
      exact no26_of_balanced hs hb i hQN hQL (G.bound_mono hBT hQT)
        (fun I hIQ => hK I (fun _ hx => hTS (hQT (hIQ hx))))
  have hh := outside_pair_common G hn hx hy hxy h0
  change T.length+2+G.deg S x+G.deg S y =
    S.length+(S.filter (fun z => G.adj x z && G.adj y z)).length at hh
  change ((S.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
    (G.deg S x : Int)+G.deg S y-24
  omega

include hb in
theorem critical51_center_cost {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    (hP : (colorGraph c hs i).pot 13 S 4≤71)
    {v : Fin 170} (hv : v∈S) (h13 : (colorGraph c hs i).deg S v=13) :
    let G := colorGraph c hs i
    G.edges2 S - G.edges2 (G.outside S [v]) ≤ 228 := by
  let G := colorGraph c hs i
  let F := G.outside S [v]
  have hh := closed_residue_size G hn hv
  change F.length+G.deg S v+1=S.length at hh
  change G.deg S v=13 at h13
  have hFL : F.length=37 := by omega
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ I : List (Fin 170), I⊆F → Clique G I → I.length=13 → False :=
    fun I hIF => hK I (fun _ hz => (G.outside_mem.mp (hIF hz)).1)
  have hFP := residue37_lower hs hb i hFn hFL hBF hFK
  change 24≤G.pot 13 F 3 at hFP
  change G.pot 13 S 4≤71 at hP
  change G.edges2 S-G.edges2 F≤228
  unfold Graph.pot at hFP hP
  omega

#print axioms outside_pair_common
#print axioms critical51_pair_common
#print axioms critical51_center_cost

include hb in
theorem core66_min14_pair_tight {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 5)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x)
    {x y : Fin 170} (hx : x∈H) (hy : y∈H) (hxy : x≠y)
    (h0 : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    let T := G.outside H [x,y]
    T.length≤38 ∧
    ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-26 ∧
    (T.length=38 → G.cross (diff H T) H ≤ 399) := by
  let G := colorGraph c hs i
  let T := G.outside H [x,y]
  let U := diff H T
  have hi := ind_pair G hxy h0
  have hI : [x,y]⊆H := by simpa using And.intro hx hy
  have hT := G.min_outside hc hc.1 (fun _ hz => hz) hc.2.1.1 hi hI (show x∈[x,y] by simp)
  change T.length≤39 at hT
  have hHL : H.length=66 := G.min_length hc
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hc.1
  have hTS : T⊆H := fun _ h => (G.outside_mem.mp h).1
  have hUS : U⊆H := (List.filter_sublist ..).subset
  have hUN : U.Nodup := (List.filter_sublist ..).nodup hc.1
  have hUT : U++T~H := diff_perm hc.1 hTN hTS
  have hUL := diff_len hc.1 hTN hTS
  change U.length+T.length=H.length at hUL
  have hBT : G.Bound T 3 := G.outside_bound hc.2.1.1 hi hI
  have hTK : ∀ K : List (Fin 170), K⊆T → Clique G K → K.length=13 → False :=
    fun K hKT hK hL => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hz => hTS (hKT hz)) hL
  have hcap := color_tur_cap hs hb i hUN 2
  change G.edges2 U ≤ (U.length : Int)*((U.length : Int)-1) -
      12*(4*(U.length : Int)-78) at hcap
  have hE := core66_budget hs hb i hc
  change G.edges2 H≤954 at hE
  have hcut := G.removed_exact H U T hUT
  have hM := G.cross_ge_of_deg U H 14 (fun z hz => hm z (hUS hz))
  have hDom : T.length≤38 := by
    by_cases h : T.length=39
    · exfalso
      have hh := residue38_39_basic hs hb i hTN (Or.inr h) hBT hTK
      rw [h] at hh
      simp only [Nat.reduceEqDiff,ite_false] at hh
      have hR : 78≤G.pot 13 T 3 := hh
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
  refine ⟨hDom,hC,?_⟩
  intro h38
  change T.length=38 at h38
  change G.cross U H≤399
  have hR := residue38_lower hs hb i hTN h38 hBT hTK
  change 61≤G.pot 13 T 3 at hR
  unfold Graph.pot at hR
  rw [h38] at hR
  have hU28 : U.length=28 := by omega
  rw [hU28] at hcap
  omega

#print axioms core66_min14_pair_tight

include hb in
theorem core66_min14_residue51 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 5)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x)
    {v : Fin 170} (hv : v∈H) (h14 : (colorGraph c hs i).deg H v=14) :
    let G := colorGraph c hs i
    let F := G.outside H [v]
    F.length=51 ∧ G.Bound F 4 ∧ G.pot 13 F 4≤97 ∧
    (∃ z∈F, (G.deg F z=12 ∨ G.deg F z=13) ∧ ∀ x∈F, G.deg F z≤G.deg F x) ∧
    (∀ z∈F, G.deg F z=12 → G.edges2 H-G.edges2 F≤268) := by
  let G := colorGraph c hs i
  let F := G.outside H [v]
  let C := G.closed H v
  have hp := G.closed_perm H v
  change C++F~H at hp
  have hL : H.length=66 := G.min_length hc
  change G.deg H v=14 at h14
  have hCL : C.length=15 := (G.closed_length hc.1 hv).trans (by rw [h14])
  have hFL : F.length=51 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    omega
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFS : F⊆H := fun _ h => (G.outside_mem.mp h).1
  have hCS : C⊆H := (List.filter_sublist ..).subset
  have hBF : G.Bound F 4 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hFK : ∀ K : List (Fin 170), K⊆F → Clique G K → K.length=13 → False :=
    fun K hKT hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK
      (fun _ hz => hFS (hKT hz)) hKl
  have hCap := color_tur_cap hs hb i hCn 1
  change G.edges2 C ≤ _ at hCap
  rw [hCL] at hCap
  have hCross := G.cross_ge_of_deg C H 14 (fun x hx => hm x (hCS hx))
  rw [hCL] at hCross
  have hCut := G.removed_exact H C F hp
  have hE := core66_budget hs hb i hc
  change G.edges2 H≤954 at hE
  have hFP : G.pot 13 F 4≤97 := by unfold Graph.pot; rw [hFL]; omega
  have hmF : ∀ z∈F, 12≤G.deg F z := by
    intro z hz
    obtain ⟨hzH,hzv,hvz⟩ := G.outside_mem.mp hz
    have hne : v≠z := by
      intro h
      exact hzv (by simp [h])
    have hh := (core66_min14_pair_tight hs hb i hc hm hv hzH hne (hvz v (by simp))).1
    change (G.outside H [v,z]).length≤38 at hh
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
  refine ⟨hFL,hBF,hFP,⟨z,hz,hd,hzm⟩,?_⟩
  intro u hu h12
  change u∈F at hu
  change G.deg F u=12 at h12
  change G.edges2 H-G.edges2 F≤268
  have h := cost12_for_51_strong hs hb i hFn (Or.inl hFL) hBF hFK hu hmF h12
  rw [hFL] at h
  simp at h
  change 87≤G.pot 13 F 4 at h
  unfold Graph.pot at h
  rw [hFL] at h
  omega

#print axioms core66_min14_residue51

include hb in
theorem critical51_cliques_disjoint {S A B : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hBnd : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False)
    (hP : (colorGraph c hs i).pot 13 S 4≤71)
    (hm : ∀ x∈S, 13≤(colorGraph c hs i).deg S x)
    (hA : Clique (colorGraph c hs i) A) (hB : Clique (colorGraph c hs i) B)
    (hAS : A⊆S) (hBS : B⊆S) (hAL : A.length=12) (hBL : B.length=12)
    (hneq : ¬ A ~ B) : ∀ z∈A, z∉B := by
  let G := colorGraph c hs i
  let R := A.filter B.contains
  let U := diff A R ++ B
  have hRn : R.Nodup := (List.filter_sublist ..).nodup hA.1
  have hRA : R⊆A := (List.filter_sublist ..).subset
  have hRB : R⊆B := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hRS : R⊆S := fun _ h => hAS (hRA h)
  have hRmem {z : Fin 170} : z∈R ↔ z∈A ∧ z∈B := by simp [R]
  have hDmem {z : Fin 170} : z∈diff A R ↔ z∈A ∧ z∉B := by
    simp [diff,hRmem]; grind
  have hUn : U.Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup hA.1,hB.1,?_⟩
    intro x hx y hy he
    subst y
    exact (hDmem.mp hx).2 hy
  have hUlen : U.length + R.length = 24 := by
    have hh := diff_len hA.1 hRn hRA
    change (diff A R ++ B).length + R.length = 24
    simp only [List.length_append]
    omega
  have hUS {z : Fin 170} : z∈U ↔ z∈A ∨ z∈B := by
    simp [U,hDmem]
    grind
  have hUSub : U⊆S := fun _ hz => (hUS.mp hz).elim (hAS ·) (hBS ·)
  have ht11 : R.length≤11 := by
    by_cases h : R.length≤11
    · exact h
    · exfalso
      have hh := diff_len hA.1 hRn hRA
      have hDA : diff A R = [] := List.length_eq_zero_iff.mp (by omega)
      have hAR := diff_perm hA.1 hRn hRA
      rw [hDA,List.nil_append] at hAR
      have hDB : diff B R = [] := List.length_eq_zero_iff.mp (by have hh := diff_len hB.1 hRn hRB; omega)
      have hBR := diff_perm hB.1 hRn hRB
      rw [hDB,List.nil_append] at hBR
      exact hneq (hAR.symm.trans hBR)
  intro z hz hzB
  have ht1 : 1≤R.length := List.length_pos_iff.mpr (List.ne_nil_of_mem (hRmem.mpr ⟨hz,hzB⟩))
  have hUbig : 13≤U.length := by omega
  obtain ⟨x,hx,y,hy,hxy,h0⟩ := has_gap G
    (fun h => by have hh := clique_len_le12 G h hUSub hK; omega) hUn
  have hcases : (x∈A ∧ x∉B ∧ y∈B ∧ y∉A) ∨ (x∈B ∧ x∉A ∧ y∈A ∧ y∉B) := by
    have ha : ¬(x∈A ∧ y∈A) := fun h => by rw [hA.2 x h.1 y h.2 hxy] at h0; contradiction
    have hb' : ¬(x∈B ∧ y∈B) := fun h => by rw [hB.2 x h.1 y h.2 hxy] at h0; contradiction
    exact by have h1 := hUS.mp hx; have h2 := hUS.mp hy; grind
  have hnx : x∉R := fun h => by have hh := hRmem.mp h; grind
  have hny : y∉R := fun h => by have hh := hRmem.mp h; grind
  have hxS := hUSub hx
  have hyS := hUSub hy
  have hCm : R⊆S.filter (fun w => G.adj x w && G.adj y w) := by
    intro w hw
    have hh := hRmem.mp hw
    have h1 : x≠w := fun he => hnx (he ▸ hw)
    have h2 : y≠w := fun he => hny (he ▸ hw)
    refine List.mem_filter.mpr ⟨hRS hw,?_⟩
    rcases hcases with h|h
    · have hax : G.adj x w = true := hA.2 x h.1 w hh.1 h1
      have hby : G.adj y w = true := hB.2 y h.2.2.1 w hh.2 h2
      change (G.adj x w && G.adj y w)=true
      rw [hax,hby] <;> decide
    · have hbx : G.adj x w = true := hB.2 x h.1 w hh.2 h1
      have hay : G.adj y w = true := hA.2 y h.2.2.1 w hh.1 h2
      change (G.adj x w && G.adj y w)=true
      rw [hbx,hay] <;> decide
  have hcm := hRn.length_le_of_subset hCm
  have hxyDeg := critical51_pair_common hs hb i hn hL hBnd hK hxS hyS hxy h0
  change ((S.filter (fun w => G.adj x w && G.adj y w)).length : Int) ≤
    (G.deg S x : Int)+G.deg S y-24 at hxyDeg
  have hRdeg : ∀ w∈R, 23-R.length≤G.deg S w := by
    intro w hw
    have hUi : w∈U := hUS.mpr (Or.inl (hRA hw))
    have hsub : U.erase w ⊆ S.filter (G.adj w) := by
      intro q hq
      have hqw : w≠q := fun he => hUn.not_mem_erase (he ▸ hq)
      have hqU := List.erase_sublist.subset hq
      refine List.mem_filter.mpr ⟨hUSub hqU,?_⟩
      rcases hUS.mp hqU with h|h
      · exact hA.2 w (hRA hw) q h hqw
      · exact hB.2 w (hRB hw) q h hqw
    have h := (List.erase_sublist.nodup hUn).length_le_of_subset hsub
    rw [List.length_erase_of_mem hUi] at h
    change U.length-1≤G.deg S w at h
    omega
  let Q := R++[x,y]
  have hQn : Q.Nodup := by
    refine List.nodup_append.mpr ⟨hRn,(by simp [hxy]),?_⟩
    intro u hu w hw h
    subst u
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl
    · exact hnx hu
    · exact hny hu
  have hQS : Q⊆S := by simpa [Q,List.append_subset] using And.intro hRS (show [x,y]⊆S by simpa using And.intro hxS hyS)
  let W := diff S Q
  have hWL := diff_len hn hQn hQS
  change W.length+Q.length=S.length at hWL
  have hQL : Q.length=R.length+2 := by simp [Q]
  have hWs : W⊆S := (List.filter_sublist ..).subset
  have hW := G.cross_ge_of_deg W S 13 (fun w hw => hm w (hWs hw))
  have hSplit : G.edges2 S = G.cross W S + G.cross R S + (G.deg S x : Int)+G.deg S y := by
    unfold Graph.edges2
    rw [← G.cross_perm_left (diff_perm hn hQn hQS) S, G.cross_append_left]
    change G.cross W S + G.cross (R++[x,y]) S = _
    rw [G.cross_append_left]
    simp [Graph.cross,Int.add_assoc]
  have hR1 := G.cross_ge_of_deg R S 13 (fun w hw => hm w (hRS hw))
  change G.pot 13 S 4≤71 at hP
  unfold Graph.pot at hP
  have hBase : G.edges2 S≤670 := by omega
  by_cases ht : 10≤R.length
  · omega
  · have hR2 := G.cross_ge_of_deg R S (23-R.length) hRdeg
    have hQ : R.length=1 ∨ R.length=2 ∨ R.length=3 ∨ R.length=4 ∨
      R.length=5 ∨ R.length=6 ∨ R.length=7 ∨ R.length=8 ∨ R.length=9 := by omega
    rcases hQ with h|h|h|h|h|h|h|h|h <;> rw [h] at hR2 <;> omega

#print axioms critical51_cliques_disjoint
end EG617R13Finish
