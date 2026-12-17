import Erdos617_R13_R16_Etap23

namespace EG617R14End
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish
open EG617Higher EG617R14F27 EG617R14F41 EG617R14F55 EG617Regular6
section Centres
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem core71_pair {H : List (Fin 197)} (hc : (colorGraph c hs i).MinCore 14 H 5)
    {x y : Fin 197} (hx : x∈H) (hy : y∈H) (hne : x≠y)
    (hxy : (colorGraph c hs i).adj x y=false) :
    ((colorGraph c hs i).outside H [x,y]).length≤41 := by
  let G := colorGraph c hs i
  let T := G.outside H [x,y]
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hc.1
  have hTH : T⊆H := fun _ hz => (G.outside_mem.mp hz).1
  have hT := G.outside_bound hc.2.1.1 (ind_pair G hne hxy) (by simpa using And.intro hx hy)
  have hh := alpha3_lt42 hs hb i hTN hTH hT (fun Q hQ hK hL =>
    no_core_clique hs hb hc (by decide) (by decide) hK hQ hL)
  change T.length≤41
  omega

include hb in
theorem core85_pair {H : List (Fin 197)} (hc : (colorGraph c hs i).MinCore 14 H 6)
    (hP : (colorGraph c hs i).pot 14 H 6≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x)
    {x y : Fin 197} (hx : x∈H) (hy : y∈H) (hne : x≠y)
    (hxy : (colorGraph c hs i).adj x y=false) :
    ((colorGraph c hs i).outside H [x,y]).length≤55 := by
  have bound56 : ∀ S : List (Fin 197), S.Nodup → S⊆H →
      (colorGraph c hs i).Bound S 4 → S.length=56 → 840≤(colorGraph c hs i).edges2 S := by
    intro S hn hSH hBS hSL
    let G := colorGraph c hs i
    have hp := f56_potential hs hb i hn hSL hBS (fun Q hQS hK hL =>
      no_core_clique hs hb hc (by decide) (by decide) hK (fun _ hx => hSH (hQS hx)) hL)
    change 112≤G.pot 14 S 4 at hp
    unfold Graph.pot at hp
    rw [hSL] at hp
    change 840≤G.edges2 S
    omega
  exact (core85_min15_pair hs hb i hc hP hD bound56 hx hy hne hxy).1

include hb in
theorem core_pair_dom {H : List (Fin 197)} {a : Nat} (ha : a=5 ∨ a=6)
    (hc : (colorGraph c hs i).MinCore 14 H a)
    (hP : (colorGraph c hs i).pot 14 H a≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x)
    {x y : Fin 197} (hx : x∈H) (hy : y∈H) (hne : x≠y)
    (hxy : (colorGraph c hs i).adj x y=false) :
    ((colorGraph c hs i).outside H [x,y]).length+30≤H.length := by
  have hHL := (colorGraph c hs i).min_length hc
  change H.length=14*a+1 at hHL
  rcases ha with h|h
  · subst a
    have hh := core71_pair hs hb i hc hx hy hne hxy
    omega
  · subst a
    have hh := core85_pair hs hb i hc hP hD hx hy hne hxy
    omega

include hb in
theorem core_common_bound {H : List (Fin 197)} {a : Nat} (ha : a=5 ∨ a=6)
    (hc : (colorGraph c hs i).MinCore 14 H a)
    (hP : (colorGraph c hs i).pot 14 H a≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x)
    {x y : Fin 197} (hx : x∈H) (hy : y∈H) (hne : x≠y)
    (hxy : (colorGraph c hs i).adj x y=false) :
    let G := colorGraph c hs i
    ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-28 := by
  have h := core_pair_dom hs hb i ha hc hP hD hx hy hne hxy
  have hh := outside_pair_common (colorGraph c hs i) hc.1 hx hy hne hxy
  dsimp
  omega

include hb in
/-- Uniform centre estimates for the final 71- and 85-vertex cores.
The edge surplus in the conclusion counts both directions. -/
theorem final_centre_budget {H : List (Fin 197)} {a : Nat}
    (ha : a=5 ∨ a=6) (hc : (colorGraph c hs i).MinCore 14 H a)
    (hP : (colorGraph c hs i).pot 14 H a≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x)
    {v : Fin 197} (hv : v∈H) (hvD : (colorGraph c hs i).deg H v=15) :
    let G := colorGraph c hs i
    let F := G.outside H [v]
    (∀ y∈F,13≤G.deg F y) ∧
    G.edges2 H-G.edges2 F-240≤(if a=5 then 66 else 70) ∧
    ((∃ y∈F,G.deg F y=13) → G.edges2 H-G.edges2 F-240≤64) := by
  let G := colorGraph c hs i
  let F := G.outside H [v]
  let C := G.closed H v
  have hn := hc.1
  have hN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFH : F⊆H := fun _ hx => (G.outside_mem.mp hx).1
  have hBF : G.Bound F (a-1) := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hHL := G.min_length hc
  change H.length=14*a+1 at hHL
  have hCL : C.length=16 := by rw [show C=G.closed H v from rfl,G.closed_length hn hv,hvD]
  have hp : C++F~H := G.closed_perm H v
  have hlen := hp.length_eq
  simp only [List.length_append,hCL] at hlen
  change 16+F.length=H.length at hlen
  have no14 : ∀ Q : List (Fin 197), Q⊆F → Clique G Q → Q.length=14 → False :=
    fun Q hQ hK hL => no_core_clique hs hb hc (by omega) (by omega) hK (fun _ hx => hFH (hQ hx)) hL
  have hmin : ∀ y∈F,13≤G.deg F y := by
    intro y hy
    have hh := G.outside_mem.mp hy
    have hne : v≠y := fun h => hh.2.1 (by simp [h])
    have hcap := core_pair_dom hs hb i ha hc hP hD hv (hFH hy) hne (hh.2.2 v (by simp))
    change (G.outside H [v,y]).length+30≤H.length at hcap
    have heq : G.outside H [v,y] = G.outside F [y] := by
      unfold F Graph.outside
      rw [List.filter_filter]
      apply List.filter_congr
      intro z _
      simp [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm,Bool.not_or]
    rw [heq] at hcap
    have hh := (G.closed_perm F y).length_eq
    simp only [List.length_append,G.closed_length hN hy] at hh
    omega
  have hne : F≠[] := by intro hf; simp [hf] at hlen; omega
  obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F hne
  have h13 : (∃ y∈F,G.deg F y=13) → G.deg F w=13 := by
    intro ⟨y,hy,hdy⟩
    have h := hwm y hy
    have hh := hmin w hw
    omega
  refine ⟨hmin,?_⟩
  rcases ha with h | h
  · subst a
    have hFL : F.length=55 := by omega
    have hchild := f55_potential hs hb i hN hFL hBF no14 hw hwm
    change 89≤G.pot 14 F 4 ∧ (G.deg F w=13 → 91≤G.pot 14 F 4) at hchild
    have he := core71_budget hs hb i hc
    change G.edges2 H≤1096 at he
    have h1 := hchild.1
    unfold Graph.pot at h1
    rw [hFL] at h1
    change (G.edges2 H-G.edges2 F-240≤66) ∧ _
    refine ⟨by omega,?_⟩
    intro hy
    change G.edges2 H-G.edges2 F-240≤64
    have hh := hchild.2 (h13 hy)
    unfold Graph.pot at hh
    rw [hFL] at hh
    omega
  · subst a
    have hFL : F.length=69 := by omega
    have hchild := f69_potential hs hb i hN hFL hBF no14 hw hwm
      (Nat.le_trans (by decide : 12≤13) (hmin w hw))
    change 109≤G.pot 14 F 5 ∧ (G.deg F w=13 → 115≤G.pot 14 F 5) at hchild
    change G.pot 14 H 6≤183 at hP
    unfold Graph.pot at hP
    rw [hHL] at hP
    have h1 := hchild.1
    unfold Graph.pot at h1
    rw [hFL] at h1
    change (G.edges2 H-G.edges2 F-240≤70) ∧ _
    refine ⟨by omega,?_⟩
    intro hy
    change G.edges2 H-G.edges2 F-240≤64
    have hh := hchild.2 (h13 hy)
    unfold Graph.pot at hh
    rw [hFL] at hh
    omega

end Centres
#print axioms final_centre_budget

section Mixed
variable {V : Type} [DecidableEq V] (G : Graph V)

def FewCross (J W : List V) : Prop :=
  ∀ x∈J, ∀ y∈J, x≠y → G.adj x y=false →
    (W.filter (fun z => G.adj x z && G.adj y z)).length≤1
theorem common_missing_mixed {J W : List V} (hCommon : FewCross G J W) :
    ls W (fun z => (opposite G).edges2 (J.filter (G.adj z))) ≤ (opposite G).edges2 J := by
  let L := opposite G
  let f : V → V → V → Int := fun z x y =>
    if G.adj z x && G.adj z y && L.adj x y then 1 else 0
  have he (z : V) : L.edges2 (J.filter (G.adj z)) = ls J (fun x => ls J (f z x)) := by
    rw [edges2_ls L,ls_filter]
    apply ls_congr
    intro x _
    rw [ls_filter]
    cases h : G.adj z x
    · have h0 := ls_lin J (fun _ : V => (0 : Int)) 0 0
      have hh : ls J (f z x)=0 := by
        have h1 : f z x=(fun _ => (0 : Int)*0+0) := by funext y; simp [f,h]
        rw [h1,h0]
        simp
      simp [hh]
    · apply ls_congr
      intro y _
      cases h' : G.adj z y <;> simp [f,h,h'] 
  have h1 : ls W (fun z => L.edges2 (J.filter (G.adj z))) =
      ls W (fun z => ls J (fun x => ls J (f z x))) := ls_congr (fun z _ => he z)
  have h2 : ls W (fun z => ls J (fun x => ls J (f z x))) =
      ls J (fun x => ls J (fun y => ls W (fun z => f z x y))) := by
    rw [ls_comm W J (fun z x => ls J (f z x))]
    apply ls_congr
    intro x _
    exact ls_comm W J (fun z y => f z x y)
  rw [h1,h2,edges2_ls L]
  apply ls_le
  intro x hx
  apply ls_le
  intro y hy
  cases h : L.adj x y
  · have hh : ls W (fun z => f z x y)=0 := by
      rw [show (fun z => f z x y)=(fun _ => (0 : Int)) from by funext z; simp [f,h]]
      exact ls_zero W
    simp [hh]
  · have h' := opp_split G h
    have hh := hCommon x hx y hy h'.1 h'.2
    have he : (fun z => f z x y)=(fun z => if G.adj x z && G.adj y z then (1 : Int) else 0) := by
      funext z
      simp [f,h,G.symm z x,G.symm z y]
    rw [he,ls_ones_filter]
    simp
    omega

theorem neighborhood_mixed_degree {J W : List V} (hn : J.Nodup) (hJW : J⊆W)
    (hCommon : FewCross G J W)
    (hNo : ∀ K : List V, K⊆J → Clique G K → K.length=5 → False)
    {u : V} (hu : u∈W) :
    ∀ w∈J.filter (G.adj u), G.deg (J.filter (G.adj u)) w≤(if u∈J then 2 else 3) := by
  let N := J.filter (G.adj u)
  intro w hw
  change w∈N at hw
  let M := G.closed N w
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hMn : M.Nodup := (List.filter_sublist ..).nodup hNn
  have hMsub : M⊆N := (List.filter_sublist ..).subset
  have hNS : N⊆J := (List.filter_sublist ..).subset
  have hwu : u≠w := by
    intro he
    subst w
    have hh := (List.mem_filter.mp hw).2
    rw [G.loopless] at hh
    contradiction
  have huN : u∉N := by
    intro h
    have hh := (List.mem_filter.mp h).2
    rw [G.loopless] at hh
    contradiction
  have hCommon2 {x y : V} (hx : x∈M) (hy : y∈M) (hxy : x≠y) : G.adj x y=true := by
    by_cases h : x=w
    · subst x
      have hh := (List.mem_filter.mp hy).2
      simpa [Graph.closed,Ne.symm hxy] using hh
    by_cases h' : y=w
    · subst y
      have hh := (List.mem_filter.mp hx).2
      have h' : G.adj w x=true := by simpa [Graph.closed,hxy] using hh
      exact (G.symm _ _).trans h'
    cases he : G.adj x y
    · exfalso
      let Q := W.filter (fun z => G.adj x z && G.adj y z)
      have hQ : Q.length≤1 :=
        hCommon x (hNS (hMsub hx)) y (hNS (hMsub hy)) hxy he
      have hU : u∈Q := by
        have h1 := (G.symm x u).trans (List.mem_filter.mp (hMsub hx)).2
        have h2 := (G.symm y u).trans (List.mem_filter.mp (hMsub hy)).2
        exact List.mem_filter.mpr ⟨hu,by rw [h1,h2]; rfl⟩
      have hW : w∈Q := by
        have h1 : G.adj w x=true := by simpa [Graph.closed,h] using (List.mem_filter.mp hx).2
        have h2 : G.adj w y=true := by simpa [Graph.closed,h'] using (List.mem_filter.mp hy).2
        have h1' := (G.symm x w).trans h1
        have h2' := (G.symm y w).trans h2
        exact List.mem_filter.mpr ⟨hJW (hNS hw),by rw [h1',h2']; rfl⟩
      have hh := (show [u,w].Nodup from by simp [hwu]).length_le_of_subset
        (show [u,w]⊆Q from by simpa using And.intro hU hW)
      change 2≤Q.length at hh
      omega
    · rfl
  have hBig : Clique G (u::M) := ⟨List.nodup_cons.mpr ⟨fun h => huN (hMsub h),hMn⟩,
    fun x hx y hy he => by
      rcases List.mem_cons.mp hx with hx|hx
      · subst x
        rcases List.mem_cons.mp hy with hy|hy
        · exact False.elim (he hy.symm)
        · exact (List.mem_filter.mp (hMsub hy)).2
      · rcases List.mem_cons.mp hy with hy|hy
        · subst y
          exact (G.symm _ _).trans (List.mem_filter.mp (hMsub hx)).2
        · exact hCommon2 hx hy he⟩
  have hLen : M.length=G.deg N w+1 := G.closed_length hNn hw
  change G.deg N w≤(if u∈J then 2 else 3)
  by_cases huJ : u∈J
  · simp only [huJ,ite_true]
    by_cases hh : G.deg N w≤2
    · exact hh
    · exfalso
      let K := (u::M).take 5
      have hKsub : K⊆u::M := List.take_subset ..
      have hKlen : K.length=5 := by
        have h5 : 5≤(u::M).length := by simp only [List.length_cons]; omega
        change ((u::M).take 5).length=5
        rw [List.length_take,Nat.min_eq_left h5]
      have hS : u::M⊆J := fun x hx => (List.mem_cons.mp hx).elim
        (fun h => h.symm ▸ huJ) (fun h => hNS (hMsub h))
      exact hNo K (fun _ hx => hS (hKsub hx)) ⟨(List.take_sublist ..).nodup hBig.1,
        fun x hx y hy => hBig.2 x (hKsub hx) y (hKsub hy)⟩ hKlen
  · simp only [huJ,ite_false]
    by_cases hh : G.deg N w≤3
    · exact hh
    · exfalso
      let K := M.take 5
      have hKsub : K⊆M := List.take_subset ..
      have hKlen : K.length=5 := by
        change (M.take 5).length=5
        rw [List.length_take,Nat.min_eq_left (show 5≤M.length by omega)]
      exact hNo K (fun _ hx => hNS (hMsub (hKsub hx))) ⟨(List.take_sublist ..).nodup hMn,
        fun x hx y hy => hCommon2 (hKsub hx) (hKsub hy)⟩ hKlen


theorem clique5_mixed {J X W : List V} (hn : W.Nodup) (hp : J++X~W)
    (hW : W.length=15) (hm : 7≤J.length) (hCommon : FewCross G J W)
    (hDense : (opposite G).edges2 J+2*(opposite G).cross X J ≤
      70-2*(X.length : Int)) :
    ∃ K : List V,K⊆J ∧ Clique G K ∧ K.length=5 := by
  apply Classical.byContradiction
  intro hNo
  let L := opposite G
  let N := fun z => J.filter (G.adj z)
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hJ : J⊆W := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hX : X⊆W := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hDegree {z : V} (hz : z∈W) :
      ∀ w∈N z,G.deg (N z) w≤(if z∈J then 2 else 3) :=
    neighborhood_mixed_degree G hN.1 hJ hCommon (fun K hK hCl hL => hNo ⟨K,hK,hCl,hL⟩) hz
  have boundJ (z : V) (hz : z∈J) : 2*(G.deg J z : Int)-6≤L.edges2 (N z) := by
    have hg := G.cross_le_of_deg (N z) (N z) 2 (fun w hw => by
      have hh := hDegree (hJ hz) w hw
      simpa only [hz,ite_true] using hh)
    change G.edges2 (N z)≤_ at hg
    have he := complement_edges G ((List.filter_sublist ..).nodup hN.1 : (N z).Nodup)
    change G.edges2 (N z)+L.edges2 (N z)=_ at he
    let d := ((N z).length : Int)
    have hnn : 0≤(d-2)*(d-3) := by
      by_cases h : d≤2
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    have hAlg : (d-2)*(d-3)=d*(d-1)-2*d-2*d+6 := by grind
    rw [hAlg] at hnn
    change 2*d-6≤_
    change G.edges2 (N z)≤d*2 at hg
    change G.edges2 (N z)+L.edges2 (N z)=d*(d-1) at he
    rw [Int.mul_comm d 2] at hg
    omega
  have boundX (z : V) (hz : z∈X) : 6*(G.deg J z : Int)-25≤L.edges2 (N z) := by
    have hz' : z∉J := fun hz' => hN.2.2 z hz' z hz rfl
    have hg := G.cross_le_of_deg (N z) (N z) 3 (fun w hw => by
      have hh := hDegree (hX hz) w hw
      simpa only [hz',ite_false] using hh)
    change G.edges2 (N z)≤_ at hg
    have he := complement_edges G ((List.filter_sublist ..).nodup hN.1 : (N z).Nodup)
    change G.edges2 (N z)+L.edges2 (N z)=_ at he
    let d := ((N z).length : Int)
    have hnn : 0≤(d-5)*(d-5) := by
      by_cases h : d≤5
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    have hAlg : (d-5)*(d-5)=d*(d-1)-3*d-6*d+25 := by grind
    rw [hAlg] at hnn
    change 6*d-25≤_
    change G.edges2 (N z)≤d*3 at hg
    change G.edges2 (N z)+L.edges2 (N z)=d*(d-1) at he
    rw [Int.mul_comm d 3] at hg
    omega
  have hj := ls_le boundJ
  change ls J (fun z => 2*(G.deg J z : Int)+(-6)) ≤ _ at hj
  rw [ls_lin] at hj
  change 2*G.edges2 J-6*(J.length : Int) ≤ ls J (fun z => L.edges2 (N z)) at hj
  have hx := ls_le boundX
  change ls X (fun z => 6*(G.deg J z : Int)+(-25)) ≤ _ at hx
  rw [ls_lin] at hx
  change 6*G.cross X J-25*(X.length : Int) ≤ ls X (fun z => L.edges2 (N z)) at hx
  have hu := common_missing_mixed G hCommon
  change ls W (fun z => L.edges2 (N z))≤L.edges2 J at hu
  have hperm := hp.map (fun z => L.edges2 (N z))
  have hsum := sum_perm_int _ _ hperm
  simp only [List.map_append,List.sum_append] at hsum
  change ls J (fun z => L.edges2 (N z))+ls X (fun z => L.edges2 (N z)) =
    ls W (fun z => L.edges2 (N z)) at hsum
  have hEq := complement_edges G hN.1
  change G.edges2 J+L.edges2 J=_ at hEq
  have hEq2 : G.cross X J + L.cross X J = (X.length : Int)*J.length := by
    have h := ls_congr (A:=X) (f := fun z => (G.deg J z : Int)+L.deg J z)
      (g := fun _ => (J.length : Int)) (fun z hz => by
        have hh := deg_external_complement G (A := J)
          (fun h => hN.2.2 z h z hz rfl)
        change G.deg J z+L.deg J z=J.length at hh
        omega)
    rw [ls_add,show ls X (fun _ => (J.length : Int)) =
      (J.length : Int)*X.length from by simpa using ls_lin X (fun _ => (0:Int)) 0 J.length] at h
    change G.cross X J+L.cross X J=(J.length : Int)*X.length at h
    rw [Int.mul_comm] at h
    exact h
  have hL := hp.length_eq
  simp only [List.length_append,hW] at hL
  change L.edges2 J+2*L.cross X J≤70-2*(X.length : Int) at hDense
  have hcases : J.length=7 ∨ J.length=8 ∨ J.length=9 ∨ J.length=10 ∨
      J.length=11 ∨ J.length=12 ∨ J.length=13 ∨ J.length=14 ∨ J.length=15 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h <;> rw [h] at hL hEq hEq2 hj <;> omega

end Mixed
#print axioms clique5_mixed


section RegularClique
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem core_regular_seven {H : List (Fin 197)} {a : Nat} (ha : a=5 ∨ a=6)
    (hc : (colorGraph c hs i).MinCore 14 H a)
    (hP : (colorGraph c hs i).pot 14 H a≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    let T := H.filter (fun z => !(decide (15<G.deg H z)))
    ∃ v∈T, G.deg H v=15 ∧ 7≤G.deg T v := by
  let G := colorGraph c hs i
  let X := H.filter (fun z => decide (15<G.deg H z))
  let T := H.filter (fun z => !(decide (15<G.deg H z)))
  have hp : X++T~H := List.filter_append_perm _ _
  have hLH := G.min_length hc
  change H.length=14*a+1 at hLH
  have hL := hp.length_eq
  simp only [List.length_append] at hL
  have hTS : T⊆H := (List.filter_sublist ..).subset
  have hXS : X⊆H := (List.filter_sublist ..).subset
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hc.1
  have hT15 : ∀ z∈T, G.deg H z=15 := by
    intro z hz
    have hu : G.deg H z≤15 := by simpa using (List.mem_filter.mp hz).2
    have hd := hD z (hTS hz)
    change 15≤G.deg H z at hd
    omega
  have hX16 : ∀ z∈X,16≤G.deg H z := fun z hz => by
    have hu : 15<G.deg H z := by simpa using (List.mem_filter.mp hz).2
    omega
  have heX := G.cross_ge_of_deg X H 16 hX16
  have heT := G.cross_ge_of_deg T H 15 (fun z hz => Nat.le_of_eq (hT15 z hz).symm)
  have he := G.cross_perm_left hp H
  rw [G.cross_append_left] at he
  change G.cross X H + G.cross T H=G.edges2 H at he
  have ht : 8*a≤T.length := by
    rcases ha with h|h
    · subst a
      have hh := core71_budget hs hb i hc
      change G.edges2 H≤1096 at hh
      omega
    · subst a
      change G.pot 14 H 6≤183 at hP
      unfold Graph.pot at hP
      omega
  have hBT := G.bound_mono hc.2.1.1 hTS
  have lower := score_nonneg G 7 a T hTN hBT
  unfold score at lower
  have hex : ∃ v∈T, 7≤G.deg T v := by
    apply Classical.byContradiction
    intro hno
    have hu : ∀ z∈T,G.deg T z≤6 := fun z hz => by
      by_cases hh : 7≤G.deg T z
      · exact False.elim (hno ⟨z,hz,hh⟩)
      · omega
    have hh := G.cross_le_of_deg T T 6 hu
    change G.edges2 T≤_ at hh
    rcases ha with h|h <;> subst a <;> omega
  obtain ⟨v,hv,hd⟩ := hex
  exact ⟨v,hv,hT15 v hv,hd⟩

include hb in
theorem core_regular_k6 {H : List (Fin 197)} {a : Nat} (ha : a=5 ∨ a=6)
    (hc : (colorGraph c hs i).MinCore 14 H a)
    (hP : (colorGraph c hs i).pot 14 H a≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    ∃ Q : List (Fin 197), Q⊆H ∧ Clique G Q ∧ Q.length=6 ∧ ∀ z∈Q,G.deg H z=15 := by
  let G := colorGraph c hs i
  let T := H.filter (fun z => !(decide (15<G.deg H z)))
  let L := opposite G
  let Xall := H.filter (fun z => decide (15<G.deg H z))
  obtain ⟨v,hvT,hvD,hd⟩ := core_regular_seven hs hb i ha hc hP hD
  change v∈T at hvT
  change G.deg H v=15 at hvD
  change 7≤G.deg T v at hd
  have hv : v∈H := (List.mem_filter.mp hvT).1
  let W := H.filter (G.adj v)
  let J := W.filter (fun z => !(decide (15<G.deg H z)))
  let X := W.filter (fun z => decide (15<G.deg H z))
  let C := G.closed H v
  let F := G.outside H [v]
  have hp : J++X~W := List.perm_append_comm.trans (List.filter_append_perm _ _)
  have hW : W.length=15 := hvD
  have hm : 7≤J.length := by
    have hJ : J=T.filter (G.adj v) := by
      simp only [J,W,T,List.filter_filter,Bool.and_comm]
    rw [hJ]
    exact hd
  have hWN : W.Nodup := (List.filter_sublist ..).nodup hc.1
  have hJN : J.Nodup := (List.filter_sublist ..).nodup hWN
  have hXN : X.Nodup := (List.filter_sublist ..).nodup hWN
  have hWH : W⊆H := (List.filter_sublist ..).subset
  have hJW : J⊆W := (List.filter_sublist ..).subset
  have hXW : X⊆W := (List.filter_sublist ..).subset
  have hreg : ∀ z∈J,G.deg H z=15 := by
    intro z hz
    have hh : G.deg H z≤15 := by simpa using (List.mem_filter.mp hz).2
    have hh' := hD z (hWH (hJW hz))
    change 15≤G.deg H z at hh'
    omega
  have hvW : v∉W := by simp [W,G.loopless]
  have hC : v::W~C := by
    have hCN : C.Nodup := (List.filter_sublist ..).nodup hc.1
    have hsub : v::W⊆C := by
      intro z hz
      rcases List.mem_cons.mp hz with h|h
      · subst z; simp [C,Graph.closed,hv]
      · obtain ⟨hzH,hzV⟩ := List.mem_filter.mp h
        simp [C,Graph.closed,hzH,hzV]
    have hCsum : C.length=16 := by rw [show C=G.closed H v from rfl,G.closed_length hc.1 hv,hvD]
    have hn' := List.nodup_cons.mpr ⟨hvW,hWN⟩
    have hs : C⊆v::W := subset_of_equal_size hn' hCN hsub (by simp [hCsum,hW])
    exact (List.perm_ext_iff_of_nodup hn' hCN).mpr (fun x => ⟨fun h => hsub h,fun h => hs h⟩)
  have hCL : C.length=16 := by
    have h := hC.length_eq
    simp [hW] at h
    omega
  have hCommon : FewCross G J W := by
    intro x hx y hy hne hxy
    have hxH := hWH (hJW hx)
    have hyH := hWH (hJW hy)
    have h := core_common_bound hs hb i ha hc hP hD hxH hyH hne hxy
    change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-28 at h
    rw [hreg x hx,hreg y hy] at h
    let Q := W.filter (fun z => G.adj x z && G.adj y z)
    have hQn : Q.Nodup := (List.filter_sublist ..).nodup hWN
    have hNn := List.nodup_cons.mpr ⟨fun hz => hvW (List.mem_filter.mp hz).1,hQn⟩
    have hsub : v::Q⊆H.filter (fun z => G.adj x z && G.adj y z) := by
      intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z
        have h1 := (G.symm x v).trans (List.mem_filter.mp (hJW hx)).2
        have h2 := (G.symm y v).trans (List.mem_filter.mp (hJW hy)).2
        exact List.mem_filter.mpr ⟨hv,by rw [h1,h2]; rfl⟩
      · obtain ⟨h1,h2⟩ := List.mem_filter.mp e
        exact List.mem_filter.mpr ⟨hWH h1,h2⟩
    have hh := hNn.length_le_of_subset hsub
    change Q.length+1≤_ at hh
    change Q.length≤1
    omega
  have hDense : L.edges2 J+2*L.cross X J≤70-2*(X.length : Int) := by
    have hcN : C.Nodup := (List.filter_sublist ..).nodup hc.1
    have hcH : C⊆H := (List.filter_sublist ..).subset
    have hWC : W⊆C := fun _ hz => hC.mem_iff.mp (List.mem_cons.mpr (Or.inr hz))
    have hXC : X⊆C := fun _ hz => hWC (hXW hz)
    have hXdeg : ∀ x∈X,16≤G.deg H x := fun x hx => by
      have hh : 15<G.deg H x := by simpa using (List.mem_filter.mp hx).2
      omega
    have hpair := diff_perm hcN hXN hXC
    have hPL := hpair.length_eq
    simp only [List.length_append,hCL] at hPL
    have h2 := G.cross_perm_left hpair H
    rw [G.cross_append_left] at h2
    have h3 := G.cross_ge_of_deg X H 16 hXdeg
    have h4 := G.cross_ge_of_deg (diff C X) H 15
      (fun z hz => hD z (hcH (mem_diff.mp hz).1))
    have hcross : 240+(X.length : Int)≤G.cross C H := by omega
    have hcap := (final_centre_budget hs hb i ha hc hP hD hv hvD).2.1
    change G.edges2 H-G.edges2 F-240≤_ at hcap
    have hcap' : G.edges2 H-G.edges2 F-240≤70 := by rcases ha with h|h <;> subst a <;> omega
    have hcut := G.removed_exact H C F (G.closed_perm H v)
    have hcom := complement_edges G hcN
    change G.edges2 C+L.edges2 C=_ at hcom
    rw [hCL] at hcom
    have hWcost := edges2_partition L (show [v]++W~C from hC)
    have hparts := edges2_partition L hp
    rw [L.cross_sym J X] at hparts
    have h1 := L.cross_nonneg [v] [v]
    have h2 := L.cross_nonneg [v] W
    have h3 := L.cross_nonneg X X
    change 0≤L.edges2 [v] at h1
    change 0≤L.edges2 X at h3
    omega
  obtain ⟨K,hKJ,hK,hKL⟩ := clique5_mixed G hWN hp hW hm hCommon hDense
  have hvK : v∉K := fun h => hvW (hJW (hKJ h))
  have hKI : Clique G (v::K) := ⟨List.nodup_cons.mpr ⟨hvK,hK.1⟩,fun x hx y hy he => by
    rcases List.mem_cons.mp hx with e|hx
    · subst x
      rcases List.mem_cons.mp hy with e|hy
      · exact False.elim (he e.symm)
      · exact (List.mem_filter.mp (hJW (hKJ hy))).2
    · rcases List.mem_cons.mp hy with e|hy
      · subst y
        exact (G.symm _ _).trans (List.mem_filter.mp (hJW (hKJ hx))).2
      · exact hK.2 x hx y hy he⟩
  refine ⟨v::K,?_,hKI,by simp [hKL],?_⟩
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hv) (fun hz => hWH (hJW (hKJ hz)))
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hvD) (fun hz => hreg z (hKJ hz))

end RegularClique
#print axioms core_regular_k6

end EG617R14End