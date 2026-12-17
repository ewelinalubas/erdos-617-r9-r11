import Erdos617_R13_R16_Etap29
namespace EG617R15End
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish EG617Higher
open EG617R14F55 EG617R14F41 EG617R14End EG617R14Terminal EG617Regular6
open EG617R15 EG617R15Small EG617R15Large
section Centres
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)

include hb in
theorem no_centres_budget38 {H : List (Fin 226)} (hn : H.Nodup)
    (hD : ∀ x∈H,16≤(colorGraph c hs i).deg H x)
    (hCommon : CommonBound16 (colorGraph c hs i) H)
    (hKno : ∀ Q : List (Fin 226), Q⊆H → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (hBudget : ∀ {x}, x∈H → (colorGraph c hs i).deg H x=16 →
      (colorGraph c hs i).edges2 H-(colorGraph c hs i).edges2 ((colorGraph c hs i).outside H [x])≤348)
    (hStrong : ∀ {x}, x∈H → (colorGraph c hs i).deg H x=16 →
       342 < (colorGraph c hs i).edges2 H-(colorGraph c hs i).edges2 ((colorGraph c hs i).outside H [x]) →
       ∀ z∈(colorGraph c hs i).outside H [x],15≤(colorGraph c hs i).deg ((colorGraph c hs i).outside H [x]) z)
    (hvertex : let G := colorGraph c hs i
      let T := H.filter (fun z => !(decide (16<G.deg H z)))
      ∃ v∈T, G.deg H v=16 ∧ 7≤G.deg T v) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  let T := H.filter (fun z => G.deg H z==16)
  obtain ⟨K0,hK0H,hK0,hK0L,hK0r⟩ := regular_k6_16 G hn hD hCommon hBudget hvertex
  have hK0T : K0⊆T := fun x hx => List.mem_filter.mpr ⟨hK0H hx,by have h:=hK0r x hx; change G.deg H x=16 at h; simp [h]⟩
  obtain ⟨Q,hQ,hQT,_,hQL,hMax⟩ := maximal_clique_extension G hK0 hK0T
  let B := H.filter (fun z => Q.all (G.adj z))
  let K := Q++B
  have hQH : Q⊆H := fun _ h => (List.mem_filter.mp (hQT h)).1
  have hqr : ∀ z∈Q,G.deg H z=16 := fun z hz => by simpa using (List.mem_filter.mp (hQT hz)).2
  have hBM {z : Fin 226} : z∈B ↔ z∈H ∧ CompleteTo G Q z := by simp [B,CompleteTo]
  have hBH : B⊆H := fun _ hz => (hBM.mp hz).1
  have hBQ : ∀ z∈B,z∉Q := by
    intro z hz hq
    have hh := (hBM.mp hz).2 z hq
    rw [G.loopless] at hh
    contradiction
  have hbr : ∀ z∈B,17≤G.deg H z := by
    intro z hz
    have h := hD z (hBH hz)
    change 16≤G.deg H z at h
    by_cases hzD : G.deg H z=16
    · have hT : z∈T := List.mem_filter.mpr ⟨hBH hz,by simp [hzD]⟩
      exact False.elim (hBQ z hz (hMax z hT (hBM.mp hz).2))
    · omega
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hn
  have hKn : K.Nodup := List.nodup_append.mpr ⟨hQ.1,hBn,
    fun x hx y hy he => hBQ y hy (he ▸ hx)⟩
  have hKH : K⊆H := fun _ hz => (List.mem_append.mp hz).elim (fun h => hQH h) (fun h => hBH h)
  have hQ6 : 6≤Q.length := by omega
  have hK6 : 6≤K.length := by simp [K]; omega
  have hclose : ∀ u∈Q,K⊆G.closed H u := by
    intro u hu z hz
    rcases List.mem_append.mp hz with hz|hz
    · refine List.mem_filter.mpr ⟨hQH hz,?_⟩
      by_cases he : z=u
      · simp [he]
      · simp [hQ.2 u hu z hz (Ne.symm he)]
    · exact List.mem_filter.mpr ⟨hBH hz,by simp [(G.symm u z).trans ((hBM.mp hz).2 u hu)]⟩
  have hex : ∀ y∈H,y∉K → ∃ u∈Q,G.adj y u=false := by
    intro y hy hyn
    apply Classical.byContradiction
    intro hh
    have hComp : CompleteTo G Q y := by
      intro u hu
      cases he : G.adj y u
      · exact False.elim (hh ⟨u,hu,he⟩)
      · rfl
    exact hyn (List.mem_append.mpr (Or.inr (hBM.mpr ⟨hy,hComp⟩)))
  have gap (y : Fin 226) (hy : y∈H) (hyn : y∉K) :
      (G.deg K y : Int)≤(G.deg H y : Int)-14 := by
    obtain ⟨u,hu,hu0⟩ := hex y hy hyn
    have hne : y≠u := fun h => hyn (List.mem_append.mpr (Or.inl (h.symm ▸ hu)))
    have hh := hCommon hy (hQH hu) hne hu0
    change ((H.filter (fun z => G.adj y z && G.adj u z)).length : Int) ≤
      (G.deg H y : Int)+G.deg H u-30 at hh
    rw [hqr u hu] at hh
    have hsub : K.filter (G.adj y)⊆H.filter (fun z => G.adj y z && G.adj u z) := by
      intro z hz
      obtain ⟨hz,hA⟩ := List.mem_filter.mp hz
      have hzC := List.mem_filter.mp (hclose u hu hz)
      have hne : z≠u := by intro h; subst z; rw [hu0] at hA; contradiction
      have hh : G.adj u z=true := by simpa [Graph.closed,hne] using hzC.2
      exact List.mem_filter.mpr ⟨hzC.1,by simp [hA,hh]⟩
    have h := ((List.filter_sublist ..).nodup hKn).length_le_of_subset hsub
    change G.deg K y≤_ at h
    omega
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<Q.length)
  have hK16 : K.length≤17 := by
    have h := hKn.length_le_of_subset (hclose u hu)
    rw [G.closed_length hn (hQH hu),hqr u hu] at h
    exact h
  let e : Int := G.cross K H-16*(K.length : Int)
  let m : Int := (K.length : Int)*((K.length : Int)-1)-G.edges2 K
  have he : 0≤e := by
    have h := G.cross_ge_of_deg K H 16 (fun x hx => hD x (hKH hx))
    dsimp [e]
    omega
  have hm : 0≤m := by
    have h := G.cross_self_bound K
    change G.edges2 K≤_ at h
    dsimp [m]
    omega
  have Lm : m=L.edges2 K := by
    have h := complement_edges G hKn
    change G.edges2 K+L.edges2 K=_ at h
    dsimp [m]
    omega
  have cut (b : Int) (z : Fin 226) (hz : z∈Q)
      (hx : ∀ x∈H,x∉K → (G.deg K x : Int)≤(G.deg H x : Int)-16+b) :
      272+2*((K.length : Int)-b)*(17-(K.length : Int))+2*e+m ≤
        G.edges2 H-G.edges2 (G.outside H [z]) := by
    let C := G.closed H z
    let F := G.outside H [z]
    have hnC : C.Nodup := (List.filter_sublist ..).nodup hn
    have hCL : C.length=17 := by rw [show C=G.closed H z from rfl,G.closed_length hn (hQH hz),hqr z hz]
    have hh := loss_from_completion17 G b (G.closed_perm H z) hnC hCL hKn (hclose z hz)
      (fun z hz hzk => hx z (List.mem_filter.mp hz).1 hzk)
    have hcap := G.cross_self_bound (diff C K)
    have hlen := diff_len hnC hKn (hclose z hz)
    change (diff C K).length+K.length=C.length at hlen
    change G.edges2 (diff C K)≤_ at hcap
    have hli : ((diff C K).length : Int)=17-(K.length : Int) := by omega
    rw [hli] at hcap
    change _≤G.edges2 H-G.edges2 F
    change 272+2*((K.length : Int)-b)*(17-(K.length : Int))+2*e+m+
      ((17-(K.length : Int))*(17-(K.length : Int)-1)-G.edges2 (diff C K))
      ≤G.edges2 H-G.edges2 F at hh
    omega
  have hpre := cut 2 u hu (fun x hx hK => by have h := gap x hx hK; omega)
  have hupp := hBudget (hQH hu) (hqr u hu)
  change G.edges2 H-G.edges2 (G.outside H [u])≤348 at hupp
  have k13 : 14≤K.length := by
    by_cases h : 14≤K.length
    · exact h
    · have hcases : K.length=6 ∨ K.length=7 ∨ K.length=8 ∨ K.length=9 ∨
          K.length=10 ∨ K.length=11 ∨ K.length=12 ∨ K.length=13 := by omega
      rcases hcases with h|h|h|h|h|h|h|h <;> rw [h] at hpre <;> omega
  have nonedge (h14 : 15≤K.length) :
      ∃ x∈B, ∃ y∈B, x≠y ∧ G.adj x y=false := by
    have hh : ¬ Clique G K := fun h =>
      (by omega : ¬ K.length≤14) (clique_len_le14 G h hKH hKno)
    obtain ⟨x,hx,y,hy,hne,h0⟩ := has_gap G hh hKn
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · rw [hQ.2 x hx y hy hne] at h0
      contradiction
    · rw [(G.symm x y).trans ((hBM.mp hy).2 x hx)] at h0
      contradiction
    · rw [(hBM.mp hx).2 y hy] at h0
      contradiction
    · exact ⟨x,hx,y,hy,hne,h0⟩
  have pair_e {x y : Fin 226} (hx : x∈B) (hy : y∈B) (hne : x≠y) :
      (G.deg H x : Int)+G.deg H y-32+(B.length : Int)-2≤e := by
    let U := diff B [x,y]
    have hN : ([x,y] : List (Fin 226)).Nodup := by simp [hne]
    have hsub : [x,y]⊆B := by simpa using And.intro hx hy
    have hpp := diff_perm hBn hN hsub
    have hLL := diff_len hBn hN hsub
    change U.length+2=B.length at hLL
    have h1 := G.cross_ge_of_deg U H 17 (fun x hx => hbr x (mem_diff.mp hx).1)
    have h2 := G.cross_ge_of_deg Q H 16 (fun x hx => Nat.le_of_eq (hqr x hx).symm)
    have h3 := G.cross_perm_left hpp H
    rw [G.cross_append_left] at h3
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h3
    change G.cross U H+((G.deg H x : Int)+G.deg H y) = G.cross B H at h3
    dsimp [e,K]
    rw [Graph.cross_append_left,List.length_append,Int.natCast_add]
    omega

  have k15extra : K.length=15 → 24≤2*e+m := by
    intro hk
    obtain ⟨x,hx,y,hy,hne,h0⟩ := nonedge (by omega)
    have hxK : x∈K := List.mem_append.mpr (Or.inr hx)
    have hyK : y∈K := List.mem_append.mpr (Or.inr hy)
    have hcommon := hCommon (hBH hx) (hBH hy) hne h0
    change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-30 at hcommon
    have hsub : K.filter (fun z => G.adj x z && G.adj y z) ⊆
        H.filter (fun z => G.adj x z && G.adj y z) := fun z hz => by
      obtain ⟨hz,h⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨hKH hz,h⟩
    have hh := ((List.filter_sublist ..).nodup hKn).length_le_of_subset hsub
    have ht := missing_pair_common_sum G hKn hxK hyK hne h0
    rw [hk,← Lm] at ht
    have heK := pair_e hx hy hne
    have hbc : 2≤B.length := by
      have hl := (show ([x,y] : List (Fin 226)).Nodup from by simp [hne]).length_le_of_subset
        (show [x,y]⊆B from by simpa using And.intro hx hy)
      exact hl
    omega
  have k15 : K.length≤15 := by
    by_cases h : K.length≤15
    · exact h
    · exfalso
      obtain ⟨x,hx,y,hy,hne,h0⟩ := nonedge (by omega)
      have hc' := hCommon (hBH hx) (hBH hy) hne h0
      change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
        (G.deg H x : Int)+G.deg H y-30 at hc'
      have hsub : Q⊆H.filter (fun z => G.adj x z && G.adj y z) :=
        fun z hz => List.mem_filter.mpr ⟨hQH hz,by simp [(hBM.mp hx).2 z hz,(hBM.mp hy).2 z hz]⟩
      have hh := hQ.1.length_le_of_subset hsub
      have heK := pair_e hx hy hne
      have hkL : K.length=Q.length+B.length := List.length_append
      have he' : (K.length : Int)-4≤e := by omega
      have hcap := color_tur_cap_general hs hb i hKn 1
      change G.edges2 K≤_ at hcap
      rcases (show K.length=16 ∨ K.length=17 by omega) with hk|hk
      · rw [hk] at hpre hcap he'
        dsimp only [m] at hpre
        rw [hk] at hpre
        omega
      · rw [hk] at hpre hcap he'
        dsimp only [m] at hpre
        rw [hk] at hpre
        omega
  have child (w : Fin 226) (hw : w∈Q) :
      ∀ z∈G.outside H [w],15≤G.deg (G.outside H [w]) z := by
    apply hStrong (hQH hw) (hqr w hw)
    change 342<G.edges2 H-G.edges2 (G.outside H [w])
    have hh := cut 2 w hw (fun x hx hk => by have h := gap x hx hk; omega)
    rcases (show K.length=14 ∨ K.length=15 by omega) with h|h
    · rw [h] at hh
      omega
    · have h' := k15extra h
      rw [h] at hh
      omega
  have hpre' := cut 1 u hu (fun x hx hk => by
    obtain ⟨w,hw,hw0⟩ := hex x hx hk
    have hn' : x≠w := fun he => hk (List.mem_append.mpr (Or.inl (he.symm ▸ hw)))
    have hxF : x∈G.outside H [w] := by
      apply G.outside_mem.mpr
      refine ⟨hx,by simpa using hn',?_⟩
      intro z hz
      have hz' : z=w := by simpa using hz
      subst z
      exact (G.symm _ _).trans hw0
    have hmin := child w hw x hxF
    have hh := deg_split G (G.closed_perm H w) x
    have hdeg := deg_mono G hKn (hclose w hw) (x:=x)
    omega)
  rcases (show K.length=14 ∨ K.length=15 by omega) with h|h
  · rw [h] at hpre'
    omega
  · have hh := k15extra h
    rw [h] at hpre'
    omega


theorem vertex_of_enough_regular (G : Graph (Fin 226)) {H : List (Fin 226)} {a : Nat}
    (hn : H.Nodup) (hB : G.Bound H a) (hD : ∀ x∈H,16≤G.deg H x)
    (_ha : 1≤a) (hE : G.edges2 H+7*(a : Int)+1≤17*(H.length : Int)) :
    let T := H.filter (fun z => !(decide (16<G.deg H z)))
    ∃ v∈T, G.deg H v=16 ∧ 7≤G.deg T v := by
  let T := H.filter (fun z => !(decide (16<G.deg H z)))
  let X := H.filter (fun z => decide (16<G.deg H z))
  have hp : X++T~H := List.filter_append_perm _ _
  have hL := hp.length_eq
  simp only [List.length_append] at hL
  have hTS : T⊆H := (List.filter_sublist ..).subset
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hreg : ∀ x∈T,G.deg H x=16 := by
    intro x hx
    have hu : G.deg H x≤16 := by simpa using (List.mem_filter.mp hx).2
    have hl := hD x (hTS hx)
    omega
  have heX := G.cross_ge_of_deg X H 17 (fun x hx => by
    have hh : 16<G.deg H x := by simpa using (List.mem_filter.mp hx).2
    omega)
  have heT := G.cross_ge_of_deg T H 16 (fun x hx => Nat.le_of_eq (hreg x hx).symm)
  have he := G.cross_perm_left hp H
  rw [G.cross_append_left] at he
  change G.cross X H+G.cross T H=G.edges2 H at he
  have ht : 7*a+1≤T.length := by omega
  have hlo := score_nonneg G 7 a T hTN (G.bound_mono hB hTS)
  unfold score at hlo
  change ∃ v∈T,G.deg H v=16 ∧ 7≤G.deg T v
  apply Classical.byContradiction
  intro hno
  have hu : ∀ x∈T,G.deg T x≤6 := fun x hx => by
    have hh : ¬7≤G.deg T x := fun h => hno ⟨x,hx,hreg x hx,h⟩
    omega
  have hh := G.cross_le_of_deg T T 6 hu
  change G.edges2 T≤_ at hh
  omega

end Centres
/-- The two small-subgraph inequalities in Part II of manuscript 48.
Ordered edge counts are used, so 628 and 682 mean 314 and 341 edges. -/
def SharpSmall91 (G : Graph (Fin 226)) (H : List (Fin 226)) : Prop :=
  ∀ S : List (Fin 226), S.Nodup → S⊆H → G.Bound S 3 →
    (S.length=43 → 628≤G.edges2 S) ∧ (S.length=44 → 682≤G.edges2 S)

section Transfer
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
local notation "G" => colorGraph c hs i

include hb in
theorem noK15_H91 {H : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (Q : List (Fin 226)) (hQ : Q⊆H) (hq : Clique G Q) (hL : Q.length=15) : False :=
  no_core_clique hs hb hc (by decide) (by decide) hq hQ hL

include hb in
theorem cutA4_H91 {H S C F : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hp : C++F~S) (hB : (colorGraph c hs i).Bound S 4)
    (hd : ∀ z∈C,C.length-1≤(colorGraph c hs i).deg S z) :
    (C.length=15 → 208+2*((F.length : Int)-28)≤(colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F) ∧
    (C.length=16 → 240+min (4*((F.length : Int)-28)-8) (2*((F.length : Int)-14)-6)≤
      (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F) := by
  have hCS : C⊆S := fun _ hz => hp.mem_iff.mp (List.mem_append.mpr (Or.inl hz))
  have hFS : F⊆S := fun _ hz => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hz))
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.1
  have hK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
  have pair : ∀ I : List (Fin 226), I⊆C → (colorGraph c hs i).Ind I → I.length=2 → (F.length : Int)-28≤(colorGraph c hs i).cross I F := by
    intro I hIC hI hIL
    let T := (colorGraph c hs i).outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTH : T⊆H := fun _ hz => hSH (hFS ((colorGraph c hs i).outside_mem.mp hz).1)
    have hT := remainder_ind G hp hB hIC hI
    rw [hIL] at hT
    have hh := length_cap G hTN hT (n:=29) (fun Q hQn hQT hQL hQB =>
      core91_no_b29 hs hb i hc hQn (fun _ hz => hTH (hQT hz)) hQL hQB)
    exact cross_of_remainder_cap G hn hp hIC (show T.length≤28 by omega)
  constructor
  · intro h
    have hcut := split_cut_pair G hn hp hd (by omega)
      (fun hC => hK C hCS hC h) ((F.length : Int)-28) pair
    rw [h] at hcut
    omega
  · intro h
    apply split_cut_sixteen G hn hp (by simpa [h] using hd) h hK _ _ pair
    intro I hIC hI hIL
    let T := (colorGraph c hs i).outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTS : T⊆S := fun _ hz => hFS ((colorGraph c hs i).outside_mem.mp hz).1
    have hh := remainder_ind G hp hB hIC hI
    rw [hIL] at hh
    exact cross_of_remainder_cap G hn hp hIC
      (clique_len_le14 G (bound_one_clique G hTN hh) hTS hK)

theorem common_from_dom32 (L : Graph (Fin 226)) {S : List (Fin 226)} (hn : S.Nodup)
    (hDom : ∀ {x y}, x∈S → y∈S → x≠y → L.adj x y=false →
      (L.outside S [x,y]).length+32≤S.length) : CommonBound16 L S := by
  intro x y hx hy hne hxy
  have hh := outside_pair_common L hn hx hy hne hxy
  have hd := hDom hx hy hne hxy
  omega

theorem child_min14_from_dom32 (L : Graph (Fin 226)) {S : List (Fin 226)} (hn : S.Nodup)
    (hDom : ∀ {x y}, x∈S → y∈S → x≠y → L.adj x y=false →
      (L.outside S [x,y]).length+32≤S.length)
    {v : Fin 226} (hv : v∈S) (hvd : L.deg S v=16)
    {y : Fin 226} (hy : y∈L.outside S [v]) : 14≤L.deg (L.outside S [v]) y := by
  let F := L.outside S [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  obtain ⟨hyS,hyv,hy0⟩ := L.outside_mem.mp hy
  have hvy : v≠y := fun e => hyv (by simp [e])
  have hh := hDom hv hyS hvy (hy0 v (by simp))
  have he : L.outside F [y] = L.outside S [v,y] := by
    unfold F Graph.outside
    simp only [List.filter_filter]
    apply List.filter_congr
    intro z hz
    simp [Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
  have h₁ := (L.closed_perm S v).length_eq
  have h₂ := (L.closed_perm F y).length_eq
  simp only [List.length_append,L.closed_length hn hv,hvd] at h₁
  simp only [List.length_append,L.closed_length hFN hy,he] at h₂
  change 16+1+F.length=S.length at h₁
  change 14≤L.deg F y
  omega

include hb in
theorem lift91_A4_small {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hh : SharpSmall91 G H) (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 4)
    (hSL : S.length=58 ∨ S.length=59) :
    (S.length=58 → 82≤(colorGraph c hs i).pot 15 S 4) ∧
    (S.length=58 → (∀ z∈S,14≤(colorGraph c hs i).deg S z) → 84≤(colorGraph c hs i).pot 15 S 4) ∧
    (S.length=59 → 109≤(colorGraph c hs i).pot 15 S 4) := by
  have hspos : S≠[] := by intro hf; rcases hSL with h|h <;> simp [hf] at h
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S hspos
  let C := (colorGraph c hs i).closed S v
  let F := (colorGraph c hs i).outside S [v]
  have hp : C++F~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFH : F⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp hz).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : (colorGraph c hs i).Bound F 3 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hcL : C.length=(colorGraph c hs i).deg S v+1 := (colorGraph c hs i).closed_length hn hv
  have hlen := hp.length_eq
  simp only [List.length_append,hcL] at hlen
  have hlo := degree_ge_alpha4_r15 hs hb i hn hB
    (fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL) hv
  have hcut := cutA4_H91 hs hb i hc hn hSH hp hB
    (fun z hz => by rw [hcL]; have ht := hm z (hCS hz); omega)
  have hdrop := drop_closed G 15 4 S hn hv hm (by decide)
  change (colorGraph c hs i).pot 15 F 3+(((colorGraph c hs i).deg S v : Int)+1-15)*(((colorGraph c hs i).deg S v : Int)+1-15)≤_ at hdrop
  have h43 := (hh F hFN hFH hBF).1
  have h44 := (hh F hFN hFH hBF).2
  have b58 (hL : S.length=58) : 14≤(colorGraph c hs i).deg S v → 84≤(colorGraph c hs i).pot 15 S 4 := by
    intro hd
    by_cases h : (colorGraph c hs i).deg S v=14
    · have hFL : F.length=43 := by omega
      have he := h43 hFL
      have hcu := hcut.1 (by omega)
      rw [hFL] at hcu
      unfold Graph.pot
      omega
    · have he := (colorGraph c hs i).cross_ge_of_deg S S 15 (fun z hz => Nat.le_trans (by omega) (hm z hz))
      change (S.length : Int)*15≤(colorGraph c hs i).edges2 S at he
      unfold Graph.pot
      omega
  refine ⟨?_,fun hL hd => b58 hL (hd _ hv),?_⟩
  · intro hL
    by_cases h : 14≤(colorGraph c hs i).deg S v
    · exact Int.le_trans (by decide) (b58 hL h)
    · have hn' : (colorGraph c hs i).deg S v=13 := by omega
      have he := h44 (by omega)
      rw [hn'] at hdrop
      unfold Graph.pot at hdrop ⊢
      omega
  · intro hL
    rcases (show (colorGraph c hs i).deg S v=14 ∨ (colorGraph c hs i).deg S v=15 ∨ 16≤(colorGraph c hs i).deg S v by omega) with h|h|h
    · have hFL : F.length=44 := by omega
      have he := h44 hFL
      have hcu := hcut.1 (by omega)
      rw [hFL] at hcu
      unfold Graph.pot
      omega
    · have hFL : F.length=43 := by omega
      have he := h43 hFL
      have hcu := hcut.2 (by omega)
      rw [hFL] at hcu
      unfold Graph.pot
      omega
    · have he := (colorGraph c hs i).cross_ge_of_deg S S 16 (fun z hz => Nat.le_trans h (hm z hz))
      change (S.length : Int)*16≤(colorGraph c hs i).edges2 S at he
      unfold Graph.pot
      omega

include hb in
theorem lift91_A4_60 {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hh : SharpSmall91 G H) (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 4)
    (hL : S.length=60) : 130≤(colorGraph c hs i).pot 15 S 4 := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S (by intro h; simp [h] at hL)

  let C := (colorGraph c hs i).closed S v
  let F := (colorGraph c hs i).outside S [v]
  have hp : C++F~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
  have hFH : F⊆H := fun _ hz => hSH (hFS hz)
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : (colorGraph c hs i).Bound F 3 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hCL : C.length=(colorGraph c hs i).deg S v+1 := (colorGraph c hs i).closed_length hn hv
  have hlen := hp.length_eq
  simp only [List.length_append,hCL,hL] at hlen
  have hcutD : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x := fun x hx => by
    have hh := hm x (hCS hx)
    omega
  have noK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hQL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hQL

  have hmin := degree_ge_alpha4_r15 hs hb i hn hB noK hv
  rcases (show (colorGraph c hs i).deg S v=15 ∨ (colorGraph c hs i).deg S v=16 ∨ 17≤(colorGraph c hs i).deg S v by omega) with h|h|h
  · have hFL : F.length=44 := by omega
    have hcut := (cutA4_H91 hs hb i hc hn hSH hp hB hcutD).2 (by omega)
    rw [hFL] at hcut
    have hb' := (hh F hFN hFH hBF).2 hFL
    unfold Graph.pot
    omega
  · apply Classical.byContradiction
    intro hno
    have hd : ∀ z∈S,16≤(colorGraph c hs i).deg S z := fun z hz => by have ht := hm z hz; omega
    have he : (colorGraph c hs i).edges2 S≤968 := by
      have hpar := (colorGraph c hs i).edges2_even S
      unfold Graph.pot at hno
      omega
    have hdom : ∀ {x y}, x∈S → y∈S → x≠y → (colorGraph c hs i).adj x y=false →
        ((colorGraph c hs i).outside S [x,y]).length+32≤S.length := by
      intro x y hx hy hne hxy
      let T := (colorGraph c hs i).outside S [x,y]
      have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
      have hTS : T⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
      have hBT := (colorGraph c hs i).outside_bound hB (ind_pair G hne hxy) (by simpa using And.intro hx hy)
      have hh := length_cap G hTn hBT (n:=29) (fun Q hQn hQT hQL hQB =>
        core91_no_b29 hs hb i hc hQn (fun _ hz => hSH (hTS (hQT hz))) hQL hQB)
      change T.length+32≤S.length
      omega
    have hvtx := vertex_of_enough_regular G hn hB hd (by decide) (by omega)
    apply no_centres_budget35 hs hb i hn hd (common_from_dom32 G hn hdom) noK _ hvtx
    intro w hw hwd
    let T := (colorGraph c hs i).outside S [w]
    have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTH : T⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp hz).1
    have hBT : (colorGraph c hs i).Bound T 3 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single w) (by simpa using hw)
    have hTL : T.length=43 := by
      have ht := ((colorGraph c hs i).closed_perm S w).length_eq
      simp only [List.length_append,(colorGraph c hs i).closed_length hn hw,hwd,hL] at ht
      change 16+1+T.length=60 at ht
      omega
    have hT := (hh T hTn hTH hBT).1 hTL
    change (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 T≤342
    omega
  · have he := (colorGraph c hs i).cross_ge_of_deg S S 17 (fun z hz => Nat.le_trans h (hm z hz))
    change (S.length : Int)*17≤(colorGraph c hs i).edges2 S at he
    unfold Graph.pot
    omega

include hb in
theorem lift91_A5_74 {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hh : SharpSmall91 G H) (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 5)
    (hL : S.length=74) (hd : ∀ z∈S,14≤(colorGraph c hs i).deg S z) :
    131≤(colorGraph c hs i).pot 15 S 5 ∧ ((∃ z∈S,(colorGraph c hs i).deg S z=14) → 137≤(colorGraph c hs i).pot 15 S 5) := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S (by intro h; simp [h] at hL)

  let C := (colorGraph c hs i).closed S v
  let F := (colorGraph c hs i).outside S [v]
  have hp : C++F~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
  have hFH : F⊆H := fun _ hz => hSH (hFS hz)
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : (colorGraph c hs i).Bound F 4 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hCL : C.length=(colorGraph c hs i).deg S v+1 := (colorGraph c hs i).closed_length hn hv
  have hlen := hp.length_eq
  simp only [List.length_append,hCL,hL] at hlen
  have hcutD : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x := fun x hx => by
    have hh := hm x (hCS hx)
    omega
  have noK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hQL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hQL

  have hmin := hd v hv
  by_cases h : (colorGraph c hs i).deg S v=14
  · have hFL : F.length=59 := by omega
    have ht := (lift91_A4_small hs hb i hc hh hFN hFH hBF (Or.inr hFL)).2.2 hFL
    have hc' := alpha5_fifteen_cut15 hs hb i hn hp (by omega)
      (fun z hz => hd z (hCS hz)) hB noK
    rw [hFL] at hc'
    unfold Graph.pot at ht ⊢
    exact ⟨by omega,fun _ => by omega⟩
  have hNot : ¬∃ z∈S,(colorGraph c hs i).deg S z=14 := fun ⟨z,hz,hz'⟩ => h (by have ht := hm z hz; omega)
  refine ⟨?_,fun h => False.elim (hNot h)⟩
  by_cases h' : (colorGraph c hs i).deg S v=15
  · have hFL : F.length=58 := by omega
    have ht := (lift91_A4_small hs hb i hc hh hFN hFH hBF (Or.inl hFL)).1 hFL
    have hcut := alpha5_sixteen_cut15 hs hb i hn hp (by omega)
      (fun z hz => by have ht := hm z (hCS hz); omega) hB noK
    have hcut' : (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F≥288 := by
      rw [hFL] at hcut
      exact hcut
    unfold Graph.pot at ht ⊢
    omega
  · have he := (colorGraph c hs i).cross_ge_of_deg S S 16 (fun z hz => Nat.le_trans (by omega) (hm z hz))
    change (S.length : Int)*16≤(colorGraph c hs i).edges2 S at he
    unfold Graph.pot
    omega

include hb in
/-- At minimum degree 16, domination of 31 vertices can be strengthened
to 32 if the complement of a 31-vertex dominated set has enough edges. -/
theorem upgrade_dom31 {S : List (Fin 226)} {E R : Int} (hn : S.Nodup)
    (hD : ∀ x∈S,16≤(colorGraph c hs i).deg S x) (hE : (colorGraph c hs i).edges2 S≤E) (hR : E+454<992+R)
    (base : ∀ {x y}, x∈S → y∈S → x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside S [x,y]).length+31≤S.length)
    (rem : ∀ {x y}, x∈S → y∈S → x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside S [x,y]).length+31=S.length → R≤(colorGraph c hs i).edges2 ((colorGraph c hs i).outside S [x,y])) :
    ∀ {x y}, x∈S → y∈S → x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside S [x,y]).length+32≤S.length := by
  intro x y hx hy hne hxy
  let T := (colorGraph c hs i).outside S [x,y]
  have ht := base hx hy hne hxy
  by_cases he : T.length+31=S.length
  · have ht' := rem hx hy hne hxy he
    change R≤(colorGraph c hs i).edges2 T at ht'
    let U := diff S T
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTS : T⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
    have hUn : U.Nodup := diff_nodup hn
    have hu := diff_len hn hTN hTS
    change U.length+T.length=S.length at hu
    have hUl : U.length=31 := by omega
    have hcut := (colorGraph c hs i).removed_exact S U T (diff_perm hn hTN hTS)
    have hdeg := (colorGraph c hs i).cross_ge_of_deg U S 16 (fun z hz => hD z (mem_diff.mp hz).1)
    rw [hUl] at hdeg
    have hcap := color_tur_cap_general hs hb i hUn 2
    rw [hUl] at hcap
    omega
  · change T.length+32≤S.length
    change T.length+31≤S.length at ht
    omega

include hb in
theorem lift91_A5_75 {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hh : SharpSmall91 G H) (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 5)
    (hL : S.length=75) : 160≤(colorGraph c hs i).pot 15 S 5 := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S (by intro h; simp [h] at hL)

  let C := (colorGraph c hs i).closed S v
  let F := (colorGraph c hs i).outside S [v]
  have hp : C++F~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
  have hFH : F⊆H := fun _ hz => hSH (hFS hz)
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : (colorGraph c hs i).Bound F 4 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hCL : C.length=(colorGraph c hs i).deg S v+1 := (colorGraph c hs i).closed_length hn hv
  have hlen := hp.length_eq
  simp only [List.length_append,hCL,hL] at hlen
  have hcutD : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x := fun x hx => by
    have hh := hm x (hCS hx)
    omega
  have noK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hQL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hQL

  have hmin := degree_deficit15 G (d:=0) hc hn hSH hB (by omega) hv
  rcases (show (colorGraph c hs i).deg S v=14 ∨ (colorGraph c hs i).deg S v=15 ∨ (colorGraph c hs i).deg S v=16 ∨ 17≤(colorGraph c hs i).deg S v by omega) with h|h|h|h
  · have hFL : F.length=60 := by omega
    have ht := lift91_A4_60 hs hb i hc hh hFN hFH hBF hFL
    have hc' := alpha5_fifteen_cut15 hs hb i hn hp (by omega)
      (fun z hz => by have ht := hm z (hCS hz); omega) hB noK
    rw [hFL] at hc'
    unfold Graph.pot at ht ⊢
    omega
  · have hFL : F.length=59 := by omega
    have ht := (lift91_A4_small hs hb i hc hh hFN hFH hBF (Or.inr hFL)).2.2 hFL
    have hcut := alpha5_sixteen_cut15 hs hb i hn hp (by omega)
      (fun z hz => by have ht := hm z (hCS hz); omega) hB noK
    have hcut' : (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 F≥292 := by
      rw [hFL] at hcut
      exact hcut
    unfold Graph.pot at ht ⊢
    omega
  · apply Classical.byContradiction
    intro hno
    have hd : ∀ z∈S,16≤(colorGraph c hs i).deg S z := fun z hz => by have ht := hm z hz; omega
    have he : (colorGraph c hs i).edges2 S≤1208 := by
      have hpar := (colorGraph c hs i).edges2_even S
      unfold Graph.pot at hno
      omega
    have hDom : ∀ {x y}, x∈S → y∈S → x≠y → (colorGraph c hs i).adj x y=false →
        ((colorGraph c hs i).outside S [x,y]).length+32≤S.length := upgrade_dom31 hs hb i hn hd he (by decide : (1208:Int)+454<992+682)
      (fun {x y} hx hy hne hxy => by
        have hIn : [x,y]⊆S := by simpa using And.intro hx hy
        have hMin := (colorGraph c hs i).min_outside hc hn hSH hB (ind_pair G hne hxy) hIn (by simp : x∈[x,y])
        change ((colorGraph c hs i).outside S [x,y]).length≤45 at hMin
        -- The independent pair bound for order 45 is strict.
        let T := (colorGraph c hs i).outside S [x,y]
        have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
        have hTS : T⊆S := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
        have hTB := (colorGraph c hs i).outside_bound hB (ind_pair G hne hxy) hIn
        have hCap := alpha3_lt45 hs hb i hTn hTS hTB noK
        change T.length+31≤S.length
        omega)
      (fun {x y} hx hy hne hxy he => by
        let T := (colorGraph c hs i).outside S [x,y]
        have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
        have hTH : T⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp hz).1
        have hTB := (colorGraph c hs i).outside_bound hB (ind_pair G hne hxy) (by simpa using And.intro hx hy)
        change T.length+31=S.length at he
        exact (hh T hTN hTH hTB).2 (by omega))
    have hvtx := vertex_of_enough_regular G hn hB hd (by decide) (by omega)
    apply no_centres_budget35 hs hb i hn hd (common_from_dom32 G hn hDom) noK _ hvtx
    intro w hw hwd
    let T := (colorGraph c hs i).outside S [w]
    have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTH : T⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp hz).1
    have hBT : (colorGraph c hs i).Bound T 4 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single w) (by simpa using hw)
    have hTL : T.length=58 := by
      have ht := ((colorGraph c hs i).closed_perm S w).length_eq
      simp only [List.length_append,(colorGraph c hs i).closed_length hn hw,hwd,hL] at ht
      change 16+1+T.length=75 at ht
      omega
    have hT := (lift91_A4_small hs hb i hc hh hTn hTH hBT (Or.inl hTL)).2.1 hTL
      (fun z hz => child_min14_from_dom32 G hn hDom hw hwd hz)
    change (colorGraph c hs i).edges2 S-(colorGraph c hs i).edges2 T≤342
    unfold Graph.pot at hT
    omega
  · have he := (colorGraph c hs i).cross_ge_of_deg S S 17 (fun z hz => Nat.le_trans h (hm z hz))
    change (S.length : Int)*17≤(colorGraph c hs i).edges2 S at he
    unfold Graph.pot
    omega

include hb in
theorem close91_from_sharp {H : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hP : (colorGraph c hs i).pot 15 H 6≤211) (hh : SharpSmall91 G H) : False := by
  have hn := hc.1
  have hL : H.length=91 := (colorGraph c hs i).min_length hc
  have hE : (colorGraph c hs i).edges2 H≤1500 := by unfold Graph.pot at hP; omega
  have hB := hc.2.1.1
  obtain ⟨_,_,v,hv,hm,hd⟩ := core15_only91 hs hb i (by decide) (by decide) hc hP
  rcases hd with hd|hd
  · let F := (colorGraph c hs i).outside H [v]
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
    have hFH : F⊆H := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
    have hBF : (colorGraph c hs i).Bound F 5 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
    have hFL : F.length=75 := by
      have ht := ((colorGraph c hs i).closed_perm H v).length_eq
      simp only [List.length_append,(colorGraph c hs i).closed_length hn hv,hd,hL] at ht
      change 15+1+F.length=91 at ht
      omega
    have hF := lift91_A5_75 hs hb i hc hh hFN hFH hBF hFL
    have hc' := cost_one_from_no15 G (d:= -1) hc (noK15_H91 hs hb i hc)
      hn (fun _ hx => hx) (by omega) hB hv hm hd (by decide)
    change 53+(colorGraph c hs i).pot 15 F 5≤_ at hc'
    omega
  · have hD : ∀ z∈H,16≤(colorGraph c hs i).deg H z := fun z hz => hd ▸ hm z hz
    have hDom : ∀ {x y}, x∈H → y∈H → x≠y → (colorGraph c hs i).adj x y=false →
        ((colorGraph c hs i).outside H [x,y]).length+32≤H.length := upgrade_dom31 hs hb i hn hD hE (by decide : (1500:Int)+454<992+970)
      (fun {x y} hx hy hne hxy => by
        have hI : [x,y]⊆H := by simpa using And.intro hx hy
        have hMin := (colorGraph c hs i).min_outside hc hn (fun _ hz => hz) hB (ind_pair G hne hxy) hI (by simp : x∈[x,y])
        change ((colorGraph c hs i).outside H [x,y]).length≤60 at hMin
        omega)
      (fun {x y} hx hy hne hxy he => by
        let T := (colorGraph c hs i).outside H [x,y]
        have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
        have hTH : T⊆H := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
        have hBT : (colorGraph c hs i).Bound T 4 := (colorGraph c hs i).outside_bound hB (ind_pair G hne hxy) (by simpa using And.intro hx hy)
        change T.length+31=H.length at he
        have hTL : T.length=60 := by omega
        have ht := lift91_A4_60 hs hb i hc hh hTN hTH hBT hTL
        change 970≤(colorGraph c hs i).edges2 T
        unfold Graph.pot at ht
        omega)
    have hvtx := vertex_of_enough_regular G hn hB hD (by decide) (by omega)
    have centre (w : Fin 226) (hw : w∈H) (hwd : (colorGraph c hs i).deg H w=16) :
        let T := (colorGraph c hs i).outside H [w]
        131≤(colorGraph c hs i).pot 15 T 5 ∧ ((∃ z∈T,(colorGraph c hs i).deg T z=14) → 137≤(colorGraph c hs i).pot 15 T 5) := by
      let T := (colorGraph c hs i).outside H [w]
      have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
      have hTH : T⊆H := fun _ hz => ((colorGraph c hs i).outside_mem.mp hz).1
      have hBT : (colorGraph c hs i).Bound T 5 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single w) (by simpa using hw)
      have hTL : T.length=74 := by
        have ht := ((colorGraph c hs i).closed_perm H w).length_eq
        simp only [List.length_append,(colorGraph c hs i).closed_length hn hw,hwd,hL] at ht
        change 16+1+T.length=91 at ht
        omega
      exact lift91_A5_74 hs hb i hc hh hTn hTH hBT hTL
        (fun z hz => child_min14_from_dom32 G hn hDom hw hwd hz)
    apply no_centres_budget38 hs hb i hn hD (common_from_dom32 G hn hDom)
      (noK15_H91 hs hb i hc) _ _ hvtx
    · intro w hw hwd
      have hh := (centre w hw hwd).1
      have ht := ((colorGraph c hs i).closed_perm H w).length_eq
      simp only [List.length_append,(colorGraph c hs i).closed_length hn hw,hwd,hL] at ht
      unfold Graph.pot at hh
      have hpar₁ := (colorGraph c hs i).edges2_even H
      have hpar₂ := (colorGraph c hs i).edges2_even ((colorGraph c hs i).outside H [w])
      omega
    · intro w hw hwd hbad z hz
      have hzmin := child_min14_from_dom32 G hn hDom hw hwd hz
      by_cases h : 15≤(colorGraph c hs i).deg ((colorGraph c hs i).outside H [w]) z
      · exact h
      · have hez : (colorGraph c hs i).deg ((colorGraph c hs i).outside H [w]) z=14 := by omega
        have hh := (centre w hw hwd).2 ⟨z,hz,hez⟩
        have ht := ((colorGraph c hs i).closed_perm H w).length_eq
        simp only [List.length_append,(colorGraph c hs i).closed_length hn hw,hwd,hL] at ht
        unfold Graph.pot at hh
        have hpar₁ := (colorGraph c hs i).edges2_even H
        have hpar₂ := (colorGraph c hs i).edges2_even ((colorGraph c hs i).outside H [w])
        omega

include hb in
theorem ext_clique14_H91 {H P : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hP : Clique G P) (hPL : P.length=14) (hPH : P⊆H)
    {x : Fin 226} (hx : x∈H) (hxP : x∉P) : (colorGraph c hs i).deg P x≤11 := by
  have hh := core91_no_dense15 hs hb i hc (List.nodup_cons.mpr ⟨hxP,hP.1⟩)
    (show x::P⊆H from by simpa using And.intro hx hPH)
    (show (x::P).length=15 from by simp [hPL])
  have he := (colorGraph c hs i).removed_vertex (x::P) P x (List.Perm.refl _)
  have heP := clique_edges14 G hP hPL
  have hd : (colorGraph c hs i).deg (x::P) x=(colorGraph c hs i).deg P x := by simp [Graph.deg,(colorGraph c hs i).loopless]
  rw [hd] at he
  omega

include hb in
/-- A regular centre of an F43 with at most 313 edges has one of two forms.
Either its exterior is two disjoint 14-cliques, or its closed neighbourhood
is a 14-clique plus one point, with exact edge counts in the exterior and
in the parent. This uses the dense-complement lemma instead of odd cycles. -/
theorem f43_regular_dichotomy {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3)
    (hL : S.length=43) (hE : (colorGraph c hs i).edges2 S≤626)
    (hD : ∀ x∈S,14≤(colorGraph c hs i).deg S x) {v : Fin 226} (hv : v∈S) (hvd : (colorGraph c hs i).deg S v=14) :
    let C := (colorGraph c hs i).closed S v
    let Z := (colorGraph c hs i).outside S [v]
    (∃ P R : List (Fin 226), Clique G P ∧ Clique G R ∧
       P.length=14 ∧ R.length=14 ∧ P++R~Z) ∨
    ((colorGraph c hs i).edges2 S=626 ∧ (colorGraph c hs i).edges2 Z=390 ∧ ∃ x∈C,Clique G (C.erase x)) := by
  let C := (colorGraph c hs i).closed S v
  let Z := (colorGraph c hs i).outside S [v]
  let L := opposite G
  have hp : C++Z~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hZH : Z⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp hz).1
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hZB : (colorGraph c hs i).Bound Z 2 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hCL : C.length=15 := by rw [show C=(colorGraph c hs i).closed S v from rfl,(colorGraph c hs i).closed_length hn hv,hvd]
  have hZL : Z.length=28 := by
    have hh := hp.length_eq
    simp only [List.length_append,hCL,hL] at hh
    omega
  have hK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
  have hI : NoInd15 L Z := by
    intro I hIZ hI hIL
    exact noK15_H91 hs hb i hc I (fun _ hz => hZH (hIZ hz))
      (red_clique_of_opposite G hI) hIL
  by_cases h : 368≤L.edges2 Z
  · obtain ⟨P,R,hP,hR,hPL,hRL,hp⟩ := trianglefree28_dense_two_shores L hZN hZL
      (trianglefree_of_bound2 G hZB) hI h
    exact Or.inl ⟨P,R,red_clique_of_opposite G hP,red_clique_of_opposite G hR,hPL,hRL,hp⟩
  · have hpar := L.edges2_even Z
    have hcomp := complement_edges G hZN
    change (colorGraph c hs i).edges2 Z+L.edges2 Z=_ at hcomp
    rw [hZL] at hcomp
    have hZlow : 390≤(colorGraph c hs i).edges2 Z := by omega
    have hD' : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x := by rw [hCL]; exact fun x hx => hD x (hCS hx)
    have hNon : ¬ Clique G C := fun hC => hK C hCS hC hCL
    have hcut := deletion_gap15 G hn hp hB hK hD' (by omega) hZL hNon
    have hstrong := deletion_strong15 G hn hp hB hK hD' (by omega) hZL
    rw [hCL] at hcut hstrong
    rcases hstrong with ht | hRaw
    · omega
    · refine Or.inr ⟨by omega,?_,hRaw⟩
      change (colorGraph c hs i).edges2 Z=390
      omega

include hb in
theorem f44_regular_dichotomy {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3)
    (hL : S.length=44) (hE : (colorGraph c hs i).edges2 S≤680)
    (hD : ∀ x∈S,15≤(colorGraph c hs i).deg S x) {v : Fin 226} (hv : v∈S) (hvd : (colorGraph c hs i).deg S v=15) :
    let C := (colorGraph c hs i).closed S v
    let Z := (colorGraph c hs i).outside S [v]
    (∃ P R : List (Fin 226), Clique G P ∧ Clique G R ∧
       P.length=14 ∧ R.length=14 ∧ P++R~Z) ∨
    (390≤(colorGraph c hs i).edges2 Z ∧
      (∀ a b d : List (Fin 226), (a++b++d).Nodup → a++b++d⊆C →
        (colorGraph c hs i).Ind a → (colorGraph c hs i).Ind b → (colorGraph c hs i).Ind d → a.length=2 → b.length=2 → d.length=2 → False) ∧
      (∀ a b : List (Fin 226), (a++b).Nodup → a++b⊆C →
        (colorGraph c hs i).Ind a → (colorGraph c hs i).Ind b → a.length=3 → b.length=2 → False)) := by
  let C := (colorGraph c hs i).closed S v
  let Z := (colorGraph c hs i).outside S [v]
  let L := opposite G
  have hp : C++Z~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hZH : Z⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp hz).1
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hZB : (colorGraph c hs i).Bound Z 2 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hCL : C.length=16 := by rw [show C=(colorGraph c hs i).closed S v from rfl,(colorGraph c hs i).closed_length hn hv,hvd]
  have hZL : Z.length=28 := by
    have hh := hp.length_eq
    simp only [List.length_append,hCL,hL] at hh
    omega
  have hK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
  have hI : NoInd15 L Z := by
    intro I hIZ hI hIL
    exact noK15_H91 hs hb i hc I (fun _ hz => hZH (hIZ hz))
      (red_clique_of_opposite G hI) hIL
  by_cases h : 368≤L.edges2 Z
  · obtain ⟨P,R,hP,hR,hPL,hRL,hp⟩ := trianglefree28_dense_two_shores L hZN hZL
      (trianglefree_of_bound2 G hZB) hI h
    exact Or.inl ⟨P,R,red_clique_of_opposite G hP,red_clique_of_opposite G hR,hPL,hRL,hp⟩
  · have hpar := L.edges2_even Z
    have hcomp := complement_edges G hZN
    change (colorGraph c hs i).edges2 Z+L.edges2 Z=_ at hcomp
    rw [hZL] at hcomp
    have hZlow : 390≤(colorGraph c hs i).edges2 Z := by omega
    have hD' : ∀ x∈C,C.length-1≤(colorGraph c hs i).deg S x := by rw [hCL]; exact fun x hx => hD x (hCS hx)
    refine Or.inr ⟨hZlow,?_,?_⟩
    · intro a b d hNd hsub hA hB' hdd ha hb' hd
      have haS : a⊆C := fun _ hx => hsub (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))
      have hbS : b⊆C := fun _ hx => hsub (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx))))
      have hdS : d⊆C := fun _ hx => hsub (List.mem_append.mpr (Or.inr hx))
      have hA' := cut_dom15 G hn hp hB hK hA haS (Or.inl ha) hZL
      have hB'' := cut_dom15 G hn hp hB hK hB' hbS (Or.inl hb') hZL
      have hD'' := cut_dom15 G hn hp hB hK hdd hdS (Or.inl hd) hZL
      rw [ha] at hA'
      rw [hb'] at hB''
      rw [hd] at hD''
      have hcu := cut_cost G hp hCN hNd hsub hD' (by omega)
      have hlen : (a++b++d).length=6 := by simp [ha,hb',hd]
      rw [hlen,hCL,Graph.cross_append_left,Graph.cross_append_left] at hcu
      have hz := (colorGraph c hs i).cross_nonneg (a++b++d) (a++b++d)
      change 0≤(colorGraph c hs i).edges2 (a++b++d) at hz
      omega
    · intro a b hNd hsub hA hB' ha hb'
      have haS : a⊆C := fun _ hx => hsub (List.mem_append.mpr (Or.inl hx))
      have hbS : b⊆C := fun _ hx => hsub (List.mem_append.mpr (Or.inr hx))
      have hA' := cut_dom15 G hn hp hB hK hA haS (Or.inr ha) hZL
      have hB'' := cut_dom15 G hn hp hB hK hB' hbS (Or.inl hb') hZL
      rw [ha] at hA'
      rw [hb'] at hB''
      have hcu := cut_cost G hp hCN hNd hsub hD' (by omega)
      have hlen : (a++b).length=5 := by simp [ha,hb']
      rw [hlen,hCL,Graph.cross_append_left] at hcu
      have hz := (colorGraph c hs i).cross_nonneg (a++b) (a++b)
      change 0≤(colorGraph c hs i).edges2 (a++b) at hz
      omega

end Transfer

/-- After stage 30, the only missing input is the two sharp small-subgraph
edge bounds in a 91-vertex minimal core. -/
theorem erdos617_r15_of_sharp91
    (sharp : ∀ (c : Fin 226 → Fin 226 → Fin 15)
      (hs : ∀ x y, c x y=c y x) (_hb : EG617.Balanced 15 c) (i : Fin 15)
      (H : List (Fin 226)), (colorGraph c hs i).MinCore 15 H 6 →
      (colorGraph c hs i).pot 15 H 6≤211 → SharpSmall91 (colorGraph c hs i) H) : EG617.P 15 := by
  apply erdos617_r15_of_no91
  intro c hs hb i H hc hP
  exact close91_from_sharp hs hb i hc hP (sharp c hs hb i H hc hP)

#print axioms erdos617_r15_of_sharp91
#print axioms close91_from_sharp
#print axioms f43_regular_dichotomy
#print axioms f44_regular_dichotomy
#print axioms ext_clique14_H91
#print axioms lift91_A4_60
#print axioms lift91_A5_74
#print axioms lift91_A5_75
#print axioms lift91_A4_small
#print axioms no_centres_budget38
#print axioms vertex_of_enough_regular
end EG617R15End
