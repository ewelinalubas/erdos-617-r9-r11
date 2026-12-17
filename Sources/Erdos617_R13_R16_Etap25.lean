import Erdos617_R13_R16_Etap24
namespace EG617R14Terminal
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues
open EG617R13Finish EG617Higher EG617R14F27 EG617Regular6 EG617R14F55 EG617R14End
section General
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem loss_from_completion16 (b : Int) {H C F K : List V} (hp : C++F~H)
    (hCn : C.Nodup) (hCL : C.length=16)
    (hkN : K.Nodup) (hkC : K⊆C)
    (hd : ∀ z∈C, z∉K → (G.deg K z : Int)≤(G.deg H z : Int)-15+b) :
    240+2*((K.length : Int)-b)*(16-(K.length : Int)) +
      2*(G.cross K H-15*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
      ((16-(K.length : Int))*(16-(K.length : Int)-1)-G.edges2 (diff C K))
      ≤G.edges2 H-G.edges2 F := by
  let R := diff C K
  have hRN : R.Nodup := (List.filter_sublist ..).nodup hCn
  have hRC : R⊆C := (List.filter_sublist ..).subset
  have hRK : ∀ z∈R, z∉K := fun z hz => by simpa [R,diff] using (List.mem_filter.mp hz).2
  have hpart := diff_perm hCn hkN hkC
  have hL := diff_len hCn hkN hkC
  change R.length+K.length=C.length at hL
  have hBound : G.cross R K≤G.cross R H+(b-15)*(R.length : Int) := by
    have hh := ls_le (A := R) (f := fun z => (G.deg K z : Int))
      (g := fun z => 1*(G.deg H z : Int)+(b-15)) (fun z hz => by have h := hd z (hRC hz) (hRK z hz); omega)
    change G.cross R K≤ls R (fun z => 1*(G.deg H z : Int)+(b-15)) at hh
    rw [ls_lin] at hh
    change G.cross R K≤1*G.cross R H+(b-15)*(R.length : Int) at hh
    omega
  have hC := G.removed_exact H C F hp
  have hCross := G.cross_perm_left hpart H
  rw [G.cross_append_left] at hCross
  change G.cross R H+G.cross K H=G.cross C H at hCross
  have hCe := edges2_partition G hpart
  change G.edges2 C=G.edges2 R+G.edges2 K+2*G.cross R K at hCe
  have hRcap := G.cross_self_bound R
  change G.edges2 R≤_ at hRcap
  have hLI : (R.length : Int)=16-(K.length : Int) := by omega
  rw [hLI] at hBound hRcap
  have hAlg : 30*(K.length : Int)+(30-2*b)*(16-(K.length : Int)) -
      (K.length : Int)*((K.length : Int)-1) -
      (16-(K.length : Int))*(16-(K.length : Int)-1)
      =240+2*((K.length : Int)-b)*(16-(K.length : Int)) := by grind
  change 240+2*((K.length : Int)-b)*(16-(K.length : Int)) +
      2*(G.cross K H-15*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
      ((16-(K.length : Int))*(16-(K.length : Int)-1)-G.edges2 R) ≤ G.edges2 H-G.edges2 F
  have hLinear : 2*((b-15)*(16-(K.length : Int))) = -((30-2*b)*(16-(K.length : Int))) := by grind
  omega


theorem missing_pair_common_sum {K : List V} (hn : K.Nodup) {x y : V}
    (hx : x∈K) (hy : y∈K) (hne : x≠y) (hxy : G.adj x y=false) :
    2*(K.length : Int)-2 ≤
      2*((K.filter (fun z => G.adj x z && G.adj y z)).length : Int)+(opposite G).edges2 K := by
  let L := opposite G
  let T := diff K [x,y]
  have hnI : ([x,y] : List V).Nodup := by simp [hne]
  have hIX : [x,y]⊆K := by simpa using And.intro hx hy
  have hp : [x,y]++T~K := List.perm_append_comm.trans (diff_perm hn hnI hIX)
  have he := L.removed_exact K [x,y] T hp
  have h2 : L.edges2 [x,y]=2 := by
    have hh : L.adj x y=true := by simp [L,opposite,hne,hxy]
    have hh' : L.adj y x=true := (L.symm _ _).trans hh
    simp [Graph.edges2,Graph.cross,Graph.deg,L.loopless,hh,hh']
  have h0 := L.cross_nonneg T T
  change 0≤L.edges2 T at h0
  rw [h2] at he
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at he
  have hxD := complement_degree G hn hx
  have hyD := complement_degree G hn hy
  change G.deg K x+L.deg K x=K.length-1 at hxD
  change G.deg K y+L.deg K y=K.length-1 at hyD
  have hp' := outside_pair_common G hn hx hy hne hxy
  change _ ≤ _+L.edges2 K
  omega

end General

section End
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem no_core71_or85 {H : List (Fin 197)} {a : Nat}
    (ha : a=5 ∨ a=6) (hc : (colorGraph c hs i).MinCore 14 H a)
    (hP : (colorGraph c hs i).pot 14 H a≤183)
    (hD : ∀ x∈H,15≤(colorGraph c hs i).deg H x) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  let T := H.filter (fun z => G.deg H z==15)
  obtain ⟨K0,hK0H,hK0,hK0L,hK0r⟩ := core_regular_k6 hs hb i ha hc hP hD
  have hK0T : K0⊆T := fun x hx => List.mem_filter.mpr ⟨hK0H hx,by have h:=hK0r x hx; change G.deg H x=15 at h; simp [h]⟩
  obtain ⟨Q,hQ,hQT,_,hQL,hMax⟩ := maximal_clique_extension G hK0 hK0T
  let B := H.filter (fun z => Q.all (G.adj z))
  let K := Q++B
  have hQH : Q⊆H := fun _ h => (List.mem_filter.mp (hQT h)).1
  have hqr : ∀ z∈Q,G.deg H z=15 := fun z hz => by simpa using (List.mem_filter.mp (hQT hz)).2
  have hBM {z : Fin 197} : z∈B ↔ z∈H ∧ CompleteTo G Q z := by simp [B,CompleteTo]
  have hBH : B⊆H := fun _ hz => (hBM.mp hz).1
  have hBQ : ∀ z∈B,z∉Q := by
    intro z hz hq
    have hh := (hBM.mp hz).2 z hq
    rw [G.loopless] at hh
    contradiction
  have hbr : ∀ z∈B,16≤G.deg H z := by
    intro z hz
    have h := hD z (hBH hz)
    change 15≤G.deg H z at h
    by_cases hzD : G.deg H z=15
    · have hT : z∈T := List.mem_filter.mpr ⟨hBH hz,by simp [hzD]⟩
      exact False.elim (hBQ z hz (hMax z hT (hBM.mp hz).2))
    · omega
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hc.1
  have hKn : K.Nodup := List.nodup_append.mpr ⟨hQ.1,hBn,
    fun x hx y hy he => hBQ y hy (he ▸ hx)⟩
  have hKH : K⊆H := fun _ hz => (List.mem_append.mp hz).elim (fun h => hQH h) (fun h => hBH h)
  have no14 : ∀ U : List (Fin 197),U⊆H → Clique G U → U.length=14 → False :=
    fun U hU hCl hL => no_core_clique hs hb hc (by omega) (by omega) hCl hU hL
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
  have gap (y : Fin 197) (hy : y∈H) (hyn : y∉K) :
      (G.deg K y : Int)≤(G.deg H y : Int)-13 := by
    obtain ⟨u,hu,hu0⟩ := hex y hy hyn
    have hne : y≠u := fun h => hyn (List.mem_append.mpr (Or.inl (h.symm ▸ hu)))
    have hh := core_common_bound hs hb i ha hc hP hD hy (hQH hu) hne hu0
    change ((H.filter (fun z => G.adj y z && G.adj u z)).length : Int) ≤
      (G.deg H y : Int)+G.deg H u-28 at hh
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
  have hK16 : K.length≤16 := by
    have h := hKn.length_le_of_subset (hclose u hu)
    rw [G.closed_length hc.1 (hQH hu),hqr u hu] at h
    exact h
  let e : Int := G.cross K H-15*(K.length : Int)
  let m : Int := (K.length : Int)*((K.length : Int)-1)-G.edges2 K
  have he : 0≤e := by
    have h := G.cross_ge_of_deg K H 15 (fun x hx => hD x (hKH hx))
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
  have cut (b : Int) (z : Fin 197) (hz : z∈Q)
      (hx : ∀ x∈H,x∉K → (G.deg K x : Int)≤(G.deg H x : Int)-15+b) :
      240+2*((K.length : Int)-b)*(16-(K.length : Int))+2*e+m ≤
        G.edges2 H-G.edges2 (G.outside H [z]) := by
    let C := G.closed H z
    let F := G.outside H [z]
    have hnC : C.Nodup := (List.filter_sublist ..).nodup hc.1
    have hCL : C.length=16 := by rw [show C=G.closed H z from rfl,G.closed_length hc.1 (hQH hz),hqr z hz]
    have hh := loss_from_completion16 G b (G.closed_perm H z) hnC hCL hKn (hclose z hz)
      (fun z hz hzk => hx z (List.mem_filter.mp hz).1 hzk)
    have hcap := G.cross_self_bound (diff C K)
    have hlen := diff_len hnC hKn (hclose z hz)
    change (diff C K).length+K.length=C.length at hlen
    change G.edges2 (diff C K)≤_ at hcap
    have hli : ((diff C K).length : Int)=16-(K.length : Int) := by omega
    rw [hli] at hcap
    change _≤G.edges2 H-G.edges2 F
    change 240+2*((K.length : Int)-b)*(16-(K.length : Int))+2*e+m+
      ((16-(K.length : Int))*(16-(K.length : Int)-1)-G.edges2 (diff C K))
      ≤G.edges2 H-G.edges2 F at hh
    omega
  have hupper (z : Fin 197) (hz : z∈Q) : G.edges2 H-G.edges2 (G.outside H [z])≤310 := by
    have h := (final_centre_budget hs hb i ha hc hP hD (hQH hz) (hqr z hz)).2.1
    change G.edges2 H-G.edges2 (G.outside H [z])-240≤_ at h
    rcases ha with h'|h' <;> subst a <;> omega
  have hpre := cut 2 u hu (fun x hx hK => by have h := gap x hx hK; omega)
  have hupp := hupper u hu
  have k13 : 13≤K.length := by
    by_cases h : 13≤K.length
    · exact h
    · have hcases : K.length=6 ∨ K.length=7 ∨ K.length=8 ∨ K.length=9 ∨
          K.length=10 ∨ K.length=11 ∨ K.length=12 := by omega
      rcases hcases with h|h|h|h|h|h|h <;> rw [h] at hpre <;> omega
  have nonedge (h14 : 14≤K.length) :
      ∃ x∈B, ∃ y∈B, x≠y ∧ G.adj x y=false := by
    have hh : ¬ Clique G K := fun h =>
      (by omega : ¬ K.length≤13) (clique_len_le13 G h hKH no14)
    obtain ⟨x,hx,y,hy,hne,h0⟩ := has_gap G hh hKn
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · rw [hQ.2 x hx y hy hne] at h0
      contradiction
    · rw [(G.symm x y).trans ((hBM.mp hy).2 x hx)] at h0
      contradiction
    · rw [(hBM.mp hx).2 y hy] at h0
      contradiction
    · exact ⟨x,hx,y,hy,hne,h0⟩
  have pair_e {x y : Fin 197} (hx : x∈B) (hy : y∈B) (hne : x≠y) :
      (G.deg H x : Int)+G.deg H y-30+(B.length : Int)-2≤e := by
    let U := diff B [x,y]
    have hN : ([x,y] : List (Fin 197)).Nodup := by simp [hne]
    have hsub : [x,y]⊆B := by simpa using And.intro hx hy
    have hpp := diff_perm hBn hN hsub
    have hLL := diff_len hBn hN hsub
    change U.length+2=B.length at hLL
    have h1 := G.cross_ge_of_deg U H 16 (fun x hx => hbr x (mem_diff.mp hx).1)
    have h2 := G.cross_ge_of_deg Q H 15 (fun x hx => Nat.le_of_eq (hqr x hx).symm)
    have h3 := G.cross_perm_left hpp H
    rw [G.cross_append_left] at h3
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h3
    change G.cross U H+((G.deg H x : Int)+G.deg H y) = G.cross B H at h3
    dsimp [e,K]
    rw [Graph.cross_append_left,List.length_append,Int.natCast_add]
    omega
  have k14 : K.length≤14 := by
    by_cases hh : K.length≤14
    · exact hh
    · exfalso
      obtain ⟨x,hx,y,hy,hne,h0⟩ := nonedge (by omega)
      have hxH := hBH hx
      have hyH := hBH hy
      have hc' := core_common_bound hs hb i ha hc hP hD hxH hyH hne h0
      change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
        (G.deg H x : Int)+G.deg H y-28 at hc'
      have hsub : Q⊆H.filter (fun z => G.adj x z && G.adj y z) :=
        fun z hz => List.mem_filter.mpr ⟨hQH hz,by simp [(hBM.mp hx).2 z hz,(hBM.mp hy).2 z hz]⟩
      have hh' := hQ.1.length_le_of_subset hsub
      have heK := pair_e hx hy hne
      have hkL : K.length=Q.length+B.length := List.length_append
      have he' : (K.length : Int)-4≤e := by omega
      have hcap := color_tur_cap_general hs hb i hKn 1
      change G.edges2 K≤_ at hcap
      have hcases : K.length=15 ∨ K.length=16 := by omega
      have hmiss : 26*((K.length : Int)-14) ≤ m := by
        dsimp only [m]
        omega
      rcases hcases with h|h
      · rw [h] at hpre hmiss he'
        change 266+2*e+m≤_ at hpre
        change 26≤m at hmiss
        change 11≤e at he'
        omega
      · rw [h] at hpre hmiss he'
        change 240+2*e+m≤_ at hpre
        change 52≤m at hmiss
        change 12≤e at he'
        omega
  have k14_extra : K.length=14 → 22≤2*e+m := by
    intro h14
    obtain ⟨x,hx,y,hy,hne,h0⟩ := nonedge (by omega)
    have hxK : x∈K := List.mem_append.mpr (Or.inr hx)
    have hyK : y∈K := List.mem_append.mpr (Or.inr hy)
    have hc' := core_common_bound hs hb i ha hc hP hD (hBH hx) (hBH hy) hne h0
    change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-28 at hc'
    have hsub : K.filter (fun z => G.adj x z && G.adj y z) ⊆
        H.filter (fun z => G.adj x z && G.adj y z) := fun z hz => by
      obtain ⟨hz,h⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨hKH hz,h⟩
    have hh' := ((List.filter_sublist ..).nodup hKn).length_le_of_subset hsub
    have hquant := missing_pair_common_sum G hKn hxK hyK hne h0
    rw [h14,← Lm] at hquant
    have heK := pair_e hx hy hne
    have hxyn : ([x,y] : List (Fin 197)).Nodup := by simp [hne]
    have hB2 : 2≤B.length := hxyn.length_le_of_subset
      (show [x,y]⊆B by simpa using And.intro hx hy)
    omega
  have strong : ∀ z∈Q,∀ y∈G.outside H [z],14≤G.deg (G.outside H [z]) y := by
    intro z hz y hy
    have hbz := final_centre_budget hs hb i ha hc hP hD (hQH hz) (hqr z hz)
    have hl := hbz.1 y hy
    change 13≤G.deg (G.outside H [z]) y at hl
    by_cases h13 : G.deg (G.outside H [z]) y=13
    · exfalso
      have hh := hbz.2.2 ⟨y,hy,h13⟩
      change G.edges2 H-G.edges2 (G.outside H [z])-240≤64 at hh
      have hcut := cut 2 z hz (fun x hx hK => by have h := gap x hx hK; omega)
      by_cases h : K.length=13
      · rw [h] at hcut
        omega
      · have ht : K.length=14 := by omega
        have hK := k14_extra ht
        rw [ht] at hcut
        omega
    · omega
  have gap' (y : Fin 197) (hy : y∈H) (hyn : y∉K) :
      (G.deg K y : Int)≤(G.deg H y : Int)-14 := by
    obtain ⟨z,hz,h0⟩ := hex y hy hyn
    have hn : y≠z := fun h => hyn (List.mem_append.mpr (Or.inl (h.symm ▸ hz)))
    have hyF : y∈G.outside H [z] := G.outside_mem.mpr ⟨hy,by simp [hn],
      fun w hw => by simp at hw; subst w; exact (G.symm z y).trans h0⟩
    have hh := strong z hz y hyF
    have hp := G.closed_perm H z
    have hds := deg_split G hp y
    have hmono := deg_mono G hKn (hclose z hz) (x := y)
    omega
  have hcut := cut 1 u hu (fun x hx hK => by have h := gap' x hx hK; omega)
  by_cases h : K.length=13
  · rw [h] at hcut
    omega
  · have ht : K.length=14 := by omega
    have hK := k14_extra ht
    rw [ht] at hcut
    omega

end End
#print axioms no_core71_or85
end EG617R14Terminal
