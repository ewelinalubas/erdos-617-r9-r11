import Erdos617_R13_R16_Etap27
namespace EG617R15Small
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish EG617Higher
open EG617R14F41 EG617R14F27 EG617R15
section Complement
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem trianglefree28_dense_two_shores {S : List V} (hn : S.Nodup) (hL : S.length=28)
    (ht : TriangleFreeOn L S) (hI : NoInd15 L S) (he : 368 ≤ L.edges2 S) :
    ∃ A B : List V, L.Ind A ∧ L.Ind B ∧ A.length=14 ∧ B.length=14 ∧ A++B ~ S := by
  have hx : ∃ x ∈ S, L.deg S x=14 := by
    apply Classical.byContradiction
    intro hno
    have hD : ∀ x ∈ S, L.deg S x ≤ 13 := fun x hx => by
      have hu := deg_at_most14 L hn ht hI hx
      have hh : L.deg S x ≠ 14 := fun h => hno ⟨x,hx,h⟩
      omega
    have h := L.cross_le_of_deg S S 13 hD
    change L.edges2 S ≤ (S.length : Int)*13 at h
    rw [hL] at h
    omega
  obtain ⟨x,hx,hxd⟩ := hx
  let A := S.filter (L.adj x)
  let C := diff S A
  have hA := trianglefree_neighbor_ind L hn ht hx
  have hAN : A.Nodup := hA.1
  have hAL : A.length=14 := hxd
  have hAS : A ⊆ S := (List.filter_sublist ..).subset
  have hC : C++A ~ S := diff_perm hn hAN hAS
  have hCL : C.length=14 := by
    have h := diff_len hn hAN hAS
    change C.length+A.length=S.length at h
    omega
  have hy : ∃ y ∈ A, 13 ≤ L.deg S y := by
    apply Classical.byContradiction
    intro hno
    have hDA : ∀ y ∈ A, L.deg S y ≤ 12 := fun y hy => by
      have h : ¬ 13 ≤ L.deg S y := fun h => hno ⟨y,hy,h⟩
      omega
    have hDC : ∀ y ∈ C, L.deg S y ≤ 14 := fun y hy => deg_at_most14 L hn ht hI
      (mem_diff.mp hy).1
    have ha := L.cross_le_of_deg A S 12 hDA
    have hc := L.cross_le_of_deg C S 14 hDC
    have hh := L.cross_perm_left hC S
    rw [L.cross_append_left] at hh
    change _ = L.edges2 S at hh
    rw [hAL] at ha
    rw [hCL] at hc
    omega
  obtain ⟨y,hyA,hyD⟩ := hy
  obtain ⟨hy,hxy⟩ := List.mem_filter.mp hyA
  let B := S.filter (L.adj y)
  have hB := trianglefree_neighbor_ind L hn ht hy
  have hBS : B ⊆ S := (List.filter_sublist ..).subset
  have hBA : ∀ z ∈ B, z ∉ A := by
    intro z hz hza
    exact ht x hx y hy z (hBS hz) hxy (List.mem_filter.mp hza).2 (List.mem_filter.mp hz).2
  have habN : (A++B).Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun x hx y hy h => hBA y hy (h ▸ hx)⟩
  have hsub : A++B ⊆ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun h => hAS h) (fun h => hBS h)
  have hBd : B.length=13 ∨ B.length=14 := by
    have hh := deg_at_most14 L hn ht hI hy
    change 13 ≤ B.length at hyD
    change B.length ≤ 14 at hh
    omega
  rcases hBd with hBL|hBL
  · let T := diff S (A++B)
    have hT : T++(A++B) ~ S := diff_perm hn habN hsub
    have hTL : T.length=1 := by
      have hh := diff_len hn habN hsub
      simp only [List.length_append,hAL,hBL,hL] at hh
      change T.length+27=28 at hh
      omega
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hTL
    have hzT : z ∈ T := by simp [hz]
    have ⟨hzS,hzAB⟩ := mem_diff.mp hzT
    have hzA : z ∉ A := fun h => hzAB (List.mem_append.mpr (Or.inl h))
    have hzB : z ∉ B := fun h => hzAB (List.mem_append.mpr (Or.inr h))
    rw [hz] at hT
    have hp : (A++B)++[z] ~ S := List.perm_append_comm.trans hT
    have hza : 1 ≤ L.deg A z := by
      by_cases h : L.deg A z=0
      · have hi := L.ind_cons hA hzA (fun _ hx => deg_zero L h hx)
        have hs : z::A ⊆ S := fun _ h => (List.mem_cons.mp h).elim
          (fun h => h ▸ hzS) (fun h => hAS h)
        exact False.elim (hI _ hs hi (by simp [hAL]))
      · omega
    have hzb : L.deg B z=0 := by
      by_cases h : L.deg B z=0
      · exact h
      · exfalso
        have hR := rectangle_bound L hp ht
        rw [hAL,hBL] at hR
        have h1 := edges2_partition L hp
        have h2 := edges2_partition L (List.Perm.refl (A++B))
        rw [edges2_ind L hA,edges2_ind L hB] at h2
        rw [L.deg_self_single,h2,L.deg_singleton,L.deg_append] at h1
        have hh := Int.mul_nonneg (a := (L.deg A z : Int)-1)
          (b := (L.deg B z : Int)-1) (by omega) (by omega)
        simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at hh
        omega
    refine ⟨A,z::B,hA,L.ind_cons hB hzB (fun _ hv => deg_zero L hzb hv),
      hAL,by simp [hBL],?_⟩
    have hr : A++(z::B) ~ (z::A)++B := by
      simp
    exact hr.trans (by simp at hT ⊢; exact hT)
  · refine ⟨A,B,hA,hB,hAL,hBL,?_⟩
    apply (List.perm_ext_iff_of_nodup habN hn).mpr
    have hh : S ⊆ A++B := subset_of_equal_size habN hn hsub (by simp [hAL,hBL,hL])
    exact fun _ => ⟨fun h => hsub h,fun h => hh h⟩

end Complement
section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem bound_common15 {R : List V} (hn : R.Nodup)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=15 → False)
    {x y : V} (hx : x∈R) (hy : y∈R) (hne : x≠y) (h0 : G.adj x y=false) :
    ((R.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg R x : Int)+G.deg R y-(R.length : Int)+16 := by
  let T := G.outside R [x,y]
  have hN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hSR : T ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hBT : G.Bound T 1 := G.outside_bound hB (ind_pair G hne h0) (by simpa using And.intro hx hy)
  have ht := clique_len_le14 G (bound_one_clique G hN hBT) hSR hK
  have h := outside_pair_common G hn hx hy hne h0
  change T.length+2+G.deg R x+G.deg R y=_ at h
  omega

theorem common_ext_bound15 {R K : List V} (hn : R.Nodup) {d : Nat} {e : Int}
    (hL : R.length=d+29) (he : G.edges2 R ≤ (d : Int)*R.length+e) (hE : e+(d : Int)<26)
    (hD : ∀ x ∈ R, d≤G.deg R x) (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=15 → False)
    (hcl : Clique G K) (hKR : K ⊆ R) (hkL : K.length=14)
    {x : V} (hx : x ∈ R) (hxK : x ∉ K) : (G.deg K x : Int) ≤ (G.deg R x : Int)-13 := by
  let T := K.filter (fun z => !G.adj x z)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hcl.1
  have hTK : T ⊆ K := (List.filter_sublist ..).subset
  have hTR : T ⊆ R := fun _ h => hKR (hTK h)
  let k := G.deg K x
  let a : Int := (G.deg R x : Int)-13
  have hsplit := (List.filter_append_perm (G.adj x) K).length_eq
  simp only [List.length_append] at hsplit
  change k+T.length=K.length at hsplit
  rw [hkL] at hsplit
  have hnT : 0 < T.length := by
    by_cases h0 : T.length=0
    · exfalso
      have hAll : ∀ y ∈ K, G.adj x y=true := by
        intro y hy
        cases hh : G.adj x y
        · have hz : y ∈ T := List.mem_filter.mpr ⟨hy,by simp [hh]⟩
          have h := List.length_pos_of_mem hz
          omega
        · rfl
      have hClique : Clique G (x::K) := by
        refine ⟨List.nodup_cons.mpr ⟨hxK,hcl.1⟩,?_⟩
        intro u hu v hv hne
        rcases List.mem_cons.mp hu with hu|hu <;> rcases List.mem_cons.mp hv with hv|hv
        · exact False.elim (hne (hu.trans hv.symm))
        · rw [hu]; exact hAll _ hv
        · rw [hv]; exact (G.symm _ _).trans (hAll _ hu)
        · exact hcl.2 _ hu _ hv hne
      exact hK _ (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx)
        (fun h => hKR h)) hClique (by simp [hkL])
    · omega
  change (k : Int) ≤ a
  by_cases h : (k : Int) ≤ a
  · exact h
  · exfalso
    have hhdeg : ∀ y ∈ T, (k : Int)+(d : Int)+13 ≤ (G.deg R x : Int)+G.deg R y := by
      intro y hy
      have hyK := hTK hy
      have hxy : x≠y := fun h => hxK (h ▸ hyK)
      have hxy0 : G.adj x y=false := by simpa using (List.mem_filter.mp hy).2
      have hh := bound_common15 G hn hB hK hx (hKR hyK) hxy hxy0
      have hsub : K.filter (G.adj x) ⊆ R.filter (fun z => G.adj x z && G.adj y z) := by
        intro w hw
        obtain ⟨hwK,hxw⟩ := List.mem_filter.mp hw
        have hne : y≠w := fun he => by subst w; simp_all
        exact List.mem_filter.mpr ⟨hKR hwK,by simp [hxw,hcl.2 _ hyK _ hwK hne]⟩
      have hh' := ((List.filter_sublist ..).nodup hcl.1).length_le_of_subset hsub
      change k ≤ _ at hh'
      omega
    let m := k+d+13-G.deg R x
    have hdy : ∀ y ∈ T, m ≤ G.deg R y := fun y hy => by have h := hhdeg y hy; dsimp [m]; omega
    have hcross := G.cross_ge_of_deg T R m hdy
    have hSp := spend_of_excess G hn he hD (List.nodup_cons.mpr
      ⟨fun h => hxK (hTK h),hTn⟩)
      (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (fun h => hTR h))
    rw [G.cross_cons,List.length_cons,Int.natCast_add] at hSp
    have hmc : (m : Int) = (k : Int)+(d : Int)-a := by dsimp [m,a]; omega
    have htc : (T.length : Int)=14-k := by omega
    have hp := Int.mul_nonneg (a := 13-(k : Int)) (b := (k : Int)-1-a) (by omega) (by omega)
    have hlinear : 13-a ≤ (14-(k : Int))*((k : Int)-a) := by
      calc 13-a ≤ 13-a+(13-(k : Int))*((k : Int)-1-a) := by omega
        _ = _ := by grind
    have hprod :
        (14-(k : Int))*((k : Int)+(d : Int)-a) =
          (d : Int)*(14-(k : Int))+(14-(k : Int))*((k : Int)-a) := by grind
    have hc : (d : Int)*(T.length : Int)+13-a ≤ G.cross T R := calc
      _ ≤ (d : Int)*(T.length : Int)+(14-(k : Int))*((k : Int)-a) := by omega
      _ = (T.length : Int)*(m : Int) := by rw [htc,hmc,hprod]
      _ ≤ _ := hcross
    simp only [Int.mul_add, Int.cast_ofNat_Int, Int.mul_one] at hSp
    dsimp [a] at hc
    omega


theorem cut_dom15 {R C Z I : List V} (hn : R.Nodup) (hp : C++Z~R)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=15 → False)
    (hi : G.Ind I) (hIC : I ⊆ C) (hIZ : I.length=2 ∨ I.length=3)
    (hZL : Z.length=28) :
    (if I.length=2 then (14:Int) else 28) ≤ G.cross I Z := by
  let T := G.outside Z I
  have hZN := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.1
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hZN
  have hIR : I ⊆ R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inl (hIC hx)))
  have htR : T ⊆ G.outside R I := by
    intro w hw
    obtain ⟨hwZ,hWI,hW0⟩ := G.outside_mem.mp hw
    exact G.outside_mem.mpr ⟨hp.mem_iff.mp (List.mem_append.mpr (Or.inr hwZ)),hWI,hW0⟩
  have hTR : T ⊆ R := fun _ hx => (G.outside_mem.mp (htR hx)).1
  have hBT := G.bound_mono (G.outside_bound hB hi hIR) htR
  have hdis : ∀ x ∈ Z, x ∉ I := fun x hx hx' =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ (hIC hx') _ hx rfl
  rcases hIZ with h2|h3
  · rw [h2] at hBT ⊢
    have hc := clique_len_le14 G (bound_one_clique G hTN hBT) hTR hK
    have hh := cut_domination_simple G hdis hc
    rw [hZL] at hh
    simpa using hh
  · rw [h3] at hBT ⊢
    have hz : T.length≤0 := by
      by_cases hh : T.length=0
      · omega
      · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < T.length)
        have h := hBT [x] (by simpa using hx) (G.ind_single x)
        simp at h
    have hh := cut_domination_simple G hdis hz
    rw [hZL] at hh
    simpa using hh

theorem deletion_gap15 {R C Z : List V} (hn : R.Nodup) (hp : C++Z~R)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=15 → False)
    (hd : ∀ x ∈ C, C.length-1 ≤ G.deg R x) (hC : 0 < C.length) (hZL : Z.length=28)
    (hnot : ¬ Clique G C) :
    (C.length : Int)*((C.length : Int)-1)+26 ≤ G.edges2 R-G.edges2 Z := by
  have hCN := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).1
  obtain ⟨x,hx,y,hy,hnxy,hxy⟩ := has_gap G hnot hCN
  have hi := ind_pair G hnxy hxy
  have hs : [x,y] ⊆ C := by simpa using And.intro hx hy
  have hc := cut_cost G hp hCN hi.1 hs hd hC
  have hdom := cut_dom15 G hn hp hB hK hi hs (Or.inl rfl) hZL
  rw [edges2_ind G hi] at hc
  change 14 ≤ G.cross [x,y] Z at hdom
  change 2*G.cross [x,y] Z+0-2*(2-1) ≤ _ at hc
  omega

theorem deletion_strong15 {R C Z : List V} (hn : R.Nodup) (hp : C++Z~R)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=15 → False)
    (hd : ∀ x ∈ C, C.length-1 ≤ G.deg R x) (hCL : 2 ≤ C.length) (hZL : Z.length=28) :
    (C.length : Int)*((C.length : Int)-1)+48 ≤ G.edges2 R-G.edges2 Z ∨
      ∃ x ∈ C, Clique G (C.erase x) := by
  have hnC := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).1
  by_cases htri : ∃ I : List V, I ⊆ C ∧ I.length=3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := htri
    have hb := cut_dom15 G hn hp hB hK hInd hIC (Or.inr hIL) hZL
    have hc := cut_cost G hp hnC hInd.1 hIC hd (by omega)
    rw [hIL,edges2_ind G hInd] at hc
    rw [hIL] at hb
    change 28 ≤ G.cross I Z at hb
    exact Or.inl (by omega)
  · by_cases hcover : ∃ x ∈ C, Clique G (C.erase x)
    · exact Or.inr hcover
    · have hnot : ∀ x ∈ C, ¬ (opposite G).Ind (C.erase x) :=
        fun x hx h => hcover ⟨x,hx,red_clique_of_opposite G h⟩
      have hTF : TriangleFreeOn (opposite G) C := by
        intro x hx y hy z hz hxy hxz hyz
        obtain ⟨hxy',hxy0⟩ := opp_split G hxy
        obtain ⟨hxz',hxz0⟩ := opp_split G hxz
        obtain ⟨hyz',hyz0⟩ := opp_split G hyz
        exact htri ⟨[x,y,z],by simpa using And.intro hx (And.intro hy hz),rfl,
          ind_triple G hxy' hxz' hyz' hxy0 hxz0 hyz0⟩
      obtain ⟨a,b,c,d,hU,hUC,hab,hcd⟩ := disjoint_or_star (opposite G) hnC hCL hnot hTF
      obtain ⟨hab',hab0⟩ := opp_split G hab
      obtain ⟨hcd',hcd0⟩ := opp_split G hcd
      have habC : [a,b] ⊆ C := fun x hx => hUC (by simp at hx ⊢; grind)
      have hcdC : [c,d] ⊆ C := fun x hx => hUC (by simp at hx ⊢; grind)
      have ha := cut_dom15 G hn hp hB hK (ind_pair G hab' hab0) habC (Or.inl rfl) hZL
      have hb := cut_dom15 G hn hp hB hK (ind_pair G hcd' hcd0) hcdC (Or.inl rfl) hZL
      have hc := cut_cost G hp hnC hU hUC hd (by omega)
      have hlow := no_triangle_red_quad G hU hUC hab0 htri
      change 14 ≤ G.cross [a,b] Z at ha
      change 14 ≤ G.cross [c,d] Z at hb
      have hs := G.cross_append_left [a,b] [c,d] Z
      change G.cross [a,b,c,d] Z = _ at hs
      change 2*G.cross [a,b,c,d] Z+G.edges2 [a,b,c,d]-4*(4-1) ≤ _ at hc
      exact Or.inl (by omega)


theorem three_ordered15 {R A B C : List V} {x : V}
    (hn : R.Nodup) (hL : R.length=43) (he : G.edges2 R ≤ 612)
    (hd : ∀ x∈R, 14≤G.deg R x) (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q⊆R → Clique G Q → Q.length=15 → False)
    (hx : x∈R) (hA : Clique G A) (hBc : Clique G B) (hC : Clique G C)
    (hAR : A⊆R) (hBR : B⊆R) (hCR : C⊆R)
    (hAL : A.length=14) (hBL : B.length=14) (_hCL : C.length=14)
    (hxA : x∉A) (hxB : x∉B) (hxC : x∉C)
    (hab : ∀ x∈A, x∉B) (hac : ∀ x∈A, x∉C) (hbc : ∀ x∈B, x∉C)
    (last : 3≤(G.outside C [x]).length) : False := by
  have hE : G.edges2 R ≤ (14:Int)*R.length+10 := by rw [hL]; omega
  have hxD := spend_of_excess G hn hE hd (G.ind_single x).1 (by simpa using hx)
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_cons,List.length_nil] at hxD
  have candidates (P : List V) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=14)
      (hxP : x∉P) : 27-(G.deg R x : Int) ≤ (G.outside P [x]).length := by
    have h := common_ext_bound15 G hn (d := 14) (e := 10) (by omega) hE (by decide)
      hd hB hK hP hPR hPL hx hxP
    have hh := one_candidates G hxP
    rw [hPL] at hh
    omega
  have choose (T : List V) (hTN : T.Nodup) (hTR : T⊆R) (hxT : x∉T)
      (hTL : 26-(G.deg R x : Int) ≤ T.length) :
      ∃ u∈T, G.deg R u=14 := by
    apply Classical.byContradiction
    intro hno
    have hu : ∀ u∈T, 15≤G.deg R u := fun u hu => by
      have hh := hd u (hTR hu)
      by_cases h : G.deg R u=14
      · exact False.elim (hno ⟨u,hu,h⟩)
      · omega
    have hh := G.cross_ge_of_deg T R 15 hu
    have h := spend_of_excess G hn hE hd (List.nodup_cons.mpr ⟨hxT,hTN⟩)
      (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (fun h => hTR h))
    rw [Graph.cross_cons,List.length_cons,Int.natCast_add] at h
    change (G.deg R x : Int)+G.cross T R ≤ (14:Int)*((T.length : Int)+1)+10 at h
    rw [Int.mul_add] at h
    omega
  have first := candidates A hA hAR hAL hxA
  let A' := G.outside A [x]
  change _ ≤ (A'.length : Int) at first
  have hA'N : A'.Nodup := (List.filter_sublist ..).nodup hA.1
  obtain ⟨u,hu,huD⟩ := choose A' hA'N (fun _ hz => hAR (G.outside_mem.mp hz).1)
    (fun h => (G.outside_mem.mp h).2.1 (by simp)) (by omega)
  have huA := (G.outside_mem.mp hu).1
  have ext (P : List V) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=14)
      {u : V} (hu : u∈P) (huD : G.deg R u=14) :
      G.deg (diff R P) u≤1 := by
    have hh := deg_split G (diff_perm hn hP.1 hPR) u
    have hl := clique_deg_eq G hP hu
    rw [hPL] at hl
    omega
  have huExt := ext A hA hAR hAL huA huD
  let B' := G.outside B [x]
  let B'' := B'.filter (fun z => !G.adj u z)
  have hB'N : B'.Nodup := (List.filter_sublist ..).nodup hBc.1
  have hB''N : B''.Nodup := (List.filter_sublist ..).nodup hB'N
  have hB'B : B'⊆B := fun _ h => (G.outside_mem.mp h).1
  have hB'sub : B'⊆ diff R A := fun _ hz =>
    mem_diff.mpr ⟨hBR (hB'B hz),fun ha => hab _ ha (hB'B hz)⟩
  have hB'cut := deg_mono G hB'N hB'sub (x := u)
  have hB'L := (List.filter_append_perm (G.adj u) B').length_eq
  simp only [List.length_append] at hB'L
  change G.deg B' u+B''.length=B'.length at hB'L
  have second := candidates B hBc hBR hBL hxB
  change _ ≤ (B'.length : Int) at second
  obtain ⟨w,hw,hwD⟩ := choose B'' hB''N
    (fun _ hz => hBR (hB'B (List.mem_filter.mp hz).1))
    (fun h => hxB (hB'B (List.mem_filter.mp h).1)) (by omega)
  obtain ⟨hwB',huw⟩ := List.mem_filter.mp hw
  have hwB := hB'B hwB'
  have hwExt := ext B hBc hBR hBL hwB hwD
  let C' := G.outside C [x]
  have hC'N : C'.Nodup := (List.filter_sublist ..).nodup hC.1
  have hC'C : C' ⊆ C := fun _ hh => (G.outside_mem.mp hh).1
  have hC'A : C' ⊆ diff R A := fun _ hz =>
    mem_diff.mpr ⟨hCR (hC'C hz),fun ha => hac _ ha (hC'C hz)⟩
  have hC'B : C' ⊆ diff R B := fun _ hz =>
    mem_diff.mpr ⟨hCR (hC'C hz),fun ha => hbc _ ha (hC'C hz)⟩
  have huC := deg_mono G hC'N hC'A (x := u)
  have hwC := deg_mono G hC'N hC'B (x := w)
  have hcut := outside_shore_lower G (K:=C') (I:=[u,w]) (by
    intro z hz hmem
    simp at hmem
    rcases hmem with h|h
    · exact hac u huA (h ▸ hC'C hz)
    · exact hbc w hwB (h ▸ hC'C hz))
  rw [G.cross_cons,G.cross_cons,G.cross_nil_left,Int.add_zero] at hcut
  change 3≤C'.length at last
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp
    (by omega : 0 < (G.outside C' [u,w]).length)
  have hzC' := (G.outside_mem.mp hz).1
  have hzC := hC'C hzC'
  have ux : G.adj x u=false := (G.outside_mem.mp hu).2.2 x (by simp)
  have wx : G.adj x w=false := (G.outside_mem.mp hwB').2.2 x (by simp)
  have zx : G.adj x z=false := (G.outside_mem.mp hzC').2.2 x (by simp)
  have uw : G.adj u w=false := by simpa using huw
  have uz : G.adj u z=false := (G.outside_mem.mp hz).2.2 u (by simp)
  have wz : G.adj w z=false := (G.outside_mem.mp hz).2.2 w (by simp)
  have nwu : w≠u := fun h => hab u huA (h ▸ hwB)
  have nuz : u≠z := fun h => hac u huA (h ▸ hzC)
  have nwz : w≠z := fun h => hbc w hwB (h ▸ hzC)
  have hi := ind_triple G (Ne.symm nwu) nuz nwz uw uz wz
  have hi' := G.ind_cons (v := x) hi (by simp; exact ⟨fun h => hxA (h ▸ huA),
    fun h => hxB (h ▸ hwB),fun h => hxC (h ▸ hzC)⟩) (by
      intro y hy
      simp at hy
      rcases hy with rfl|rfl|rfl <;> assumption)
  have hsub : [x,u,w,z] ⊆ R := by simpa using And.intro hx (And.intro (hAR huA)
    (And.intro (hBR hwB) (hCR hzC)))
  have hh := hB [x,u,w,z] hsub hi'
  simp at hh


end Generic
section Colour
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
include hb in
theorem f44_potential {R : List (Fin 226)} (hn : R.Nodup) (hL : R.length=44)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 226), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=15 → False) : 69 ≤ (colorGraph c hs i).pot 15 R 3 := by
  let G := colorGraph c hs i
  change 69 ≤ G.pot 15 R 3
  apply Classical.byContradiction
  intro hlow
  have hE : G.edges2 R ≤ 668 := by
    have hh := G.edges2_even R
    unfold Graph.pot at hlow
    rw [hL] at hlow
    omega
  have he : G.edges2 R ≤ (15:Int)*R.length+8 := by rw [hL]; omega
  have hd : ∀ x ∈ R, 15≤G.deg R x := by
    intro x hx
    have h := residue_r15_degree hs hb i hn (by omega) hB hK hx
    change R.length ≤ G.deg R x+29 at h
    omega
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hL)
  have hvD : G.deg R v=15 := by
    have hv' := hd v hv
    by_cases h : G.deg R v=15
    · exact h
    · have hsum := G.cross_ge_of_deg R R 16 (fun x hx => Nat.le_trans (by omega) (hm x hx))
      change (R.length : Int)*16 ≤ G.edges2 R at hsum
      rw [hL] at hsum
      omega
  let C := G.closed R v
  let Z := G.outside R [v]
  let L := opposite G
  have hp : C++Z~R := G.closed_perm R v
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hCR : C ⊆ R := (List.filter_sublist ..).subset
  have hZR : Z ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hCL : C.length=16 := by rw [show C=G.closed R v from rfl,G.closed_length hn hv,hvD]
  have hZL : Z.length=28 := by
    have h := hp.length_eq
    simp only [List.length_append,hCL,hL] at h
    omega
  have hZB : G.Bound Z 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hcut : 288 ≤ G.edges2 R-G.edges2 Z := by
    have h := deletion_strong15 G hn hp hB hK (by rw [hCL]; exact fun x hx => hd x (hCR hx))
      (by omega) hZL
    rcases h with h | ⟨x,hx,hcl⟩
    · rw [hCL] at h
      omega
    · exfalso
      exact hK _ (fun _ hz => hCR (List.erase_sublist.subset hz)) hcl
        (by rw [List.length_erase_of_mem hx,hCL])
  have hle : 368 ≤ L.edges2 Z := by
    have he := complement_edges G hZN
    change G.edges2 Z+L.edges2 Z=_ at he
    rw [hZL] at he
    omega
  have hInd : NoInd15 L Z := by
    intro I hsub hi hL
    exact hK I (fun _ hx => hZR (hsub hx)) (red_clique_of_opposite G hi) hL
  obtain ⟨A,B,hA,hBB,hAL,hBL,hAB⟩ := trianglefree28_dense_two_shores L hZN hZL
    (trianglefree_of_bound2 G hZB) hInd hle
  have hAZ : A ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hBZ : B ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hAR : A ⊆ R := fun _ hx => hZR (hAZ hx)
  have hBR : B ⊆ R := fun _ hx => hZR (hBZ hx)
  have hdis : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    (List.nodup_append.mp (hAB.nodup_iff.mpr hZN)).2.2 _ ha _ hb rfl
  have hAk := red_clique_of_opposite G hA
  have hBk := red_clique_of_opposite G hBB

  have hCpos : C ≠ [] := by intro h; simp [h] at hCL
  obtain ⟨z,hz,hmax⟩ := Graph.argmin_list (fun x => R.length-G.deg R x) C hCpos
  have hCL' : (C.erase z).length=15 := by rw [List.length_erase_of_mem hz,hCL]
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G
    (fun hc => hK _ (fun _ hx => hCR (List.erase_sublist.subset hx)) hc hCL')
    (hCN.erase _)
  have hxC := List.erase_sublist.subset hx
  have hyC := List.erase_sublist.subset hy
  have hzx : z≠x := fun e => hCN.not_mem_erase (e ▸ hx)
  have hzy : z≠y := fun e => hCN.not_mem_erase (e ▸ hy)
  have hDx : G.deg R x≤G.deg R z := by
    have hh := hmax x hxC
    have h1 := List.length_filter_le (G.adj x) R
    have h2 := List.length_filter_le (G.adj z) R
    change R.length-G.deg R z≤R.length-G.deg R x at hh
    change G.deg R x≤R.length at h1
    change G.deg R z≤R.length at h2
    omega
  have hDy : G.deg R y≤G.deg R z := by
    have hh := hmax y hyC
    have h1 := List.length_filter_le (G.adj y) R
    have h2 := List.length_filter_le (G.adj z) R
    change R.length-G.deg R z≤R.length-G.deg R y at hh
    change G.deg R y≤R.length at h1
    change G.deg R z≤R.length at h2
    omega
  have h3n : ([x,y,z] : List (Fin 226)).Nodup := by simp [hxy,Ne.symm hzx,Ne.symm hzy]
  have h3s : [x,y,z]⊆R := by simpa using And.intro (hCR hxC) (And.intro (hCR hyC) (hCR hz))
  have hsum := spend_of_excess G hn he hd h3n h3s
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_cons,List.length_nil] at hsum
  have hDxy : G.deg R x+G.deg R y≤35 := by omega
  have hCZ : ∀ w∈Z, w∉[x,y] := by
    intro w hw hi
    have hI : [x,y]⊆C := by simpa using And.intro hxC hyC
    exact (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ (hI hi) _ hw rfl
  have candidates (P : List (Fin 226)) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=14) (hPZ : P⊆Z) :
      5≤(G.outside P [x,y]).length := by
    have hxP : x∉P := fun h => hCZ x (hPZ h) (by simp)
    have hyP : y∉P := fun h => hCZ y (hPZ h) (by simp)
    have h1 := common_ext_bound15 G hn (d := 15) (e := 8) (by omega) he (by decide)
      hd hB hK hP hPR hPL (hCR hxC) hxP
    have h2 := common_ext_bound15 G hn (d := 15) (e := 8) (by omega) he (by decide)
      hd hB hK hP hPR hPL (hCR hyC) hyP
    have hc := outside_shore_lower G (K:=P) (I:=[x,y]) (fun w hw => hCZ w (hPZ hw))
    rw [hPL] at hc
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hc
    omega
  let A' := G.outside A [x,y]
  let B' := G.outside B [x,y]
  have hA' : 5≤A'.length := candidates A hAk hAR hAL hAZ
  have hB' : 5≤B'.length := candidates B hBk hBR hBL hBZ
  have hAn' : A'.Nodup := (List.filter_sublist ..).nodup hA.1
  have hBn' : B'.Nodup := (List.filter_sublist ..).nodup hBB.1
  have hAs' : A'⊆A := (List.filter_sublist ..).subset
  have hBs' : B'⊆B := (List.filter_sublist ..).subset
  have hcap : G.cross A B≤14 := by
    have hu := color_tur_cap_general hs hb i hZN 1
    change G.edges2 Z≤_ at hu
    rw [hZL] at hu
    have hh := edges2_partition G hAB
    rw [clique_edges14 G hAk hAL,clique_edges14 G hBk hBL] at hh
    omega
  have hpair : ∃ u∈A', ∃ w∈B', G.adj u w=false := by
    apply Classical.byContradiction
    intro hno
    have hdeg : ∀ u∈A', 5≤G.deg B u := by
      intro u hu
      have hBfil : B'⊆B.filter (G.adj u) := by
        intro w hw
        refine List.mem_filter.mpr ⟨hBs' hw,?_⟩
        cases hh : G.adj u w
        · exact False.elim (hno ⟨u,hu,w,hw,hh⟩)
        · rfl
      have hh := hBn'.length_le_of_subset hBfil
      change B'.length≤G.deg B u at hh
      omega
    have hlo := G.cross_ge_of_deg A' B 5 hdeg
    have hpart := G.cross_perm_left (diff_perm hA.1 hAn' hAs') B
    rw [G.cross_append_left] at hpart
    have hnon := G.cross_nonneg (diff A A') B
    omega
  obtain ⟨u,hu,w,hw,huw⟩ := hpair
  have huA := hAs' hu
  have hwB := hBs' hw
  have hnuw : u≠w := fun he => hdis u huA (he ▸ hwB)
  have hind := G.ind_append (ind_pair G hxy hgap) (ind_pair G hnuw huw)
    (by
      intro a ha hb
      simp at hb
      rcases hb with h | h
      · exact (G.outside_mem.mp hu).2.1 (h ▸ ha)
      · exact (G.outside_mem.mp hw).2.1 (h ▸ ha))
    (by intro a ha b hb; simp at hb; rcases hb with rfl|rfl
        · exact (G.outside_mem.mp hu).2.2 a ha
        · exact (G.outside_mem.mp hw).2.2 a ha)
  have hs : [x,y]++[u,w] ⊆ R := by
    simpa using And.intro (hCR hxC) (And.intro (hCR hyC) (And.intro (hAR huA) (hBR hwB)))
  have hh := hB _ hs hind
  simp at hh

theorem f43_potential_without_b29 {R : List (Fin 226)} (hn : R.Nodup) (hL : R.length=43)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 226), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=15 → False)
    (no29 : ∀ Q : List (Fin 226), Q.Nodup → Q⊆R → Q.length=29 →
      (colorGraph c hs i).Bound Q 2 → False) :
    42 ≤ (colorGraph c hs i).pot 15 R 3 := by
  let G := colorGraph c hs i
  change 42 ≤ G.pot 15 R 3
  apply Classical.byContradiction
  intro hlow
  have he : G.edges2 R ≤ 612 := by
    have hh := G.edges2_even R
    unfold Graph.pot at hlow
    rw [hL] at hlow
    omega
  have hE : G.edges2 R ≤ (14:Int)*R.length+10 := by rw [hL]; omega
  have hd : ∀ x ∈ R, 14≤G.deg R x := by
    intro x hx
    let T := G.outside R [x]
    have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTR : T⊆R := fun _ hz => (G.outside_mem.mp hz).1
    have hTB : G.Bound T 2 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
    have hlen := (G.closed_perm R x).length_eq
    simp only [List.length_append,G.closed_length hn hx,hL] at hlen
    change G.deg R x+1+T.length=43 at hlen
    by_cases h : T.length≤28
    · omega
    · let I := T.take 29
      have hiT : I⊆T := (List.take_sublist ..).subset
      have hiL : I.length=29 := by simp [I,List.length_take,Nat.min_eq_left (show 29≤T.length by omega)]
      exact False.elim (no29 I ((List.take_sublist ..).nodup hTn)
        (fun _ hx => hTR (hiT hx)) hiL (G.bound_mono hTB hiT))
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hL)
  have hvD : G.deg R v=14 := by
    have hv' := hd v hv
    by_cases h : G.deg R v=14
    · exact h
    · have hsum := G.cross_ge_of_deg R R 15 (fun x hx => Nat.le_trans (by omega) (hm x hx))
      change (R.length : Int)*15 ≤ G.edges2 R at hsum
      rw [hL] at hsum
      omega
  let C := G.closed R v
  let Z := G.outside R [v]
  let L := opposite G
  have hp : C++Z~R := G.closed_perm R v
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hCR : C ⊆ R := (List.filter_sublist ..).subset
  have hZR : Z ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hCL : C.length=15 := by rw [show C=G.closed R v from rfl,G.closed_length hn hv,hvD]
  have hZL : Z.length=28 := by
    have h := hp.length_eq
    simp only [List.length_append,hCL,hL] at h
    omega
  have hZB : G.Bound Z 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hcut := deletion_gap15 G hn hp hB hK (by rw [hCL]; exact fun x hx => hd x (hCR hx))
    (by omega) hZL (fun h => hK C hCR h hCL)
  rw [hCL] at hcut
  have hle : 368 ≤ L.edges2 Z := by
    have he := complement_edges G hZN
    change G.edges2 Z+L.edges2 Z=_ at he
    rw [hZL] at he
    omega
  have hInd : NoInd15 L Z := by
    intro I hsub hi hL
    exact hK I (fun _ hx => hZR (hsub hx)) (red_clique_of_opposite G hi) hL
  obtain ⟨A,B,hA,hBB,hAL,hBL,hAB⟩ := trianglefree28_dense_two_shores L hZN hZL
    (trianglefree_of_bound2 G hZB) hInd hle
  have hAZ : A ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hBZ : B ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hAR : A ⊆ R := fun _ hx => hZR (hAZ hx)
  have hBR : B ⊆ R := fun _ hx => hZR (hBZ hx)
  have hab : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    (List.nodup_append.mp (hAB.nodup_iff.mpr hZN)).2.2 _ ha _ hb rfl
  have hAk := red_clique_of_opposite G hA
  have hBk := red_clique_of_opposite G hBB
  have hZedges : 364 ≤ G.edges2 Z := by
    have h := score_nonneg G 14 2 Z hZN hZB
    unfold score at h
    rw [hZL] at h
    omega
  have hcov := deletion_strong15 G hn hp hB hK
    (by rw [hCL]; exact fun x hx => hd x (hCR hx))
    (by omega) hZL
  rcases hcov with h | ⟨x,hx,hD⟩
  · rw [hCL] at h
    omega
  let D := C.erase x
  change Clique G D at hD
  have hDL : D.length=14 := by rw [show D=C.erase x from rfl,List.length_erase_of_mem hx,hCL]
  have hDC : D⊆C := List.erase_sublist.subset
  have hDR : D⊆R := fun _ h => hCR (hDC h)
  have hND := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hxZ : x ∉ Z := fun h => hND.2.2 x hx x h rfl
  have hxA : x∉A := fun h => hxZ (hAZ h)
  have hxB : x∉B := fun h => hxZ (hBZ h)
  have hxD : x∉D := hCN.not_mem_erase
  have hda : ∀ y∈D, y∉A := fun y hy ha => hND.2.2 y (hDC hy) y (hAZ ha) rfl
  have hdb : ∀ y∈D, y∉B := fun y hy hb => hND.2.2 y (hDC hy) y (hBZ hb) rfl
  have hAD : ∀ y∈A, y∉D := fun y hy h => hda y h hy
  have hBD : ∀ y∈B, y∉D := fun y hy h => hdb y h hy
  have larg : 3≤(G.outside A [x]).length ∨ 3≤(G.outside B [x]).length ∨
      3≤(G.outside D [x]).length := by
    apply Classical.byContradiction
    intro hno
    have ha := one_candidates G hxA
    have hb := one_candidates G hxB
    have hc := one_candidates G hxD
    rw [hAL] at ha
    rw [hBL] at hb
    rw [hDL] at hc
    have ha' : (G.outside A [x]).length≤2 := by
      by_cases h : 3≤(G.outside A [x]).length
      · exact False.elim (hno (Or.inl h))
      · omega
    have hb' : (G.outside B [x]).length≤2 := by
      by_cases h : 3≤(G.outside B [x]).length
      · exact False.elim (hno (Or.inr (Or.inl h)))
      · omega
    have hc' : (G.outside D [x]).length≤2 := by
      by_cases h : 3≤(G.outside D [x]).length
      · exact False.elim (hno (Or.inr (Or.inr h)))
      · omega
    have hrc := deg_split G hp x
    have hza := deg_split G hAB x
    have hpp : [x]++D ~ C := (List.perm_cons_erase hx).symm
    have hcR := deg_split G hpp x
    have hzero : G.deg [x] x=0 := by simp [Graph.deg,G.loopless]
    rw [hzero] at hcR
    have hxE := spend_of_excess G hn hE hd (G.ind_single x).1 (by simpa using hCR hx)
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_cons,List.length_nil] at hxE
    omega
  rcases larg with h|h|h
  · exact three_ordered15 G hn hL he hd hB hK (hCR hx)
      hBk hD hAk hBR hDR hAR hBL hDL hAL hxB hxD hxA hBD
      (fun z hz h => hab z h hz) hda h
  · exact three_ordered15 G hn hL he hd hB hK (hCR hx)
      hAk hD hBk hAR hDR hBR hAL hDL hBL hxA hxD hxB hAD hab hdb h
  · exact three_ordered15 G hn hL he hd hB hK (hCR hx)
      hAk hBk hD hAR hBR hDR hAL hBL hDL hxA hxB hxD hab hAD hBD h


end Colour
#print axioms f44_potential
#print axioms f43_potential_without_b29

section LargerGeneric
variable {V : Type} [DecidableEq V] (G : Graph V)
def NoB29 (S : List V) : Prop :=
  ∀ T : List V, T.Nodup → T ⊆ S → T.length=29 → G.Bound T 2 → False

omit [DecidableEq V] in
theorem noB29_mono {S T : List V} (h : NoB29 G S) (hTS : T ⊆ S) : NoB29 G T :=
  fun Q hn hQ hL hB => h Q hn (fun _ hx => hTS (hQ hx)) hL hB

theorem split_cut_sixteen {R C F : List V} (hr : R.Nodup) (hp : C++F~R)
    (hd : ∀ x∈C,15≤G.deg R x) (hCL : C.length=16)
    (hno : ∀ T : List V,T⊆R → Clique G T → T.length=15 → False)
    (p q : Int) (hpair : ∀ I : List V, I⊆C → G.Ind I → I.length=2 → p ≤ G.cross I F)
    (htri : ∀ I : List V, I⊆C → G.Ind I → I.length=3 → q ≤ G.cross I F) :
    240+min (4*p-8) (2*q-6) ≤ G.edges2 R-G.edges2 F := by
  have hnC := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).1
  have hCsub : C⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inl hx))
  have hd' : ∀ x∈C,C.length-1≤G.deg R x := by rw [hCL]; exact hd
  by_cases hT : ∃ I : List V,I⊆C ∧ I.length=3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := hT
    have h := htri I hIC hInd hIL
    have hc := cut_cost G hp hnC hInd.1 hIC hd' (by omega)
    rw [hIL,hCL,edges2_ind G hInd] at hc
    exact Int.le_trans (Int.add_le_add_left (Int.min_le_right _ _) _) (by omega)
  · have hnot : ∀ x∈C, ¬ (opposite G).Ind (C.erase x) := by
      intro x hx hxI
      exact hno _ (fun _ hz => hCsub (List.erase_sublist.subset hz))
        (red_clique_of_opposite G hxI) (by rw [List.length_erase_of_mem hx,hCL])
    have hTF : TriangleFreeOn (opposite G) C := by
      intro x hx y hy z hz hxy hxz hyz
      obtain ⟨hxy',hxy0⟩ := opp_split G hxy
      obtain ⟨hxz',hxz0⟩ := opp_split G hxz
      obtain ⟨hyz',hyz0⟩ := opp_split G hyz
      exact hT ⟨[x,y,z],by simpa using And.intro hx (And.intro hy hz),rfl,
        ind_triple G hxy' hxz' hyz' hxy0 hxz0 hyz0⟩
    obtain ⟨a,b,c,d,hU,hUC,hab,hcd⟩ := disjoint_or_star (opposite G) hnC (by omega) hnot hTF
    obtain ⟨hab',hab0⟩ := opp_split G hab
    obtain ⟨hcd',hcd0⟩ := opp_split G hcd
    have habC : [a,b] ⊆ C := fun x hx => hUC (by simp at hx ⊢; grind)
    have hcdC : [c,d] ⊆ C := fun x hx => hUC (by simp at hx ⊢; grind)
    have ha := hpair [a,b] habC (ind_pair G hab' hab0) rfl
    have hb := hpair [c,d] hcdC (ind_pair G hcd' hcd0) rfl
    have hc := cut_cost G hp hnC hU hUC hd' (by omega)
    have hlow := no_triangle_red_quad G hU hUC hab0 hT
    have hs := G.cross_append_left [a,b] [c,d] F
    change G.cross [a,b,c,d] F = _ at hs
    rw [hCL] at hc
    change 2*G.cross [a,b,c,d] F+G.edges2 [a,b,c,d]-4*(4-1) ≤ _ at hc
    exact Int.le_trans (Int.add_le_add_left (Int.min_le_left _ _) _) (by omega)


end LargerGeneric

section LargerColour
open EG617R14F55
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
include hb in
theorem degree_ge_alpha4_r15 {R : List (Fin 226)} (hn : R.Nodup)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    {x : Fin 226} (hx : x∈R) : R.length ≤ (colorGraph c hs i).deg R x+45 := by
  let G := colorGraph c hs i
  let T := G.outside R [x]
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
  have hTR : T⊆R := fun _ h => (G.outside_mem.mp h).1
  have hBT : G.Bound T 3 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
  have hl := length_cap G hTn hBT (n := 45) (fun Q hn hs' hL hB' =>
    no45_r15 hs hb i hn hL hB' (fun I hi hK' hIL => hK I (fun _ hx => hTR (hs' (hi hx))) hK' hIL))
  have hp := (G.closed_perm R x).length_eq
  simp only [List.length_append,G.closed_length hn hx] at hp
  change G.deg R x+1+T.length=R.length at hp
  change R.length ≤ G.deg R x+45
  omega


include hb in
theorem alpha2_lt30 {R T : List (Fin 226)} (hn : T.Nodup) (hTR : T⊆R)
    (hB : (colorGraph c hs i).Bound T 2)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False) :
    T.length<30 := by
  let G := colorGraph c hs i
  exact length_cap G hn hB (fun Q hQn hQT hQL hQB =>
    no30_of_balanced hs hb i hQn hQL hQB (fun I hIQ hC hL =>
      hK I (fun _ hx => hTR (hQT (hIQ hx))) hC hL))
include hb in
theorem alpha4_sixteen_cut {R C F : List (Fin 226)} (hr : R.Nodup) (hp : C++F~R)
    (hCL : C.length=16) (hd : ∀ x∈C,15≤(colorGraph c hs i).deg R x)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (k : Nat) (hk : k=29 ∨ (k=28 ∧ NoB29 (colorGraph c hs i) F)) :
    240+min (4*((F.length : Int)-k)-8) (2*((F.length : Int)-14)-6) ≤
      (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F := by
  let G := colorGraph c hs i
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.1
  have hFR : F⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  apply split_cut_sixteen G hr hp hd hCL hK
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTF : T⊆F := fun _ hx => (G.outside_mem.mp hx).1
    have hTR : T⊆R := fun _ hx => hFR (hTF hx)
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    have hT : T.length≤k := by
      rcases hk with rfl | ⟨rfl,hNo⟩
      · have hh := alpha2_lt30 hs hb i hTN hTR hTB hK
        omega
      · have hh := length_cap G hTN hTB (n := 29)
          (fun Q hn hQT hQL hB => hNo Q hn (fun _ hx => hTF (hQT hx)) hQL hB)
        omega
    exact cross_of_remainder_cap G hr hp hIC hT
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    exact cross_of_remainder_cap G hr hp hIC (clique_len_le14 G (bound_one_clique G hTN hTB) hTR hK)


include hb in
theorem noB29_in_low59 {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=59)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (hd : ∀ x∈R,15≤(colorGraph c hs i).deg R x)
    (he : (colorGraph c hs i).edges2 R≤904) : NoB29 (colorGraph c hs i) R := by
  let G := colorGraph c hs i
  intro T hn hTR hTL hTB
  obtain ⟨U,hUN,hUT,hUL,heU,heU'⟩ := b29_dense15 hs hb i hn hTL hTB
    (fun I hIT hI hL => hK I (fun _ hx => hTR (hIT hx)) hI hL)
  have hUR : U⊆R := fun _ hx => hTR (hUT hx)
  let F := diff R U
  have hFN : F.Nodup := diff_nodup hr
  have hFR : F⊆R := diff_sub
  have hFL : F.length=44 := by
    have h := diff_len hr hUN hUR
    change F.length+U.length=R.length at h
    omega
  have hBF := dense15_remainder hs hb i hUN hUR hUL heU (b := 4) (by decide) hB
  have hpot := f44_potential hs hb i hFN hFL hBF
    (fun I hIF hI hL => hK I (fun _ hx => hFR (hIF hx)) hI hL)
  change 69≤G.pot 15 F 3 at hpot
  unfold Graph.pot at hpot
  rw [hFL] at hpot
  have hE := G.removed_exact R U F (List.perm_append_comm.trans (diff_perm hr hUN hUR))
  have hD := G.cross_ge_of_deg U R 15 (fun x hx => hd x (hUR hx))
  rw [hUL] at hD
  change G.edges2 R≤904 at he
  change G.edges2 U≤208 at heU'
  omega


include hb in
theorem f59_potential {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=59)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    {v : Fin 226} (hv : v∈R) (hm : ∀ x∈R,(colorGraph c hs i).deg R v≤(colorGraph c hs i).deg R x) :
    let G := colorGraph c hs i
    95≤G.pot 15 R 4 ∧ (G.deg R v=14 → 99≤G.pot 15 R 4) := by
  let G := colorGraph c hs i
  change 95 ≤ G.pot 15 R 4 ∧ (G.deg R v=14 → 99 ≤ G.pot 15 R 4)
  change ∀ x∈R, G.deg R v≤G.deg R x at hm
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  have hmin := degree_ge_alpha4_r15 hs hb i hr hB hK hv
  change R.length≤G.deg R v+45 at hmin
  by_cases hv13 : G.deg R v=14
  · have hCL : C.length=15 := by omega
    have hFL : F.length=44 := by omega
    have hf := f44_potential hs hb i hFN hFL hFB hFK
    change 69≤G.pot 15 F 3 at hf
    have hcut := split_cut_pair G hr hp (by rw [hCL]; exact fun x hx => by have hh := hm x (hCR hx); omega)
      (by omega) (fun h => hK C hCR h hCL) 16 (by
        intro I hIC hI hIL
        let T := G.outside F I
        have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
        have hTF : T ⊆ F := fun _ h => (G.outside_mem.mp h).1
        have hTB := remainder_ind G hp hB hIC hI
        rw [hIL] at hTB
        have ht := noB29_in_large hs hb i hFN (by omega) hTN hTF hFB hTB hFK
        have hh := cross_of_remainder_cap G hr hp hIC ht
        rw [hFL] at hh
        exact hh)
    rw [hCL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    exact ⟨by omega,fun _ => by omega⟩
  · refine ⟨?_,fun h => False.elim (hv13 h)⟩
    by_cases hv14 : G.deg R v=15
    · apply Classical.byContradiction
      intro hlow
      change ¬95 ≤ G.pot 15 R 4 at hlow
      have hpar := G.edges2_even R
      have hE : G.edges2 R≤904 := by
        unfold Graph.pot at hlow
        rw [hRL] at hlow
        omega
      have hD : ∀ x∈R,15≤G.deg R x := fun x hx => Nat.le_trans (by omega) (hm x hx)
      have hno := noB29_in_low59 hs hb i hr hRL hB hK hD hE
      have hCL : C.length=16 := by omega
      have hFL : F.length=43 := by omega
      have hnoF := noB29_mono G hno hFR
      have hcut := alpha4_sixteen_cut hs hb i hr hp hCL
        (fun x hx => hD x (hCR hx)) hB hK 28 (Or.inr ⟨rfl,hnoF⟩)
      change 240+min (4*((F.length : Int)-28)-8) (2*((F.length : Int)-14)-6) ≤
        G.edges2 R-G.edges2 F at hcut
      rw [hFL] at hcut
      have hf := f43_potential_without_b29 hs i hFN hFL hFB hFK hnoF
      change 42≤G.pot 15 F 3 at hf
      unfold Graph.pot at hf
      rw [hFL] at hf
      change 292 ≤ G.edges2 R-G.edges2 F at hcut
      omega
    · have hsum := G.cross_ge_of_deg R R 16 (fun x hx => Nat.le_trans (by omega) (hm x hx))
      change (R.length : Int)*16 ≤ G.edges2 R at hsum
      unfold Graph.pot
      rw [hRL] at hsum ⊢
      omega


include hb in
theorem f60_potential {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=60)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False) :
    120≤(colorGraph c hs i).pot 15 R 4 := by
  let G := colorGraph c hs i
  change 120≤G.pot 15 R 4
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hRL)
  have hmin := degree_ge_alpha4_r15 hs hb i hr hB hK hv
  change R.length≤G.deg R v+45 at hmin
  by_cases hv14 : G.deg R v=15
  · let C := G.closed R v
    let F := G.outside R [v]
    have hp : C++F~R := G.closed_perm R v
    have hCR : C⊆R := (List.filter_sublist ..).subset
    have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
    have hFB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
    have hCL : C.length=16 := by rw [show C=G.closed R v from rfl,G.closed_length hr hv,hv14]
    have hFL : F.length=44 := by have h := hp.length_eq; simp [hCL,hRL] at h; omega
    have hf := f44_potential hs hb i hFN hFL hFB
      (fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL)
    change 69≤G.pot 15 F 3 at hf
    have hcut := alpha4_sixteen_cut hs hb i hr hp hCL
      (fun x hx => by change 15≤G.deg R x; have hh := hm x (hCR hx); omega) hB hK 29 (Or.inl rfl)
    change 240+min (4*((F.length : Int)-29)-8) (2*((F.length : Int)-14)-6) ≤
      G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    change 292 ≤ G.edges2 R-G.edges2 F at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  · have hsum := G.cross_ge_of_deg R R 16 (fun x hx => Nat.le_trans (by omega) (hm x hx))
    change (R.length : Int)*16 ≤ G.edges2 R at hsum
    unfold Graph.pot
    rw [hRL] at hsum ⊢
    omega


include hb in
theorem f58_potential_without_b29 {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=58)
    (hB : (colorGraph c hs i).Bound R 4)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (hNo : NoB29 (colorGraph c hs i) R) : 70≤(colorGraph c hs i).pot 15 R 4 := by
  let G := colorGraph c hs i
  change 70≤G.pot 15 R 4
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hRL)
  have hlo := degree_ge_alpha4_r15 hs hb i hr hB hK hv
  change R.length≤G.deg R v+45 at hlo
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  by_cases hv12 : G.deg R v=13
  · have hFL : F.length=44 := by omega
    have hc := f44_potential hs hb i hFN hFL hFB hFK
    change 69≤G.pot 15 F 3 at hc
    have h := drop_closed G 15 4 R hr hv hm (by decide)
    change G.pot 15 F 3+((G.deg R v : Int)+1-15)*((G.deg R v : Int)+1-15)≤G.pot 15 R 4 at h
    rw [hv12] at h
    omega
  by_cases hv13 : G.deg R v=14
  · have hCL : C.length=15 := by omega
    have hFL : F.length=43 := by omega
    have hNoF := noB29_mono G hNo hFR
    have hf := f43_potential_without_b29 hs i hFN hFL hFB hFK hNoF
    change 42≤G.pot 15 F 3 at hf
    have hcut := split_cut_pair G hr hp (by rw [hCL]; exact fun x hx => by have h := hm x (hCR hx); omega)
      (by omega) (fun h => hK C hCR h hCL) 15 (by
        intro I hIC hI hIL
        let T := G.outside F I
        have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
        have hTF : T ⊆ F := fun _ hx => (G.outside_mem.mp hx).1
        have hTB := remainder_ind G hp hB hIC hI
        rw [hIL] at hTB
        have hT := length_cap G hTN hTB (n := 29)
          (fun Q hn hQT hQL hB => hNoF Q hn (fun _ hx => hTF (hQT hx)) hQL hB)
        have hh := cross_of_remainder_cap G hr hp hIC (show T.length≤28 by omega)
        rw [hFL] at hh
        exact hh)
    rw [hCL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  · have hsum := G.cross_ge_of_deg R R 15 (fun x hx => Nat.le_trans (by omega) (hm x hx))
    change (R.length : Int)*15 ≤ G.edges2 R at hsum
    unfold Graph.pot
    rw [hRL] at hsum ⊢
    omega


include hb in
theorem noB29_in_low74 {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=74)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (hd : ∀ x∈R,15≤(colorGraph c hs i).deg R x)
    (he : (colorGraph c hs i).edges2 R≤1138) : NoB29 (colorGraph c hs i) R := by
  let G := colorGraph c hs i
  intro T hn hTR hTL hTB
  obtain ⟨U,hUN,hUT,hUL,heU,heU'⟩ := b29_dense15 hs hb i hn hTL hTB
    (fun I hIT hI hL => hK I (fun _ hx => hTR (hIT hx)) hI hL)
  have hUR : U⊆R := fun _ hx => hTR (hUT hx)
  let F := diff R U
  have hFN : F.Nodup := diff_nodup hr
  have hFR : F⊆R := diff_sub
  have hFL : F.length=59 := by
    have h := diff_len hr hUN hUR
    change F.length+U.length=R.length at h
    omega
  have hBF := dense15_remainder hs hb i hUN hUR hUL heU (b := 5) (by decide) hB
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
  have hpot := (f59_potential hs hb i hFN hFL hBF
    (fun I hIF hI hL => hK I (fun _ hx => hFR (hIF hx)) hI hL) hv hm).1
  change 95≤G.pot 15 F 4 at hpot
  unfold Graph.pot at hpot
  rw [hFL] at hpot
  have hE := G.removed_exact R U F (List.perm_append_comm.trans (diff_perm hr hUN hUR))
  have hD := G.cross_ge_of_deg U R 15 (fun x hx => hd x (hUR hx))
  rw [hUL] at hD
  change G.edges2 R≤1138 at he
  change G.edges2 U≤208 at heU'
  omega


include hb in
theorem alpha3_lt45 {R T : List (Fin 226)} (hn : T.Nodup) (hTR : T⊆R)
    (hB : (colorGraph c hs i).Bound T 3)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False) :
    T.length<45 := by
  let G := colorGraph c hs i
  exact length_cap G hn hB (fun Q hQn hQT hQL hQB =>
    no45_r15 hs hb i hQn hQL hQB (fun I hIQ hC hL =>
      hK I (fun _ hx => hTR (hQT (hIQ hx))) hC hL))
include hb in
theorem alpha5_sixteen_cut15 {R C F : List (Fin 226)} (hr : R.Nodup) (hp : C++F~R)
    (hCL : C.length=16) (hd : ∀ x∈C,15≤(colorGraph c hs i).deg R x)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False) :
    240+min (4*((F.length : Int)-44)-8) (2*((F.length : Int)-29)-6) ≤
      (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F := by
  let G := colorGraph c hs i
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.1
  have hFR : F⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  apply split_cut_sixteen G hr hp hd hCL hK
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    have hT := alpha3_lt45 hs hb i hTN hTR hTB hK
    exact cross_of_remainder_cap G hr hp hIC (show T.length≤44 by omega)
  · intro I hIC hI hIL
    let T := G.outside F I
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
    have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
    have hTB := remainder_ind G hp hB hIC hI
    rw [hIL] at hTB
    have hT := alpha2_lt30 hs hb i hTN hTR hTB hK
    exact cross_of_remainder_cap G hr hp hIC (show T.length≤29 by omega)

include hb in
theorem alpha5_fifteen_cut15 {R C F : List (Fin 226)} (hr : R.Nodup) (hp : C++F~R)
    (hCL : C.length=15) (hd : ∀ x∈C,14≤(colorGraph c hs i).deg R x)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False) :
    208+2*((F.length : Int)-44) ≤ (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 F := by
  let G := colorGraph c hs i
  have hFN := (List.nodup_append.mp (hp.nodup_iff.mpr hr)).2.1
  have hFR : F⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inr hx))
  have hCR : C⊆R := fun _ hx => hp.mem_iff.mp (List.mem_append.mpr (Or.inl hx))
  have hcut := split_cut_pair G hr hp (by rw [hCL]; exact hd) (by omega)
    (fun h => hK C hCR h hCL) ((F.length : Int)-44) (by
      intro I hIC hI hIL
      let T := G.outside F I
      have hTN : T.Nodup := (List.filter_sublist ..).nodup hFN
      have hTR : T⊆R := fun _ hx => hFR (G.outside_mem.mp hx).1
      have hTB := remainder_ind G hp hB hIC hI
      rw [hIL] at hTB
      have hT := alpha3_lt45 hs hb i hTN hTR hTB hK
      exact cross_of_remainder_cap G hr hp hIC (show T.length≤44 by omega))
  rw [hCL] at hcut
  change _ ≤ G.edges2 R-G.edges2 F
  omega

include hb in
theorem f74_potential {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=74)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    {v : Fin 226} (hv : v∈R) (hm : ∀ x∈R,(colorGraph c hs i).deg R v≤(colorGraph c hs i).deg R x)
    (hmin : 13≤(colorGraph c hs i).deg R v) :
    let G := colorGraph c hs i
    119≤G.pot 15 R 5 ∧ (G.deg R v=14 → 123≤G.pot 15 R 5) := by
  let G := colorGraph c hs i
  change 119≤G.pot 15 R 5 ∧ (G.deg R v=14 → 123≤G.pot 15 R 5)
  change 13≤G.deg R v at hmin
  change ∀ x∈R,G.deg R v≤G.deg R x at hm
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 4 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  by_cases hv13 : G.deg R v=14
  · have hCL : C.length=15 := by omega
    have hFL : F.length=59 := by omega
    obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
    have hf := (f59_potential hs hb i hFN hFL hFB hFK hw hwm).1
    change 95≤G.pot 15 F 4 at hf
    have hcut := alpha5_fifteen_cut15 hs hb i hr hp hCL
      (fun x hx => by change 14≤G.deg R x; have h := hm x (hCR hx); omega) hB hK
    change 208+2*((F.length : Int)-44) ≤ G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    exact ⟨by omega,fun _ => by omega⟩
  · refine ⟨?_,fun h => False.elim (hv13 h)⟩
    by_cases hv12 : G.deg R v=13
    · have hFL : F.length=60 := by omega
      have hf := f60_potential hs hb i hFN hFL hFB hFK
      change 120≤G.pot 15 F 4 at hf
      have h := drop_closed G 15 5 R hr hv hm (by decide)
      change G.pot 15 F 4+((G.deg R v : Int)+1-15)*((G.deg R v : Int)+1-15)≤G.pot 15 R 5 at h
      rw [hv12] at h
      omega
    · by_cases hv14 : G.deg R v=15
      · apply Classical.byContradiction
        intro hlow
        have hpar := G.edges2_even R
        have hE : G.edges2 R≤1138 := by
          unfold Graph.pot at hlow
          rw [hRL] at hlow
          omega
        have hD : ∀ x∈R,15≤G.deg R x := fun x hx => Nat.le_trans (by omega) (hm x hx)
        have hno := noB29_in_low74 hs hb i hr hRL hB hK hD hE
        have hCL : C.length=16 := by omega
        have hFL : F.length=58 := by omega
        have hnoF := noB29_mono G hno hFR
        have hcut := alpha5_sixteen_cut15 hs hb i hr hp hCL
          (fun x hx => hD x (hCR hx)) hB hK
        change 240+min (4*((F.length : Int)-44)-8) (2*((F.length : Int)-29)-6) ≤
          G.edges2 R-G.edges2 F at hcut
        rw [hFL] at hcut
        change 288 ≤ G.edges2 R-G.edges2 F at hcut
        have hf := f58_potential_without_b29 hs hb i hFN hFL hFB hFK hnoF
        change 70≤G.pot 15 F 4 at hf
        unfold Graph.pot at hf
        rw [hFL] at hf
        omega
      · have hsum := G.cross_ge_of_deg R R 16 (fun x hx => Nat.le_trans (by omega) (hm x hx))
        change (R.length : Int)*16 ≤ G.edges2 R at hsum
        unfold Graph.pot
        rw [hRL] at hsum ⊢
        omega

include hb in
theorem f75_potential {R : List (Fin 226)} (hr : R.Nodup) (hRL : R.length=75)
    (hB : (colorGraph c hs i).Bound R 5)
    (hK : ∀ Q : List (Fin 226), Q⊆R → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (hmin : ∀ x∈R,14≤(colorGraph c hs i).deg R x) : 148≤(colorGraph c hs i).pot 15 R 5 := by
  let G := colorGraph c hs i
  change 148≤G.pot 15 R 5
  change ∀ x∈R,14≤G.deg R x at hmin
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hRL)
  have hminv := hmin v hv
  let C := G.closed R v
  let F := G.outside R [v]
  have hp : C++F~R := G.closed_perm R v
  have hCR : C⊆R := (List.filter_sublist ..).subset
  have hFR : F⊆R := fun _ hx => (G.outside_mem.mp hx).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hr
  have hFB : G.Bound F 4 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFK : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hcl hL => hK Q (fun _ hx => hFR (hQ hx)) hcl hL
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=R.length at hlen
  have hvL : C.length=G.deg R v+1 := G.closed_length hr hv
  by_cases hv13 : G.deg R v=14
  · have hCL : C.length=15 := by omega
    have hFL : F.length=60 := by omega
    have hf := f60_potential hs hb i hFN hFL hFB hFK
    change 120≤G.pot 15 F 4 at hf
    have hcut := alpha5_fifteen_cut15 hs hb i hr hp hCL (fun x hx => hmin x (hCR hx)) hB hK
    change 208+2*((F.length : Int)-44) ≤ G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  by_cases hv14 : G.deg R v=15
  · have hCL : C.length=16 := by omega
    have hFL : F.length=59 := by omega
    obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F (by intro h; simp [h] at hFL)
    have hf := (f59_potential hs hb i hFN hFL hFB hFK hw hwm).1
    change 95≤G.pot 15 F 4 at hf
    have hcut := alpha5_sixteen_cut15 hs hb i hr hp hCL
      (fun x hx => by change 15≤G.deg R x; have h := hm x (hCR hx); omega) hB hK
    change 240+min (4*((F.length : Int)-44)-8) (2*((F.length : Int)-29)-6) ≤
      G.edges2 R-G.edges2 F at hcut
    rw [hFL] at hcut
    change 292 ≤ G.edges2 R-G.edges2 F at hcut
    unfold Graph.pot at hf ⊢
    rw [hFL] at hf
    rw [hRL]
    omega
  · have hsum := G.cross_ge_of_deg R R 16 (fun x hx => Nat.le_trans (by omega) (hm x hx))
    change (R.length : Int)*16 ≤ G.edges2 R at hsum
    unfold Graph.pot
    rw [hRL] at hsum ⊢
    omega



end LargerColour
#print axioms f59_potential
#print axioms f60_potential
#print axioms f58_potential_without_b29
#print axioms f74_potential
#print axioms f75_potential

end EG617R15Small
