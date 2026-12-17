import Erdos617_R13_R16_Etap21
namespace EG617R14F41
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish EG617Higher EG617R14F27
section IndependentShore
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem trianglefree26_dense_two_shores {S : List V} (hn : S.Nodup) (hL : S.length=26)
    (ht : TriangleFreeOn L S) (hI : NoInd14 L S) (he : 316 ≤ L.edges2 S) :
    ∃ A B : List V, L.Ind A ∧ L.Ind B ∧ A.length=13 ∧ B.length=13 ∧ A++B ~ S := by
  have hx : ∃ x ∈ S, L.deg S x=13 := by
    apply Classical.byContradiction
    intro hno
    have hD : ∀ x ∈ S, L.deg S x ≤ 12 := fun x hx => by
      have hu := deg_at_most13 L hn ht hI hx
      have hh : L.deg S x ≠ 13 := fun h => hno ⟨x,hx,h⟩
      omega
    have h := L.cross_le_of_deg S S 12 hD
    change L.edges2 S ≤ (S.length : Int)*12 at h
    rw [hL] at h
    omega
  obtain ⟨x,hx,hxd⟩ := hx
  let A := S.filter (L.adj x)
  let C := diff S A
  have hA := trianglefree_neighbor_ind L hn ht hx
  have hAN : A.Nodup := hA.1
  have hAL : A.length=13 := hxd
  have hAS : A ⊆ S := (List.filter_sublist ..).subset
  have hC : C++A ~ S := diff_perm hn hAN hAS
  have hCL : C.length=13 := by
    have h := diff_len hn hAN hAS
    change C.length+A.length=S.length at h
    omega
  have hy : ∃ y ∈ A, 12 ≤ L.deg S y := by
    apply Classical.byContradiction
    intro hno
    have hDA : ∀ y ∈ A, L.deg S y ≤ 11 := fun y hy => by
      have h : ¬ 12 ≤ L.deg S y := fun h => hno ⟨y,hy,h⟩
      omega
    have hDC : ∀ y ∈ C, L.deg S y ≤ 13 := fun y hy => deg_at_most13 L hn ht hI
      (mem_diff.mp hy).1
    have ha := L.cross_le_of_deg A S 11 hDA
    have hc := L.cross_le_of_deg C S 13 hDC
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
  have hBd : B.length=12 ∨ B.length=13 := by
    have hh := deg_at_most13 L hn ht hI hy
    change 12 ≤ B.length at hyD
    change B.length ≤ 13 at hh
    omega
  rcases hBd with hBL|hBL
  · let T := diff S (A++B)
    have hT : T++(A++B) ~ S := diff_perm hn habN hsub
    have hTL : T.length=1 := by
      have hh := diff_len hn habN hsub
      simp only [List.length_append,hAL,hBL,hL] at hh
      change T.length+25=26 at hh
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

theorem disjoint_or_star {C : List V} (hn : C.Nodup) (hL : 2 ≤ C.length)
    (hI : ∀ x ∈ C, ¬ L.Ind (C.erase x)) (ht : TriangleFreeOn L C) :
    ∃ a b c d : V, [a,b,c,d].Nodup ∧ [a,b,c,d] ⊆ C ∧
      L.adj a b = true ∧ L.adj c d = true := by
  classical
  have off (x : V) (hx : x ∈ C) :
      ∃ u ∈ C, ∃ v ∈ C, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ L.adj u v = true := by
    let T := C.erase x
    have hT : T.Nodup := List.erase_sublist.nodup hn
    have hTC : T ⊆ C := List.erase_sublist.subset
    apply Classical.byContradiction
    intro ht
    apply hI x hx
    refine ⟨hT,?_⟩
    intro u hu v hv
    by_cases h : u=v
    · subst v; exact L.loopless u
    · cases h' : L.adj u v
      · rfl
      · exact False.elim (ht ⟨u,hTC hu,v,hTC hv,
          fun h => hn.not_mem_erase (h ▸ hu),
          fun h => hn.not_mem_erase (h ▸ hv),h,h'⟩)
  have hc : ∃ a, a ∈ C := List.length_pos_iff_exists_mem.mp (by omega)
  obtain ⟨a,ha⟩ := hc
  obtain ⟨x,hx,y,hy,_,_,hxy,hXY⟩ := off a ha
  apply Classical.byContradiction
  intro hno
  have meet {a b c d : V} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
      (hab : a ≠ b) (hcd : c ≠ d) (he1 : L.adj a b = true) (he2 : L.adj c d = true) :
      c=a ∨ c=b ∨ d=a ∨ d=b := by
    apply Classical.byContradiction
    intro h
    apply hno
    refine ⟨a,b,c,d,?_,by simpa using And.intro ha (And.intro hb (And.intro hc hd)),he1,he2⟩
    simp at h
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    grind
  have incident {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
      (he : L.adj x y = true) :
      ∃ z ∈ C, z ≠ x ∧ z ≠ y ∧ L.adj y z = true := by
    obtain ⟨u,hu,v,hv,hux,hvx,huv,hed⟩ := off x hx
    have hh := meet hx hy hu hv hxy huv he hed
    rcases hh with h|h|h|h
    · exact False.elim (hux h)
    · exact ⟨v,hv,hvx,fun hh => huv (h.trans hh.symm),h ▸ hed⟩
    · exact False.elim (hvx h)
    · exact ⟨u,hu,hux,fun hh => huv (hh.trans h.symm),(L.symm _ _).trans (h ▸ hed)⟩
  obtain ⟨z,hz,hzx,hzy,hYZ⟩ := incident hx hy hxy hXY
  obtain ⟨w,hw,hwy,hwx,hXW⟩ := incident hy hx (Ne.symm hxy) ((L.symm _ _).trans hXY)
  have hwz := meet hy hz hx hw (Ne.symm hzy) (Ne.symm hwx) hYZ hXW
  have hwz' : w=z := by grind
  have hXZ : L.adj x z = true := hwz' ▸ hXW
  exact ht x hx y hy z hz hXY hXZ hYZ

end IndependentShore

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem spend_of_excess {R T : List V} (hn : R.Nodup) {d : Nat} {e : Int}
    (he : G.edges2 R ≤ (d : Int)*R.length+e) (hd : ∀ x ∈ R, d ≤ G.deg R x)
    (ht : T.Nodup) (hTR : T ⊆ R) :
    G.cross T R ≤ (d : Int)*T.length+e := by
  let U := diff R T
  have hp := diff_perm hn ht hTR
  have hL := diff_len hn ht hTR
  change U.length+T.length=R.length at hL
  have heq := G.cross_perm_left hp R
  rw [G.cross_append_left] at heq
  change G.cross U R+G.cross T R=G.edges2 R at heq
  have hlow := G.cross_ge_of_deg U R d (fun x hx => hd x (mem_diff.mp hx).1)
  have hc : (R.length : Int) = (U.length : Int)+T.length := by omega
  rw [hc,Int.mul_add,Int.mul_comm (d : Int) (U.length : Int)] at he
  omega

theorem bound_common {R : List V} (hn : R.Nodup)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=14 → False)
    {x y : V} (hx : x∈R) (hy : y∈R) (hne : x≠y) (h0 : G.adj x y=false) :
    ((R.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg R x : Int)+G.deg R y-(R.length : Int)+15 := by
  let T := G.outside R [x,y]
  have hN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hSR : T ⊆ R := fun _ h => (G.outside_mem.mp h).1
  have hBT : G.Bound T 1 := G.outside_bound hB (ind_pair G hne h0) (by simpa using And.intro hx hy)
  have ht := clique_len_le13 G (bound_one_clique G hN hBT) hSR hK
  have h := outside_pair_common G hn hx hy hne h0
  change T.length+2+G.deg R x+G.deg R y=_ at h
  omega

theorem common_ext_bound {R K : List V} (hn : R.Nodup) {d : Nat} {e : Int}
    (hL : R.length=d+27) (he : G.edges2 R ≤ (d : Int)*R.length+e) (hE : e+(d : Int)<24)
    (hD : ∀ x ∈ R, d≤G.deg R x) (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=14 → False)
    (hcl : Clique G K) (hKR : K ⊆ R) (hkL : K.length=13)
    {x : V} (hx : x ∈ R) (hxK : x ∉ K) : (G.deg K x : Int) ≤ (G.deg R x : Int)-12 := by
  let T := K.filter (fun z => !G.adj x z)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hcl.1
  have hTK : T ⊆ K := (List.filter_sublist ..).subset
  have hTR : T ⊆ R := fun _ h => hKR (hTK h)
  let k := G.deg K x
  let a : Int := (G.deg R x : Int)-12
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
    have hhdeg : ∀ y ∈ T, (k : Int)+(d : Int)+12 ≤ (G.deg R x : Int)+G.deg R y := by
      intro y hy
      have hyK := hTK hy
      have hxy : x≠y := fun h => hxK (h ▸ hyK)
      have hxy0 : G.adj x y=false := by simpa using (List.mem_filter.mp hy).2
      have hh := bound_common G hn hB hK hx (hKR hyK) hxy hxy0
      have hsub : K.filter (G.adj x) ⊆ R.filter (fun z => G.adj x z && G.adj y z) := by
        intro w hw
        obtain ⟨hwK,hxw⟩ := List.mem_filter.mp hw
        have hne : y≠w := fun he => by subst w; simp_all
        exact List.mem_filter.mpr ⟨hKR hwK,by simp [hxw,hcl.2 _ hyK _ hwK hne]⟩
      have hh' := ((List.filter_sublist ..).nodup hcl.1).length_le_of_subset hsub
      change k ≤ _ at hh'
      omega
    let m := k+d+12-G.deg R x
    have hdy : ∀ y ∈ T, m ≤ G.deg R y := fun y hy => by have h := hhdeg y hy; dsimp [m]; omega
    have hcross := G.cross_ge_of_deg T R m hdy
    have hSp := spend_of_excess G hn he hD (List.nodup_cons.mpr
      ⟨fun h => hxK (hTK h),hTn⟩)
      (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (fun h => hTR h))
    rw [G.cross_cons,List.length_cons,Int.natCast_add] at hSp
    have hmc : (m : Int) = (k : Int)+(d : Int)-a := by dsimp [m,a]; omega
    have htc : (T.length : Int)=13-k := by omega
    have hp := Int.mul_nonneg (a := 12-(k : Int)) (b := (k : Int)-1-a) (by omega) (by omega)
    have hlinear : 12-a ≤ (13-(k : Int))*((k : Int)-a) := by
      calc 12-a ≤ 12-a+(12-(k : Int))*((k : Int)-1-a) := by omega
        _ = _ := by grind
    have hprod :
        (13-(k : Int))*((k : Int)+(d : Int)-a) =
          (d : Int)*(13-(k : Int))+(13-(k : Int))*((k : Int)-a) := by grind
    have hc : (d : Int)*(T.length : Int)+12-a ≤ G.cross T R := calc
      _ ≤ (d : Int)*(T.length : Int)+(13-(k : Int))*((k : Int)-a) := by omega
      _ = (T.length : Int)*(m : Int) := by rw [htc,hmc,hprod]
      _ ≤ _ := hcross
    simp only [Int.mul_add, Int.cast_ofNat_Int, Int.mul_one] at hSp
    dsimp [a] at hc
    omega

/-- Count vertices in a shore avoiding all the chosen outside vertices. -/
theorem outside_shore_lower {K I : List V} (hdis : ∀ x ∈ K, x ∉ I) :
    (K.length : Int)-G.cross I K ≤ (G.outside K I).length := by
  have hEq : G.outside K I = K.filter (fun z => !(I.any (fun w => G.adj w z))) := by
    unfold Graph.outside
    apply List.filter_congr
    intro z hz
    simp [hdis z hz]
  have hn := (List.filter_append_perm (fun z => I.any (fun w => G.adj w z)) K).length_eq
  simp only [List.length_append] at hn
  rw [← hEq] at hn
  have hc := count_dominated_le_cross G K I
  omega

end Generic

section Deletion
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem cut_dom_for_small_alpha {R C Z I : List V} (hn : R.Nodup) (hp : C++Z~R)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=14 → False)
    (hi : G.Ind I) (hIC : I ⊆ C) (hIZ : I.length=2 ∨ I.length=3)
    (hZL : Z.length=26) :
    (if I.length=2 then (13:Int) else 26) ≤ G.cross I Z := by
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
    have hc := clique_len_le13 G (bound_one_clique G hTN hBT) hTR hK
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

theorem deletion_gap_bound {R C Z : List V} (hn : R.Nodup) (hp : C++Z~R)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=14 → False)
    (hd : ∀ x ∈ C, C.length-1 ≤ G.deg R x) (hC : 0 < C.length) (hZL : Z.length=26)
    (hnot : ¬ Clique G C) :
    (C.length : Int)*((C.length : Int)-1)+24 ≤ G.edges2 R-G.edges2 Z := by
  have hCN := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).1
  obtain ⟨x,hx,y,hy,hnxy,hxy⟩ := has_gap G hnot hCN
  have hi := ind_pair G hnxy hxy
  have hs : [x,y] ⊆ C := by simpa using And.intro hx hy
  have hc := cut_cost G hp hCN hi.1 hs hd hC
  have hdom := cut_dom_for_small_alpha G hn hp hB hK hi hs (Or.inl rfl) hZL
  rw [edges2_ind G hi] at hc
  change 13 ≤ G.cross [x,y] Z at hdom
  change 2*G.cross [x,y] Z+0-2*(2-1) ≤ _ at hc
  omega

theorem deletion_strong_or_cover {R C Z : List V} (hn : R.Nodup) (hp : C++Z~R)
    (hB : G.Bound R 3) (hK : ∀ Q : List V, Q ⊆ R → Clique G Q → Q.length=14 → False)
    (hd : ∀ x ∈ C, C.length-1 ≤ G.deg R x) (hCL : 2 ≤ C.length) (hZL : Z.length=26) :
    (C.length : Int)*((C.length : Int)-1)+44 ≤ G.edges2 R-G.edges2 Z ∨
      ∃ x ∈ C, Clique G (C.erase x) := by
  have hnC := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).1
  by_cases htri : ∃ I : List V, I ⊆ C ∧ I.length=3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := htri
    have hb := cut_dom_for_small_alpha G hn hp hB hK hInd hIC (Or.inr hIL) hZL
    have hc := cut_cost G hp hnC hInd.1 hIC hd (by omega)
    rw [hIL,edges2_ind G hInd] at hc
    rw [hIL] at hb
    change 26 ≤ G.cross I Z at hb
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
      have ha := cut_dom_for_small_alpha G hn hp hB hK (ind_pair G hab' hab0) habC (Or.inl rfl) hZL
      have hb := cut_dom_for_small_alpha G hn hp hB hK (ind_pair G hcd' hcd0) hcdC (Or.inl rfl) hZL
      have hc := cut_cost G hp hnC hU hUC hd (by omega)
      have hlow := no_triangle_red_quad G hU hUC hab0 htri
      change 13 ≤ G.cross [a,b] Z at ha
      change 13 ≤ G.cross [c,d] Z at hb
      have hs := G.cross_append_left [a,b] [c,d] Z
      change G.cross [a,b,c,d] Z = _ at hs
      change 2*G.cross [a,b,c,d] Z+G.edges2 [a,b,c,d]-4*(4-1) ≤ _ at hc
      exact Or.inl (by omega)

end Deletion

section Orders
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

include hb in
theorem f41_potential {R : List (Fin 197)} (hn : R.Nodup) (hL : R.length=41)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 197), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=14 → False) : 63 ≤ (colorGraph c hs i).pot 14 R 3 := by
  let G := colorGraph c hs i
  change 63 ≤ G.pot 14 R 3
  apply Classical.byContradiction
  intro hlow
  have hE : G.edges2 R ≤ 580 := by
    have hh := G.edges2_even R
    unfold Graph.pot at hlow
    rw [hL] at hlow
    omega
  have he : G.edges2 R ≤ (14:Int)*R.length+6 := by rw [hL]; omega
  have hd : ∀ x ∈ R, 14≤G.deg R x := by
    intro x hx
    have h := residue_r14_degree hs hb i hn (by omega) hB hK hx
    change R.length ≤ G.deg R x+27 at h
    omega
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
  have hZL : Z.length=26 := by
    have h := hp.length_eq
    simp only [List.length_append,hCL,hL] at h
    omega
  have hZB : G.Bound Z 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hcut : 254 ≤ G.edges2 R-G.edges2 Z := by
    have h := deletion_strong_or_cover G hn hp hB hK (by rw [hCL]; exact fun x hx => hd x (hCR hx))
      (by omega) hZL
    rcases h with h | ⟨x,hx,hcl⟩
    · rw [hCL] at h
      omega
    · exfalso
      exact hK _ (fun _ hz => hCR (List.erase_sublist.subset hz)) hcl
        (by rw [List.length_erase_of_mem hx,hCL])
  have hle : 316 ≤ L.edges2 Z := by
    have he := complement_edges G hZN
    change G.edges2 Z+L.edges2 Z=_ at he
    rw [hZL] at he
    omega
  have hInd : NoInd14 L Z := by
    intro I hsub hi hL
    exact hK I (fun _ hx => hZR (hsub hx)) (red_clique_of_opposite G hi) hL
  obtain ⟨A,B,hA,hBB,hAL,hBL,hAB⟩ := trianglefree26_dense_two_shores L hZN hZL
    (trianglefree_of_bound2 G hZB) hInd hle
  have hAZ : A ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hBZ : B ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hAR : A ⊆ R := fun _ hx => hZR (hAZ hx)
  have hBR : B ⊆ R := fun _ hx => hZR (hBZ hx)
  have hdis : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    (List.nodup_append.mp (hAB.nodup_iff.mpr hZN)).2.2 _ ha _ hb rfl
  have hAk := red_clique_of_opposite G hA
  have hBk := red_clique_of_opposite G hBB
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G
    (fun hc => hK (C.take 14) (fun _ hx => hCR ((List.take_sublist ..).subset hx))
      ⟨(List.take_sublist ..).nodup hCN,
        fun u hu w hw hn => hc.2 u ((List.take_sublist ..).subset hu)
          w ((List.take_sublist ..).subset hw) hn⟩ (by simp [List.length_take,hCL])) hCN
  let I := [x,y]
  have hi := ind_pair G hxy hgap
  have hIR : I ⊆ R := by simpa [I] using And.intro (hCR hx) (hCR hy)
  have hIC : I ⊆ C := by simpa [I] using And.intro hx hy
  have hCZ : ∀ z ∈ Z, z ∉ I := fun z hz hi =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ (hIC hi) _ hz rfl
  have hsI := spend_of_excess G hn he hd hi.1 hIR
  change G.cross [x,y] R ≤ _ at hsI
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_cons,List.length_nil] at hsI
  have candidates (P : List (Fin 197)) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=13)
      (hPZ : P ⊆ Z) : 37-(G.deg R x : Int)-G.deg R y ≤ (G.outside P I).length := by
    have h1 := common_ext_bound G hn (d := 14) (e := 6) (by omega) he (by decide)
      hd hB hK hP hPR hPL (hCR hx) (fun h => hCZ x (hPZ h) (by simp [I]))
    have h2 := common_ext_bound G hn (d := 14) (e := 6) (by omega) he (by decide)
      hd hB hK hP hPR hPL (hCR hy) (fun h => hCZ y (hPZ h) (by simp [I]))
    have hc := outside_shore_lower G (K := P) (I := I) (fun x hx => hCZ x (hPZ hx))
    rw [hPL] at hc
    simp only [I,Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hc
    change 13-((G.deg P x : Int)+G.deg P y) ≤ (G.outside P I).length at hc
    omega
  let A' := G.outside A I
  let B' := G.outside B I
  have hA' := candidates A hAk hAR hAL hAZ
  have hB' := candidates B hBk hBR hBL hBZ
  have hAN : A'.Nodup := (List.filter_sublist ..).nodup hA.1
  have hBN : B'.Nodup := (List.filter_sublist ..).nodup hBB.1
  have hAr : A' ⊆ R := fun _ h => hAR (G.outside_mem.mp h).1
  have hreg : ∃ u ∈ A', G.deg R u=14 := by
    apply Classical.byContradiction
    intro hno
    have hu : ∀ u ∈ A', 15≤G.deg R u := fun u hu => by
      have hh := hd u (hAr hu)
      by_cases h : G.deg R u=14
      · exact False.elim (hno ⟨u,hu,h⟩)
      · omega
    have hh := G.cross_ge_of_deg A' R 15 hu
    have hN : (I++A').Nodup := List.nodup_append.mpr ⟨hi.1,hAN,fun x hx y hy he =>
      (G.outside_mem.mp hy).2.1 (he ▸ hx)⟩
    have hsub : I++A' ⊆ R := fun _ hx => (List.mem_append.mp hx).elim (fun h => hIR h) (fun h => hAr h)
    have h := spend_of_excess G hn he hd hN hsub
    rw [Graph.cross_append_left] at h
    simp only [I,Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_append,
      List.length_cons,List.length_nil] at h
    change _ ≤ (A'.length : Int) at hA'
    omega
  obtain ⟨u,hu,huD⟩ := hreg
  have huA := (G.outside_mem.mp hu).1
  have hDs := deg_split G (diff_perm hn hAk.1 hAR) u
  have h12 := clique_deg_eq G hAk huA
  rw [hAL] at h12
  have hBsub : B' ⊆ diff R A := by
    intro z hz
    have hzB := (G.outside_mem.mp hz).1
    exact mem_diff.mpr ⟨hBR hzB,fun hh => hdis z hh hzB⟩
  have hdeg := deg_mono G hBN hBsub (x := u)
  have hw : ∃ w ∈ B', G.adj u w=false := by
    apply Classical.byContradiction
    intro hno
    have hh : ∀ z ∈ B', G.adj u z=true := by
      intro z hz
      cases h0 : G.adj u z
      · exact False.elim (hno ⟨z,hz,h0⟩)
      · rfl
    have hf : B'.filter (G.adj u) = B' := List.filter_eq_self.mpr hh
    change (B'.filter (G.adj u)).length ≤ _ at hdeg
    rw [hf] at hdeg
    change _ ≤ (B'.length : Int) at hB'
    omega
  obtain ⟨w,hw,huw⟩ := hw
  have hwB := (G.outside_mem.mp hw).1
  have hnuw : u≠w := fun hh => hdis u huA (hh ▸ hwB)
  have hind := G.ind_append hi (ind_pair G hnuw huw)
    (by
      intro a ha hb
      simp at hb
      rcases hb with h | h
      · exact (G.outside_mem.mp hu).2.1 (h ▸ ha)
      · exact (G.outside_mem.mp hw).2.1 (h ▸ ha))
    (by
      intro a ha b hb
      simp at hb
      rcases hb with rfl|rfl
      · exact (G.outside_mem.mp hu).2.2 a ha
      · exact (G.outside_mem.mp hw).2.2 a ha)
  have hs : I++[u,w] ⊆ R := by
    simpa [I] using And.intro (hCR hx) (And.intro (hCR hy) (And.intro (hAR huA) (hBR hwB)))
  have hh := hB _ hs hind
  simp [I] at hh

end Orders
#print axioms f41_potential

section ThreeCliques
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem one_candidates {P : List V} {x : V} (hx : x∉P) :
    (G.outside P [x]).length + G.deg P x = P.length := by
  have heq : G.outside P [x] = P.filter (fun y => !G.adj x y) := by
    unfold Graph.outside
    apply List.filter_congr
    intro y hy
    have hh : y≠x := fun h => hx (h ▸ hy)
    simp [hh]
  have h := (List.filter_append_perm (G.adj x) P).length_eq
  simp only [List.length_append] at h
  rw [← heq] at h
  change G.deg P x+(G.outside P [x]).length=_ at h
  omega

theorem three_ordered {R A B C : List V} {x : V}
    (hn : R.Nodup) (hL : R.length=40) (he : G.edges2 R ≤ 530)
    (hd : ∀ x∈R, 13≤G.deg R x) (hB : G.Bound R 3)
    (hK : ∀ Q : List V, Q⊆R → Clique G Q → Q.length=14 → False)
    (hx : x∈R) (hA : Clique G A) (hBc : Clique G B) (hC : Clique G C)
    (hAR : A⊆R) (hBR : B⊆R) (hCR : C⊆R)
    (hAL : A.length=13) (hBL : B.length=13) (_hCL : C.length=13)
    (hxA : x∉A) (hxB : x∉B) (hxC : x∉C)
    (hab : ∀ x∈A, x∉B) (hac : ∀ x∈A, x∉C) (hbc : ∀ x∈B, x∉C)
    (last : 3≤(G.outside C [x]).length) : False := by
  have hE : G.edges2 R ≤ (13:Int)*R.length+10 := by rw [hL]; omega
  have hxD := spend_of_excess G hn hE hd (G.ind_single x).1 (by simpa using hx)
  simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_cons,List.length_nil] at hxD
  have candidates (P : List V) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=13)
      (hxP : x∉P) : 25-(G.deg R x : Int) ≤ (G.outside P [x]).length := by
    have h := common_ext_bound G hn (d := 13) (e := 10) (by omega) hE (by decide)
      hd hB hK hP hPR hPL hx hxP
    have hh := one_candidates G hxP
    rw [hPL] at hh
    omega
  have choose (T : List V) (hTN : T.Nodup) (hTR : T⊆R) (hxT : x∉T)
      (hTL : 24-(G.deg R x : Int) ≤ T.length) :
      ∃ u∈T, G.deg R u=13 := by
    apply Classical.byContradiction
    intro hno
    have hu : ∀ u∈T, 14≤G.deg R u := fun u hu => by
      have hh := hd u (hTR hu)
      by_cases h : G.deg R u=13
      · exact False.elim (hno ⟨u,hu,h⟩)
      · omega
    have hh := G.cross_ge_of_deg T R 14 hu
    have h := spend_of_excess G hn hE hd (List.nodup_cons.mpr ⟨hxT,hTN⟩)
      (fun _ hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (fun h => hTR h))
    rw [Graph.cross_cons,List.length_cons,Int.natCast_add] at h
    change (G.deg R x : Int)+G.cross T R ≤ (13:Int)*((T.length : Int)+1)+10 at h
    rw [Int.mul_add] at h
    omega
  have first := candidates A hA hAR hAL hxA
  let A' := G.outside A [x]
  change _ ≤ (A'.length : Int) at first
  have hA'N : A'.Nodup := (List.filter_sublist ..).nodup hA.1
  obtain ⟨u,hu,huD⟩ := choose A' hA'N (fun _ hz => hAR (G.outside_mem.mp hz).1)
    (fun h => (G.outside_mem.mp h).2.1 (by simp)) (by omega)
  have huA := (G.outside_mem.mp hu).1
  have ext (P : List V) (hP : Clique G P) (hPR : P⊆R) (hPL : P.length=13)
      {u : V} (hu : u∈P) (huD : G.deg R u=13) :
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

end ThreeCliques

section Order40
variable {c : Fin 197 → Fin 197 → Fin 14}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 14 c) (i : Fin 14)

theorem f40_potential_without_b27 {R : List (Fin 197)} (hn : R.Nodup) (hL : R.length=40)
    (hB : (colorGraph c hs i).Bound R 3)
    (hK : ∀ Q : List (Fin 197), Q ⊆ R → Clique (colorGraph c hs i) Q →
      Q.length=14 → False)
    (no27 : ∀ Q : List (Fin 197), Q.Nodup → Q⊆R → Q.length=27 →
      (colorGraph c hs i).Bound Q 2 → False) :
    40 ≤ (colorGraph c hs i).pot 14 R 3 := by
  let G := colorGraph c hs i
  change 40 ≤ G.pot 14 R 3
  apply Classical.byContradiction
  intro hlow
  have he : G.edges2 R ≤ 530 := by
    have hh := G.edges2_even R
    unfold Graph.pot at hlow
    rw [hL] at hlow
    omega
  have hE : G.edges2 R ≤ (13:Int)*R.length+10 := by rw [hL]; omega
  have hd : ∀ x ∈ R, 13≤G.deg R x := by
    intro x hx
    let T := G.outside R [x]
    have hTn : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTR : T⊆R := fun _ hz => (G.outside_mem.mp hz).1
    have hTB : G.Bound T 2 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
    have hlen := (G.closed_perm R x).length_eq
    simp only [List.length_append,G.closed_length hn hx,hL] at hlen
    change G.deg R x+1+T.length=40 at hlen
    by_cases h : T.length≤26
    · omega
    · let I := T.take 27
      have hiT : I⊆T := (List.take_sublist ..).subset
      have hiL : I.length=27 := by simp [I,List.length_take,Nat.min_eq_left (show 27≤T.length by omega)]
      exact False.elim (no27 I ((List.take_sublist ..).nodup hTn)
        (fun _ hx => hTR (hiT hx)) hiL (G.bound_mono hTB hiT))
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg R) R (by intro h; simp [h] at hL)
  have hvD : G.deg R v=13 := by
    have hv' := hd v hv
    by_cases h : G.deg R v=13
    · exact h
    · have hsum := G.cross_ge_of_deg R R 14 (fun x hx => Nat.le_trans (by omega) (hm x hx))
      change (R.length : Int)*14 ≤ G.edges2 R at hsum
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
  have hCL : C.length=14 := by rw [show C=G.closed R v from rfl,G.closed_length hn hv,hvD]
  have hZL : Z.length=26 := by
    have h := hp.length_eq
    simp only [List.length_append,hCL,hL] at h
    omega
  have hZB : G.Bound Z 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hcut := deletion_gap_bound G hn hp hB hK (by rw [hCL]; exact fun x hx => hd x (hCR hx))
    (by omega) hZL (fun h => hK C hCR h hCL)
  rw [hCL] at hcut
  have hle : 316 ≤ L.edges2 Z := by
    have he := complement_edges G hZN
    change G.edges2 Z+L.edges2 Z=_ at he
    rw [hZL] at he
    omega
  have hInd : NoInd14 L Z := by
    intro I hsub hi hL
    exact hK I (fun _ hx => hZR (hsub hx)) (red_clique_of_opposite G hi) hL
  obtain ⟨A,B,hA,hBB,hAL,hBL,hAB⟩ := trianglefree26_dense_two_shores L hZN hZL
    (trianglefree_of_bound2 G hZB) hInd hle
  have hAZ : A ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hBZ : B ⊆ Z := fun _ h => hAB.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hAR : A ⊆ R := fun _ hx => hZR (hAZ hx)
  have hBR : B ⊆ R := fun _ hx => hZR (hBZ hx)
  have hab : ∀ a ∈ A, a ∉ B := fun a ha hb =>
    (List.nodup_append.mp (hAB.nodup_iff.mpr hZN)).2.2 _ ha _ hb rfl
  have hAk := red_clique_of_opposite G hA
  have hBk := red_clique_of_opposite G hBB
  have hZedges : 312 ≤ G.edges2 Z := by
    have h := score_nonneg G 13 2 Z hZN hZB
    unfold score at h
    rw [hZL] at h
    omega
  have hcov := deletion_strong_or_cover G hn hp hB hK
    (by rw [hCL]; exact fun x hx => hd x (hCR hx))
    (by omega) hZL
  rcases hcov with h | ⟨x,hx,hD⟩
  · rw [hCL] at h
    omega
  let D := C.erase x
  change Clique G D at hD
  have hDL : D.length=13 := by rw [show D=C.erase x from rfl,List.length_erase_of_mem hx,hCL]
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
  · exact three_ordered G hn hL he hd hB hK (hCR hx)
      hBk hD hAk hBR hDR hAR hBL hDL hAL hxB hxD hxA hBD
      (fun z hz h => hab z h hz) hda h
  · exact three_ordered G hn hL he hd hB hK (hCR hx)
      hAk hD hBk hAR hDR hBR hAL hDL hBL hxA hxD hxB hAD hab hdb h
  · exact three_ordered G hn hL he hd hB hK (hCR hx)
      hAk hBk hD hAR hBR hDR hAL hBL hDL hxA hxB hxD hab hAD hBD h

end Order40
#print axioms f40_potential_without_b27

end EG617R14F41
