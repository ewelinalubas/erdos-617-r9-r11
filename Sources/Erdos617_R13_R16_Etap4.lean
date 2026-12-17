import Erdos617_R13_R16_Etap3

namespace EG617Small
open List EG617Core EG617Local
variable {V : Type} [DecidableEq V] (G : Graph V)

def score (k : Nat) (F : List V) (b : Nat) : Int :=
  G.edges2 F - 2*(k : Int)*F.length + (k : Int)*(k+1)*b

private theorem consecutive_nonneg (z : Int) : 0 ≤ z*(z-1) := by
  by_cases h : 1 ≤ z
  · exact Int.mul_nonneg (by omega) (by omega)
  · have hh := Int.mul_nonneg (a := -z) (b := -(z-1)) (by omega) (by omega)
    simpa [Int.neg_mul_neg] using hh

private theorem delete_alg (k n z b e e' : Int) (h : z*(z-1) ≤ e-e') :
    e'-2*k*(n-z)+k*(k+1)*(b-1)+(z-k)*(z-k-1) ≤
      e-2*k*n+k*(k+1)*b := by grind

theorem delete_score (k b : Nat) (S : List V) (hn : S.Nodup)
    {v : V} (hv : v ∈ S) (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hb : 1 ≤ b) :
    let F := G.outside S [v]
    let t := (G.deg S v : Int)+1-k
    score G k F (b-1)+t*(t-1) ≤ score G k S b := by
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F ~ S := G.closed_perm S v
  have hz : C.length = G.deg S v+1 := G.closed_length hn hv
  have hm : ∀ x ∈ C, C.length-1 ≤ G.deg S x := by
    intro x hx
    have hh := hmin x (List.mem_filter.mp hx).1
    omega
  have he := G.removed_closed_bound S C F hp hm (by omega)
  have hL := hp.length_eq
  simp only [List.length_append] at hL
  have hLI : (F.length : Int) = (S.length : Int)-(C.length : Int) := by omega
  have ht : (G.deg S v : Int)+1-(k : Int) = (C.length : Int)-k := by omega
  dsimp
  change score G k F (b-1)+_ ≤ _
  rw [ht]
  unfold score
  rw [hLI,Int.ofNat_sub hb]
  exact delete_alg _ _ _ _ _ _ he

/-- An elementary integral tangent bound for every k, via minimum-degree
    closed-neighborhood deletion. Gives the exact Turán complement cost
    when k = floor(n/b). -/
theorem score_nonneg (k b : Nat) (S : List V) (hn : S.Nodup) (hb : G.Bound S b) :
    0 ≤ score G k S b := by
  by_cases he : S = []
  · subst S
    unfold score Graph.edges2 Graph.cross
    simp
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  · obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S he
    let F := G.outside S [v]
    have hs : [v] ⊆ S := by simpa using hv
    have hb' : 1 ≤ b := hb [v] hs (G.ind_single v)
    have hF : F.Nodup := (List.filter_sublist ..).nodup hn
    have hfsmall : F.length < S.length :=
      G.outside_strict (by simp : v ∈ [v]) hs
    have h1 := score_nonneg k (b-1) F hF (G.outside_bound hb (G.ind_single v) hs)
    have h2 := delete_score G k b S hn hv hm hb'
    have h3 := consecutive_nonneg ((G.deg S v : Int)+1-k)
    dsimp at h2
    change score G k F (b-1)+_ ≤ _ at h2
    omega
termination_by S.length

omit [DecidableEq V] in
theorem sum_perm_int (A B : List Int) (h : A ~ B) : A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y S => simp only [List.sum_cons]; omega
  | trans _ _ h h' => exact h.trans h'

theorem red_edge_cap {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (i : Fin r)
    {S : List (Fin (r*r+1))} (hn : S.Nodup) (k : Int)
    (hl : ∀ j : Fin r, j ≠ i → k ≤ (colorGraph c hs j).edges2 S) :
    (colorGraph c hs i).edges2 S ≤ (S.length : Int)*((S.length : Int)-1) -
      ((r-1 : Nat) : Int)*k := by
  let J := (List.finRange r).erase i
  let e (j : Fin r) := (colorGraph c hs j).edges2 S
  have hJ : J.length = r-1 := by simp [J, List.length_erase_of_mem (List.mem_finRange i)]
  have he : ∀ j ∈ J, k ≤ e j := fun j hj => hl j
    (fun h => (List.nodup_finRange r).not_mem_erase (h ▸ hj))
  have hlow := sumOn_ge e J k he
  rw [hJ] at hlow
  have hp := (List.perm_cons_erase (List.mem_finRange i)).map e
  have hsum : sumOn e (List.finRange r) = e i + sumOn e J := sum_perm_int _ _ hp
  have htot := colors_partition c hs S
  rw [complete_edges (r*r+1) S hn] at htot
  change sumOn e _ = _ at htot
  rw [hsum] at htot
  change e i ≤ _
  omega

theorem color_tur_cap {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {S : List (Fin 170)} (hn : S.Nodup) (k : Nat) :
    (colorGraph c hs i).edges2 S ≤ (S.length : Int)*((S.length : Int)-1) -
      12*(2*(k : Int)*S.length - (k : Int)*(k+1)*13) := by
  apply red_edge_cap hs i hn
  intro j _
  have h := score_nonneg (colorGraph c hs j) k 13 S hn (balanced_bounds hs hb j S)
  unfold score at h
  omega

theorem deg_lower_without_no26 {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {S : List (Fin 170)} (hn : S.Nodup) (hB : (colorGraph c hs i).Bound S 3)
    (no13 : ∀ I : List (Fin 170), I ⊆ S → Clique (colorGraph c hs i) I →
      I.length = 13 → False) {v : Fin 170} (hv : v ∈ S) :
    S.length ≤ (colorGraph c hs i).deg S v+26 := by
  let G := colorGraph c hs i
  let F := G.outside S [v]
  let C := G.closed S v
  have hz : C.length = G.deg S v+1 := G.closed_length hn hv
  have hlen := (G.closed_perm S v).length_eq
  simp only [List.length_append] at hlen
  change C.length+F.length=S.length at hlen
  have hsub : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 2 :=
    G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  by_cases h : F.length ≤ 25
  · change S.length ≤ G.deg S v+26
    omega
  · let T := F.take 26
    have hTS : T ⊆ F := (List.take_sublist ..).subset
    have hTn : T.Nodup := (List.take_sublist ..).nodup hFn
    have hTL : T.length = 26 := by
      change (F.take 26).length = 26
      rw [List.length_take,Nat.min_eq_left (show 26 ≤ F.length by omega)]
    exact False.elim (no26_of_balanced hs hb i hTn hTL (G.bound_mono hBF hTS)
      (fun I hi hK hL => no13 I (fun _ hx => hsub (hTS (hi hx))) hK hL))

theorem no_core_a3 {c : Fin 170 → Fin 170 → Fin 13} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 13 c) (i : Fin 13) {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 3) : False := by
  let G := colorGraph c hs i
  have hH : H.length = 40 := G.min_length hc
  have hdeg : ∀ x ∈ H, 14 ≤ G.deg H x := by
    intro x hx
    have hh := deg_lower_without_no26 hs hb i hc.1 hc.2.1.1
      (fun I hi hK hL => no_core_clique hs hb hc (by decide) (by decide) hK hi hL) hx
    change H.length ≤ G.deg H x+26 at hh
    omega
  have hlow := G.cross_ge_of_deg H H 14 hdeg
  change (H.length : Int)*14 ≤ G.edges2 H at hlow
  have hhi := color_tur_cap hs hb i hc.1 3
  change G.edges2 H ≤ _ at hhi
  rw [hH] at hlow hhi
  omega

#print axioms score_nonneg
#print axioms color_tur_cap
#print axioms no_core_a3

end EG617Small

namespace EG617Small
open List EG617Core EG617Local
variable {V : Type} [DecidableEq V] (G : Graph V)

def NoFive (S : List V) : Prop :=
  ∀ C : List V, C ⊆ S → Clique G C → C.length = 5 → False

omit [DecidableEq V] in
/-- Missing one edge on five points lowers the ordered count by at least two. -/
theorem missing_five {C : List V} (hn : C.Nodup) (hL : C.length = 5)
    (hK : ¬ Clique G C) : G.edges2 C ≤ 18 := by
  classical
  obtain ⟨x,hx,y,hy,hxy,hg⟩ := has_gap G hK hn
  let T := C.erase x
  have hp := List.perm_cons_erase hx
  have htL : T.length = 4 := by rw [show T=C.erase x by rfl,List.length_erase_of_mem hx,hL]
  have hxD : G.deg C x ≤ 3 := by
    have hc : G.deg C x = G.deg T x := by
      have hh := (hp.filter (G.adj x)).length_eq
      simpa [Graph.deg,G.loopless] using hh
    have hyT : y ∈ T := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
    have hh : (T.filter (G.adj x)).length < T.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨y,hyT,by simp [hg]⟩
    change G.deg T x < T.length at hh
    omega
  have htD := G.cross_le_of_deg T C 4 (fun v hv => by
    have h := G.deg_lt_size (List.erase_sublist.subset hv)
    omega)
  rw [htL] at htD
  have he := G.cross_perm_left hp C
  rw [G.cross_cons] at he
  change G.edges2 C = (G.deg C x : Int)+G.cross T C at he
  have parity := G.edges2_even C
  omega

omit [DecidableEq V] in
private theorem score_after_cut4 {S F : List V} {b z : Nat}
    (hb : 1 ≤ b) (hL : S.length = F.length+z)
    (hΔ : 24 ≤ G.edges2 S-G.edges2 F) (hz : z = 5) :
    score G 4 F (b-1) + 4 ≤ score G 4 S b := by
  unfold score
  rw [Int.ofNat_sub hb]
  omega

/-- If the cheap five-vertex cut has only one missing edge, take two
    independent endpoints and remove their remaining neighbors too. -/
theorem score4_double_cut {S C F : List V} {b : Nat}
    (hp : C++F ~ S) (hn : S.Nodup) (hL : C.length = 5)
    (hmin : ∀ x ∈ S, 4 ≤ G.deg S x)
    (hcn : ¬Clique G C) (hBF : G.Bound S b) (hS : 4*b < S.length)
    (hcheap : G.edges2 S - G.edges2 F < 24) :
    ∃ T : List V, T.Nodup ∧ T ⊆ S ∧ T.length < S.length ∧
      4*(b-2) < T.length ∧ G.Bound T (b-2) ∧
      score G 4 T (b-2)+4 ≤ score G 4 S b := by
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hCS : C ⊆ S := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hFS : F ⊆ S := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hCSum := G.cross_ge_of_deg C S 4 (fun v hv => hmin v (hCS hv))
  rw [hL] at hCSum
  have hCC := missing_five G hN.1 hL hcn
  have hEx := G.removed_exact S C F hp
  have hparS := G.edges2_even S
  have hparF := G.edges2_even F
  have hLS : G.edges2 S - G.edges2 F = 22 := by omega
  have hCSum' : G.cross C S = 20 := by omega
  have hCC' : G.edges2 C = 18 := by omega
  have hCF : G.cross C F = 2 := by
    have h : G.cross C S = G.edges2 C+G.cross C F := by
      unfold Graph.edges2
      rw [G.cross_sym C S, ← G.cross_perm_left hp C, G.cross_sym (C++F) C,
        G.cross_append_right]
    omega
  let Z := F.filter (fun x => C.any fun y => G.adj y x)
  let T := F.filter (fun x => !(C.any fun y => G.adj y x))
  have hZT : Z++T ~ F := List.filter_append_perm _ _
  have hZlen : Z.length ≤ 2 := by
    have hh := count_dominated_le_cross G F C
    change (Z.length : Int) ≤ G.cross C F at hh
    omega
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
  have hTS : T ⊆ S := fun _ hz => hFS (List.mem_filter.mp hz).1
  have hZS : Z ⊆ S := fun _ hz => hFS (List.mem_filter.mp hz).1
  have hsize := hp.length_eq
  have hTF := hZT.length_eq
  simp only [List.length_append] at hsize hTF
  have hsmall : T.length < S.length := by omega
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hcn hN.1
  have hI := ind_pair G hxy hgap
  have hIS : [x,y] ⊆ S := by simpa using And.intro (hCS hx) (hCS hy)
  have hb : 2 ≤ b := by simpa using hBF [x,y] hIS hI
  have hbMul : 4*b = 4*(b-2)+8 := by omega
  have hTexcess : 4*(b-2) < T.length := by omega
  have hTB : G.Bound T (b-2) := by
    have hsub : T ⊆ G.outside S [x,y] := by
      intro z hz
      have hzF := (List.mem_filter.mp hz).1
      have hN' := (List.mem_filter.mp hz).2
      have hzC : z ∉ C := fun hh => hN.2.2 z hh z hzF rfl
      refine G.outside_mem.mpr ⟨hTS hz, ?_, ?_⟩
      · intro hh
        have hzs : z ∈ C := by
          simp at hh
          rcases hh with h|h
          · exact h ▸ hx
          · exact h ▸ hy
        exact hzC hzs
      · intro u hu
        have huC : u ∈ C := by
          simp at hu
          rcases hu with h|h
          · exact h ▸ hx
          · exact h ▸ hy
        by_cases h : G.adj u z = false
        · exact h
        · have ht : G.adj u z = true := by cases h' : G.adj u z <;> simp_all
          have ha : C.any (fun y => G.adj y z) := List.any_eq_true.mpr ⟨u,huC,ht⟩
          simp [ha] at hN'
    have hh := G.bound_mono (G.outside_bound hBF hI hIS) hsub
    simpa using hh
  have hCZ : G.cross Z C ≤ 2 := by
    have hh : G.cross C F = G.cross Z C+G.cross T C := by
      rw [G.cross_sym C F, ← G.cross_perm_left hZT C, G.cross_append_left]
    have hT := G.cross_nonneg T C
    omega
  have hZF : G.cross Z F ≥ 4*(Z.length : Int)-2 := by
    have h := G.cross_ge_of_deg Z S 4 (fun z hz => hmin z (hZS hz))
    have hh : G.cross Z S = G.cross Z C + G.cross Z F := by
      rw [G.cross_sym Z S, ← G.cross_perm_left hp Z, G.cross_sym (C++F) Z,
        G.cross_append_right]
    omega
  have hcost := G.removed_exact F Z T hZT
  have hzE := G.cross_self_bound Z
  have hzProd : (Z.length : Int)*((Z.length : Int)-1) ≤ 2 := by
    have cases : Z.length=0 ∨ Z.length=1 ∨ Z.length=2 := by omega
    rcases cases with h|h|h <;> rw [h] <;> decide
  refine ⟨T,hTN,hTS,hsmall,hTexcess,hTB,?_⟩
  unfold score
  rw [Int.ofNat_sub hb]
  omega

theorem score4_no_five (S : List V) (b : Nat)
    (hn : S.Nodup) (hS : 4*b < S.length) (hB : G.Bound S b) (hK : NoFive G S) :
    4 ≤ score G 4 S b := by
  have he : S ≠ [] := by intro hf; simp [hf] at hS
  obtain ⟨v,hv,hmin⟩ := Graph.argmin_list (G.deg S) S he
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F ~ S := G.closed_perm S v
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hz : C.length = G.deg S v+1 := G.closed_length hn hv
  have hsub : [v] ⊆ S := by simpa using hv
  have hb : 1 ≤ b := hB [v] hsub (G.ind_single v)
  have hb' : 2 ≤ b := by
    by_cases h : b=1
    · subst b
      let Q := S.take 5
      have hd : Q.Nodup := (List.take_sublist ..).nodup hn
      have hQ : Q ⊆ S := (List.take_sublist ..).subset
      have hQL : Q.length = 5 := by
        change (S.take 5).length = 5
        rw [List.length_take,Nat.min_eq_left (show 5 ≤ S.length by omega)]
      exact False.elim (hK Q hQ (bound_one_clique G hd (G.bound_mono hB hQ)) hQL)
    · omega
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F (b-1) := G.outside_bound hB (G.ind_single v) hsub
  have hFs : F.length < S.length := by omega
  have hchild := score_nonneg G 4 (b-1) F hFn hBF
  let t : Int := (C.length : Int)-4
  have hD := delete_score G 4 b S hn hv hmin hb
  dsimp at hD
  have htr : ↑(G.deg S v)+(1:Int)-4 = t := by dsimp [t]; omega
  rw [htr] at hD
  change score G 4 F (b-1)+t*(t-1) ≤ score G 4 S b at hD
  by_cases hFlarge : 4*(b-1) < F.length
  · have hh := score4_no_five F (b-1) hFn hFlarge hBF
      (fun Q hQ hQQ hL => hK Q (fun _ hx => hFS (hQ hx)) hQQ hL)
    have hnon := consecutive_nonneg t
    omega
  · have htl : 1 ≤ t := by dsimp [t]; omega
    by_cases ht : 3 ≤ t
    · have hprod := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ t-1 by omega)
      have hprod' := Int.mul_le_mul_of_nonneg_left (show 2 ≤ t-1 by omega) (show (0:Int) ≤ 3 by decide)
      omega
    · by_cases ht2 : t=2
      · have hC : C.length = 6 := by dsimp [t] at ht2; omega
        have hD : ∀ x ∈ S, 5 ≤ G.deg S x := fun x hx => by
          have hh := hmin x hx
          omega
        have hE := G.cross_ge_of_deg S S 5 hD
        change (S.length : Int)*5 ≤ G.edges2 S at hE
        unfold score
        omega
      · have hc5 : C.length = 5 := by dsimp [t] at *; omega
        by_cases hl : 24 ≤ G.edges2 S-G.edges2 F
        · have hscore := score_after_cut4 G hb (by omega) hl hc5
          omega
        · have hcn : ¬ Clique G C := fun h =>
            hK C ((List.filter_sublist ..).subset) h hc5
          have hm : ∀ x ∈ S, 4 ≤ G.deg S x := fun x hx => by
            have hh := hmin x hx
            omega
          obtain ⟨T,hTN,hTS,hts,hTL,hTB,hscore⟩ :=
            score4_double_cut G hp hn hc5 hm hcn hB hS (by omega)
          have hh := score_nonneg G 4 (b-2) T hTN hTB
          omega
termination_by S.length

#print axioms score4_double_cut
#print axioms score4_no_five

end EG617Small

namespace EG617Small
open List EG617Core EG617Local

theorem color_clique_independent {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) {i j : Fin r} (hne : j ≠ i)
    {C : List (Fin (r*r+1))} (hc : Clique (colorGraph c hs j) C) :
    (colorGraph c hs i).Ind C := by
  refine ⟨hc.1, ?_⟩
  intro x hx y hy
  by_cases h : x=y
  · subst y; exact (colorGraph c hs i).loopless x
  · have hh := hc.2 x hx y hy h
    have he : c x y = j := by simpa [colorGraph,h] using hh
    simp [colorGraph,he,hne]

theorem no_core_a4 {c : Fin 170 → Fin 170 → Fin 13} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 13 c) (i : Fin 13) {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 4) : False := by
  let G := colorGraph c hs i
  have hL : H.length = 53 := G.min_length hc
  have hhi : G.edges2 H ≤ 740 := by
    have he : ∀ j : Fin 13, j ≠ i → 168 ≤ (colorGraph c hs j).edges2 H := by
      intro j hj
      have hn : NoFive (colorGraph c hs j) H := by
        intro C hCH hC hCL
        have hh := hc.2.1.1 C hCH (color_clique_independent hs hj hC)
        omega
      have h := score4_no_five (colorGraph c hs j) H 13 hc.1 (by omega)
        (balanced_bounds hs hb j H) hn
      unfold score at h
      rw [hL] at h
      omega
    have hu := red_edge_cap hs i hc.1 168 he
    change G.edges2 H ≤ _ at hu
    rw [hL] at hu
    omega
  have hne : H ≠ [] := by intro hf; simp [hf] at hL
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hlow := G.min_degree hc hv
  have hdeg : G.deg H v = 13 := by
    by_cases h : G.deg H v = 13
    · exact h
    · have hD : ∀ x ∈ H, 14 ≤ G.deg H x := fun x hx => by
        have hh := hm x hx
        omega
      have he := G.cross_ge_of_deg H H 14 hD
      change (H.length : Int)*14 ≤ G.edges2 H at he
      rw [hL] at he
      omega
  have hHK : ∀ Q : List (Fin 170), Q ⊆ H → Clique G Q → Q.length=13 → False :=
    fun Q hQ hK hQL => no_core_clique hs hb hc (by decide) (by decide) hK hQ hQL
  have no26 : ∀ Q : List (Fin 170), Q.Nodup → Q ⊆ H → G.Bound Q 2 →
      Q.length=26 → False :=
    fun Q hN hQ hB hL => no26_of_balanced hs hb i hN hL hB
      (fun Z hZ hK hZL => hHK Z (fun _ hx => hQ (hZ hx)) hK hZL)
  have hinput := local_inputs_of_no26 hs hb hc (by decide) (by decide) no26
  let F := G.outside H [v]
  have hC := G.closed_length hc.1 hv
  have hlen := (G.closed_perm H v).length_eq
  simp only [List.length_append] at hlen
  have hF : F.length = 39 := by
    change (G.closed H v).length+F.length = H.length at hlen
    omega
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFS : F ⊆ H := fun _ h => (G.outside_mem.mp h).1
  have hB : G.Bound F 3 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hres := residual_of_graph G hc hinput 3 0 (G.pot 13 F 3)
    ⟨F,hFN,hFS,by simp [hF],hB,rfl⟩
  have hr : 64 ≤ G.pot 13 F 3 := by
    by_cases h : 64 ≤ G.pot 13 F 3
    · exact h
    · have hh := EG617.R13.sound hres (P := 63) (by omega)
      contradiction
  have hstep := cost_one_from_no13 G hc hHK hc.1 (fun _ h => h)
    (b := 4) (d := -1) (by simp [hL]) hc.2.1.1 hv hm hdeg (by decide)
  change 45 + G.pot 13 F 3 ≤ G.pot 13 H 4 at hstep
  have hpot : G.pot 13 H 4 ≤ 91 := by
    unfold Graph.pot
    rw [hL]
    omega
  omega

/-- All remaining cases of the 13-color theorem after the small-core stage. -/
theorem core13_only_5_6_13 {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) :
    ∃ (i : Fin 13) (H : List (Fin 170)) (a : Nat),
      (a = 5 ∨ a = 6 ∨ a = 13) ∧ (colorGraph c hs i).MinCore 13 H a ∧
        H.length = 13*a+1 ∧ (colorGraph c hs i).pot 13 H a ≤ 157 := by
  obtain ⟨i,H,a,hcases,hC,hL,hP⟩ := core13_remaining hs hb
  refine ⟨i,H,a,?_,hC,hL,hP⟩
  rcases hcases with h|h|h|h|h
  · subst a
    exact False.elim (no_core_a3 hs hb i hC)
  · subst a
    exact False.elim (no_core_a4 hs hb i hC)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#print axioms color_clique_independent
#print axioms no_core_a4
#print axioms core13_only_5_6_13

end EG617Small

namespace EG617Small
open List EG617Core EG617Local
variable {V : Type} [DecidableEq V] (G : Graph V)

def NoSix (S : List V) : Prop :=
  ∀ C : List V, C ⊆ S → Clique G C → C.length = 6 → False

omit [DecidableEq V] in
theorem missing_one_ordered {C : List V} (hK : ¬ Clique G C) (hn : C.Nodup) :
    G.edges2 C ≤ (C.length : Int)*((C.length : Int)-1)-1 := by
  classical
  obtain ⟨x,hx,y,hy,hxy,hg⟩ := has_gap G hK hn
  let T := C.erase x
  have hp := List.perm_cons_erase hx
  have htL : T.length+1 = C.length := by
    have hh := List.length_erase_of_mem hx
    have hpos := List.length_pos_of_mem hx
    change T.length = C.length-1 at hh
    omega
  have hxD : G.deg C x < T.length := by
    have hc : G.deg C x = G.deg T x := by
      have hh := (hp.filter (G.adj x)).length_eq
      simpa [Graph.deg,G.loopless] using hh
    have hyT : y ∈ T := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
    have hh : (T.filter (G.adj x)).length < T.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨y,hyT,by simp [hg]⟩
    rw [hc]
    exact hh
  have htD := G.cross_le_of_deg T C T.length (fun v hv => by
    have h := G.deg_lt_size (List.erase_sublist.subset hv)
    omega)
  have he := G.cross_perm_left hp C
  rw [G.cross_cons] at he
  change G.edges2 C = (G.deg C x : Int)+G.cross T C at he
  have hpoly : (C.length : Int)*((C.length : Int)-1) =
      (T.length : Int)*(T.length : Int)+T.length := by
    have h : (C.length : Int) = (T.length : Int)+1 := by omega
    rw [h]
    grind
  omega

omit [DecidableEq V] in
theorem no_six_large_not_clique {S C : List V} (hn : C.Nodup)
    (hK : NoSix G S) (hCS : C ⊆ S) (hL : 6 ≤ C.length) : ¬Clique G C := by
  intro hc
  let Q := C.take 6
  have hQC : Q ⊆ C := (List.take_sublist ..).subset
  have hQ : Clique G Q := ⟨(List.take_sublist ..).nodup hn,
    fun x hx y hy => hc.2 x (hQC hx) y (hQC hy)⟩
  exact hK Q (fun _ hx => hCS (hQC hx)) hQ (by simp [Q,List.length_take,Nat.min_eq_left hL])

/-- For k = 5, the low-cost six-point neighborhood can be enlarged to a
    deletion with two independent vertices and at most four extra vertices. -/
theorem score5_double_cut {S C F : List V} {b : Nat}
    (hp : C++F ~ S) (hn : S.Nodup) (hL : C.length = 6)
    (hmin : ∀ x ∈ S, 5 ≤ G.deg S x)
    (hcn : ¬Clique G C) (hBF : G.Bound S b)
    (hcheap : G.edges2 S-G.edges2 F < 38) : 8 ≤ score G 5 S b := by
  have hN := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hCS : C ⊆ S := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inl h))
  have hFS : F ⊆ S := fun _ h => hp.mem_iff.mp (List.mem_append.mpr (Or.inr h))
  have hCSum := G.cross_ge_of_deg C S 5 (fun v hv => hmin v (hCS hv))
  rw [hL] at hCSum
  have hCC := missing_one_ordered G hcn hN.1
  rw [hL] at hCC
  have hEx := G.removed_exact S C F hp
  have hparS := G.edges2_even S
  have hparF := G.edges2_even F
  have hparC := G.edges2_even C
  have hLS : 32 ≤ G.edges2 S-G.edges2 F := by omega
  have hUS : G.edges2 S-G.edges2 F ≤ 36 := by omega
  have hCF : G.cross C F ≤ 6 := by
    have h : G.cross C S = G.edges2 C+G.cross C F := by
      unfold Graph.edges2
      rw [G.cross_sym C S, ← G.cross_perm_left hp C, G.cross_sym (C++F) C,
        G.cross_append_right]
    omega
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hcn hN.1
  let I := [x,y]
  have hI : G.Ind I := ind_pair G hxy hgap
  have hIC : I ⊆ C := by simpa [I] using And.intro hx hy
  have hIS : I ⊆ S := fun _ h => hCS (hIC h)
  have hb : 2 ≤ b := by simpa [I] using hBF I hIS hI
  have hcut := cut_cost G hp hN.1 hI.1 hIC
    (fun z hz => by rw [hL]; exact hmin z (hCS hz)) (by omega)
  have hIL : I.length = 2 := rfl
  rw [hIL,hL,edges2_ind G hI] at hcut
  let Z := F.filter (fun x => I.any fun y => G.adj y x)
  let T := F.filter (fun x => !(I.any fun y => G.adj y x))
  have hZT : Z++T ~ F := List.filter_append_perm _ _
  have hZlen : Z.length ≤ 4 := by
    have hh := count_dominated_le_cross G F I
    change (Z.length : Int) ≤ G.cross I F at hh
    omega
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
  have hZS : Z ⊆ S := fun _ hz => hFS (List.mem_filter.mp hz).1
  have hsize := hp.length_eq
  have hTF := hZT.length_eq
  simp only [List.length_append] at hsize hTF
  have hTB : G.Bound T (b-2) := by
    have hsub : T ⊆ G.outside S I := by
      intro z hz
      have hzF := (List.mem_filter.mp hz).1
      have hN' := (List.mem_filter.mp hz).2
      refine G.outside_mem.mpr ⟨hFS hzF,
        fun hh => hN.2.2 z (hIC hh) z hzF rfl, ?_⟩
      intro u hu
      by_cases h : G.adj u z = false
      · exact h
      · have ht : G.adj u z = true := by cases h' : G.adj u z <;> simp_all
        have ha : I.any (fun y => G.adj y z) := List.any_eq_true.mpr ⟨u,hu,ht⟩
        simp [ha] at hN'
    have hh := G.bound_mono (G.outside_bound hBF hI hIS) hsub
    simpa [I] using hh
  have hCZ : G.cross Z C ≤ 6 := by
    have hh : G.cross C F = G.cross Z C+G.cross T C := by
      rw [G.cross_sym C F, ← G.cross_perm_left hZT C, G.cross_append_left]
    have hT := G.cross_nonneg T C
    omega
  have hZF : G.cross Z F ≥ 5*(Z.length : Int)-6 := by
    have h := G.cross_ge_of_deg Z S 5 (fun z hz => hmin z (hZS hz))
    have hh : G.cross Z S = G.cross Z C + G.cross Z F := by
      rw [G.cross_sym Z S, ← G.cross_perm_left hp Z, G.cross_sym (C++F) Z,
        G.cross_append_right]
    omega
  have hcost := G.removed_exact F Z T hZT
  have hzE := G.cross_self_bound Z
  have hzProd : (Z.length : Int)*((Z.length : Int)-1) ≤ 12 := by
    have cases : Z.length=0 ∨ Z.length=1 ∨ Z.length=2 ∨ Z.length=3 ∨ Z.length=4 := by omega
    rcases cases with h|h|h|h|h <;> rw [h] <;> decide
  have h0 := score_nonneg G 5 (b-2) T hTN hTB
  unfold score at h0 ⊢
  rw [Int.ofNat_sub hb] at h0
  omega

theorem score5_no_six (S : List V) (b : Nat)
    (hn : S.Nodup) (hS : 5*b < S.length) (hB : G.Bound S b) (hK : NoSix G S) :
    8 ≤ score G 5 S b := by
  have he : S ≠ [] := by intro hf; simp [hf] at hS
  obtain ⟨v,hv,hmin⟩ := Graph.argmin_list (G.deg S) S he
  let C := G.closed S v
  let F := G.outside S [v]
  have hp : C++F ~ S := G.closed_perm S v
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hz : C.length = G.deg S v+1 := G.closed_length hn hv
  have hsub : [v] ⊆ S := by simpa using hv
  have hb : 1 ≤ b := hB [v] hsub (G.ind_single v)
  have hb' : 2 ≤ b := by
    by_cases h : b=1
    · subst b
      exact False.elim (no_six_large_not_clique G hn hK (fun _ hx => hx) (by omega)
        (bound_one_clique G hn hB))
    · omega
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hBF : G.Bound F (b-1) := G.outside_bound hB (G.ind_single v) hsub
  have hFs : F.length < S.length := by omega
  have hchild := score_nonneg G 5 (b-1) F hFn hBF
  let t : Int := (C.length : Int)-5
  have hD := delete_score G 5 b S hn hv hmin hb
  dsimp at hD
  have htr : ↑(G.deg S v)+(1:Int)-5 = t := by dsimp [t]; omega
  rw [htr] at hD
  change score G 5 F (b-1)+t*(t-1) ≤ score G 5 S b at hD
  by_cases hFlarge : 5*(b-1) < F.length
  · have hh := score5_no_six F (b-1) hFn hFlarge hBF
      (fun Q hQ hQQ hL => hK Q (fun _ hx => hFS (hQ hx)) hQQ hL)
    have hnon := consecutive_nonneg t
    omega
  · have htl : 1 ≤ t := by dsimp [t]; omega
    by_cases ht : 4 ≤ t
    · have hprod := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ t-1 by omega)
      have hprod' := Int.mul_le_mul_of_nonneg_left (show 3 ≤ t-1 by omega) (show (0:Int) ≤ 4 by decide)
      omega
    · by_cases ht2 : 2 ≤ t
      · have hD : ∀ x ∈ S, 6 ≤ G.deg S x := fun x hx => by
          have hh := hmin x hx
          dsimp [t] at ht2
          omega
        have hE := G.cross_ge_of_deg S S 6 hD
        change (S.length : Int)*6 ≤ G.edges2 S at hE
        have hS' : S.length ≤ 5*b+3 := by dsimp [t] at ht; omega
        unfold score
        omega
      · have hc6 : C.length = 6 := by dsimp [t] at *; omega
        by_cases hl : 38 ≤ G.edges2 S-G.edges2 F
        · unfold score at hchild ⊢
          rw [Int.ofNat_sub hb] at hchild
          omega
        · have hcn : ¬ Clique G C := no_six_large_not_clique G
            ((List.filter_sublist ..).nodup hn) hK hCS (by omega)
          have hm : ∀ x ∈ S, 5 ≤ G.deg S x := fun x hx => by
            have hh := hmin x hx
            omega
          exact score5_double_cut G hp hn hc6 hm hcn hB (by omega)
termination_by S.length

theorem core66_budget {c : Fin 170 → Fin 170 → Fin 13} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 13 c) (i : Fin 13) {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 5) : (colorGraph c hs i).edges2 H ≤ 954 := by
  let G := colorGraph c hs i
  have hL : H.length = 66 := G.min_length hc
  have he : ∀ j : Fin 13, j ≠ i → 278 ≤ (colorGraph c hs j).edges2 H := by
    intro j hj
    have hn : NoSix (colorGraph c hs j) H := by
      intro C hCH hC hCL
      have hh := hc.2.1.1 C hCH (color_clique_independent hs hj hC)
      omega
    have h := score5_no_six (colorGraph c hs j) H 13 hc.1 (by omega)
      (balanced_bounds hs hb j H) hn
    unfold score at h
    rw [hL] at h
    omega
  have hu := red_edge_cap hs i hc.1 278 he
  rw [hL] at hu
  omega

#print axioms score5_no_six
#print axioms core66_budget

end EG617Small

namespace EG617Small
open List EG617Core EG617Local

/-- All four global thresholds 14, 27, 40, 53 for the color-13 model.
    No extra degree, red clique, or edge budget hypothesis is required. -/
theorem global_small_thresholds {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
    {S : List (Fin 170)} (hn : S.Nodup) {b : Nat} (h4 : b ≤ 4)
    (hB : (colorGraph c hs i).Bound S b) : S.length ≤ 13*b := by
  let G := colorGraph c hs i
  by_cases hh : S.length ≤ 13*b
  · exact hh
  · exfalso
    obtain ⟨a₀,ha₀,hA⟩ := G.alpha_exists_of_bound S b hB
    obtain ⟨H,hHS,a,hC⟩ := G.exists_minCore 13 S hn
      ⟨a₀,hA,by omega⟩
    obtain ⟨I,hIH,hInd,hIL⟩ := hC.2.1.2
    have hab := hB I (fun _ hx => hHS (hIH hx)) hInd
    have ha := core_alpha_ge_two (by decide : 2 ≤ 13) hs hb i hC
    have hr : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hr with h|h|h
    · rw [h] at hC
      refine no_core_a2_of_no26 G hC (fun T hTN hTH hTB hTL => ?_)
      exact no26_of_balanced hs hb i hTN hTL hTB (fun D hDT hK hDL =>
        no_core_clique hs hb hC (by decide) (by decide) hK
          (fun _ hx => hTH (hDT hx)) hDL)
    · rw [h] at hC; exact no_core_a3 hs hb i hC
    · rw [h] at hC; exact no_core_a4 hs hb i hC

#print axioms global_small_thresholds

end EG617Small
