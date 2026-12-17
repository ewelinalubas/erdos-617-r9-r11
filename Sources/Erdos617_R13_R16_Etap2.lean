import Erdos617_R13_R16_Etap1

namespace EG617Core
open List
variable {V : Type}

structure Graph (V : Type) where
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

namespace Graph
variable (G : Graph V)

def Ind (I : List V) : Prop :=
  I.Nodup ∧ ∀ x ∈ I, ∀ y ∈ I, G.adj x y = false

def Bound (S : List V) (b : Nat) : Prop :=
  ∀ I : List V, I ⊆ S → G.Ind I → I.length ≤ b

def Alpha (S : List V) (a : Nat) : Prop :=
  G.Bound S a ∧ ∃ I : List V, I ⊆ S ∧ G.Ind I ∧ I.length = a

theorem ind_nil : G.Ind ([] : List V) := by simp [Ind]

theorem ind_single (v : V) : G.Ind [v] := by simp [Ind, G.loopless]

theorem ind_cons {v : V} {I : List V} (hi : G.Ind I) (hn : v ∉ I)
    (ha : ∀ x ∈ I, G.adj v x = false) : G.Ind (v :: I) := by
  refine ⟨List.nodup_cons.mpr ⟨hn, hi.1⟩, ?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hx with hx | hx
  · rcases List.mem_cons.mp hy with hy | hy
    · rw [hx, hy]; exact G.loopless _
    · rw [hx]; exact ha _ hy
  · rcases List.mem_cons.mp hy with hy | hy
    · rw [hy]; exact (G.symm _ _).trans (ha _ hx)
    · exact hi.2 _ hx _ hy

theorem ind_append {I J : List V} (hi : G.Ind I) (hj : G.Ind J)
    (hd : ∀ x ∈ I, x ∉ J) (ha : ∀ x ∈ I, ∀ y ∈ J, G.adj x y = false) :
    G.Ind (I ++ J) := by
  induction I with
  | nil => simpa using hj
  | cons x I ih =>
    have hni := List.nodup_cons.mp hi.1
    have hi' : G.Ind I :=
      ⟨hni.2, fun u hu v hv => hi.2 u (by simp [hu]) v (by simp [hv])⟩
    have htail := ih hi' (fun y hy => hd y (by simp [hy]))
      (fun y hy => ha y (by simp [hy]))
    apply G.ind_cons htail
    · simp [hni.1, hd x (by simp)]
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hi.2 x (by simp) y (by simp [hy])
      · exact ha x (by simp) y hy

theorem bound_mono {S T : List V} {b : Nat} (h : G.Bound T b)
    (hsub : S ⊆ T) : G.Bound S b := fun I hi hI => h I (fun _ hx => hsub (hi hx)) hI

theorem alpha_exists_of_bound (S : List V) (b : Nat) (hb : G.Bound S b) :
    ∃ a ≤ b, G.Alpha S a := by
  induction b with
  | zero =>
    exact ⟨0, by omega, hb, [], (by simp), G.ind_nil, rfl⟩
  | succ b ih =>
    by_cases h : G.Bound S b
    · obtain ⟨a, ha, hx⟩ := ih h
      exact ⟨a, by omega, hx⟩
    · unfold Bound at h
      have h' : ∃ I : List V, I ⊆ S ∧ G.Ind I ∧ b < I.length := by
        classical
        apply Classical.byContradiction
        intro hn
        apply h
        intro I hs hi
        by_cases hp : I.length ≤ b
        · exact hp
        · exact False.elim (hn ⟨I, hs, hi, by omega⟩)
      obtain ⟨I, hs, hi, hl⟩ := h'
      have hu := hb I hs hi
      exact ⟨b+1, by omega, hb, I, hs, hi, by omega⟩

theorem alpha_exists (S : List V) : ∃ a, G.Alpha S a := by
  obtain ⟨a, _, h⟩ := G.alpha_exists_of_bound S S.length
    (fun I hs hi => hi.1.length_le_of_subset hs)
  exact ⟨a, h⟩

def Excess (r : Nat) (S : List V) : Prop :=
  ∃ a, G.Alpha S a ∧ r*a < S.length

def MinCore (r : Nat) (S : List V) (a : Nat) : Prop :=
  S.Nodup ∧ G.Alpha S a ∧ r*a < S.length ∧
  ∀ T : List V, T.Nodup → T ⊆ S → T.length < S.length → ¬ G.Excess r T

theorem exists_minCore (r : Nat) (S : List V) (hs : S.Nodup)
    (he : G.Excess r S) : ∃ T : List V, T ⊆ S ∧ ∃ a, G.MinCore r T a := by
  classical
  by_cases hm : ∃ T : List V, T.Nodup ∧ T ⊆ S ∧ T.length < S.length ∧ G.Excess r T
  · obtain ⟨T, ht, hsub, hlen, hx⟩ := hm
    obtain ⟨U, hUT, hu⟩ := exists_minCore r T ht hx
    exact ⟨U, fun _ hv => hsub (hUT hv), hu⟩
  · obtain ⟨a, ha, hlt⟩ := he
    refine ⟨S, fun _ h => h, a, hs, ha, hlt, ?_⟩
    intro T ht hsub hlen hx
    exact hm ⟨T, ht, hsub, hlen, hx⟩
termination_by S.length

theorem min_bound {r a b : Nat} {S T : List V} (hc : G.MinCore r S a)
    (ht : T.Nodup) (hs : T ⊆ S) (hl : T.length < S.length) (hb : G.Bound T b) :
    T.length ≤ r*b := by
  obtain ⟨c, hcb, ha⟩ := G.alpha_exists_of_bound T b hb
  have hn := hc.2.2.2 T ht hs hl
  have h₁ : T.length ≤ r*c := by
    by_cases hh : T.length ≤ r*c
    · exact hh
    · exact False.elim (hn ⟨c, ha, by omega⟩)
  have h₂ := Nat.mul_le_mul_left r hcb
  omega

theorem min_length {r a : Nat} {S : List V} (hc : G.MinCore r S a) :
    S.length = r*a+1 := by
  have h := hc.2.2.1
  cases S with
  | nil => simp at h
  | cons v T =>
    have hn := (List.nodup_cons.mp hc.1).2
    have hsub : T ⊆ v::T := fun _ hx => List.mem_cons_of_mem _ hx
    have hu := G.min_bound hc hn hsub (by simp) (G.bound_mono hc.2.1.1 hsub)
    simp only [List.length_cons] at h ⊢
    omega

section
variable [DecidableEq V]

def outside (S I : List V) : List V :=
  S.filter (fun x => !(I.contains x) && !(I.any (fun y => G.adj y x)))

theorem outside_mem {S I : List V} {x : V} :
    x ∈ G.outside S I ↔ x ∈ S ∧ x ∉ I ∧ ∀ y ∈ I, G.adj y x = false := by
  simp [outside]

theorem outside_bound {S I : List V} {b : Nat}
    (hb : G.Bound S b) (hi : G.Ind I) (hs : I ⊆ S) :
    G.Bound (G.outside S I) (b-I.length) := by
  intro J hj hJ
  have hinfo : ∀ x ∈ J, x ∈ S ∧ x ∉ I ∧ ∀ y ∈ I, G.adj y x = false :=
    fun x hx => G.outside_mem.mp (hj hx)
  have hnd := G.ind_append hi hJ
    (fun x hx h => (hinfo x h).2.1 hx) (fun x hx y hy => (hinfo y hy).2.2 x hx)
  have hsub : I ++ J ⊆ S := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hs h) (fun h => (hinfo x h).1)
  have h := hb _ hsub hnd
  simp only [List.length_append] at h
  omega

theorem outside_strict {S I : List V} {v : V} (hv : v ∈ I) (hs : I ⊆ S) :
    (G.outside S I).length < S.length := by
  unfold outside
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨v, hs hv, by simp [hv]⟩

/-- MIN-F: the undominated part fits in r*(b-|I|) vertices. -/
theorem min_outside {r a b : Nat} {H F I : List V} {v : V}
    (hc : G.MinCore r H a) (hf : F.Nodup) (hFH : F ⊆ H)
    (hb : G.Bound F b) (hi : G.Ind I) (hIF : I ⊆ F) (hv : v ∈ I) :
    (G.outside F I).length ≤ r*(b-I.length) := by
  have hn : (G.outside F I).Nodup := by
    unfold outside
    exact (List.filter_sublist ..).nodup hf
  have hs : G.outside F I ⊆ H := fun _ hx => hFH (G.outside_mem.mp hx).1
  have hl := G.outside_strict hv hIF
  have hFHlen := hf.length_le_of_subset hFH
  exact G.min_bound hc hn hs (by omega) (G.outside_bound hb hi hIF)

end

def deg (S : List V) (x : V) : Nat := (S.filter (G.adj x)).length

def cross (S T : List V) : Int := (S.map fun x => (G.deg T x : Int)).sum

def edges2 (S : List V) : Int := G.cross S S

def pot (r : Nat) (S : List V) (b : Nat) : Int :=
  G.edges2 S - (2*(r : Int)-1)*S.length + (r : Int)*(r : Int)*b

theorem cross_nil_left (T : List V) : G.cross [] T = 0 := rfl
theorem cross_nil_right (S : List V) : G.cross S [] = 0 := by
  induction S with
  | nil => rfl
  | cons x S ih => simp [cross, deg] at ih ⊢; exact ih

theorem cross_cons (x : V) (S T : List V) :
    G.cross (x::S) T = (G.deg T x : Int) + G.cross S T := rfl

theorem cross_append_left (A B T : List V) :
    G.cross (A++B) T = G.cross A T + G.cross B T := by
  simp [cross, List.sum_append]

theorem deg_append (A B : List V) (x : V) :
    G.deg (A++B) x = G.deg A x + G.deg B x := by simp [deg]

theorem cross_append_right (T A B : List V) :
    G.cross T (A++B) = G.cross T A + G.cross T B := by
  induction T with
  | nil => simp only [cross_nil_left]; decide
  | cons x T ih => simp only [cross_cons, deg_append, Int.natCast_add, ih]; omega

theorem deg_singleton (S : List V) (x : V) :
    G.cross S [x] = G.deg S x := by
  induction S with
  | nil => rfl
  | cons y S ih =>
    rw [cross_cons, ih]
    cases h : G.adj x y <;> simp [deg, G.symm y x, h, Int.add_comm]

theorem cross_sym (S T : List V) : G.cross S T = G.cross T S := by
  induction S with
  | nil => rw [cross_nil_left, cross_nil_right]
  | cons x S ih =>
    rw [cross_cons, ih, show x::S = [x]++S by rfl, cross_append_right, deg_singleton]

theorem cross_perm_left {S S' : List V} (h : S ~ S') (T : List V) :
    G.cross S T = G.cross S' T := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [cross_cons, ih]
  | swap x y S => simp only [cross_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem edges2_perm {S T : List V} (hp : S ~ T) : G.edges2 S = G.edges2 T := by
  unfold edges2
  calc G.cross S S = G.cross T S := G.cross_perm_left hp S
    _ = G.cross S T := G.cross_sym T S
    _ = G.cross T T := G.cross_perm_left hp T

theorem cross_nonneg (A B : List V) : 0 ≤ G.cross A B := by
  induction A with
  | nil => simp [cross]
  | cons x A ih =>
    rw [cross_cons]
    omega

theorem cross_ge_of_deg (T S : List V) (k : Nat)
    (h : ∀ x ∈ T, k ≤ G.deg S x) :
    (T.length : Int)*k ≤ G.cross T S := by
  induction T with
  | nil => simp [cross]
  | cons x T ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [cross_cons, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul]
    omega

theorem cross_le_of_deg (T S : List V) (k : Nat)
    (h : ∀ x ∈ T, G.deg S x ≤ k) :
    G.cross T S ≤ (T.length : Int)*k := by
  induction T with
  | nil => simp [cross]
  | cons x T ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [cross_cons, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul]
    omega

theorem deg_lt_size {T : List V} {x : V} (hx : x ∈ T) : G.deg T x < T.length := by
  unfold deg
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [G.loopless]⟩

theorem cross_self_bound (T : List V) :
    G.edges2 T ≤ (T.length : Int)*(T.length-1) := by
  cases T with
  | nil => simp [edges2, cross]
  | cons x T =>
    have h := G.cross_le_of_deg (x::T) (x::T) T.length
      (fun y hy => by have hm := G.deg_lt_size hy; simp only [List.length_cons] at hm; omega)
    simpa [edges2, Int.add_mul] using h

/-- S is split into removed vertices C and surviving vertices F. -/
theorem removed_exact (S C F : List V) (h : C++F ~ S) :
    G.edges2 S - G.edges2 F = 2*G.cross C S - G.edges2 C := by
  have hc : G.cross C (C++F) = G.cross C S := by
    rw [G.cross_sym C (C++F), G.cross_perm_left h C, G.cross_sym S C]
  rw [← G.edges2_perm h]
  unfold edges2
  rw [← hc]
  simp only [cross_append_left, cross_append_right]
  rw [G.cross_sym F C]
  omega

/-- Each removed edge is counted at most twice in the removed degree sum. -/
theorem removed_ge_cross (S C F : List V) (h : C++F ~ S) :
    G.cross C S ≤ G.edges2 S - G.edges2 F := by
  have he := G.removed_exact S C F h
  have hc : G.cross C S = G.cross C (C++F) := by
    rw [G.cross_sym C S, ← G.cross_perm_left h C, G.cross_sym (C++F) C]
  rw [G.cross_append_right] at hc
  have hn := G.cross_nonneg C F
  unfold edges2 at he ⊢
  omega

/-- Minimum degree |C|-1 gives at least binom(|C|,2) removed edges. -/
theorem removed_closed_bound (S C F : List V) (h : C++F ~ S)
    (hmin : ∀ x ∈ C, C.length-1 ≤ G.deg S x) (hC : 0 < C.length) :
    (C.length : Int)*((C.length : Int)-1) ≤ G.edges2 S - G.edges2 F := by
  have he := G.removed_exact S C F h
  have hL := G.cross_ge_of_deg C S (C.length-1) hmin
  have hU := G.cross_self_bound C
  have hcast : ((C.length-1 : Nat) : Int) = (C.length : Int)-1 := by omega
  rw [hcast] at hL
  omega

theorem deg_self_single (v : V) : G.edges2 [v] = 0 := by
  simp [edges2, cross, deg, G.loopless]

theorem removed_vertex (S F : List V) (v : V) (h : v::F ~ S) :
    G.edges2 S - G.edges2 F = 2*(G.deg S v : Int) := by
  have he := G.removed_exact S [v] F h
  simpa [cross, G.deg_self_single] using he

/-- Ordered-edge count is even, without adding any graph axioms. -/
theorem edges2_even (S : List V) : G.edges2 S % 2 = 0 := by
  induction S with
  | nil => simp [edges2, cross]
  | cons v S ih =>
    have h := G.removed_vertex (v::S) S v (List.Perm.refl _)
    omega

section
variable [DecidableEq V]

def closed (S : List V) (v : V) : List V :=
  S.filter (fun x => x == v || G.adj v x)

theorem closed_perm (S : List V) (v : V) :
    G.closed S v ++ G.outside S [v] ~ S := by
  unfold closed outside
  have hp := List.filter_append_perm (fun x => x == v || G.adj v x) S
  -- Pointwise Boolean equality, including the orientation of equality.
  have he : (fun x => !(List.contains [v] x) && !(List.any [v] (G.adj · x))) =
      (fun x => !(x == v || G.adj v x)) := by
    funext x
    by_cases h : x = v
    · simp [h]
    · simp [h]
  rw [he]
  exact hp

theorem closed_length {S : List V} {v : V} (hn : S.Nodup) (hv : v ∈ S) :
    (G.closed S v).length = G.deg S v+1 := by
  have hp : G.closed S v ~ v :: (S.filter (G.adj v)) := by
    apply (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn) ?_).mpr
    · intro x
      simp
      grind
    · exact List.nodup_cons.mpr ⟨by simp [G.loopless], (List.filter_sublist ..).nodup hn⟩
  simpa [deg] using hp.length_eq

theorem min_degree {r a : Nat} {S : List V} (hc : G.MinCore r S a)
    {v : V} (hv : v ∈ S) : r ≤ G.deg S v := by
  have hsub : [v] ⊆ S := by simpa using hv
  have ho := G.min_outside hc hc.1 (fun _ hx => hx) hc.2.1.1
    (G.ind_single v) hsub (by simp : v ∈ [v])
  have ha : 1 ≤ a := hc.2.1.1 [v] hsub (G.ind_single v)
  have he := (G.closed_perm S v).length_eq
  have hcL := G.closed_length hc.1 hv
  have hS := G.min_length hc
  have prod : r*a = r*(a-1)+r := by
    conv => lhs; rw [show a = (a-1)+1 by omega, Nat.mul_add, Nat.mul_one]
  simp only [List.length_append, List.length_singleton] at he ho
  omega

omit [DecidableEq V] in
theorem argmin_list (f : V → Nat) (S : List V) (hne : S ≠ []) :
    ∃ v ∈ S, ∀ w ∈ S, f v ≤ f w := by
  induction S with
  | nil => exact False.elim (hne rfl)
  | cons x S ih =>
    by_cases h : S = []
    · subst S; exact ⟨x, by simp, by simp⟩
    · obtain ⟨v, hv, hl⟩ := ih h
      by_cases hh : f x ≤ f v
      · refine ⟨x, by simp, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with h | h
        · rw [h]
          exact Nat.le_refl _
        · exact Nat.le_trans hh (hl w h)
      · refine ⟨v, by simp [hv], ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with h | h
        · rw [h]; omega
        · exact hl w h

private theorem closeAlgebra (r z n b e e' : Int)
    (hrz : z ≤ r) (he : z*(z-1) ≤ e-e') :
    e'-(2*r-1)*(n-z)+r*r*(b-1) ≤ e-(2*r-1)*n+r*r*b := by
  have hn := Int.mul_nonneg (a := r-z) (b := r-z) (by omega) (by omega)
  grind

private theorem singleAlgebra (r n b e e' : Int)
    (he : 2*r ≤ e-e') :
    e'-(2*r-1)*(n-1)+r*r*b ≤ e-(2*r-1)*n+r*r*b := by grind

/-- Greedy deletions: reach n = rb+1 with minimum degree at least r
    without increasing the potential. All edge counts refer to the current graph. -/
theorem trim (r : Nat) (S : List V) (b : Nat) (hn : S.Nodup)
    (hsize : r*b < S.length) (hb : G.Bound S b) :
    ∃ J : List V, J.Nodup ∧ J ⊆ S ∧ ∃ q ≤ b,
      J.length = r*q+1 ∧ G.Bound J q ∧ (∀ v ∈ J, r ≤ G.deg J v) ∧
      G.pot r J q ≤ G.pot r S b := by
  have hne : S ≠ [] := by intro hh; simp [hh] at hsize
  obtain ⟨v, hv, hmin⟩ := argmin_list (G.deg S) S hne
  have hbpos : 1 ≤ b := hb [v] (by simpa using hv) (G.ind_single v)
  by_cases hlow : G.deg S v < r
  · let C := G.closed S v
    let F := G.outside S [v]
    have hperm : C++F ~ S := G.closed_perm S v
    have hz : C.length = G.deg S v+1 := G.closed_length hn hv
    have hF : F.Nodup := (List.filter_sublist ..).nodup hn
    have hfsub : F ⊆ S := fun _ hx => (G.outside_mem.mp hx).1
    have hfl : (C++F).length = S.length := hperm.length_eq
    simp only [List.length_append] at hfl
    have hFsmall : F.length < S.length := by omega
    have hFb : G.Bound F (b-1) := G.outside_bound hb (G.ind_single v) (by simpa using hv)
    have hprod : r*b = r*(b-1)+r := by
      conv => lhs; rw [show b = (b-1)+1 by omega, Nat.mul_add, Nat.mul_one]
    have hFsize : r*(b-1) < F.length := by omega
    have hd := G.removed_closed_bound S C F hperm
      (fun x hx => by
        have hxs : x ∈ S := (List.mem_filter.mp hx).1
        specialize hmin x hxs
        omega) (by omega)
    have hpot : G.pot r F (b-1) ≤ G.pot r S b := by
      unfold pot
      have hlen : (F.length : Int) = (S.length : Int)-(C.length : Int) := by omega
      rw [hlen, Int.ofNat_sub hbpos]
      exact closeAlgebra _ _ _ _ _ _ (by omega) hd
    obtain ⟨J, hJ, hJs, q, hq, hJlen, hB, hD, hP⟩ := trim r F (b-1) hF hFsize hFb
    exact ⟨J, hJ, fun _ hx => hfsub (hJs hx), q, by omega, hJlen, hB, hD,
      Int.le_trans hP hpot⟩
  · by_cases he : S.length = r*b+1
    · exact ⟨S, hn, fun _ hx => hx, b, by omega, he, hb,
        fun w hw => Nat.le_trans (by omega) (hmin w hw), by omega⟩
    · let F := S.erase v
      have hF : F.Nodup := List.erase_sublist.nodup hn
      have hfsub : F ⊆ S := List.erase_sublist.subset
      have hFlen : F.length = S.length-1 := List.length_erase_of_mem hv
      have hFsmall : F.length < S.length := by omega
      have hFsize : r*b < F.length := by omega
      have hd := G.removed_vertex S F v (List.perm_cons_erase hv).symm
      have hpot : G.pot r F b ≤ G.pot r S b := by
        unfold pot
        have hlen : (F.length : Int) = (S.length : Int)-1 := by omega
        rw [hlen]
        exact singleAlgebra _ _ _ _ _ (by omega)
      obtain ⟨J, hJ, hJs, q, hq, hJlen, hB, hD, hP⟩ :=
        trim r F b hF hFsize (G.bound_mono hb hfsub)
      exact ⟨J, hJ, fun _ hx => hfsub (hJs hx), q, hq, hJlen, hB, hD,
        Int.le_trans hP hpot⟩
termination_by S.length

theorem subset_perm (S H : List V) (hn : S.Nodup) (hh : H.Nodup) (hH : H ⊆ S) :
    S.filter (fun x => !H.contains x) ++ H ~ S := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨
    (List.filter_sublist ..).nodup hn, hh, ?_⟩) hn).mpr
  · intro x
    simp
    grind
  · intro x
    simp
    grind

private theorem coreAlgebra (r n m a b z e e' : Int)
    (hz : z = n-m) (hn : n = r*b+1) (hm : m = r*a+1)
    (he : z*r ≤ e-e') :
    e'-(2*r-1)*m+r*r*a+r*(b-a) ≤ e-(2*r-1)*n+r*r*b := by
  subst n
  subst m
  subst z
  grind

/-- Starting with the sparse-color graph and its initial bound, deliver an actual
    minimum core, its inherited budget, and its own minimum-degree conclusion. -/
theorem reduction (r : Nat) (S : List V) (b : Nat) (hn : S.Nodup)
    (hsize : r*b < S.length) (hb : G.Bound S b) :
    ∃ H : List V, H ⊆ S ∧ ∃ a ≤ b,
      G.MinCore r H a ∧ H.length = r*a+1 ∧
        (∀ v ∈ H, r ≤ G.deg H v) ∧ G.pot r H a ≤ G.pot r S b := by
  obtain ⟨J, hJ, hJs, q, hq, hJlen, hB, hD, hP⟩ := G.trim r S b hn hsize hb
  obtain ⟨a₀, ha₀, hA⟩ := G.alpha_exists_of_bound J q hB
  have hmul := Nat.mul_le_mul_left r ha₀
  obtain ⟨H, hHJ, a, hC⟩ := G.exists_minCore r J hJ ⟨a₀, hA, by omega⟩
  obtain ⟨I, hIH, hi, hI⟩ := hC.2.1.2
  have haJ := hB I (fun _ hx => hHJ (hIH hx)) hi
  have hHlen := G.min_length hC
  let C := J.filter (fun x => !H.contains x)
  have hp : C++H ~ J := subset_perm J H hJ hC.1 hHJ
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hCdeg : ∀ x ∈ C, r ≤ G.deg J x := fun x hx => hD x (List.mem_filter.mp hx).1
  have he := Int.le_trans (G.cross_ge_of_deg C J r hCdeg) (G.removed_ge_cross J C H hp)
  have hpot : G.pot r H a + (r : Int)*((q : Int)-a) ≤ G.pot r J q := by
    unfold pot
    have hJ' : (J.length : Int) = (r : Int)*q+1 := by exact_mod_cast hJlen
    have hH' : (H.length : Int) = (r : Int)*a+1 := by exact_mod_cast hHlen
    exact coreAlgebra _ _ _ _ _ _ _ _ (by omega) hJ' hH' he
  have hnon := Int.mul_nonneg (a := (r : Int)) (b := (q : Int)-a) (by omega) (by omega)
  exact ⟨H, fun _ hx => hJs (hHJ hx), a, by omega, hC, hHlen,
    fun _ hx => G.min_degree hC hx, by omega⟩

#print axioms trim
#print axioms reduction

end

#print axioms edges2_even
#print axioms removed_exact
#print axioms removed_closed_bound
#print axioms min_degree

#print axioms exists_minCore
#print axioms min_length
#print axioms min_outside

end Graph

section Colors
variable {W : Type}

def sumOn (F : V → Int) (S : List V) : Int := (S.map F).sum

theorem sumOn_add (F H : V → Int) (S : List V) :
    sumOn (fun x => F x+H x) S = sumOn F S+sumOn H S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem sumOn_comm (F : V → W → Int) (S : List V) (T : List W) :
    sumOn (fun x => sumOn (F x) T) S = sumOn (fun y => sumOn (fun x => F x y) S) T := by
  induction S with
  | nil =>
    change 0 = sumOn (fun _ : W => 0) T
    induction T with
    | nil => rfl
    | cons y T ih =>
      change 0 = 0 + sumOn (fun _ : W => 0) T
      rw [Int.zero_add, ← ih]
  | cons x S ih =>
    change sumOn (F x) T + sumOn (fun x => sumOn (F x) T) S =
      sumOn (fun y => F x y + sumOn (fun x => F x y) S) T
    rw [sumOn_add, ih]

theorem sumOn_eq_of_mem (F H : V → Int) (S : List V)
    (hh : ∀ x ∈ S, F x = H x) : sumOn F S = sumOn H S := by
  unfold sumOn
  rw [List.map_congr_left hh]

theorem sumOn_ge (F : V → Int) (S : List V) (k : Int)
    (hh : ∀ x ∈ S, k ≤ F x) : (S.length : Int)*k ≤ sumOn F S := by
  induction S with
  | nil => simp [sumOn]
  | cons x S ih =>
    have hx := hh x (by simp)
    have ht := ih (fun y hy => hh y (by simp [hy]))
    simp only [sumOn, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul] at ht ⊢
    omega

def mark (b : Bool) : Int := if b then 1 else 0

theorem sumOn_mark (f : V → Bool) (S : List V) :
    sumOn (fun x => mark (f x)) S = (S.filter f).length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    cases h : f x <;> simp_all [sumOn, mark, Int.add_comm]

theorem countedOnce {W : Type} [DecidableEq W] (S : List W) (w : W)
    (hn : S.Nodup) (hw : w ∈ S) :
    sumOn (fun x => mark (decide (x = w))) S = 1 := by
  rw [sumOn_mark]
  have hp : S.filter (fun x => decide (x = w)) ~ [w] := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn) (by simp)).mpr ?_
    intro x
    simp
    grind
  have he := hp.length_eq
  exact_mod_cast he

def colorGraph {r n : Nat} (c : Fin n → Fin n → Fin r)
    (hs : ∀ x y, c x y = c y x) (i : Fin r) : Graph (Fin n) where
  adj x y := decide (x ≠ y) && decide (c x y = i)
  symm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h, hs x y]
  loopless x := by simp

def completeGraph (n : Nat) : Graph (Fin n) where
  adj x y := decide (x ≠ y)
  symm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  loopless x := by simp

theorem edges2_sum (G : Graph V) (S : List V) :
    G.edges2 S = sumOn (fun x => sumOn (fun y => mark (G.adj x y)) S) S := by
  apply sumOn_eq_of_mem
  intro x _
  exact (sumOn_mark (G.adj x) S).symm

theorem colors_partition {r n : Nat} (c : Fin n → Fin n → Fin r)
    (hs : ∀ x y, c x y = c y x) (S : List (Fin n)) :
    sumOn (fun i => (colorGraph c hs i).edges2 S) (List.finRange r) =
      (completeGraph n).edges2 S := by
  simp only [edges2_sum]
  rw [sumOn_comm]
  apply sumOn_eq_of_mem
  intro x _
  rw [sumOn_comm]
  apply sumOn_eq_of_mem
  intro y _
  by_cases h : x = y
  · subst y
    have hh : (fun i : Fin r => mark ((colorGraph c hs i).adj x x)) =
        (fun _ => mark false) := by funext i; rw [(colorGraph c hs i).loopless]
    rw [hh, (completeGraph n).loopless, sumOn_mark]
    simp [mark]
  · have he : (fun i : Fin r => mark ((colorGraph c hs i).adj x y)) =
        (fun i => mark (decide (i = c x y))) := by
      funext i
      by_cases hi : c x y = i
      · simp [colorGraph, h, hi]
      · simp [colorGraph, h, hi, Ne.symm hi]
    rw [he, countedOnce _ _ (List.nodup_finRange _) (List.mem_finRange _)]
    simp [completeGraph, h, mark]

theorem complete_edges (n : Nat) (S : List (Fin n)) (hn : S.Nodup) :
    (completeGraph n).edges2 S = (S.length : Int)*(S.length-1) := by
  cases S with
  | nil => simp [Graph.edges2, Graph.cross]
  | cons x S =>
    have hd : ∀ y ∈ x::S, (completeGraph n).deg (x::S) y = S.length := by
      intro y hy
      have hp : (x::S).filter ((completeGraph n).adj y) ~ (x::S).erase y := by
        apply (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn)
          (List.erase_sublist.nodup hn)).mpr
        intro z
        by_cases hz : z = y
        · subst z; simp [completeGraph, hn.not_mem_erase]
        · simp [completeGraph, Ne.symm hz, hz, List.mem_erase_of_ne]
      have h := hp.length_eq
      rw [List.length_erase_of_mem hy] at h
      simpa [Graph.deg] using h
    have hu := (completeGraph n).cross_le_of_deg (x::S) (x::S) S.length
      (fun y hy => Nat.le_of_eq (hd y hy))
    have hl := (completeGraph n).cross_ge_of_deg (x::S) (x::S) S.length
      (fun y hy => Nat.le_of_eq (hd y hy).symm)
    have he : (completeGraph n).edges2 (x::S) = ( (x::S).length : Int)*S.length := by
      unfold Graph.edges2
      omega
    rw [he]
    simp

theorem rare_color {r : Nat} (hr : 0 < r)
    (c : Fin (r*r+1) → Fin (r*r+1) → Fin r)
    (hs : ∀ x y, c x y = c y x) :
    ∃ i : Fin r, (colorGraph c hs i).edges2 (List.finRange (r*r+1)) ≤
      (r : Int)*((r : Int)*r+1) := by
  let S := List.finRange (r*r+1)
  let F : Fin r → Int := fun i => (colorGraph c hs i).edges2 S
  let N : Int := (r : Int)*r+1
  have hlen : (S.length : Int) = N := by simp [S, N]
  have hsum : sumOn F (List.finRange r) = N*(N-1) := by
    rw [show sumOn F (List.finRange r) = (completeGraph (r*r+1)).edges2 S from
      colors_partition c hs S, complete_edges _ S (List.nodup_finRange _), hlen]
  by_cases h : ∃ i : Fin r, F i ≤ (r : Int)*N
  · exact h
  · have h' : ∀ i ∈ List.finRange r, (r : Int)*N+1 ≤ F i := by
      intro i _
      have hn : ¬ F i ≤ (r : Int)*N := fun hi => h ⟨i, hi⟩
      omega
    have hu := sumOn_ge F (List.finRange r) ((r : Int)*N+1) h'
    simp only [List.length_finRange, hsum] at hu
    have hp : N*(N-1) = (r : Int)*((r : Int)*N) := by dsimp [N]; grind
    rw [hp, Int.mul_add, Int.mul_one] at hu
    exact False.elim (by omega)

end Colors

section Bridge

theorem balanced_bounds {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced r c) (i : Fin r)
    (S : List (Fin (r*r+1))) : (colorGraph c hs i).Bound S r := by
  intro I _ hind
  by_cases hh : I.length ≤ r
  · exact hh
  · let emb (x : Fin (r+1)) : Fin (r*r+1) := I[x.val]'(by omega)
    have hinj : ∀ x y, emb x = emb y → x = y := by
      intro x y he
      apply Fin.ext
      exact hind.1.eq_of_getElem_eq _ _ he
    obtain ⟨x, y, hxy, hc⟩ := hb emb hinj i
    have ha := hind.2 (emb x) (List.getElem_mem _) (emb y) (List.getElem_mem _)
    have hne : emb x ≠ emb y := fun he => hxy (hinj x y he)
    simp [colorGraph, hne, hc] at ha

theorem core_of_balanced {r : Nat} (hr : 0 < r)
    {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced r c) :
    ∃ (i : Fin r) (H : List (Fin (r*r+1))) (a : Nat),
      a ≤ r ∧ (colorGraph c hs i).MinCore r H a ∧ H.length = r*a+1 ∧
        (∀ v ∈ H, r ≤ (colorGraph c hs i).deg H v) ∧
        (colorGraph c hs i).pot r H a ≤ (r : Int)*r-r+1 := by
  obtain ⟨i, hi⟩ := rare_color hr c hs
  let S := List.finRange (r*r+1)
  let G := colorGraph c hs i
  have hsize : r*r < S.length := by simp [S]
  obtain ⟨H, _, a, ha, hC, hL, hD, hP⟩ := G.reduction r S r
    (List.nodup_finRange _) hsize (balanced_bounds hs hb i S)
  have hinit : G.pot r S r ≤ (r : Int)*r-r+1 := by
    have hid : (S.length : Int) = (r : Int)*r+1 := by simp [S]
    unfold Graph.pot
    rw [hid]
    change G.edges2 S ≤ (r : Int)*((r : Int)*r+1) at hi
    have he : (r : Int)*((r : Int)*r+1) -
      (2*(r : Int)-1)*((r : Int)*r+1)+(r : Int)*(r : Int)*r =
      (r : Int)*r-r+1 := by grind
    omega
  exact ⟨i, H, a, ha, hC, hL, hD, Int.le_trans hP hinit⟩

/-- For at least two colors, a one-independent core would be a forbidden
    monochromatic clique on r+1 vertices. -/
theorem core_alpha_ge_two {r : Nat} (hr : 2 ≤ r)
    {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y = c y x) (hb : EG617.Balanced r c) (i : Fin r)
    {H : List (Fin (r*r+1))} {a : Nat}
    (hC : (colorGraph c hs i).MinCore r H a) : 2 ≤ a := by
  let G := colorGraph c hs i
  have hL := G.min_length hC
  have hne : H ≠ [] := by intro hf; simp [hf] at hL
  obtain ⟨v, hv, _⟩ := Graph.argmin_list (G.deg H) H hne
  have ha : 1 ≤ a := hC.2.1.1 [v] (by simpa using hv) (G.ind_single v)
  by_cases h : a = 1
  · have hc : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c x y = i := by
      intro x hx y hy hxy
      by_cases he : c x y = i
      · exact he
      · have hnot : G.adj x y = false := by simp [G, colorGraph, he]
        have hi : G.Ind [x,y] := G.ind_cons (G.ind_single y) (by simpa using hxy)
          (by simpa using hnot)
        have hxyH : [x,y] ⊆ H := by simpa using And.intro hx hy
        have htwo := hC.2.1.1 [x,y] hxyH hi
        simp at htwo
        omega
    let j₀ : Fin r := ⟨0, by omega⟩
    let j₁ : Fin r := ⟨1, by omega⟩
    have hj : ∃ j : Fin r, i ≠ j := by
      by_cases h0 : i = j₀
      · refine ⟨j₁, ?_⟩
        rw [h0]
        intro hj
        have hh := congrArg Fin.val hj
        simp [j₀, j₁] at hh
      · exact ⟨j₀, h0⟩
    obtain ⟨j, hj⟩ := hj
    have hI : (colorGraph c hs j).Ind H := by
      refine ⟨hC.1, ?_⟩
      intro x hx y hy
      by_cases hh : x = y
      · subst y; exact (colorGraph c hs j).loopless x
      · simp [colorGraph, hc x hx y hy hh, hj]
    have hu := balanced_bounds hs hb j H H (fun _ hx => hx) hI
    rw [h, Nat.mul_one] at hL
    omega
  · omega

/-- At the boundary a=r the potential and the minimum degree force regularity.
    The following use of Brooks' theorem in the manuscript is not part of this lemma. -/
theorem core_boundary_regular {r : Nat} {n : Nat} (G : Graph (Fin n))
    {H : List (Fin n)}
    (hC : G.MinCore r H r) (hP : G.pot r H r ≤ (r : Int)*r-r+1)
    {v : Fin n} (hv : v ∈ H) : G.deg H v = r := by
  have hmin : ∀ {w}, w ∈ H → r ≤ G.deg H w := fun hw => G.min_degree hC hw
  have hL := G.min_length hC
  have hLI : (H.length : Int) = (r : Int)*r+1 := by exact_mod_cast hL
  have hu : G.edges2 H ≤ (H.length : Int)*r := by
    unfold Graph.pot at hP
    rw [hLI] at hP ⊢
    grind
  let F := H.erase v
  have hf : F ⊆ H := List.erase_sublist.subset
  have hfL : F.length = H.length-1 := List.length_erase_of_mem hv
  have hp : v::F ~ H := (List.perm_cons_erase hv).symm
  have hsplit := G.cross_perm_left hp H
  rw [G.cross_cons] at hsplit
  have hl := G.cross_ge_of_deg F H r (fun x hx => hmin (hf hx))
  have hHpos := List.length_pos_of_mem hv
  have hFx : (F.length : Int) = (H.length : Int)-1 := by omega
  rw [hFx, Int.sub_mul, Int.one_mul] at hl
  change _ = G.edges2 H at hsplit
  have hdeg := hmin hv
  omega

/-- Entry point for the four remaining local graph proofs. -/
theorem conjecture_of_core_exclusion (r : Nat) (hr : 2 ≤ r)
    (exclude : ∀ (c : Fin (r*r+1) → Fin (r*r+1) → Fin r)
      (hs : ∀ x y, c x y = c y x), EG617.Balanced r c →
      ∀ (i : Fin r) (H : List (Fin (r*r+1))) (a : Nat),
        2 ≤ a → a ≤ r → (colorGraph c hs i).MinCore r H a →
        H.length = r*a+1 → (∀ v ∈ H, r ≤ (colorGraph c hs i).deg H v) →
        (colorGraph c hs i).pot r H a ≤ (r : Int)*r-r+1 → False) :
    EG617.P r := by
  apply (EG617.iff_no_balanced r).mpr
  intro c hs hb
  obtain ⟨i,H,a,ha,hC,hL,hD,hP⟩ := core_of_balanced (by omega) hs hb
  exact exclude c hs hb i H a (core_alpha_ge_two hr hs hb i hC) ha hC hL hD hP

#print axioms conjecture_of_core_exclusion

theorem small_core_budgets :
    ([13,14,15,16].map (fun r : Int => r*r-r+1)) = [157,183,211,241] := by decide

#print axioms core_alpha_ge_two
#print axioms core_boundary_regular
#print axioms small_core_budgets

#print axioms balanced_bounds
#print axioms core_of_balanced

end Bridge

end EG617Core
