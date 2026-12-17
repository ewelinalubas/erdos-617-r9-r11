import Lean

/-! Numerical profile compression for II.md §§8–10 (r=11).
No graph reduction. The rows are ordered by nonincreasing contact degree d. -/
namespace EG617Small.R11Contact

def choose2 (n : Nat) : Nat := n*(n-1)/2

def D11 (n : Nat) : Nat :=
  choose2 n - 10*(11*choose2 (n/11) + (n/11)*(n%11))

def pairs (test : Nat → Nat → Bool) : List Nat → Nat
 | [] => 0
 | x::xs => xs.countP (test x) + pairs test xs

/-- All arithmetic in this interface is Nat. II supplies `a ≤ L-h ≤ 10`;
so the size `10+d-a` is the intended nonnegative integer. The deficit
`d-2-a` is deliberately truncated at zero. -/
abbrev LocalSlack (h a d : Nat) : Prop := (10-d)*(d-2-a) ≤ h

abbrev Through (ds : List Nat) (a d : Nat) : Prop :=
  a < d → 10 ≤ d + ((ds.erase d).take 2).sum

abbrev Neighbourhood (ds : List Nat) (a d : Nat) : Prop :=
  let m := 10+d-a
  let t := (ds.erase d).take m
  m ≤ 21 ∧
  pairs (fun x y => decide (x+y < 10-d)) t ≤ D11 m ∧
  (11 ≤ m → 3 ≤ pairs (fun x y => decide (10-d ≤ x+y)) (t.drop (m-11)))

def PrefixOK (ds : List Nat) : Prop :=
  ∀ j, j ≤ ds.length → (ds.take j).sum ≤ D11 (10+j) - 45

abbrev dropMaxOK (ds : List Nat) : Prop := 10 ≤ (ds.drop 1 |>.take 3).sum

theorem dropMax_of_all {ds : List Nat} (hne : ds ≠ [])
    (f2 : ∀ d ∈ ds, 10 ≤ ((ds.erase d).take 3).sum) : dropMaxOK ds := by
  cases ds with
  | nil => contradiction
  | cons d ds => simpa [dropMaxOK, List.erase] using f2 d (by simp)

theorem size_same_form (d a : Nat) (ha : a ≤ 10) :
    10+d-a = 10-a+d := by omega

def degreeList (rows : List (Nat × Nat)) : List Nat := rows.map Prod.snd

structure Profile (L h : Nat) (rows : List (Nat × Nat)) : Prop where
  len : rows.length = 22
  nonincreasing : (degreeList rows).Pairwise (fun i j => j ≤ i)
  degreeMax : ∀ d ∈ degreeList rows, d ≤ 7
  aSum : (rows.map Prod.fst).sum = L-h
  dSum : (degreeList rows).sum = 20+h
  prefixBounds : PrefixOK (degreeList rows)
  avoid : dropMaxOK (degreeList rows)
  localSlack : ∀ a d, (a,d) ∈ rows → LocalSlack h a d
  through : ∀ a d, (a,d) ∈ rows → Through (degreeList rows) a d
  neighbourhood : ∀ a d, (a,d) ∈ rows → Neighbourhood (degreeList rows) a d

def fits (useIV : Bool) (h : Nat) (ds : List Nat) (a d : Nat) : Bool :=
  decide (LocalSlack h a d) && decide (Through ds a d) &&
  (!useIV || decide (Neighbourhood ds a d))

theorem fits_of (useIV : Bool) (h : Nat) (ds : List Nat) (a d : Nat)
    (h1 : LocalSlack h a d) (h2 : Through ds a d) (h3 : Neighbourhood ds a d) :
    fits useIV h ds a d = true := by
  unfold fits
  rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]
  cases useIV <;> rfl

def foldMin (test : Nat → Bool) (fallback : Nat) (choices : List Nat) : Nat :=
  choices.foldr (fun a z => if test a then min a z else z) fallback

theorem foldMin_le (test : Nat → Bool) (z : Nat) (as : List Nat) {a : Nat}
    (hm : a ∈ as) (ht : test a = true) : foldMin test z as ≤ a := by
  induction as with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm
    rcases hm with he | hm
    · subst x
      simp only [foldMin, List.foldr_cons, ht, ite_true]
      exact Nat.min_le_left _ _
    · have h := ih hm
      simp only [foldMin, List.foldr_cons]
      split
      · exact Nat.le_trans (Nat.min_le_right _ _) h
      · exact h

def localMin (useIV : Bool) (L h : Nat) (ds : List Nat) (d : Nat) : Nat :=
  foldMin (fun a => fits useIV h ds a d) (L-h+1) (List.range (L-h+1))

def cost (useIV : Bool) (L h : Nat) (ds : List Nat) : Nat :=
  (ds.map (localMin useIV L h ds)).sum

theorem sumMap_le {α : Type} (ls : List α) (f g : α → Nat)
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add hx ht

theorem le_sum_mem (ls : List Nat) {a : Nat} (h : a ∈ ls) : a ≤ ls.sum := by
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with ha | ht
    · subst x; simp [List.sum_cons]
    · have := ih ht
      simp only [List.sum_cons]
      omega

theorem cost_le {L h : Nat} {rows : List (Nat × Nat)} (p : Profile L h rows) (f : Bool) :
    cost f L h (degreeList rows) ≤ L-h := by
  rw [← p.aSum]
  unfold cost degreeList
  rw [List.map_map]
  apply sumMap_le rows
  rintro ⟨a,d⟩ hm
  have ha : a ≤ L-h := by
    have hn := le_sum_mem (rows.map Prod.fst)
      (List.mem_map.mpr ⟨(a,d),hm,rfl⟩)
    simpa only [p.aSum] using hn
  exact foldMin_le _ _ _ (List.mem_range.mpr (by omega))
    (fits_of _ _ _ _ _ (p.localSlack a d hm) (p.through a d hm) (p.neighbourhood a d hm))

/-- Enumerate contact lists directly, with no enumeration of the a assignments.
The guard discards a branch only if no sorted finite tail could have the
remaining mass. -/
def states : Nat → Nat → Nat → List (List Nat)
  | 0, _, total => if total = 0 then [[]] else []
  | n+1, hi, total => (List.range (min hi total + 1)).flatMap fun d =>
      if total-d ≤ n*d then (states n d (total-d)).map (fun xs => d::xs)
      else []

theorem sum_le_len_mul {ds : List Nat} (k : Nat) (h : ∀ d ∈ ds, d ≤ k) :
    ds.sum ≤ ds.length*k := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simpa only [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hd hs

theorem in_states (ds : List Nat) (hi : Nat)
    (sort : ds.Pairwise (fun x y => y ≤ x)) (h : ∀ d ∈ ds, d ≤ hi) :
    ds ∈ states ds.length hi ds.sum := by
  induction ds generalizing hi with
  | nil => simp [states]
  | cons d ds ih =>
    have hs := List.pairwise_cons.mp sort
    have hd := h d (by simp)
    have tail := ih d hs.2 hs.1
    have size := sum_le_len_mul d hs.1
    simp only [List.length_cons, List.sum_cons, states, List.mem_flatMap, List.mem_range]
    refine ⟨d,by omega,?_⟩
    simp only [Nat.add_sub_cancel_left, size, ite_true, List.mem_map]
    exact ⟨ds,tail,rfl⟩

def prefixCheck (ds : List Nat) : Bool :=
  (List.range (ds.length+1)).all (fun j => (ds.take j).sum ≤ D11 (10+j) - 45)

theorem prefixCheck_of (ds : List Nat) (h : PrefixOK ds) : prefixCheck ds = true := by
  apply List.all_eq_true.mpr
  intro j hj
  exact decide_eq_true (h j (by have := List.mem_range.mp hj; omega))

def eliminated (L h : Nat) (ds : List Nat) : Bool :=
  !(prefixCheck ds) || decide (¬ dropMaxOK ds) ||
    decide (L-h < cost false L h ds) || decide (L-h < cost true L h ds)

def ticket (L h : Nat) : Bool :=
  (states 22 7 (20+h)).all (eliminated L h)

theorem ticket_sound {L h : Nat} {rows : List (Nat × Nat)}
    (hk : ticket L h = true) (p : Profile L h rows) : False := by
  have hm := in_states (degreeList rows) 7 p.nonincreasing p.degreeMax
  have hl : (degreeList rows).length = 22 := by simpa [degreeList] using p.len
  rw [hl,p.dSum] at hm
  have E := (List.all_eq_true.mp hk) _ hm
  have C0 := cost_le p false
  have C1 := cost_le p true
  have N0 : ¬ (L-h < cost false L h (degreeList rows)) := by omega
  have N1 : ¬ (L-h < cost true L h (degreeList rows)) := by omega
  have H := p.avoid
  simp [dropMaxOK] at H
  simp [eliminated, prefixCheck_of _ p.prefixBounds, N0, N1] at E
  omega

end EG617Small.R11Contact
