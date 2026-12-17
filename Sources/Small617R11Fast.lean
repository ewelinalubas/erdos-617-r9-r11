import Small617R11Contact

/-! Equivalent certification route: stop scanning at the first viable a,
and stop summing as soon as the remaining budget is exceeded. The soundness
bridge yields the *original* ticket, with unchanged filters and states. -/
namespace EG617Small.R11Contact
namespace Fast

def firstFrom (test : Nat → Bool) (start : Nat) : Nat → Nat
 | 0 => start
 | n+1 => if test start then start else firstFrom test (start+1) n

theorem firstFrom_le_end (test : Nat → Bool) (start n : Nat) :
    firstFrom test start n ≤ start+n := by
  induction n generalizing start with
  | zero => simp [firstFrom]
  | succ n ih =>
    simp only [firstFrom]
    split
    · omega
    · have h := ih (start+1)
      omega

theorem firstFrom_le_hit (test : Nat → Bool) {start n a : Nat}
    (hs : start ≤ a) (hn : a < start+n) (ht : test a = true) :
    firstFrom test start n ≤ a := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [firstFrom]
    split
    · exact hs
    · rename_i hnot
      have ne : a ≠ start := by
        intro e
        subst a
        exact hnot ht
      exact ih (by omega) (by omega)

theorem le_foldMin_of_all (test : Nat → Bool) (base lower : Nat) (as : List Nat)
    (hb : lower ≤ base) (ha : ∀ a ∈ as, test a = true → lower ≤ a) :
    lower ≤ foldMin test base as := by
  induction as with
  | nil => exact hb
  | cons a as ih =>
    have h := ih (fun x hx => ha x (by simp [hx]))
    simp only [foldMin, List.foldr_cons]
    split
    · rename_i ht
      exact Nat.le_min.mpr ⟨ha a (by simp) ht,h⟩
    · exact h

def localFirst (useIV : Bool) (L h : Nat) (ds : List Nat) (d : Nat) : Nat :=
  firstFrom (fun a => fits useIV h ds a d) 0 (L-h+1)

theorem localFirst_le (useIV : Bool) (L h : Nat) (ds : List Nat) (d : Nat) :
    localFirst useIV L h ds d ≤ localMin useIV L h ds d := by
  unfold localFirst localMin
  apply le_foldMin_of_all
  · simpa only [Nat.zero_add] using firstFrom_le_end (fun a => fits useIV h ds a d) 0 (L-h+1)
  · intro a ha ht
    exact firstFrom_le_hit _ (Nat.zero_le a) (by simpa only [Nat.zero_add] using List.mem_range.mp ha) ht

def budgetCheck (weights : Nat → Nat) : List Nat → Nat → Bool
 | [], _ => true
 | d::ds, b => if weights d ≤ b then budgetCheck weights ds (b-weights d) else false

theorem budgetCheck_of_sum (weights : Nat → Nat) {ds : List Nat} {b : Nat}
    (hs : (ds.map weights).sum ≤ b) : budgetCheck weights ds b = true := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have h : weights d ≤ b := by omega
    simp only [budgetCheck, h, ite_true]
    exact ih (by omega)

theorem budget_rejected {useIV : Bool} {L h : Nat} {ds : List Nat}
    (reject : !(budgetCheck (localFirst useIV L h ds) ds (L-h)) = true) :
    L-h < cost useIV L h ds := by
  by_cases hx : L-h < cost useIV L h ds
  · exact hx
  · have hb : (ds.map (localFirst useIV L h ds)).sum ≤ cost useIV L h ds :=
      sumMap_le ds _ _ (fun d _ => localFirst_le useIV L h ds d)
    have hc : (ds.map (localFirst useIV L h ds)).sum ≤ L-h := by omega
    have hh := budgetCheck_of_sum (localFirst useIV L h ds) hc
    simp [hh] at reject

def eliminatedFast (L h : Nat) (ds : List Nat) : Bool :=
  !(prefixCheck ds) || decide (¬ dropMaxOK ds) ||
    !(budgetCheck (localFirst false L h ds) ds (L-h)) ||
    !(budgetCheck (localFirst true L h ds) ds (L-h))

theorem eliminated_of_fast {L h : Nat} {ds : List Nat}
    (hf : eliminatedFast L h ds = true) : eliminated L h ds = true := by
  simp only [eliminatedFast, eliminated, Bool.or_eq_true, decide_eq_true_eq] at hf ⊢
  rcases hf with (h|h)|h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (budget_rejected h))
  · exact Or.inr (budget_rejected h)

def ticketFast (L h : Nat) : Bool :=
  (states 22 7 (20+h)).all (eliminatedFast L h)

theorem ticket_of_fast {L h : Nat} (hc : ticketFast L h = true) : ticket L h = true := by
  apply List.all_eq_true.mpr
  intro ds hd
  exact eliminated_of_fast ((List.all_eq_true.mp hc) ds hd)

#print axioms ticket_of_fast

end Fast
end EG617Small.R11Contact
