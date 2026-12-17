import Small617R11Fast

/-! No enumeration for h=9 and h=10: one unit of budget cannot support
two contacts of size ≥4, which are already required by F2. -/
namespace EG617Small.R11Contact

theorem states_ordered_bounded {n hi total : Nat} {ds : List Nat}
    (hm : ds ∈ states n hi total) :
    ds.Pairwise (fun i j => j ≤ i) ∧ ∀ d ∈ ds, d ≤ hi := by
  induction n generalizing hi total ds with
  | zero =>
    by_cases hz : total = 0
    · simp [states, hz] at hm
      subst ds
      simp
    · simp [states, hz] at hm
  | succ n ih =>
    simp only [states, List.mem_flatMap, List.mem_range] at hm
    obtain ⟨d, hd, hm⟩ := hm
    split at hm
    · obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hm
      have hp := ih hxs
      have hb : d ≤ hi := by omega
      refine ⟨List.pairwise_cons.mpr ⟨hp.2,hp.1⟩, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb
      · exact Nat.le_trans (hp.2 x hx) hb
    · simp at hm

theorem localSlack_nonzero {h a d : Nat} (hh : h ≤ 10) (hd : 4 ≤ d) (hd' : d ≤ 7)
    (fit : LocalSlack h a d) : 1 ≤ a := by
  by_cases ha : a = 0
  · subst a
    have hv : d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
    rcases hv with rfl | rfl | rfl | rfl <;> omega
  · omega

theorem localMin_nonzero {h d : Nat} (hh : h ≤ 10) (hd : 4 ≤ d) (hd' : d ≤ 7)
    (ds : List Nat) : 1 ≤ localMin false 10 h ds d := by
  unfold localMin
  apply Fast.le_foldMin_of_all
  · omega
  · intro a _ ha
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact localSlack_nonzero hh hd hd' ha.1.1

theorem high_has_big_tail {xs : List Nat} (h : 10 ≤ (xs.take 3).sum) :
    ∃ d ∈ xs, 4 ≤ d := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ d ∈ xs.take 3, d ≤ 3 := by
    intro d hd
    by_cases hc : 4 ≤ d
    · exact False.elim (hn ⟨d,List.mem_of_mem_take hd,hc⟩)
    · omega
  have hsum := sum_le_len_mul 3 hall
  have hlen := List.length_take_le 3 xs
  omega

theorem eliminated_high {h : Nat} (hh : h ≤ 10) (hh' : 9 ≤ h)
    {ds : List Nat} (hs : ds.Pairwise (fun i j => j ≤ i)) (hb : ∀ d ∈ ds, d ≤ 7) :
    eliminated 10 h ds = true := by
  cases ds with
  | nil => simp [eliminated, dropMaxOK]
  | cons d xs =>
    by_cases hf : dropMaxOK (d::xs)
    · have htail : 10 ≤ (xs.take 3).sum := by simpa [dropMaxOK] using hf
      obtain ⟨q,hq,hq4⟩ := high_has_big_tail htail
      have hqd := (List.pairwise_cons.mp hs).1 q hq
      have hd7 := hb d (by simp)
      have hq7 := hb q (by simp [hq])
      have c0 := localMin_nonzero hh (by omega : 4 ≤ d) hd7 (d::xs)
      have c1 := localMin_nonzero hh hq4 hq7 (d::xs)
      have qr : localMin false 10 h (d::xs) q ∈ xs.map (localMin false 10 h (d::xs)) :=
        List.mem_map.mpr ⟨q,hq,rfl⟩
      have tail := le_sum_mem _ qr
      have hcost : 10-h < cost false 10 h (d::xs) := by
        simp only [cost, List.map_cons, List.sum_cons]
        omega
      simp only [eliminated, decide_eq_true hcost, Bool.or_true, Bool.true_or]
    · have hp : decide (¬ dropMaxOK (d::xs)) = true := decide_eq_true hf
      simp only [eliminated, hp, Bool.or_true, Bool.true_or]

theorem high_ticket {h : Nat} (hh : h ≤ 10) (hh' : 9 ≤ h) :
    ticket 10 h = true := by
  apply List.all_eq_true.mpr
  intro ds hd
  have h := states_ordered_bounded hd
  exact eliminated_high hh hh' h.1 h.2

theorem high_ticket9 : ticket 10 9 = true := high_ticket (by decide) (by decide)
theorem high_ticket10 : ticket 10 10 = true := high_ticket (by decide) (by decide)

#print axioms high_ticket9
#print axioms high_ticket10

end EG617Small.R11Contact
