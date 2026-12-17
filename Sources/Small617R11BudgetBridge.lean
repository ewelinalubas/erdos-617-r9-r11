import Small617R11Contact

/-! A ticket at a larger budget covers all smaller budgets, since valid
hypothetical rows already give a local witness within the smaller bound. -/
namespace EG617Small.R11Contact

theorem cost_le_of_budget {L h B : Nat} {rows : List (Nat × Nat)} (p : Profile L h rows)
    (hLB : L ≤ B) (useIV : Bool) : cost useIV B h (degreeList rows) ≤ B-h := by
  have hb : (rows.map Prod.fst).sum ≤ B-h := by
    rw [p.aSum]
    exact Nat.sub_le_sub_right hLB _
  apply Nat.le_trans _ hb
  unfold cost degreeList
  rw [List.map_map]
  apply sumMap_le rows
  rintro ⟨a,d⟩ hm
  have ha : a ≤ B-h := Nat.le_trans
    (le_sum_mem (rows.map Prod.fst) (List.mem_map.mpr ⟨(a,d),hm,rfl⟩)) hb
  exact foldMin_le _ _ _ (List.mem_range.mpr (by omega))
    (fits_of _ _ _ _ _ (p.localSlack a d hm) (p.through a d hm) (p.neighbourhood a d hm))

theorem ticket_sound_budget {L h B : Nat} {rows : List (Nat × Nat)}
    (hk : ticket B h = true) (hle : L ≤ B) (p : Profile L h rows) : False := by
  have hm := in_states (degreeList rows) 7 p.nonincreasing p.degreeMax
  have hl : (degreeList rows).length = 22 := by simpa [degreeList] using p.len
  rw [hl,p.dSum] at hm
  have E := (List.all_eq_true.mp hk) _ hm
  have C0 := cost_le_of_budget p hle false
  have C1 := cost_le_of_budget p hle true
  have N0 : ¬ (B-h < cost false B h (degreeList rows)) := by omega
  have N1 : ¬ (B-h < cost true B h (degreeList rows)) := by omega
  have H := p.avoid
  simp [dropMaxOK] at H
  simp [eliminated, prefixCheck_of _ p.prefixBounds, N0, N1] at E
  omega

#print axioms ticket_sound_budget
end EG617Small.R11Contact
