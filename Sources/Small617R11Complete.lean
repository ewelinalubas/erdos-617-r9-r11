import Small617R11H0
import Small617R11H1
import Small617R11H2
import Small617R11H3
import Small617R11H4
import Small617R11H5
import Small617R11H6
import Small617R11FastH7
import Small617R11FastPilot
import Small617R11High
import Small617R11BudgetBridge

namespace EG617Small.R11Contact

theorem all_max_budget_tickets {h : Nat} (hh : h ≤ 10) : ticket 10 h = true := by
  have cases_h : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 := by omega
  rcases cases_h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked10_0
  · exact checked10_1
  · exact checked10_2
  · exact checked10_3
  · exact checked10_4
  · exact checked10_5
  · exact checked10_6
  · exact checked10_7_fast
  · exact checked10_8_probe
  · exact high_ticket9
  · exact high_ticket10

/-- The entire numerical profile of II, §§8–10. No graph transfer. -/
theorem ii_no_profile_all {L h : Nat} {rows : List (Nat × Nat)}
    (hl : L ≤ 10) (hh : h ≤ L) (p : Profile L h rows) : False :=
  ticket_sound_budget (all_max_budget_tickets (Nat.le_trans hh hl)) hl p

/-- The previously agreed even-budget interface. -/
theorem ii_no_profile {L h : Nat} {rows : List (Nat × Nat)}
    (hl : L ≤ 10) (_he : L % 2 = 0) (hh : h ≤ L) (p : Profile L h rows) : False :=
  ii_no_profile_all hl hh p

#print axioms all_max_budget_tickets
#print axioms ii_no_profile_all
#print axioms ii_no_profile
end EG617Small.R11Contact
