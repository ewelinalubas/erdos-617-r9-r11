import Erdos617_R13_R16_Etap40
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace EG617R12Profiles
private theorem zero_at_1 : count 11 8 12 1=0 := by decide +kernel
private theorem zero_at_2 : count 11 8 12 2=0 := by decide +kernel
private theorem zero_at_3 : count 11 8 12 3=0 := by decide +kernel
private theorem zero_at_4 : count 11 8 12 4=0 := by decide +kernel
private theorem zero_at_5 : count 11 8 12 5=0 := by decide +kernel
private theorem zero_at_6 : count 11 8 12 6=0 := by decide +kernel
private theorem zero_at_7 : count 11 8 12 7=0 := by decide +kernel
private theorem zero_at_8 : count 11 8 12 8=0 := by decide +kernel
private theorem zero_at_9 : count 11 8 12 9=0 := by decide +kernel
private theorem zero_at_10 : count 11 8 12 10=0 := by decide +kernel
private theorem zero_at_11 : count 11 8 12 11=0 := by decide +kernel
theorem all_low_budget_profiles_excluded {H : List Nat} {h : Nat}
    (hh : h≤12) (hl : H.length=9) (hn : H.sum=24) (hw : weight 8 H=22+h) :
    survives 11 8 12 h H=false := by
  have cases_h : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 := by omega
  rcases cases_h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact count_excludes zero_at_0 hl hn hw
  · exact count_excludes zero_at_1 hl hn hw
  · exact count_excludes zero_at_2 hl hn hw
  · exact count_excludes zero_at_3 hl hn hw
  · exact count_excludes zero_at_4 hl hn hw
  · exact count_excludes zero_at_5 hl hn hw
  · exact count_excludes zero_at_6 hl hn hw
  · exact count_excludes zero_at_7 hl hn hw
  · exact count_excludes zero_at_8 hl hn hw
  · exact count_excludes zero_at_9 hl hn hw
  · exact count_excludes zero_at_10 hl hn hw
  · exact count_excludes zero_at_11 hl hn hw
  · exact count_excludes zero_at_12 hl hn hw

#print axioms all_low_budget_profiles_excluded
end EG617R12Profiles

namespace EG617R12Rank
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Local
section Low
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)

include hb in
/-- In an actual 35-vertex K2 region the degree excess is at least 14.
This is the low-budget part of JD-G. The degree-excess 14 and 16 cases
require the separate six-vertex mask argument. -/
theorem g35_degree_excess_at_least14 {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 (colorGraph c hs i) S)
    (hBnd : (colorGraph c hs i).Bound S 3) : 434≤(colorGraph c hs i).edges2 S := by
  let G := colorGraph c hs i
  apply Classical.byContradiction
  intro hnB
  have he : G.edges2 S≤432 := by
    change ¬434≤G.edges2 S at hnB
    have hh := G.edges2_even S
    omega
  obtain ⟨B,h,H,hBS,hBc,hMax,hh,hB11,hdata⟩ :=
    g35_surviving_histogram hs hb i hn hS hK hBnd (budget:=12) (by decide) he
  have hBL := hB11 (by decide)
  simp [hBL] at hdata
  obtain ⟨hHL,hHN,hHW,hOK⟩ := hdata
  have hno := all_low_budget_profiles_excluded hh hHL hHN hHW
  rw [hno] at hOK
  contradiction

end Low
#print axioms g35_degree_excess_at_least14
end EG617R12Rank
