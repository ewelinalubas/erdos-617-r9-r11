import Lean

namespace EG617R10
set_option autoImplicit false

private def bit : Bool→Int
  | false=>0
  | true=>1

/-- Contribution of edges between two designated matching pairs,
minus their common-neighbour overlaps. -/
def twoByTwoLoss (a b c d : Bool) : Int :=
  bit a+bit b+bit c+bit d - bit (a&&b) - bit (c&&d) - bit (a&&c) - bit (b&&d)

theorem twoByTwoLoss_cases (a b c d : Bool) :
    twoByTwoLoss a b c d≤2 ∧
    (twoByTwoLoss a b c d=2 ↔
      (a=true ∧ d=true ∧ b=false ∧ c=false) ∨
      (b=true ∧ c=true ∧ a=false ∧ d=false)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- HH7 excludes degree 10 after the alpha-two bound gives q_i≥23. -/
theorem hh_degree10_numeric {q₁ q₂ a2 : Int} (a : a2≤30) (q1 : 23≤q₁) (q2 : 23≤q₂)
    (matchingBound : 2*(q₁+q₂)≤2*(2*11+4)+a2) : False := by omega

/-- For degree 11 the same inequality at a three-edge matching is
saturated term by term. Actual overlaps and slacks are handled in graph transfer. -/
theorem hh_degree11_numeric {q₁ q₂ q₃ a2 : Int} (a : a2≤48)
    (q1 : 23≤q₁) (q2 : 23≤q₂) (q3 : 23≤q₃)
    (matchingBound : 2*(q₁+q₂+q₃)≤2*(3*12+9)+a2) :
    a2=48 ∧ q₁=23 ∧ q₂=23 ∧ q₃=23 := by omega

end EG617R10
#print axioms EG617R10.twoByTwoLoss_cases
#print axioms EG617R10.hh_degree10_numeric
#print axioms EG617R10.hh_degree11_numeric
