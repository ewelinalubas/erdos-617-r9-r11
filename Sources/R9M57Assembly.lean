import R9M57IndexedHub
import R9M57FastPredicate

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617Small
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W : List V}

theorem excludeM57_from_quick
    (quickShell57f8 : fastFinalShell57 8=[(hub57Q 4,hub57Edges 4)])
    (quickShell57f9 : fastFinalShell57 9=[])
    (quickShell57f10 : fastFinalShell57 10=[(hub57Q 5,hub57Edges 5)])
    (quickShell57f11 : fastFinalShell57 11=[])
    (quickShell57f12 : fastFinalShell57 12=[(hub57Q 6,hub57Edges 6)])
    (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    (core57 : (complement G).edges2 W=114) : False := by
  let F := complement G
  obtain ⟨T,f,tp,f8,f12,fen,loc⟩ := mappedScalar C dis (m:=57) (by decide)
    (by simpa using core57)
  have n9 : T.length=9 := tp.length_eq.trans C.shellSize
  change T.map (G.deg W)∈(boundedProfiles 9 (f+12) 16).filter (scalarM56 f) at loc
  have out := fastFinalShell57_contains f _ _ (actualShell57 C tp dis n9 loc fen)
  have cases : f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · rw [quickShell57f8] at out
    exact excludeIndexedHub57 C dis core57 tp n9 0 (by simpa using out)
  · rw [quickShell57f9] at out
    exact List.not_mem_nil out
  · rw [quickShell57f10] at out
    exact excludeIndexedHub57 C dis core57 tp n9 1 (by simpa using out)
  · rw [quickShell57f11] at out
    exact List.not_mem_nil out
  · rw [quickShell57f12] at out
    exact excludeIndexedHub57 C dis core57 tp n9 2 (by simpa using out)

end EG617R9Work

#print axioms EG617R9Work.excludeM57_from_quick

