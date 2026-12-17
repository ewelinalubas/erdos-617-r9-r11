import Erdos617_R13_R16_Etap55
/- Numerical certificate for the weighted light-edge lemma in Robert Sneiderman's r=7 proof.
   Source: https://github.com/Robby955/erdos-617-fixed-cases/blob/main/r7-r8/main.tex
   This implementation uses only degree/weight profiles, not graph enumeration. -/
namespace EG617R7Light
open List EG617Core EG617R12Profiles
abbrev Entry := Nat × Nat
def deg (r : Entry) := r.1
def mass (r : Entry) := r.2
def score (r : Entry) := deg r + mass r
def available (B : Nat) (r : Entry) (R : List Entry) :=
  (R.filter (fun q => decide (B-1≤score r+score q))).length -
    (if B-1≤2*score r then 1 else 0)
def consistent (B : Nat) (R : List Entry) : Bool :=
  R.all fun r => decide (deg r≤available B r R)

def profiles : Nat → Nat → Nat → Nat → List (List Entry)
  | 0, _, s, _ => if s=0 then [[]] else []
  | n+1, dmax, s, w =>
    (List.range (min dmax s+1)).flatMap fun d =>
      if s-d≤n*d then
        (List.range (w+1)).flatMap fun z =>
          (profiles n d (s-d) (w-z)).map ((d,z)::·)
      else []

theorem mem_profiles {R : List Entry} {cap s w : Nat}
    (hs : (R.map deg).sum=s) (hw : (R.map mass).sum≤w)
    (hd : ∀ q∈R,deg q≤cap)
    (ho : R.Pairwise (fun a b => deg b≤deg a)) :
    R∈profiles R.length cap s w := by
  induction R generalizing cap s w with
  | nil =>
    simp at hs
    simp [profiles,← hs]
  | cons r R ih =>
    have hd' := hd r (by simp)
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp ho
    have hds : deg r≤s := by simp at hs; omega
    have hws : mass r≤w := by simp at hw; omega
    have hsum : (R.map deg).sum=s-deg r := by simp at hs; omega
    have hmass : (R.map mass).sum≤w-mass r := by simp at hw; omega
    have hcap : (R.map deg).sum≤R.length*deg r := by
      have hh := EG617R12Finite.bounded_sum (R.map deg) (deg r)
        (fun v hv => by obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv; exact hhead q hq)
      simpa using hh
    have hrec := ih hsum hmass hhead htail
    rw [List.length_cons,profiles]
    apply List.mem_flatMap.mpr
    refine ⟨deg r, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (show s-deg r≤R.length*deg r by rw [← hsum]; exact hcap)]
    apply List.mem_flatMap.mpr
    refine ⟨mass r, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨R,hrec,?_⟩⟩
    cases r
    rfl

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem finite_light_table (B m : Nat) (hB : B=8 ∨ B=9) (hm : 6≤m) (hw : m≤B) :
    (profiles 7 (min 6 (m-1)) (2*m) (B-m)).any (consistent B)=false := by
  rcases hB with rfl|rfl
  · have hh : m=6 ∨ m=7 ∨ m=8 := by omega
    rcases hh with rfl|rfl|rfl <;> decide +kernel
  · have hh : m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms finite_light_table
end EG617R7Light
