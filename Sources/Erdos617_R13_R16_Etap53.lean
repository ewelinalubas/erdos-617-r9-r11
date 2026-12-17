import Erdos617_R13_R16_Etap52
namespace EG617R12Finite
open List EG617R12Profiles EG617R12MaskCheck
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Search each histogram pre separately. A leaf still tests the exact
original predicate. No ordering or coordinate is omitted. -/
def histAny (n w : Nat) (p : List Nat → Bool) : Nat → Bool
  | 0 => if w=0 then p [n] else false
  | j+1 => (List.range (min n (w/(j+1))+1)).any fun a =>
      if w-a*(j+1)≤(n-a)*j then
        histAny (n-a) (w-a*(j+1)) (fun H => p (a::H)) j
      else false

theorem histAny_eq (n w j : Nat) (p : List Nat → Bool) :
    histAny n w p j = (histories n w j).any p := by
  induction j generalizing n w p with
  | zero =>
    by_cases h : w=0
    · simp [histAny,histories,h]
    · simp [histAny,histories,h]
  | succ j ih =>
    simp only [histAny,histories,List.any_flatMap]
    apply List.any_congr rfl
    intro a
    by_cases h : w-a*(j+1)≤(n-a)*j
    · rw [ite_eq_left h,ite_eq_left h,List.any_map]
      exact ih (n-a) (w-a*(j+1)) (fun H => p (a::H))
    · simp [h]

/-- An empty search assembles from independently checked children. -/
theorem histAny_false_of_children {n w j : Nat} {p : List Nat → Bool}
    (h : ∀ a≤min n (w/(j+1)), w-a*(j+1)≤(n-a)*j →
        histAny (n-a) (w-a*(j+1)) (fun H => p (a::H)) j=false) :
    histAny n w p (j+1)=false := by
  unfold histAny
  apply List.any_eq_false.mpr
  intro a ha
  have ha' := List.mem_range.mp ha
  by_cases hag : w-a*(j+1)≤(n-a)*j
  · rw [ite_eq_left hag,h a (by omega) hag]
    decide
  · rw [ite_eq_right hag]
    decide

theorem count10_from_tree (h : Nat)
    (ht : histAny 25 (30+h) (survives 10 9 16 h) 9=false) :
    count 10 9 16 h=0 := by
  rw [histAny_eq,List.any_eq_false] at ht
  change ((histories 25 (30+h) 9).filter (survives 10 9 16 h)).length=0
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  exact ht

theorem count11_from_tree (h : Nat)
    (ht : histAny 24 (22+h) (fun H => survives 11 8 16 h H && survivingThreshold 16 h H) 8=false) :
    thresholdBin 16 h=0 := by
  rw [histAny_eq,List.any_eq_false] at ht
  unfold thresholdBin
  rw [List.filter_filter,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro H hH
  simpa only [Bool.and_comm (survivingThreshold 16 h H) (survives 11 8 16 h H)] using ht H hH


/-- Two cheap monotone pre cuts. If even the vertices already chosen
exceed either budget, every completion fails the original checker. -/
def prefixOK (k h L : Nat) (pre : List Nat) : Bool :=
  decide (pre.sum+k*(k-1)/2≤tur (k+pre.length) ∧ (pre.map (lower k h)).sum≤L-h)

theorem survives_prefix {k j L h : Nat} {H pre suffix : List Nat}
    (hv : values j H=pre++suffix) (hs : survives k j L h H=true) :
    prefixOK k h L pre=true := by
  unfold survives at hs
  dsimp only at hs
  have hb : ((values j H).map (lower k h)).sum≤L-h := by
    by_cases hbad : ((values j H).map (lower k h)).sum>L-h
    · split at hs
      · contradiction
      · contradiction
    · omega
  have hc : cap k (values j H)=true := by
    cases he : cap k (values j H)
    · simp [he] at hs
    · rfl
  have hh := List.all_eq_true.mp hc pre.length
    (by rw [hv,List.length_append]; exact List.mem_range.mpr (by omega))
  have hsuf : (pre.map (lower k h)).sum≤L-h := by
    rw [hv,List.map_append,List.sum_append] at hb
    omega
  change decide (((values j H).take pre.length).sum+k*(k-1)/2≤tur (k+pre.length))=true at hh
  rw [hv,List.take_append_of_le_length (Nat.le_refl _),List.take_length] at hh
  exact decide_eq_true ⟨of_decide_eq_true hh,hsuf⟩

/-- The state holds the contact degrees already chosen, separate from the
predicate on a histogram. Checking the pre before recursing avoids
constructing lists for subtrees that fail a monotone necessary condition. -/
def histPruned (k h L : Nat) (pre : List Nat) (n w : Nat)
    (p : List Nat → Bool) : Nat → Bool
  | 0 => if w=0 then prefixOK k h L (pre++List.replicate n 0) && p [n] else false
  | j+1 => (List.range (min n (w/(j+1))+1)).any fun a =>
      let next := pre++List.replicate a (j+1)
      if w-a*(j+1)≤(n-a)*j && prefixOK k h L next then
        histPruned k h L next (n-a) (w-a*(j+1)) (fun H => p (a::H)) j
      else false

theorem histPruned_eq (k h L : Nat) (pre : List Nat) (n w j : Nat)
    (p : List Nat → Bool)
    (ok : ∀ H, p H=true → ∀ A B, pre++values j H=A++B → prefixOK k h L A=true) :
    histPruned k h L pre n w p j=histAny n w p j := by
  induction j generalizing pre n w p with
  | zero =>
    by_cases hzero : w=0
    · rw [histPruned,histAny,ite_eq_left hzero,ite_eq_left hzero]
      cases he : p [n]
      · simp
      · have hk := ok [n] he (pre++List.replicate n 0) [] (by simp [values])
        simp [hk]
    · rw [histPruned,histAny,ite_eq_right hzero,ite_eq_right hzero]
  | succ j ih =>
    simp only [histPruned,histAny]
    apply List.any_congr rfl
    intro a
    by_cases hw : w-a*(j+1)≤(n-a)*j
    · simp only [hw,decide_true,Bool.true_and,ite_true]
      let next := pre++List.replicate a (j+1)
      cases hnext : prefixOK k h L next
      · simp only [Bool.false_eq_true,ite_false]
        symm
        rw [histAny_eq,List.any_eq_false]
        intro H _ he
        have hbad := ok (a::H) he next (values j H) (by simp [next,values,List.append_assoc])
        rw [hnext] at hbad
        contradiction
      · simp only [ite_true]
        apply ih
        intro H hp A B he
        apply ok (a::H) hp A B
        simpa [values,List.append_assoc] using he
    · simp [hw]

theorem pruned10 (h : Nat)
    (ht : histPruned 10 h 16 [] 25 (30+h) (survives 10 9 16 h) 9=false) :
    count 10 9 16 h=0 := by
  apply count10_from_tree h
  rw [histPruned_eq] at ht
  · exact ht
  · intro H hH A B hv
    exact survives_prefix (by simpa using hv) hH

theorem pruned11 (h : Nat)
    (ht : histPruned 11 h 16 [] 24 (22+h)
      (fun H => survives 11 8 16 h H && survivingThreshold 16 h H) 8=false) :
    thresholdBin 16 h=0 := by
  apply count11_from_tree h
  rw [histPruned_eq] at ht
  · exact ht
  · intro H hH A B hv
    have hh : survives 11 8 16 h H=true := by
      cases he : survives 11 8 16 h H <;> simp_all
    exact survives_prefix (by simpa using hv) hh

#print axioms pruned10
#print axioms pruned11

#print axioms count10_from_tree
#print axioms count11_from_tree
end EG617R12Finite

namespace EG617R12Finite
open EG617R12Profiles EG617R12MaskCheck
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem shortest_outer_k10 : histAny 22 3 (fun H => survives 10 9 16 0 (3::H)) 8=false := by decide +kernel
theorem shortest_outer_k11 : histAny 22 6 (fun H => survives 11 8 16 0 (2::H) && survivingThreshold 16 0 (2::H)) 7=false := by decide +kernel
#print axioms shortest_outer_k10
#print axioms shortest_outer_k11
end EG617R12Finite
