import Erdos617_R13_R16_Etap54
namespace EG617R12Finite
open List EG617R12Profiles EG617R12MaskCheck EG617R12Rank
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem select_sound {n : Nat} {xs U Z : List Nat} (hm : (U,Z)∈select n xs) :
    U.length=n ∧ U++Z~xs := by
  induction n generalizing xs U Z with
  | zero =>
    simp [select] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact ⟨rfl,List.Perm.refl _⟩
  | succ n ih =>
    obtain ⟨x,hx,hxm⟩ := List.mem_flatMap.mp hm
    obtain ⟨p,hp,hval⟩ := List.mem_map.mp hxm
    obtain ⟨A,B⟩ := p
    have hx' := List.mem_eraseDups.mp hx
    have ⟨hAL,hP⟩ := ih hp
    have hp1 : U=x::A := congrArg Prod.fst hval.symm
    have hp2 : Z=B := congrArg Prod.snd hval.symm
    subst U
    subst Z
    exact ⟨by simp [hAL],(hP.cons x).trans (List.perm_cons_erase hx').symm⟩

theorem select_sum_le {n : Nat} {xs U Z : List Nat} (hm : (U,Z)∈select n xs)
    (hs : xs.Pairwise (fun a b => b≤a)) :
    U.sum≤(xs.take n).sum := by
  have ⟨hLen,hPerm⟩ := select_sound hm
  obtain ⟨P,hP,hSub⟩ := List.exists_perm_sublist (List.sublist_append_left U Z) hPerm
  have h := sublist_sum_le_prefix hSub hs
  rw [hP.length_eq,sum_perm_nat hP,hLen] at h
  exact h

def selectQuick : Nat → List Nat → Nat → (List Nat → List Nat → Bool) → Bool
  | 0, xs, need, test => decide (need=0) && test [] xs
  | n+1, xs, need, test =>
    if (xs.take (n+1)).sum<need then false
    else xs.eraseDups.any fun x =>
      selectQuick n (xs.erase x) (need-x) (fun U Z => test (x::U) Z)

theorem selectQuick_eq (n : Nat) (xs : List Nat) (need : Nat)
    (test : List Nat → List Nat → Bool) (hs : xs.Pairwise (fun a b => b≤a)) :
    selectQuick n xs need test =
      (select n xs).any fun (U,Z) => decide (need≤U.sum) && test U Z := by
  induction n generalizing xs need test with
  | zero =>
    simp [selectQuick,select]
  | succ n ih =>
    rw [selectQuick]
    by_cases h : (xs.take (n+1)).sum<need
    · rw [ite_eq_left h]
      symm
      apply List.any_eq_false.mpr
      intro p hp htest
      obtain ⟨U,Z⟩ := p
      have hh := select_sum_le hp hs
      have ht : need≤U.sum := by simpa using (Bool.and_eq_true_iff.mp htest).1
      omega
    · rw [ite_eq_right h]
      simp only [select,List.any_flatMap,List.any_map]
      apply List.any_congr rfl
      intro x
      rw [ih (xs.erase x) (need-x) (fun U Z => test (x::U) Z)
        (hs.sublist List.erase_sublist)]
      apply List.any_congr rfl
      intro p
      obtain ⟨U,Z⟩ := p
      have he : need-x≤U.sum ↔ need≤(x::U).sum := by simp; omega
      change (decide (need-x≤U.sum) && test (x::U) Z) =
        (decide (need≤(x::U).sum) && test (x::U) Z)
      simp only [he]

theorem threshold_needs_sum {b h : Nat} {ds U Z : List Nat} {shape : Bool}
    (ht : thresholdFilter b h ds U Z shape=true) : 22≤U.sum := by
  unfold thresholdFilter at ht
  dsimp only at ht
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1
  exact (of_decide_eq_true he).2.2.1

def survivingFastMask (L h : Nat) (H : List Nat) : Bool :=
  let ds := values 8 H
  selectQuick 6 ds 22 (fun U Z => thresholdFilter L h ds U Z false || thresholdFilter L h ds U Z true)

theorem survivingFastMask_eq (L h : Nat) (H : List Nat) :
    survivingFastMask L h H=survivingThreshold L h H := by
  unfold survivingFastMask survivingThreshold
  dsimp only
  rw [selectQuick_eq _ _ _ _ (values_sorted ..)]
  apply List.any_congr rfl
  intro p
  obtain ⟨U,Z⟩ := p
  by_cases hh : 22≤U.sum
  · simp [hh]
  · have no {shape : Bool} : thresholdFilter L h (values 8 H) U Z shape=false := by
      cases he : thresholdFilter L h (values 8 H) U Z shape
      · rfl
      · exact False.elim (hh (threshold_needs_sum he))
    simp [no]

theorem quick11Fast (h : Nat)
    (ht : histPruned 11 h 16 [] 24 (22+h)
      (fun H => survivesQuick 11 8 16 h H && survivingFastMask 16 h H) 8=false) :
    thresholdBin 16 h=0 := by
  apply quick11 h
  simpa only [survivingFastMask_eq] using ht


def topBound (pre : List Nat) (j : Nat) : Nat :=
  ((pre.drop 1).take 3).sum + (3-(pre.drop 1).length)*j

theorem bounded_sum (xs : List Nat) (j : Nat) (h : ∀ x∈xs,x≤j) :
    xs.sum≤xs.length*j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem topBound_sound (pre : List Nat) (j : Nat) (H : List Nat) :
    (((pre++values j H).drop 1).take 3).sum≤topBound pre j := by
  rw [List.drop_append,List.take_append,List.sum_append]
  let T := ((values j H).drop (1-pre.length)).take (3-(pre.drop 1).length)
  have he : T.length≤3-(pre.drop 1).length := by
    change (List.take _ _).length≤_
    rw [List.length_take]
    exact Nat.min_le_left ..
  have hsub : T<+values j H := (List.take_sublist ..).trans (List.drop_sublist ..)
  have hs := bounded_sum T j (fun x hx => values_le j H x (hsub.subset hx))
  have hb := Nat.mul_le_mul_right j he
  change (((pre.drop 1).take 3).sum)+T.sum≤topBound pre j
  unfold topBound
  omega

theorem survivesQuick_top {k dmax L h : Nat} {H : List Nat}
    (ht : survivesQuick k dmax L h H=true) : k≤(((values dmax H).drop 1).take 3).sum := by
  unfold survivesQuick at ht
  dsimp only at ht
  split at ht
  · contradiction
  · omega

theorem histPruned_false_if_top {k h L n w j dmax : Nat} {pre : List Nat}
    {f : List Nat → List Nat} {p : List Nat → Bool}
    (hp : ∀ H, p H=true → survivesQuick k dmax L h (f H)=true)
    (hf : ∀ H, values dmax (f H)=pre++values j H)
    (hbad : topBound pre j<k) :
    histPruned k h L pre n w p j=false := by
  have none (H : List Nat) : p H≠true := by
    intro ht
    have hh := survivesQuick_top (hp H ht)
    rw [hf] at hh
    have hq := topBound_sound pre j H
    omega
  rw [histPruned_eq]
  · rw [histAny_eq,List.any_eq_false]
    exact fun H _ => none H
  · intro H hh A B _
    exact False.elim (none H hh)

#print axioms histPruned_false_if_top

#print axioms selectQuick_eq
#print axioms quick11Fast
end EG617R12Finite
