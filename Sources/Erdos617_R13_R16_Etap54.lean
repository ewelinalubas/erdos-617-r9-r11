import Erdos617_R13_R16_Etap53
namespace EG617R12Finite
open List EG617R12Profiles EG617R12MaskCheck
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Count only as many successful pairs as the deficit requires. -/
def rowDebt (t x : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | b+1, [] => b+1
  | b+1, y::ys => rowDebt t x (if t≤x+y then b else b+1) ys

theorem rowDebt_eq (t x n : Nat) (ys : List Nat) :
    rowDebt t x n ys=n-(ys.filter (fun y => decide (t≤x+y))).length := by
  induction ys generalizing n with
  | nil => cases n <;> simp [rowDebt]
  | cons y ys ih =>
    cases n with
    | zero => simp [rowDebt]
    | succ n =>
      by_cases he : t≤x+y
      · simp [rowDebt,he,ih] <;> omega
      · simp [rowDebt,he,ih]

def pairDebt (t : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | b+1, [] => b+1
  | b+1, x::xs => pairDebt t (rowDebt t x (b+1) xs) xs

theorem pairDebt_eq (t b : Nat) (xs : List Nat) :
    pairDebt t b xs=b-allowedPairs t xs := by
  induction xs generalizing b with
  | nil => cases b <;> simp [pairDebt,allowedPairs]
  | cons x xs ih =>
    cases b with
    | zero => simp [pairDebt]
    | succ b => simp [pairDebt,allowedPairs,ih,rowDebt_eq,Nat.sub_sub]

def localQuick (k d n a : Nat) (other : List Nat) : Bool :=
  let b := n+d
  if b<13+a then false
  else
    let m := b-(13+a)
    if n≤m then false
    else
      let t := other.take m
      (List.range (m-k)).all fun offset =>
        let j := k+1+offset
        let needed := max (j*(j-1)/2-tur j) (if j=12 then 3 else 1)
        pairDebt (k-d) needed (t.drop (m-j))=0

theorem localQuick_eq (k d n a : Nat) (other : List Nat) :
    localQuick k d n a other=localOK k d n a other := by
  unfold localQuick localOK
  dsimp only
  split
  · rfl
  · split
    · rfl
    · apply List.all_congr rfl
      intro i
      rw [pairDebt_eq]
      simp only [Nat.sub_eq_zero_iff_le]

def strongerQuick (k h L d : Nat) (ds : List Nat) : Nat :=
  let a := lower k h d
  let other := ds.erase d
  let r := (List.range (L-h+1-a)).find? fun j => localQuick k d ds.length (a+j) other
  match r with
  | some j => a+j
  | none => L+1

theorem strongerQuick_eq (k h L d : Nat) (ds : List Nat) :
    strongerQuick k h L d ds=stronger k h L d ds := by
  unfold strongerQuick stronger
  simp only [localQuick_eq] <;> rfl

def survivesQuick (k dmax L h : Nat) (hist : List Nat) : Bool :=
  let ds := values dmax hist
  if k > ((ds.drop 1).take 3).sum then false
  else if (ds.map (lower k h)).sum > L-h then false
  else if !cap k ds then false
  else
    let costs := (List.range (dmax+1)).map fun d => if ds.contains d then strongerQuick k h L d ds else 0
    (ds.map (fun d => costs[d]!)).sum ≤ L-h

theorem survivesQuick_eq (k dmax L h : Nat) (H : List Nat) :
    survivesQuick k dmax L h H=survives k dmax L h H := by
  unfold survivesQuick survives
  simp only [strongerQuick_eq]

theorem quick10 (h : Nat)
    (ht : histPruned 10 h 16 [] 25 (30+h) (survivesQuick 10 9 16 h) 9=false) :
    count 10 9 16 h=0 := by
  apply pruned10 h
  have he : survivesQuick 10 9 16 h = survives 10 9 16 h := funext (fun H => survivesQuick_eq 10 9 16 h H)
  rw [← he]
  exact ht

theorem quick11 (h : Nat)
    (ht : histPruned 11 h 16 [] 24 (22+h)
      (fun H => survivesQuick 11 8 16 h H && survivingThreshold 16 h H) 8=false) :
    thresholdBin 16 h=0 := by
  apply pruned11 h
  simpa only [survivesQuick_eq] using ht

theorem histPruned_false_of_children {k h L n w j : Nat} {pre : List Nat} {p : List Nat → Bool}
    (hchild : ∀ a≤min n (w/(j+1)), w-a*(j+1)≤(n-a)*j →
        prefixOK k h L (pre++List.replicate a (j+1))=true →
        histPruned k h L (pre++List.replicate a (j+1)) (n-a) (w-a*(j+1))
          (fun H => p (a::H)) j=false) :
    histPruned k h L pre n w p (j+1)=false := by
  unfold histPruned
  apply List.any_eq_false.mpr
  intro a ha
  have ha' := List.mem_range.mp ha
  by_cases hw : w-a*(j+1)≤(n-a)*j
  · cases hk : prefixOK k h L (pre++List.replicate a (j+1))
    · simp [hw,hk]
    · have hdone := hchild a (by omega) hw hk
      simp [hw,hk,hdone]
  · simp [hw]

#print axioms histPruned_false_of_children
#print axioms quick10
#print axioms quick11
end EG617R12Finite
