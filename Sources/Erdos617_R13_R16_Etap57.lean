import Erdos617_R13_R16_Etap56
namespace EG617R12Finite
open List EG617R12Profiles EG617R12MaskCheck EG617R12Rank
set_option maxHeartbeats 0

theorem pair_zero_of_small {t : Nat} {xs : List Nat} (ht : 8<t) (hx : ∀ x∈xs,x≤4) :
    allowedPairs t xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hX := hx x (by simp)
    have hxs : ∀ y∈xs,y≤4 := fun y hy => hx y (by simp [hy])
    have hn : xs.filter (fun y => decide (t≤x+y))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy he
      have hh := of_decide_eq_true he
      have hy' := hxs y hy
      omega
    simp [allowedPairs,hn,ih hxs]

theorem local10_small_degree {d a : Nat} {xs : List Nat} (hd : d≤1)
    (hx : ∀ x∈xs,x≤4) (ho : localOK 10 d 25 a xs=true) :
    2≤a+d := by
  unfold localOK at ho
  dsimp only at ho
  split at ho
  · omega
  · rename_i hfirst
    split at ho
    · contradiction
    · let m := 25+d-(13+a)
      by_cases hl : m≤10
      · change 25+d-(13+a)≤10 at hl
        omega
      · have hz : 0∈List.range (m-10) := List.mem_range.mpr (by omega)
        have htest := List.all_eq_true.mp ho 0 hz
        let T := (xs.take m).drop (m-(10+1+0))
        have hsub : T<+xs := (List.drop_sublist ..).trans (List.take_sublist ..)
        have hpair := pair_zero_of_small (t:=10-d) (by omega) (fun x hx' => hx x (hsub.subset hx'))
        have hp : max ((10+1+0)*(10+1+0-1)/2-tur (10+1+0)) (if 10+1+0=12 then 3 else 1)
            ≤ allowedPairs (10-d) T := of_decide_eq_true htest
        simp [hpair] at hp

theorem stronger10_small {h d : Nat} {ds : List Nat} (hn : ds.length=25)
    (hx : ∀ x∈ds,x≤4) :
    2≤d+stronger 10 h 16 d ds := by
  by_cases hd : d≤1
  · unfold stronger
    dsimp only
    split
    · rename_i j he
      have hv := List.find?_some he
      rw [hn] at hv
      have ht := local10_small_degree hd (fun x hx' => hx x (List.erase_sublist.subset hx')) hv
      omega
    · omega
  · omega

theorem sum10_small {ds : List Nat} {h : Nat}
    (h16 : h≤16) (hn : ds.length=25) (hw : ds.sum=30+h) (hx : ∀ x∈ds,x≤4) :
    ¬(ds.map (fun d => stronger 10 h 16 d ds)).sum≤16-h := by
  intro hc
  have hh : ∀ x∈ds,2≤x+stronger 10 h 16 x ds := fun x _ => stronger10_small hn hx
  have hsum : ∀ T : List Nat, T⊆ds →
      2*T.length≤T.sum+(T.map (fun x => stronger 10 h 16 x ds)).sum := by
    intro T
    induction T with
    | nil => simp
    | cons x T ih =>
      intro hT
      have h := hh x (hT (by simp))
      have ht := ih (fun y hy => hT (by simp [hy]))
      simp only [List.length_cons,List.sum_cons,List.map_cons]
      omega
  have hs := hsum ds (fun _ hz => hz)
  omega


theorem survivors_pay {k j B h : Nat} {H : List Nat}
    (hs : survives k j B h H=true) :
    ((values j H).map (fun d => stronger k h B d (values j H))).sum≤B-h := by
  let ds := values j H
  let costs := (List.range (j+1)).map fun d => if ds.contains d then stronger k h B d ds else 0
  have he : ds.map (fun d => costs[d]!)=ds.map (fun d => stronger k h B d ds) := by
    apply List.map_congr_left
    intro x hx
    have hi : x<costs.length := by
      have hh := values_le j H x hx
      simp [costs]
      omega
    apply List.getElem!_of_getElem?
    rw [List.getElem?_eq_getElem hi]
    simp [costs,hx]
  change (if k>((ds.drop 1).take 3).sum then false else
      if (ds.map (lower k h)).sum>B-h then false else
      if !cap k ds then false else decide ((ds.map (fun d => costs[d]!)).sum≤B-h))=true at hs
  rw [he] at hs
  split at hs
  · contradiction
  · split at hs
    · contradiction
    · split at hs
      · contradiction
      · exact of_decide_eq_true hs

theorem histories_values_stats {n w j : Nat} {H : List Nat} (h : H∈histories n w j) :
    (values j H).length=n ∧ (values j H).sum=w := by
  induction j generalizing n w H with
  | zero =>
    by_cases hw : w=0
    · simp [histories,hw] at h
      subst H
      simp [values,hw]
    · simp [histories,hw] at h
  | succ j ih =>
    rw [histories] at h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    split at hm
    · obtain ⟨T,ht,hT⟩ := List.mem_map.mp hm
      obtain ⟨hlen,hsum⟩ := ih ht
      have ha' := List.mem_range.mp ha
      have hn : a≤n := by omega
      have hw : a*(j+1)≤w := by
        exact (Nat.le_div_iff_mul_le (by omega : 0<j+1)).mp (by omega)
      subst H
      simp [values,List.sum_replicate_nat,hlen,hsum]
      omega
    · simp at hm

theorem small_tree10 (h j : Nat) (hh : h≤16) (hj : j≤4) (f : List Nat→List Nat)
    (hf : ∀ H, values 9 (f H)=values j H) :
    histPruned 10 h 16 [] 25 (30+h) (fun H => survivesQuick 10 9 16 h (f H)) j=false := by
  rw [histPruned_eq]
  · rw [histAny_eq,List.any_eq_false]
    intro H hH hs
    obtain ⟨hLen,hSum⟩ := histories_values_stats hH
    rw [survivesQuick_eq] at hs
    have hp := survivors_pay hs
    rw [hf] at hp
    exact (sum10_small hh hLen hSum (fun x hx => Nat.le_trans (values_le j H x hx) hj)) hp
  · intro H hs A B he
    rw [survivesQuick_eq] at hs
    exact survives_prefix (H:=f H) (by rw [hf]; simpa using he) hs

#print axioms small_tree10

end EG617R12Finite
