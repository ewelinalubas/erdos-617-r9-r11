import R8_Floor24Complete
namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light

def cap2 (n : Nat) : Nat :=
  let k := n/8
  n*(n-1)-7*(2*k*n-k*(k+1)*8)

def starCost2 (d : Nat) : Nat :=
  if d=7 then 58 else max (d*(d+1)) (2*d*(d+1)-cap2 (d+1))

def candidate (base d n : Nat) : Nat :=
  max (base+starCost2 d) (2*((n*d+1)/2))

def floors : Array (Array Nat) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,152,182,212,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,48,76,104,136,168,194,210,240,268,298,330,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,26,50,54,82,88,116,124,156,166,198,210,236,252,268,298,326,354,384,416,448,482,518,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,26,28,52,56,60,88,94,100,128,136,144,176,186,196,228,240,252,278,294,310,326,356,384,412,440,470,502,534,566,600,634,670,706,744,784,10000,10000,10000,10000,10000],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,26,28,30,54,58,62,66,94,100,106,112,140,148,156,164,196,206,216,226,258,270,282,294,320,336,352,368,384,414,442,470,498,526,556,588,620,652,684,718]
]
def recFloor (a n : Nat) : Nat := (floors.getD a #[]).getD n 0

set_option maxHeartbeats 0 in
theorem cap2_as_int (n : Fin 66) :
    (cap2 n.val : Int)=(n.val : Int)*((n.val:Int)-1)-
      7*(2*((n.val/8 : Nat):Int)*n.val-((n.val/8 : Nat):Int)*(((n.val/8 : Nat):Int)+1)*8) := by
  decide +revert +kernel

set_option maxHeartbeats 0 in
theorem recFloor_step (a : Fin 4) (n : Fin 66) (d : Fin 65) :
    d.val<n.val →
      let b := candidate (recFloor a.val (n.val-1-d.val)) d.val n.val
      cap2 n.val<b ∨ recFloor (a.val+1) n.val≤b := by
  have hh : ∀ (aa : Fin 4) (nn : Fin 66) (dd : Fin 65), dd.val<nn.val →
      let b := candidate (recFloor aa.val (nn.val-1-dd.val)) dd.val nn.val
      cap2 nn.val<b ∨ recFloor (aa.val+1) nn.val≤b := by
    decide +kernel
  exact hh a n d

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

theorem colour_nodup_le65 {S : List (Fin 65)} (hn : S.Nodup) : S.length≤65 := by
  have hh := hn.length_le_of_subset (show S⊆List.finRange 65 from fun u _ => List.mem_finRange u)
  simpa using hh

include hb in
theorem colour_cap_formula (S : List (Fin 65)) (hn : S.Nodup) :
    (colorGraph c hs i).edges2 S≤(cap2 S.length:Int) := by
  have h := colour_cap8 hs hb i S hn (S.length/8)
  have hn' := colour_nodup_le65 hn
  have he := cap2_as_int ⟨S.length,by omega⟩
  change (cap2 S.length:Int)=_ at he
  rw [he]
  exact h

include hb in
theorem colour_starCost (S : List (Fin 65)) (hn : S.Nodup) {x : Fin 65} (hx : x∈S)
    (hmin : ∀ y∈S,(colorGraph c hs i).deg S x≤(colorGraph c hs i).deg S y)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False) :
    let L := G
    L.edges2 (L.outside S [x])+(starCost2 (L.deg S x):Int)≤L.edges2 S := by
  let L := G
  let d := L.deg S x
  let W := L.outside S [x]
  change L.edges2 W+(starCost2 d:Int)≤L.edges2 S
  by_cases h7 : d=7
  · have hh := star7_cost_of_no8 L S x hn hx h7 (fun v hv => by have h := hmin v hv; change d≤L.deg S v at h; omega) hNo
    simpa [starCost2,h7,W] using hh
  · have hbase := minimum_removal L S x hn hx hmin
    change L.edges2 W+(d:Int)*((d:Int)+1)≤L.edges2 S at hbase
    let C := L.closed S x
    have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
    have hCl : C.length=d+1 := L.closed_length hn hx
    have hCap := colour_cap_formula hs hb i C hCn
    change L.edges2 C≤(cap2 C.length:Int) at hCap
    rw [hCl] at hCap
    have hminC := L.cross_ge_of_deg C S d (fun y hy => hmin y (List.mem_filter.mp hy).1)
    rw [hCl] at hminC
    have hcut := L.removed_exact S C W (L.closed_perm S x)
    change L.edges2 S-L.edges2 W=2*L.cross C S-L.edges2 C at hcut
    have hbig : L.edges2 W+((2*d*(d+1)-cap2 (d+1):Nat):Int)≤L.edges2 S := by
      by_cases hh : cap2 (d+1)≤2*d*(d+1)
      · rw [Int.ofNat_sub hh]
        simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int]
        simp only [Int.natCast_add,Int.cast_ofNat_Int] at hminC
        rw [Int.mul_comm ((d:Int)+1) (d:Int)] at hminC
        rw [Int.mul_assoc]
        omega
      · have hh' : 2*d*(d+1)-cap2 (d+1)=0 := by omega
        rw [hh',Int.natCast_zero,Int.add_zero]
        have hprod := Int.mul_nonneg (show 0≤(d:Int) by omega) (show 0≤(d:Int)+1 by omega)
        omega
    rw [starCost2,ite_eq_right h7]
    by_cases hAB : d*(d+1)≤2*d*(d+1)-cap2 (d+1)
    · rw [Nat.max_eq_right hAB]
      exact hbig
    · rw [Nat.max_eq_left (by omega : 2*d*(d+1)-cap2 (d+1) ≤ d*(d+1))]
      simpa only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] using hbase

set_option maxHeartbeats 0 in
theorem recFloor_base (n : Fin 25) :
    recFloor 0 n.val = if n.val=24 then 212 else if n.val=23 then 182 else if n.val=22 then 152 else 0 := by
  decide +revert +kernel

set_option maxHeartbeats 0 in
theorem recFloor_empty (a : Fin 5) : recFloor a.val 0=0 := by decide +revert +kernel

include hb in
theorem colour_recFloor (a : Nat) (ha : a≤4) (S : List (Fin 65)) (hn : S.Nodup)
    (hBnd : (colorGraph c hs i).Bound S (3+a))
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False) :
    (recFloor a S.length:Int)≤(colorGraph c hs i).edges2 S := by
  let L := G
  induction a generalizing S with
  | zero =>
    have h3 : L.Bound S 3 := hBnd
    have hSize := colour_bound_three_max24 hs hb i S hn h3 hNo
    have he := recFloor_base ⟨S.length,by omega⟩
    change recFloor 0 S.length=_ at he
    rw [he]
    split
    · exact colour_floor3_24_sharp hs hb i S hn (by assumption) h3 hNo
    next h24 =>
      split
      · exact colour_floor3_23_sharp hs hb i S hn (by assumption) h3 hNo
      next h23 =>
        split
        · have hh := colour_floor3_22_24 hs hb i S hn rfl
            (Or.inl (by assumption)) h3 hNo
          simpa [h24,h23,show S.length=22 by assumption] using hh
        · exact L.cross_nonneg S S
  | succ a ih =>
    by_cases h0 : S=[]
    · subst S
      have hh := recFloor_empty ⟨a+1,by omega⟩
      change recFloor (a+1) 0=0 at hh
      change (recFloor (a+1) 0:Int)≤0
      rw [hh]
      decide
    · obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg S) S h0
      let d := L.deg S x
      let n := S.length
      let W := L.outside S [x]
      have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
      have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
      have hWb : L.Bound W (3+a) :=
        L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
      have hW := ih (by omega) W hWn hWb (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
      have hlo := (L.closed_perm S x).length_eq
      rw [List.length_append,L.closed_length hn hx] at hlo
      change d+1+W.length=n at hlo
      have hWl : W.length=n-1-d := by omega
      change (recFloor a W.length:Int)≤L.edges2 W at hW
      rw [hWl] at hW
      have hCost := colour_starCost hs hb i S hn hx hmin hNo
      change L.edges2 W+(starCost2 d:Int)≤L.edges2 S at hCost
      have hAvg := L.cross_ge_of_deg S S d hmin
      change (n:Int)*d≤L.edges2 S at hAvg
      have hEven := L.edges2_even S
      have hRounded : ((2*((n*d+1)/2):Nat):Int)≤L.edges2 S := by
        have hNat : ((n*d:Nat):Int)≤L.edges2 S := by simpa only [Int.natCast_mul] using hAvg
        omega
      have hCandidate : (candidate (recFloor a (n-1-d)) d n:Int)≤L.edges2 S := by
        have hsum : ((recFloor a (n-1-d)+starCost2 d:Nat):Int)≤L.edges2 S := by
          rw [Int.natCast_add]
          omega
        unfold candidate
        by_cases hp : recFloor a (n-1-d)+starCost2 d≤2*((n*d+1)/2)
        · rw [Nat.max_eq_right hp]
          exact hRounded
        · rw [Nat.max_eq_left (by omega : 2*((n*d+1)/2)≤recFloor a (n-1-d)+starCost2 d)]
          exact hsum
      have hn65 := colour_nodup_le65 hn
      have hdn := L.deg_lt_size hx
      change n≤65 at hn65
      change d<n at hdn
      have hStep := recFloor_step ⟨a,by omega⟩ ⟨n,by omega⟩ ⟨d,by omega⟩ hdn
      change cap2 n<candidate (recFloor a (n-1-d)) d n ∨
        recFloor (a+1) n≤candidate (recFloor a (n-1-d)) d n at hStep
      have hCap := colour_cap_formula hs hb i S hn
      change L.edges2 S≤(cap2 n:Int) at hCap
      change (recFloor (a+1) n:Int)≤L.edges2 S
      rcases hStep with h|h
      · omega
      · omega

end Colour
#print axioms colour_recFloor
#print axioms recFloor_step
end EG617R8Terminal

