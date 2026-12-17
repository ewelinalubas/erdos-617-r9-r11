import R9Bridge37
import R9PackingData

/- Refines the project-local R8_FloorRecursion template to r=9. -/
namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617R9Terminal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Colour
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

theorem colour_nodup_le82 {S : List (Fin 82)} (hn : S.Nodup) : S.length≤82 := by
  have hh := hn.length_le_of_subset (show S⊆List.finRange 82 from fun u _ => List.mem_finRange u)
  simpa using hh

include hb in
theorem colour_cap_formula (S : List (Fin 82)) (hn : S.Nodup) :
    (colorGraph c hs i).edges2 S≤(colourCap2 S.length:Int) := by
  have h := colour_cap9 hs hb i S hn (S.length/9)
  have hn' := colour_nodup_le82 hn
  have he := cap9_as_int ⟨S.length,by omega⟩
  change (colourCap2 S.length:Int)=_ at he
  rw [he]
  exact h

include hb in
theorem colour_starCost (S : List (Fin 82)) (hn : S.Nodup) {x : Fin 82} (hx : x∈S)
    (hmin : ∀ y∈S,(colorGraph c hs i).deg S x≤(colorGraph c hs i).deg S y)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) :
    let L := G
    L.edges2 (L.outside S [x])+(star9Cost (L.deg S x):Int)≤L.edges2 S := by
  let L := G
  let d := L.deg S x
  let W := L.outside S [x]
  change L.edges2 W+(star9Cost d:Int)≤L.edges2 S
  by_cases hd8 : d=8
  · let C := L.closed S x
    let M := complement L
    have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
    have hCl : C.length=d+1 := L.closed_length hn hx
    have hCS : C⊆S := (List.filter_sublist ..).subset
    have hC9 : C.length=9 := by omega
    have hMe : 2≤M.edges2 C := by
      apply Classical.byContradiction
      intro hb0
      have hN := M.cross_nonneg C C
      change 0≤M.edges2 C at hN
      have hE := M.edges2_even C
      have hZ : M.edges2 C=0 := by omega
      apply hNo C hCS ⟨hCn,?_⟩ hC9
      intro a ha b hb' ne
      cases hab : L.adj a b
      · have hm := (complement_true_iff L a b).mpr ⟨ne,hab⟩
        have hmem : b∈C.filter (M.adj a) := List.mem_filter.mpr ⟨hb',hm⟩
        have hpos := List.length_pos_iff_exists_mem.mpr ⟨b,hmem⟩
        change 0<M.deg C a at hpos
        have hp := M.cross_perm_left (List.perm_cons_erase ha).symm C
        rw [M.cross_cons] at hp
        change (M.deg C a:Int)+M.cross (C.erase a) C=M.edges2 C at hp
        have hn0 := M.cross_nonneg (C.erase a) C
        omega
      · rfl
    have he := compl_edge_sum L hCn hC9
    change L.edges2 C+M.edges2 C=72 at he
    have hminC := L.cross_ge_of_deg C S d (fun y hy => hmin y (hCS hy))
    rw [hC9,hd8] at hminC
    have hcut := L.removed_exact S C W (L.closed_perm S x)
    change L.edges2 S-L.edges2 W=2*L.cross C S-L.edges2 C at hcut
    rw [star9Cost,ite_eq_left hd8]
    change L.edges2 W+74≤L.edges2 S
    omega
  · have hbase := minimum_removal L S x hn hx hmin
    change L.edges2 W+(d:Int)*((d:Int)+1)≤L.edges2 S at hbase
    let C := L.closed S x
    have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
    have hCl : C.length=d+1 := L.closed_length hn hx
    have hCap := colour_cap_formula hs hb i C hCn
    change L.edges2 C≤(colourCap2 C.length:Int) at hCap
    rw [hCl] at hCap
    have hminC := L.cross_ge_of_deg C S d (fun y hy => hmin y (List.mem_filter.mp hy).1)
    rw [hCl] at hminC
    have hcut := L.removed_exact S C W (L.closed_perm S x)
    change L.edges2 S-L.edges2 W=2*L.cross C S-L.edges2 C at hcut
    have hbig : L.edges2 W+((2*d*(d+1)-colourCap2 (d+1):Nat):Int)≤L.edges2 S := by
      by_cases hh : colourCap2 (d+1)≤2*d*(d+1)
      · rw [Int.ofNat_sub hh]
        simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int]
        simp only [Int.natCast_add,Int.cast_ofNat_Int] at hminC
        rw [Int.mul_comm ((d:Int)+1) (d:Int)] at hminC
        rw [Int.mul_assoc]
        omega
      · have hh' : 2*d*(d+1)-colourCap2 (d+1)=0 := by omega
        rw [hh',Int.natCast_zero,Int.add_zero]
        have hprod := Int.mul_nonneg (show 0≤(d:Int) by omega) (show 0≤(d:Int)+1 by omega)
        omega
    rw [star9Cost,ite_eq_right hd8]
    by_cases hAB : d*(d+1)≤2*d*(d+1)-colourCap2 (d+1)
    · rw [Nat.max_eq_right hAB]
      exact hbig
    · rw [Nat.max_eq_left (by omega : 2*d*(d+1)-colourCap2 (d+1) ≤ d*(d+1))]
      simpa only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] using hbase

include hb in
theorem colour_recFloor9 (a : Nat) (ha : a≤5) (recStep : RecStep9) (terminal : Lower26 c hs i 242)
    (S : List (Fin 82)) (hn : S.Nodup)
    (hBnd : (colorGraph c hs i).Bound S (3+a))
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) :
    (recFloor9 a S.length:Int)≤(colorGraph c hs i).edges2 S := by
  let L := G
  induction a generalizing S with
  | zero =>
    have h3 : L.Bound S 3 := hBnd
    have hSize := colour_bound_three_max26 hs hb i S hn h3 hNo
    have he := recFloor9_base ⟨S.length,by omega⟩
    change recFloor9 0 S.length=_ at he
    rw [he]
    split
    · exact terminal S hn (by assumption) h3 hNo
    · exact L.cross_nonneg S S
  | succ a ih =>
    by_cases hSpecial : a=0 ∧ S.length=37
    · obtain ⟨rfl,hLen⟩ := hSpecial
      have hh := lower37_192_of_121 hs hb i terminal S hn hLen hBnd hNo
      rw [hLen,recFloor9_bridge]
      exact hh
    by_cases h0 : S=[]
    · subst S
      have hh := recFloor9_empty ⟨a+1,by omega⟩
      change recFloor9 (a+1) 0=0 at hh
      change (recFloor9 (a+1) 0:Int)≤0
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
      change (recFloor9 a W.length:Int)≤L.edges2 W at hW
      rw [hWl] at hW
      have hCost := colour_starCost hs hb i S hn hx hmin hNo
      change L.edges2 W+(star9Cost d:Int)≤L.edges2 S at hCost
      have hAvg := L.cross_ge_of_deg S S d hmin
      change (n:Int)*d≤L.edges2 S at hAvg
      have hEven := L.edges2_even S
      have hRounded : ((2*((n*d+1)/2):Nat):Int)≤L.edges2 S := by
        have hNat : ((n*d:Nat):Int)≤L.edges2 S := by simpa only [Int.natCast_mul] using hAvg
        omega
      have hCandidate : (candidate9 (recFloor9 a (n-1-d)) d n:Int)≤L.edges2 S := by
        have hsum : ((recFloor9 a (n-1-d)+star9Cost d:Nat):Int)≤L.edges2 S := by
          rw [Int.natCast_add]
          omega
        unfold candidate9
        by_cases hp : recFloor9 a (n-1-d)+star9Cost d≤2*((n*d+1)/2)
        · rw [Nat.max_eq_right hp]
          exact hRounded
        · rw [Nat.max_eq_left (by omega : 2*((n*d+1)/2)≤recFloor9 a (n-1-d)+star9Cost d)]
          exact hsum
      have hn65 := colour_nodup_le82 hn
      have hdn := L.deg_lt_size hx
      change n≤82 at hn65
      change d<n at hdn
      have hNot : a≠0 ∨ n≠37 := by
        by_cases hA : a=0
        · exact Or.inr fun hN => hSpecial ⟨hA,hN⟩
        · exact Or.inl hA
      have hStep := recStep ⟨a,by omega⟩ ⟨n,by omega⟩ ⟨d,by omega⟩ hdn hNot
      change colourCap2 n<candidate9 (recFloor9 a (n-1-d)) d n ∨
        recFloor9 (a+1) n≤candidate9 (recFloor9 a (n-1-d)) d n at hStep
      have hCap := colour_cap_formula hs hb i S hn
      change L.edges2 S≤(colourCap2 n:Int) at hCap
      change (recFloor9 (a+1) n:Int)≤L.edges2 S
      rcases hStep with h|h
      · omega
      · omega

end Colour
end EG617R9Work
#print axioms EG617R9Work.colour_starCost
#print axioms EG617R9Work.colour_recFloor9
