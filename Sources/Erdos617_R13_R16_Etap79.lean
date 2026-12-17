import Erdos617_R13_R16_Etap78
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

def dvCost12 (p a : Nat) : Int :=
  let n := 12*(12-p)+1
  let k := (n-a)/a
  let m : Int := if a=13-p then (p : Int)-1 else 12
  132*(p : Int)+m*p*((p : Int)-1)+2*((p : Int)*a)+
    2*((n : Int)-a)*((a : Int)-(12-(p : Int))+1)+
    2*(k : Int)*((n : Int)-a)-(k : Int)*((k : Int)+1)*a

theorem dvCost12_checked :
    ((List.range 13).all fun p => (List.range 13).all fun a =>
      decide (3≤p ∧ 12-p<a ∧ a≤12*(12-p)+1 → 1746≤dvCost12 p a)) = true := by
  decide +kernel

theorem dvCost12_lower {p a : Nat} (hp : 3≤p) (hpu : p≤12)
    (ha : 12-p<a) (hau : a≤12) (han : a≤12*(12-p)+1) : 1746≤dvCost12 p a := by
  have hh := List.all_eq_true.mp dvCost12_checked p (List.mem_range.mpr (by omega))
  have hh' := List.all_eq_true.mp hh a (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hh' ⟨hp,ha,han⟩

section DVFinish
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r12_dv_of_three {S R : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hSL : S.length=145) (hQ : Packing12 G S R Q)
    (hp : 3≤Q.length) (hE : (colorGraph c hs i).edges2 S≤1740) :
    (colorGraph c hs i).Bound R (12-Q.length) := by
  let L := G
  let p := Q.length
  have hlen := packing12_length L hQ
  change R.length+12*p=S.length at hlen
  have hpU : p≤12 := by omega
  have hnR : R.length=12*(12-p)+1 := by omega
  have hSR : R⊆S := fun _ hx=>hQ.1.subset (List.mem_append_left _ hx)
  obtain ⟨a,hal,ha⟩ := L.alpha_exists_of_bound R 12 (balanced_bounds hs hb i R)
  by_cases h : a≤12-p
  · exact fun I hI hi=>Nat.le_trans (ha.1 I hI hi) h
  · exfalso
    obtain ⟨I,hIR,hi,hIL⟩ := ha.2
    have han := hi.1.length_le_of_subset hIR
    rw [hIL,hnR] at han
    have he := packing12_large_ind_edges2 hs hb i hn hSL hQ hIR a ha hi hIL (show 12-Q.length<a by omega)
      ((12*(12-p)+1-a)/a)
    rw [hnR] at he
    change dvCost12 p a≤L.edges2 S at he
    have hlo : 1746≤dvCost12 p a := dvCost12_lower hp hpU (by omega) hal han
    change L.edges2 S≤1740 at hE
    omega

end DVFinish
#print axioms r12_dv_of_three
end EG617R12Parent
