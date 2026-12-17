import Erdos617_R13_R16_Etap60
namespace EG617R12Parent
open List EG617Core EG617Local EG617R12Local EG617R12G35 EG617Higher
set_option maxHeartbeats 0

section R34
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r34_many_min_centres {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=34)
    (hBnd : (colorGraph c hs i).Bound R 3) (hK : K2 G R)
    (hE : (colorGraph c hs i).edges2 R≤384) :
    (∀ x∈R,11≤(colorGraph c hs i).deg R x) ∧
      24≤(R.filter (fun x=>decide ((colorGraph c hs i).deg R x=11))).length := by
  let L := G
  let M := R.filter (fun x=>decide (L.deg R x=11))
  let T := R.filter (fun x=> !decide (L.deg R x=11))
  have hmin (x : Fin 145) (hx : x∈R) : 11≤L.deg R x := by
    have hh := k2_bound_three_min_degree hs hb i hn hK hBnd hx
    change R.length≤L.deg R x+23 at hh
    omega
  have hm := L.cross_ge_of_deg M R 11 (fun x hx=>hmin x (List.mem_filter.mp hx).1)
  have ht := L.cross_ge_of_deg T R 12 (fun x hx=>by
    obtain ⟨hxR,he⟩:=List.mem_filter.mp hx
    have hh := hmin x hxR
    have hne : L.deg R x≠11 := by simpa using he
    omega)
  have hp : M++T~R := List.filter_append_perm _ _
  have hlen := hp.length_eq
  simp only [List.length_append,hR] at hlen
  have hsum := L.cross_perm_left hp R
  rw [L.cross_append_left] at hsum
  change L.cross M R+L.cross T R=L.edges2 R at hsum
  change L.edges2 R≤384 at hE
  exact ⟨hmin, by change 24≤M.length; omega⟩

end R34
#print axioms r34_many_min_centres
end EG617R12Parent
