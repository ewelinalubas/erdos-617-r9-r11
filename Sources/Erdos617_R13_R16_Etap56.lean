import Erdos617_R13_R16_Etap55
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12Local EG617R12G35
set_option maxHeartbeats 0

section R49
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

def localCentreCost (L : Graph (Fin 145)) (R : List (Fin 145)) (v : Fin 145) : Int :=
  let C := L.closed R v
  (182-L.edges2 C)/2 + (L.cross C R-182)

theorem local_centre_identity {R : List (Fin 145)} (v : Fin 145) :
    (colorGraph c hs i).edges2 R-(colorGraph c hs i).edges2 ((colorGraph c hs i).outside R [v])=
      182+2*localCentreCost G R v := by
  let L := G
  let C := L.closed R v
  have he := L.removed_exact R C (L.outside R [v]) (L.closed_perm R v)
  have heven := L.edges2_even C
  change L.edges2 R-L.edges2 (L.outside R [v])=
    182+2*((182-L.edges2 C)/2+(L.cross C R-182))
  omega

include hb in
theorem r49_saturation {R : List (Fin 145)} {v : Fin 145}
    (hn : R.Nodup) (hR : R.length=49) (hBnd : (colorGraph c hs i).Bound R 4)
    (hK : K2 G R) (hv : v∈R) (hvdeg : (colorGraph c hs i).deg R v=13)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S)
    (hA : 30≤localCentreCost G R v) :
    (colorGraph c hs i).edges2 R=680 ∧
      (colorGraph c hs i).edges2 ((colorGraph c hs i).outside R [v])=438 ∧
      localCentreCost G R v=30 := by
  let L := G
  let F := L.outside R [v]
  have hFS : F⊆R := fun _ hx => (L.outside_mem.mp hx).1
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFb : L.Bound F 3 := L.outside_bound hBnd (L.ind_single v) (by simpa using hv)
  have hFl := (L.closed_perm R v).length_eq
  change L.deg R v=13 at hvdeg
  simp only [List.length_append,L.closed_length hn hv,hvdeg,hR] at hFl
  change 13+1+F.length=49 at hFl
  have hFlo := g35 F hFn (by omega) (k2_mono hK hFS) hFb
  have hRhi := color_tur_cap_general hs hb i hn 4
  rw [hR] at hRhi
  have hm := local_centre_identity hs i (R:=R) v
  change L.edges2 R-L.edges2 F=182+2*localCentreCost L R v at hm
  change L.edges2 R ≤ 680 at hRhi
  change 438≤L.edges2 F at hFlo
  change 30≤localCentreCost L R v at hA
  change L.edges2 R=680 ∧ L.edges2 F=438 ∧ localCentreCost L R v=30
  omega

end R49
#print axioms r49_saturation
end EG617R12Parent
