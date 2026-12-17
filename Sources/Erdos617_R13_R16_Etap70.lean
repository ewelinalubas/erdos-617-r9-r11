import Erdos617_R13_R16_Etap69
import Erdos617_R13_R16_Etap41
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R14F41 EG617R14F27 EG617Residues
set_option maxHeartbeats 0

section R61End
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem centre_remainder_length {R : List (Fin 145)} (hn : R.Nodup)
    {v : Fin 145} (hv : v∈R) :
    ((colorGraph c hs i).outside R [v]).length+((colorGraph c hs i).deg R v+1)=R.length := by
  have h := ((colorGraph c hs i).closed_perm R v).length_eq
  simp only [List.length_append,(colorGraph c hs i).closed_length hn hv] at h
  omega

theorem r12_pair_outside_bound {R : List (Fin 145)} (hn : R.Nodup)
    (hK : K2 G R) {b q : Nat}
    (hBnd : (colorGraph c hs i).Bound R b)
    (cap : ∀ F : List (Fin 145), F.Nodup → K2 G F →
      (colorGraph c hs i).Bound F (b-2) → F.length≤q) :
    ∀ x∈R,∀ y∈R,x≠y → (colorGraph c hs i).adj x y=false →
      ((colorGraph c hs i).outside R [x,y]).length≤q := by
  let L := G
  intro x hx y hy hne hxy
  let F := L.outside R [x,y]
  have hFR : F⊆R := fun _ h=>(L.outside_mem.mp h).1
  have hFB := L.outside_bound hBnd (ind_pair L hne hxy) (by simp [hx,hy])
  exact cap F ((List.filter_sublist ..).nodup hn) (k2_mono hK hFR) hFB

include hb in
theorem r61_min_core_excluded {R : List (Fin 145)}
    (hM : (colorGraph c hs i).MinCore 12 R 5)
    (hE : (colorGraph c hs i).edges2 R≤816) : False := by
  let L := G
  have hR : R.length=61 := L.min_length hM
  have hn := hM.1
  have hK := r61_min_core_k2 hs hb i hM
  have hB : L.Bound R 5 := hM.2.1.1
  have hm := r61_min_core_degree hs i hM
  have hout := r12_pair_outside_bound hs i hn hK (b:=5) (q:=35) hB
    (fun _ hN hK' hB'=>k2_bound_three hs hb i hN hK' hB')
  obtain ⟨v,hv,hvM⟩ := Graph.argmin_list (L.deg R) R (by intro h; simp [h] at hR)
  have hvLo : 12≤L.deg R v := hm v hv
  have hRlow := L.cross_ge_of_deg R R (L.deg R v) hvM
  change (R.length : Int)*L.deg R v≤L.edges2 R at hRlow
  rw [hR] at hRlow
  change L.edges2 R≤816 at hE
  have hvHi : L.deg R v≤13 := by omega
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hCS : C⊆R := (List.filter_sublist ..).subset
  have hFS : F⊆R := fun _ hx => (L.outside_mem.mp hx).1
  have hFK := k2_mono hK hFS
  have hFB : L.Bound F 4 := L.outside_bound hB (L.ind_single v) (by simpa using hv)
  have hFL := centre_remainder_length hs i hn hv
  change F.length+(L.deg R v+1)=R.length at hFL
  have hvCases : L.deg R v=12 ∨ L.deg R v=13 := by omega
  rcases hvCases with hvD|hvD
  · have h48 : F.length=48 := by omega
    have hcut := r12_centre_deg12_charge hs hb i hn hK hv hvD hm hout
    change L.edges2 R-L.edges2 F≥148+4*((F.length : Int)-35) at hcut
    rw [h48] at hcut
    have hFE : L.edges2 F≤616 := by omega
    obtain ⟨w,hw,hwM⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at h48)
    let T := L.outside F [w]
    have hTS : T⊆F := fun _ hx=>(L.outside_mem.mp hx).1
    have hTB : L.Bound T 3 := L.outside_bound hFB (L.ind_single w) (by simpa using hw)
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
    have hTK := k2_mono hFK hTS
    have hTL := centre_remainder_length hs i hN.2.1 hw
    change T.length+(L.deg F w+1)=F.length at hTL
    have hTcap := k2_bound_three hs hb i hTN hTK hTB
    have hwLo : 12≤L.deg F w := by omega
    have hwE := L.cross_ge_of_deg F F (L.deg F w) hwM
    change (F.length : Int)*L.deg F w≤L.edges2 F at hwE
    rw [h48] at hwE
    have hwD : L.deg F w=12 := by omega
    have h35 : T.length=35 := by omega
    have houtF := r12_pair_outside_bound hs i hN.2.1 hFK (b:=4) (q:=22) hFB
      (fun _ hN' hK' hB'=>k2_bound_two hs hb i hN' hK' hB')
    have hcutF := r12_centre_deg12_charge hs hb i hN.2.1 hFK hw hwD (fun x hx=>by
      have hh := hwM x hx
      change 12≤L.deg F x
      omega) houtF
    change L.edges2 F-L.edges2 T≥148+4*((T.length : Int)-22) at hcutF
    rw [h35] at hcutF
    have hLo := EG617R12Rank.g35_degree_excess_at_least14 hs hb i hTN h35 hTK hTB
    change 434≤L.edges2 T at hLo
    omega
  · have h47 : F.length=47 := by omega
    have hC14 : C.length=14 := by rw [L.closed_length hn hv,hvD]
    obtain ⟨a,b,d,e,f,g,hN',hU,hab,hde,hfg⟩ :=
      r49_centre_matching hs hb i hn (fun U hUR hU hUL=>no_clique12_of_K2 hK hUR hU hUL) hv hvD
    have hcut := r61_three_pairs_charge L hn hCF hC14 h47 (fun x hx=>by
      have hh := hvM x (hCS hx)
      omega) hN' hU (opp_split L hab).2 (opp_split L hde).2 (opp_split L hfg).2
      (fun x hx y hy=>hout x (hCS hx) y (hCS hy))
    have hFE : L.edges2 F≤580 := by omega
    obtain ⟨w,hw,hwM⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at h47)
    let T := L.outside F [w]
    have hTS : T⊆F := fun _ hx=>(L.outside_mem.mp hx).1
    have hTB : L.Bound T 3 := L.outside_bound hFB (L.ind_single w) (by simpa using hw)
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
    have hTK := k2_mono hFK hTS
    have hTL := centre_remainder_length hs i hN.2.1 hw
    change T.length+(L.deg F w+1)=F.length at hTL
    have hTcap := k2_bound_three hs hb i hTN hTK hTB
    have hwLo : 11≤L.deg F w := by omega
    have hwE := L.cross_ge_of_deg F F (L.deg F w) hwM
    change (F.length : Int)*L.deg F w≤L.edges2 F at hwE
    rw [h47] at hwE
    have hwD : L.deg F w=11 ∨ L.deg F w=12 := by omega
    have houtF := r12_pair_outside_bound hs i hN.2.1 hFK (b:=4) (q:=22) hFB
      (fun _ hN' hK' hB'=>k2_bound_two hs hb i hN' hK' hB')
    rcases hwD with hwD|hwD
    · have h35 : T.length=35 := by omega
      have hcutF := r12_centre_deg11_charge hs i hN.2.1 hFK hw hwD
        (fun x hx=>by have hh:=hwM x hx; change 11≤L.deg F x; omega) houtF
      change L.edges2 F-L.edges2 T≥130+2*((T.length : Int)-22) at hcutF
      rw [h35] at hcutF
      have hLo := EG617R12Rank.g35_degree_excess_at_least14 hs hb i hTN h35 hTK hTB
      change 434≤L.edges2 T at hLo
      omega
    · have h34 : T.length=34 := by omega
      have hcutF := r12_centre_deg12_charge hs hb i hN.2.1 hFK hw hwD
        (fun x hx=>by have hh:=hwM x hx; change 12≤L.deg F x; omega) houtF
      change L.edges2 F-L.edges2 T≥148+4*((T.length : Int)-22) at hcutF
      rw [h34] at hcutF
      have hLo := r34_edges_lower hs hb i hTN h34 hTB hTK
      change 386≤L.edges2 T at hLo
      omega

include hb in
theorem r61_excluded_using_g35 {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=61)
    (hB : (colorGraph c hs i).Bound R 5) (hK : NoRed12 G R)
    (hE : (colorGraph c hs i).edges2 R≤816)
    (g35 : ∀ S : List (Fin 145), S.Nodup → S.length=35 → K2 G S →
      (colorGraph c hs i).Bound S 3 → 438≤(colorGraph c hs i).edges2 S) : False := by
  exact r61_min_core_excluded hs hb i (r61_minimal_using_g35 hs hb i hn hR hB hK g35) hE

end R61End
#print axioms r61_min_core_excluded
#print axioms r61_excluded_using_g35
end EG617R12Parent
