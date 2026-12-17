import R7_Blocks
namespace EG617R7Light
open List EG617Core EG617Local
section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)
include hb in
theorem colour_floor4_27 (F : List (Fin 50)) (hn : F.Nodup) (hF : F.length=27)
    (hBnd : (colorGraph c hs i).Bound F 4)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    172≤(colorGraph c hs i).edges2 F := by
  let L := G
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 3 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv))
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = 27 at hlen
  have hav := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hav
  rw [hF] at hav

  apply Classical.byContradiction
  intro he
  change ¬172≤L.edges2 F at he
  have heven := L.edges2_even F
  have he' : L.edges2 F≤170 := by omega
  have h3 := colour_bound_three_max21 hs hb i W hWn hWb hNoW
  by_cases h5 : L.deg F x=5
  · have hh := colour_floor3_20_21 hs hb i W hWn (by omega : W.length=21)
        (Or.inr rfl) hWb hNoW
    have hc := minimum_removal L F x hn hx hmin
    rw [h5] at hc
    change 150≤L.edges2 W at hh
    change L.edges2 W+30≤L.edges2 F at hc
    omega
  · have h6 : L.deg F x=6 := by omega
    have hh := colour_floor3_20_21 hs hb i W hWn (by omega : W.length=20)
        (Or.inl rfl) hWb hNoW
    change 126≤L.edges2 W at hh
    have he'' : L.edges2 F≤L.edges2 W+48 := by omega
    obtain ⟨U,hUW,hUb,hUlen⟩ := star6_small_budget_residual L F x hn hx h6
      (by intro y hy; have hh := hmin y hy; omega) hBnd hNo he''
    have hu := colour_bound_two_max13 hs hb i U (hUW.nodup hWn) hUb
      (fun Q hQ => hNoW Q (fun _ hv => hUW.subset (hQ hv)))
    change W.length≤U.length+4 at hUlen
    omega

private theorem floor34_small_centre : ∀ d : Fin 6, 216≤floor4Table (33-d.val)+starTable d.val := by
  decide +kernel

include hb in
theorem colour_floor5_34 (F : List (Fin 50)) (hn : F.Nodup) (hF : F.length=34)
    (hBnd : (colorGraph c hs i).Bound F 5)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    216≤(colorGraph c hs i).edges2 F := by
  let L := G
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 4 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv))
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = 34 at hlen
  have hav := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hav
  rw [hF] at hav

  change 216≤L.edges2 F
  by_cases h7 : 7≤L.deg F x
  · omega
  have hcut := colour_min_star_bound hs hb i F hn hx hmin hNo
  change L.edges2 W+(starTable (L.deg F x) : Int)≤L.edges2 F at hcut
  by_cases h6 : L.deg F x=6
  · have h := colour_floor4_27 hs hb i W hWn (by omega) hWb hNoW
    change 172≤L.edges2 W at h
    rw [h6] at hcut
    change L.edges2 W+44≤L.edges2 F at hcut
    omega
  · have h := colour_floor4_table hs hb i W hWn hWb hNoW
    have ha := floor34_small_centre ⟨L.deg F x,by omega⟩
    change 216≤floor4Table (33-L.deg F x)+starTable (L.deg F x) at ha
    rw [show 33-L.deg F x=W.length by omega] at ha
    change (floor4Table W.length : Int)≤L.edges2 W at h
    omega

private theorem floor42_small_centre : ∀ d : Fin 7, 284≤floor5Table (41-d.val)+starTable d.val := by
  decide +kernel

include hb in
theorem colour_floor6_42 (F : List (Fin 50)) (hn : F.Nodup) (hF : F.length=42)
    (hBnd : (colorGraph c hs i).Bound F 6)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    284≤(colorGraph c hs i).edges2 F := by
  let L := G
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 5 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv))
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = 42 at hlen
  have hav := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hav
  rw [hF] at hav

  change 284≤L.edges2 F
  by_cases h8 : 8≤L.deg F x
  · omega
  have hcut := colour_min_star_bound hs hb i F hn hx hmin hNo
  change L.edges2 W+(starTable (L.deg F x) : Int)≤L.edges2 F at hcut
  by_cases h7 : L.deg F x=7
  · have h := colour_floor5_34 hs hb i W hWn (by omega) hWb hNoW
    change 216≤L.edges2 W at h
    rw [h7] at hcut
    change L.edges2 W+68≤L.edges2 F at hcut
    omega
  · have h := colour_floor5_table hs hb i W hWn hWb hNoW
    have ha := floor42_small_centre ⟨L.deg F x,by omega⟩
    change 284≤floor5Table (41-L.deg F x)+starTable (L.deg F x) at ha
    rw [show 41-L.deg F x=W.length by omega] at ha
    change (floor5Table W.length : Int)≤L.edges2 W at h
    omega

end Colour
#print axioms colour_floor4_27
#print axioms colour_floor5_34
#print axioms colour_floor6_42
end EG617R7Light
