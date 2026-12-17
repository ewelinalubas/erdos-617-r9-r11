import R7_Floor28
namespace EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem minimum_removal (F : List V) (x : V) (hn : F.Nodup) (hx : x∈F)
    (hmin : ∀ y∈F,L.deg F x≤L.deg F y) :
    L.edges2 (L.outside F [x])+(L.deg F x : Int)*((L.deg F x : Int)+1)≤L.edges2 F := by
  let C := L.closed F x
  let W := L.outside F [x]
  have hC : C.length=L.deg F x+1 := L.closed_length hn hx
  have hc : ∀ y∈C,C.length-1≤L.deg F y := by
    intro y hy
    have hh := hmin y (List.mem_filter.mp hy).1
    omega
  have h := L.removed_closed_bound F C W (L.closed_perm F x) hc (by omega)
  rw [hC] at h
  change L.edges2 W+(L.deg F x : Int)*((L.deg F x : Int)+1)≤L.edges2 F
  push_cast at h
  rw [show (L.deg F x : Int)+1-1=L.deg F x by omega,Int.mul_comm] at h
  omega

end

section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_floor5_35_36_of_max29 (F : List (Fin 50)) (hn : F.Nodup)
    {n : Nat} (hF : F.length=n) (hnn : n=35 ∨ n=36)
    (hBnd : (colorGraph c hs i).Bound F 5)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False)
    (h4max : ∀ W : List (Fin 50),W⊆F → W.Nodup → (colorGraph c hs i).Bound W 4 → W.length≤29) :
    (if n=35 then 244 else 268)≤(colorGraph c hs i).edges2 F := by
  let L := G
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF; omega)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 4 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv))
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = n at hlen
  have hsize := h4max W hWF hWn hWb
  have hav := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hav
  rw [hF] at hav
  have heven := L.edges2_even F
  have h29 (hL : W.length=29) : 226≤L.edges2 W :=
    colour_floor4_29 hs hb i W hWn hL hWb hNoW
  have h28 (hL : W.length=28) : 200≤L.edges2 W :=
    colour_floor4_28 hs hb i W hWn hL hWb hNoW
  apply Classical.byContradiction
  intro he
  rcases hnn with rfl|rfl
  · have he' : L.edges2 F≤242 := by change ¬244≤L.edges2 F at he; omega
    by_cases h5 : L.deg F x=5
    · have hcut := minimum_removal L F x hn hx hmin
      rw [h5] at hcut
      have hh := h29 (by omega)
      change L.edges2 W+(5:Int)*(5+1)≤L.edges2 F at hcut
      omega
    · have h6 : L.deg F x=6 := by omega
      have hcut := star6_cost_of_no7 L F x hn hx h6
        (fun y hy => by have h := hmin y hy; omega) hNo
      have hh := h28 (by omega)
      change L.edges2 W+44≤L.edges2 F at hcut
      omega
  · have he' : L.edges2 F≤266 := by change ¬268≤L.edges2 F at he; omega
    by_cases h6 : L.deg F x=6
    · have hcut := star6_cost_of_no7 L F x hn hx h6
        (fun y hy => by have h := hmin y hy; omega) hNo
      have hh := h29 (by omega)
      change L.edges2 W+44≤L.edges2 F at hcut
      omega
    · have h7 : L.deg F x=7 := by omega
      have hcut := star7_cost_of_cap L F x hn hx h7
        (fun y hy => by have h := hmin y hy; omega)
        (fun Q _ hQn hQL => colour_cap8 hs hb i Q hQn hQL)
      have hh := h28 (by omega)
      change L.edges2 W+68≤L.edges2 F at hcut
      omega


include hb in
theorem colour_floor6_43_of_input_floors (F : List (Fin 50)) (hn : F.Nodup) (hF : F.length=43)
    (hBnd : (colorGraph c hs i).Bound F 6)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False)
    (h4max : ∀ W : List (Fin 50),W⊆F → W.Nodup → (colorGraph c hs i).Bound W 4 → W.length≤29)
    (h5max : ∀ W : List (Fin 50),W⊆F → W.Nodup → (colorGraph c hs i).Bound W 5 → W.length≤39)
    (h5floor : ∀ W : List (Fin 50),W⊆F → W.Nodup → (colorGraph c hs i).Bound W 5 →
      (286≤(colorGraph c hs i).edges2 W ∨ W.length≠37) ∧
      (306≤(colorGraph c hs i).edges2 W ∨ W.length≠38) ∧
      (352≤(colorGraph c hs i).edges2 W ∨ W.length≠39)) :
    312≤(colorGraph c hs i).edges2 F := by
  let L := G
  apply Classical.byContradiction
  intro he
  change ¬312≤L.edges2 F at he
  have heven := L.edges2_even F
  have he' : L.edges2 F≤310 := by omega
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hF)
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 5 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hNoW : ∀ Q : List (Fin 50),Q⊆W → Clique L Q → Q.length=7 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv))
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx,hF] at hlen
  change L.deg F x + 1 + W.length = 43 at hlen
  have hsize := h5max W hWF hWn hWb
  have hav := L.cross_ge_of_deg F F (L.deg F x) hmin
  change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hav
  rw [hF] at hav
  have h4W : ∀ J : List (Fin 50),J⊆W → J.Nodup → L.Bound J 4 → J.length≤29 :=
    fun J hj hJn hJb => h4max J (fun _ h => hWF (hj h)) hJn hJb
  have hd : L.deg F x=3 ∨ L.deg F x=4 ∨ L.deg F x=5 ∨ L.deg F x=6 ∨ L.deg F x=7 := by omega
  rcases hd with h3|h4|h5|h6|h7
  · have hh := ((h5floor W hWF hWn hWb).2.2).resolve_right (by omega)
    have hcut := minimum_removal L F x hn hx hmin
    rw [h3] at hcut
    change L.edges2 W+(3:Int)*(3+1)≤L.edges2 F at hcut
    change 352≤L.edges2 W at hh
    omega
  · have hh := ((h5floor W hWF hWn hWb).2.1).resolve_right (by omega)
    have hcut := minimum_removal L F x hn hx hmin
    rw [h4] at hcut
    change L.edges2 W+(4:Int)*(4+1)≤L.edges2 F at hcut
    change 306≤L.edges2 W at hh
    omega
  · have hh := ((h5floor W hWF hWn hWb).1).resolve_right (by omega)
    have hcut := minimum_removal L F x hn hx hmin
    rw [h5] at hcut
    change L.edges2 W+(5:Int)*(5+1)≤L.edges2 F at hcut
    change 286≤L.edges2 W at hh
    omega
  · have hv : W.length=36 := by omega
    have hh := colour_floor5_35_36_of_max29 hs hb i W hWn hv (Or.inr rfl) hWb hNoW h4W
    have hcut := star6_cost_of_no7 L F x hn hx h6
      (fun y hy => by have h := hmin y hy; omega) hNo
    change 268≤L.edges2 W at hh
    change L.edges2 W+44≤L.edges2 F at hcut
    omega
  · have hv : W.length=35 := by omega
    have hh := colour_floor5_35_36_of_max29 hs hb i W hWn hv (Or.inl rfl) hWb hNoW h4W
    have hcut := star7_cost_of_cap L F x hn hx h7
      (fun y hy => by have h := hmin y hy; omega)
      (fun Q _ hQn hQL => colour_cap8 hs hb i Q hQn hQL)
    change 244≤L.edges2 W at hh
    change L.edges2 W+68≤L.edges2 F at hcut
    omega

end Colour
#print axioms colour_floor5_35_36_of_max29
#print axioms colour_floor6_43_of_input_floors
end EG617R7Light
