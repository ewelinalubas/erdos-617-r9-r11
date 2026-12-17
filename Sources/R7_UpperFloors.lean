import R7_Propagation
namespace EG617R7Light
open List EG617Core EG617Local

def floor4Table (n : Nat) : Nat :=
  if 32≤n then 10*n else if n=31 then 279 else if n=30 then 246 else
    if n=29 then 226 else if n=28 then 200 else 0

def floor5Table (n : Nat) : Nat :=
  if 40≤n then 8*n else if n=39 then 312 else if n=38 then 304 else if n=37 then 286 else
    if n=36 then 268 else if n=35 then 244 else 0

def starTable (d : Nat) : Nat :=
  if d=7 then 68 else if d=6 then 44 else d*(d+1)

section Colour
variable {c : Fin 50 → Fin 50 → Fin 7}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 7 c) (i : Fin 7)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_floor4_table (F : List (Fin 50)) (hn : F.Nodup)
    (hBnd : (colorGraph c hs i).Bound F 4)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    (floor4Table F.length : Int)≤(colorGraph c hs i).edges2 F := by
  let L := G
  have hnbr (x : Fin 50) (hx : x∈F) : F.length≤L.deg F x+22 := by
    let W := L.outside F [x]
    have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
    have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
    have hWb : L.Bound W 3 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
    have h3 := colour_bound_three_max21 hs hb i W hWn hWb
      (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
    have hlen := (L.closed_perm F x).length_eq
    rw [List.length_append,L.closed_length hn hx] at hlen
    change L.deg F x+1+W.length=F.length at hlen
    omega
  by_cases h32 : 32≤F.length
  · have hlow := L.cross_ge_of_deg F F 10 (fun v hv => by have h := hnbr v hv; omega)
    simp only [floor4Table,h32,ite_true]
    change (F.length : Int)*10≤L.edges2 F at hlow
    change ((10*F.length : Nat) : Int)≤L.edges2 F
    omega
  by_cases h31 : F.length=31
  · have hlow := L.cross_ge_of_deg F F 9 (fun v hv => by have h := hnbr v hv; omega)
    rw [h31]
    change 279≤L.edges2 F
    change (F.length : Int)*9≤L.edges2 F at hlow
    omega
  by_cases h30 : F.length=30
  · rw [h30]
    change 246≤L.edges2 F
    obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at h30)
    by_cases h8 : L.deg F x=8
    · let W := L.outside F [x]
      let C := L.closed F x
      have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
      have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
      have hWb : L.Bound W 3 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
      have hCL : C.length=9 := by rw [show C=L.closed F x from rfl,L.closed_length hn hx,h8]
      have hlen := (L.closed_perm F x).length_eq
      rw [List.length_append] at hlen
      change C.length+W.length=F.length at hlen
      have hWL : W.length=21 := by omega
      have hW := colour_floor3_20_21 hs hb i W hWn hWL (Or.inr rfl) hWb
        (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
      change 150≤L.edges2 W at hW
      have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
      have hCap := colour_cap7 hs hb i C hCn 1
      rw [hCL] at hCap
      change L.edges2 C≤48 at hCap
      have hCross := L.cross_ge_of_deg C F 8 (fun y hy => by
        have h := hmin y (List.mem_filter.mp hy).1
        omega)
      rw [hCL] at hCross
      have hcut := L.removed_exact F C W (L.closed_perm F x)
      change 246≤L.edges2 F
      omega
    · have h9 : 9≤L.deg F x := by have hh := hnbr x hx; omega
      have hlow := L.cross_ge_of_deg F F 9 (fun v hv => (Nat.le_trans h9 (hmin v hv)))
      change (F.length : Int)*9≤L.edges2 F at hlow
      change 246≤L.edges2 F
      omega
  by_cases h29 : F.length=29
  · rw [h29]
    change 226≤L.edges2 F
    exact colour_floor4_29 hs hb i F hn h29 hBnd hNo
  by_cases h28 : F.length=28
  · rw [h28]
    change 200≤L.edges2 F
    exact colour_floor4_28 hs hb i F hn h28 hBnd hNo
  simp only [floor4Table,h32,ite_false,h31,h30,h29,h28]
  exact L.cross_nonneg F F

include hb in
theorem colour_min_star_bound (F : List (Fin 50)) (hn : F.Nodup) {x : Fin 50}
    (hx : x∈F) (hm : ∀ y∈F,(colorGraph c hs i).deg F x≤(colorGraph c hs i).deg F y)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    (colorGraph c hs i).edges2 ((colorGraph c hs i).outside F [x])+
      (starTable ((colorGraph c hs i).deg F x) : Int)≤(colorGraph c hs i).edges2 F := by
  let L := G
  by_cases h7 : L.deg F x=7
  · have h := star7_cost_of_cap L F x hn hx h7 (by intro y hy; have hh := hm y hy; change L.deg F x≤L.deg F y at hh; omega)
      (fun Q _ hQn hQL => colour_cap8 hs hb i Q hQn hQL)
    change L.edges2 (L.outside F [x])+(starTable (L.deg F x) : Int)≤L.edges2 F
    simpa [starTable,h7] using h
  by_cases h6 : L.deg F x=6
  · have h := star6_cost_of_no7 L F x hn hx h6 (by intro y hy; have hh := hm y hy; change L.deg F x≤L.deg F y at hh; omega) hNo
    change L.edges2 (L.outside F [x])+(starTable (L.deg F x) : Int)≤L.edges2 F
    simpa [starTable,h6] using h
  have h := minimum_removal L F x hn hx hm
  change L.edges2 (L.outside F [x])+(starTable (L.deg F x) : Int)≤L.edges2 F
  simpa [starTable,h6,h7] using h


private theorem floor5_arithmetic : ∀ n : Fin 5, ∀ d : Fin 8,
    floor5Table (35+n.val)≤ floor4Table (35+n.val-d.val-1)+starTable d.val ∨
    floor5Table (35+n.val)≤d.val*(35+n.val) := by
  decide +kernel

private theorem floor5_avg : ∀ n : Fin 5, floor5Table (35+n.val)≤8*(35+n.val) := by
  decide +kernel

include hb in
theorem colour_floor5_table (F : List (Fin 50)) (hn : F.Nodup)
    (hBnd : (colorGraph c hs i).Bound F 5)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    (floor5Table F.length : Int)≤(colorGraph c hs i).edges2 F := by
  let L := G
  by_cases h35 : F.length<35
  · have hh : floor5Table F.length=0 := by
      simp [floor5Table,show ¬40≤F.length by omega,show F.length≠39 by omega,
        show F.length≠38 by omega,show F.length≠37 by omega,show F.length≠36 by omega,
        show F.length≠35 by omega]
    rw [hh]
    exact L.cross_nonneg F F
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at h35)
  have heTarget : floor5Table F.length≤8*F.length := by
    by_cases h40 : 40≤F.length
    · simp [floor5Table,h40]
    · have h := floor5_avg ⟨F.length-35,by omega⟩
      change floor5Table (35+(F.length-35))≤8*(35+(F.length-35)) at h
      simpa only [show 35+(F.length-35)=F.length by omega] using h
  by_cases h8 : 8≤L.deg F x
  · have hlow := L.cross_ge_of_deg F F 8 (fun v hv => Nat.le_trans h8 (hmin v hv))
    change (F.length : Int)*8≤L.edges2 F at hlow
    change (floor5Table F.length : Int)≤L.edges2 F
    omega
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 4 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx] at hlen
  change L.deg F x + 1 + W.length = F.length at hlen
  have h4 := colour_floor4_table hs hb i W hWn hWb
    (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
  change (floor4Table W.length : Int)≤L.edges2 W at h4
  have hc := colour_min_star_bound hs hb i F hn hx hmin hNo
  change L.edges2 W+(starTable (L.deg F x) : Int)≤L.edges2 F at hc
  change (floor5Table F.length : Int)≤L.edges2 F
  by_cases h40 : 40≤F.length
  · have hl : 32≤W.length := by omega
    simp only [floor5Table,h40,ite_true]
    simp only [floor4Table,hl,ite_true] at h4
    omega
  · have h := floor5_arithmetic ⟨F.length-35,by omega⟩ ⟨L.deg F x,by omega⟩
    change floor5Table (35+(F.length-35)) ≤
      floor4Table (35+(F.length-35)-L.deg F x-1)+starTable (L.deg F x) ∨
      floor5Table (35+(F.length-35))≤L.deg F x*(35+(F.length-35)) at h
    rw [show 35+(F.length-35)=F.length by omega,show F.length-L.deg F x-1=W.length by omega] at h
    rcases h with h|h
    · omega
    · have hlow := L.cross_ge_of_deg F F (L.deg F x) hmin
      change (F.length : Int)*(L.deg F x : Int)≤L.edges2 F at hlow
      rw [Int.mul_comm] at hlow
      exact Int.le_trans (by exact_mod_cast h) hlow

def floor6Table (n : Nat) : Nat :=
  if n=43 then 312 else if n=44 then 330 else 8*n-20

private theorem floor6_arithmetic : ∀ n : Fin 7, ∀ d : Fin 8,
    floor6Table (43+n.val)≤ floor5Table (43+n.val-d.val-1)+starTable d.val := by
  decide +kernel

private theorem floor6_avg : ∀ n : Fin 7, floor6Table (43+n.val)≤8*(43+n.val) := by
  decide +kernel

include hb in
theorem colour_floor6_table (F : List (Fin 50)) (hn : F.Nodup)
    (hlo : 43≤F.length) (hhi : F.length≤49)
    (hBnd : (colorGraph c hs i).Bound F 6)
    (hNo : ∀ Q : List (Fin 50),Q⊆F → Clique G Q → Q.length=7 → False) :
    (floor6Table F.length : Int)≤(colorGraph c hs i).edges2 F := by
  let L := G
  have hF : 43+(F.length-43)=F.length := by omega
  let n : Fin 7 := ⟨F.length-43,by omega⟩
  have heTarget := floor6_avg n
  change floor6Table (43+(F.length-43))≤8*(43+(F.length-43)) at heTarget
  rw [hF] at heTarget
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (L.deg F) F (by intro h; simp [h] at hlo)
  by_cases h8 : 8≤L.deg F x
  · have hlow := L.cross_ge_of_deg F F 8 (fun v hv => Nat.le_trans h8 (hmin v hv))
    change (F.length : Int)*8≤L.edges2 F at hlow
    change (floor6Table F.length : Int)≤L.edges2 F
    omega
  let W := L.outside F [x]
  have hWF : W⊆F := fun u hu => (L.outside_mem.mp hu).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWb : L.Bound W 5 := L.outside_bound hBnd (L.ind_single x) (by simpa using hx)
  have hlen := (L.closed_perm F x).length_eq
  rw [List.length_append,L.closed_length hn hx] at hlen
  change L.deg F x + 1 + W.length = F.length at hlen
  have h5 := colour_floor5_table hs hb i W hWn hWb
    (fun Q hQ => hNo Q (fun _ hv => hWF (hQ hv)))
  change (floor5Table W.length : Int)≤L.edges2 W at h5
  have hc := colour_min_star_bound hs hb i F hn hx hmin hNo
  change L.edges2 W+(starTable (L.deg F x) : Int)≤L.edges2 F at hc
  have h := floor6_arithmetic n ⟨L.deg F x,by omega⟩
  change floor6Table (43+(F.length-43)) ≤
    floor5Table (43+(F.length-43)-L.deg F x-1)+starTable (L.deg F x) at h
  rw [hF,show F.length-L.deg F x-1=W.length by omega] at h
  change (floor6Table F.length : Int)≤L.edges2 F
  omega

end Colour
#print axioms colour_floor4_table
#print axioms colour_floor5_table
#print axioms colour_floor6_table
end EG617R7Light
