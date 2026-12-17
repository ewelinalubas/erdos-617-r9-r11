import Erdos617_R13_R16_Etap77
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section DVMisc
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem cross_mono_left {A B W : List V} (ha : A.Nodup) (hb : B.Nodup) (hS : A⊆B) :
    L.cross A W≤L.cross B W := by
  have hh := L.cross_perm_left (diff_perm hb ha hS) W
  rw [L.cross_append_left] at hh
  have hn := L.cross_nonneg (diff B A) W
  omega

omit [DecidableEq V] in
theorem packed_degree_eq {Q : List (List V)} (x : V)
    (h : ∀ A∈Q,L.deg A x=1) : L.deg Q.flatten x=Q.length := by
  induction Q with
  | nil => simp [Graph.deg]
  | cons A Q ih =>
    have hA := h A (by simp)
    have hQ := ih (fun B hB=>h B (List.mem_cons_of_mem _ hB))
    have hh := EG617Regular.deg_split L (List.Perm.refl (A++Q.flatten)) x
    change L.deg (A::Q).flatten x=L.deg A x+L.deg Q.flatten x at hh
    simp only [List.length_cons]
    omega

end DVMisc

section DVArithmetic
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing12_large_ind_edges2 {S R I : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hSL : S.length=145) (hQ : Packing12 G S R Q) (hIR : I⊆R)
    (a : Nat) (hI : (colorGraph c hs i).Alpha R a) (hi : (colorGraph c hs i).Ind I)
    (hIL : I.length=a) (ha : 12-Q.length<a) (k0 : Nat) :
    let p : Int := Q.length
    let s : Int := 12-Q.length
    let m : Int := if a=13-Q.length then p-1 else 12
    132*p+m*p*(p-1)+2*(p*a)+2*((R.length : Int)-a)*((a : Int)-s+1)+
      2*(k0 : Int)*((R.length : Int)-a)-(k0 : Int)*((k0 : Int)+1)*a≤
        (colorGraph c hs i).edges2 S := by
  let L := G
  let s := 12-Q.length
  let k := 13-Q.length
  let m : Int := if a=k then (Q.length : Int)-1 else 12
  let T := diff R I
  let U := Q.flatten
  have hN := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have hlen := packing12_length L hQ
  have hp : Q.length≤12 := by omega
  have hsI : k=s+1 := by dsimp [k,s]; omega
  have hka : k≤a := by dsimp [k,s] at *; omega
  have haBound : a≤12 := by
    have hh := balanced_bounds hs hb i S I (fun _ hx=>hQ.1.subset (List.mem_append_left _ (hIR hx))) hi
    omega
  have hsCast : (s : Int)=(12 : Int)-Q.length := by omega
  have hTlen := diff_len hN.1 hi.1 hIR
  change T.length+I.length=R.length at hTlen
  have hTn : T.Nodup := diff_nodup hN.1
  have hTsub : T⊆R := diff_sub
  have hTR : T++I~R := diff_perm hN.1 hi.1 hIR
  have hTBound : L.Bound T a := L.bound_mono hI.1 hTsub
  have hScore := score_nonneg L k0 a T hTn hTBound
  unfold score at hScore
  have hDegree (J : List (Fin 145)) (hJR : J⊆R) (hJ : L.Ind J)
      (hJL : k≤J.length) (x : Fin 145) (hx : x∈J) : L.deg U x=Q.length := by
    obtain ⟨B,hBi,hBJ,hxB,hBL⟩ := ind_extend_within L hJ (by simp : [x].Nodup)
      (by simpa using hx : [x]⊆J) (show [x].length≤k by simp; omega) hJL
    exact packed_degree_eq L x (fun A hA=>
      (packing12_contacts_exact hs hb i hn hQ (fun _ hz=>hJR (hBJ hz)) hBi
        (by dsimp [k] at hBL; omega) hA).2 x (hxB (by simp)))
  have hpairs (A : List (Fin 145)) (hA : A∈Q) (B : List (Fin 145)) (hB : B∈Q)
      (hAB : A≠B) : m≤L.cross A B := by
    by_cases h : a=k
    · let F := L.outside A I
      have hSize := packing12_lists_exact hs hb i hn hQ hIR hi (by dsimp [k] at h; omega) A hA
      have hF : F⊆A := fun _ h=>(L.outside_mem.mp h).1
      have hFn : F.Nodup := (List.filter_sublist ..).nodup (hQ.2 A hA).2.1
      have hDeg (x : Fin 145) (hx : x∈F) : 1≤L.deg B x := by
        have hOne := packing12_lists_cross_exact hs hb i hn hQ hIR hi
          (by dsimp [k] at h; omega) A hA B hB hAB x hx
        have hu : L.outside B I⊆B := fun _ h=>(L.outside_mem.mp h).1
        have hBn : (L.outside B I).Nodup := (List.filter_sublist ..).nodup (hQ.2 B hB).2.1
        have hM := EG617Regular.deg_mono L hBn hu (x:=x)
        change L.deg (L.outside B I) x=1 at hOne
        omega
      have hCross := L.cross_ge_of_deg F B 1 hDeg
      have hcm := cross_mono_left L hFn (hQ.2 A hA).2.1 (W:=B) hF
      have hpos := List.length_pos_of_mem hA
      simp only [m,ite_eq_left h]
      change F.length=Q.length-1 at hSize
      omega
    · have hp' : Q.length≤11 := by
        have hcap := hi.1.length_le_of_subset hIR
        dsimp [k] at h hka
        omega
      have hh := packing12_full_cross hs hb i hn hQ hIR hi (by dsimp [k] at hka h; omega)
        hp' A hA B hB hAB
      have hLow := L.cross_ge_of_deg A B 1 (fun x hx=>Nat.le_of_eq (hh x hx).symm)
      have hLen := (hQ.2 A hA).1
      rw [hLen] at hLow
      simpa [m,h] using hLow
  have hPU := packing12_internal_cross_budget L hN.2.1 hQ.2 hpairs
  have hcontact (x : Fin 145) (hx : x∈T) : a-s+1≤L.deg I x+L.deg U x := by
    obtain ⟨hxR,hxI⟩ := mem_diff.mp hx
    let Z := L.outside I [x]
    have hZsub : Z⊆I := fun _ hz=>(L.outside_mem.mp hz).1
    have hZn : Z.Nodup := (List.filter_sublist ..).nodup hi.1
    have hxZ : x∉Z := fun hz=>(L.outside_mem.mp hz).2.1 (by simp)
    have hZcalc : Z.length+L.deg I x=I.length := by
      have h := (L.closed_perm I x).length_eq
      rw [List.length_append] at h
      have hc : L.closed I x=I.filter (L.adj x) := by
        apply List.filter_congr
        intro y hy
        have hne : y≠x := fun he=>hxI (he ▸ hy)
        simp [hne]
      rw [hc] at h
      change L.deg I x+Z.length=I.length at h
      omega
    by_cases hZ : s≤Z.length
    · let W := Z.take s
      have hW : W⊆Z := (List.take_sublist ..).subset
      have hWL : W.length=s := by simp [W,List.length_take,Nat.min_eq_left hZ]
      have hWI : W⊆I := fun _ hy=>hZsub (hW hy)
      have hWn : W.Nodup := (List.take_sublist ..).nodup hZn
      have hf : ∀ y∈W,L.adj x y=false := fun y hy=>(L.outside_mem.mp (hW hy)).2.2 x (by simp)
      have hJ : L.Ind (x::W) := L.ind_cons (ind_restrict L hi hWn hWI)
        (fun h=>hxZ (hW h)) hf
      have hJR : x::W⊆R := fun _ hz=>(List.mem_cons.mp hz).elim (fun h=>h ▸ hxR) (fun h=>hIR (hWI h))
      have hdU := hDegree (x::W) hJR hJ (by simp [hWL,hsI]) x (by simp)
      have hdI : 1≤L.deg I x := by
        by_cases hd : L.deg I x=0
        · have hh := L.ind_cons hi hxI (fun y hy=>deg_zero L hd hy)
          have hSub : x::I⊆R := fun _ hz=>(List.mem_cons.mp hz).elim (fun h=>h ▸ hxR) (fun h=>hIR h)
          have he := hI.1 _ hSub hh
          simp [hIL] at he
          omega
        · omega
      dsimp [s] at *
      omega
    · omega
  have hcIR := L.cross_ge_of_deg I U Q.length (fun x hx=>Nat.le_of_eq (hDegree I hIR hi (by omega) x hx).symm)
  have hAll := L.cross_ge_of_deg T (I++U) (a-s+1) (fun x hx=>by
    have h := hcontact x hx
    have he := EG617Regular.deg_split L (List.Perm.refl (I++U)) x
    omega)
  have hSplit := edges2_partition L hQ.1
  have hRsplit := edges2_partition L hTR
  rw [edges2_ind L hi] at hRsplit
  have hUcross := L.cross_perm_left hTR U
  rw [L.cross_append_left] at hUcross
  rw [L.cross_sym T (I++U),L.cross_append_left,L.cross_sym I T,L.cross_sym U T] at hAll
  change _≤L.edges2 S
  change L.edges2 S=L.edges2 R+L.edges2 U+2*L.cross R U at hSplit
  have hLenCast : (T.length : Int)=(R.length : Int)-a := by omega
  have hCoefCast : ((a-s+1 : Nat) : Int)=(a : Int)-(s : Int)+1 := by
    have hh : s≤a := by dsimp [s] at *; omega
    omega
  rw [hLenCast,hCoefCast] at hAll
  rw [hLenCast] at hScore
  rw [hIL] at hcIR
  change 132*(Q.length : Int)+m*Q.length*((Q.length : Int)-1)≤L.edges2 U at hPU
  rw [←hsCast]
  change 132*(Q.length : Int)+m*Q.length*((Q.length : Int)-1)+2*((Q.length : Int)*a)+
    2*((R.length : Int)-a)*((a : Int)-(s : Int)+1)+2*(k0 : Int)*((R.length : Int)-a)-
      (k0 : Int)*((k0 : Int)+1)*a≤L.edges2 S
  rw [Int.mul_comm (Q.length : Int) (a : Int)]
  rw [Int.mul_assoc 2 ((R.length : Int)-a) ((a : Int)-(s : Int)+1)]
  change L.edges2 R=L.edges2 T+0+2*L.cross T I at hRsplit
  omega

end DVArithmetic
#print axioms packing12_large_ind_edges2
end EG617R12Parent
