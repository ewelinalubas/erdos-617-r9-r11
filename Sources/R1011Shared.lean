import Erdos617_R13_R16_Etap78

/-! Common graph interface for #617, r = 10 and 11. The graph conventions are
    those of Etap 2. Generic packing lemmas are ports of Etap 72, and no r=12
    bound or certified graph enumeration is used. -/
namespace EG617SmallShared
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option autoImplicit false
set_option maxHeartbeats 0

def Tur {V : Type} (L : Graph V) (r : Nat) (S : List V) : Prop :=
  ∀ W : List V, W ⊆ S → W.Nodup → ∀ k : Nat,
    L.edges2 W ≤ (W.length : Int)*((W.length : Int)-1) -
      ((r-1 : Nat) : Int)*(2*(k : Int)*W.length - (k : Int)*(k+1)*r)

def Bud {V : Type} (L : Graph V) (r : Nat) (S : List V) : Prop :=
  L.edges2 S ≤ (r : Int)*((r : Int)*r+1)

def NoClique {V : Type} (L : Graph V) (r : Nat) (S : List V) : Prop :=
  ∀ A : List V, A⊆S → Clique L A → A.length=r → False

def S4 {V : Type} (L : Graph V) (r : Nat) (S : List V) (b p : Nat) : Int :=
  L.edges2 S-(4*(r : Int)-6)*S.length+((r : Int)-1)*(3*(r : Int)-4)*b+(2*(r : Int)-4)*p

theorem tur_mono {V : Type} {L : Graph V} {r : Nat} {S R : List V}
    (h : Tur L r S) (hRS : R⊆S) : Tur L r R := fun W hW => h W (fun _ x => hRS (hW x))

theorem balanced_tur {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
    (S : List (Fin (r*r+1))) : Tur (colorGraph c hs i) r S :=
  fun _ _ hN k => color_tur_cap_general hs hb i hN k

section Pack
variable {V : Type} [DecidableEq V] (L : Graph V)
variable {r : Nat}

def Packing (r : Nat) (S R : List V) (Q : List (List V)) : Prop :=
  R++Q.flatten~S ∧ ∀ T∈Q, T.length=r ∧ Clique L T

omit [DecidableEq V] in
theorem packing_length {S R : List V} {Q : List (List V)} (h : Packing L r S R Q) :
    R.length+r*Q.length=S.length := by
  have hh := h.1.length_eq
  have hp : Q.flatten.length=r*Q.length := by
    have hc := h.2
    clear h hh
    induction Q with
    | nil => simp
    | cons A B ih =>
      have hA := (hc A (by simp)).1
      have hB := ih (fun T ht=>hc T (List.mem_cons_of_mem _ ht))
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      rw [hA, hB, Nat.mul_succ]
      omega
  rw [List.length_append,hp] at hh
  exact hh

theorem packing_edge_budget {S R : List V} {Q : List (List V)} (h : Packing L r S R Q) :
    L.edges2 R+((r : Int)*((r : Int)-1))*Q.length≤L.edges2 S := by
  have hp : ((r : Int)*((r : Int)-1))*(Q.length : Int)≤L.edges2 Q.flatten := by
    have hc := h.2
    clear h
    induction Q with
    | nil => simp [Graph.edges2,Graph.cross]
    | cons A B ih =>
      obtain ⟨hl,ha⟩ := hc A (by simp)
      have hB := ih (fun T ht=>hc T (List.mem_cons_of_mem _ ht))
      have hf := clique_edge_formula L ha
      rw [hl] at hf
      have hE := edges2_partition L (List.Perm.refl (A++B.flatten))
      have hX := L.cross_nonneg A B.flatten
      change L.edges2 (A::B).flatten=L.edges2 A+L.edges2 B.flatten+2*L.cross A B.flatten at hE
      simp only [List.length_cons] at *
      rw [Int.natCast_succ, Int.mul_add]
      omega
  have hE := edges2_partition L h.1
  have hC := L.cross_nonneg R Q.flatten
  omega

omit [DecidableEq V] in
theorem packing_max_aux {S : List V} {k : Nat}
    (hBound : ∀ R (Q : List (List V)), Packing L r S R Q → Q.length≤k) :
    ∃ (R : List V) (Q : List (List V)), Packing L r S R Q ∧
      ∀ U (T : List (List V)), Packing L r S U T → T.length≤Q.length := by
  induction k with
  | zero =>
    exact ⟨S,[],⟨by simp,by simp⟩,fun U T hT=>by simpa using hBound U T hT⟩
  | succ k ih =>
    by_cases h : ∃ (R : List V) (Q : List (List V)), Packing L r S R Q ∧ Q.length=k+1
    · obtain ⟨R,Q,hQ,hQL⟩:=h
      exact ⟨R,Q,hQ,fun U T hT=>by rw [hQL]; exact hBound U T hT⟩
    · exact ih (fun R Q hQ=>by
        have h1 := hBound R Q hQ
        have h2 : Q.length≠k+1 := fun he=>h ⟨R,Q,hQ,he⟩
        omega)

omit [DecidableEq V] in
theorem packing_max_exists (hr : 0<r) (S : List V) :
    ∃ (R : List V) (Q : List (List V)), Packing L r S R Q ∧
      ∀ U (T : List (List V)), Packing L r S U T → T.length≤Q.length := by
  apply packing_max_aux L (k:=S.length/r)
  intro R Q h
  have hh := packing_length L h
  apply (Nat.le_div_iff_mul_le hr).2
  rw [Nat.mul_comm]
  omega

theorem packing_max_remainder_no_clique {S R : List V} {Q : List (List V)}
    (hn : S.Nodup) (h : Packing L r S R Q)
    (hmax : ∀ U (T : List (List V)), Packing L r S U T → T.length≤Q.length) :
    ∀ A : List V, A⊆R → Clique L A → A.length=r → False := by
  intro A hAR hA hAL
  have hRn := (List.nodup_append.mp (h.1.nodup_iff.mpr hn)).1
  have hd := diff_perm hRn hA.1 hAR
  have he : Packing L r S (diff R A) (A::Q) := by
    refine ⟨?_,?_⟩
    · change diff R A++(A++Q.flatten)~S
      rw [←List.append_assoc]
      exact (hd.append_right _).trans h.1
    · intro T ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨hAL,hA⟩
      · exact h.2 T ht
  have hh := hmax _ _ he
  simp at hh
  omega

end Pack


section Entry
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c)
local notation "S" => List.finRange (r*r+1)

include hb in
/-- This is unconditional; DV's bound on the independence of the remainder
    is deliberately not in this conclusion. -/
theorem balanced_rare_packing (hr : 0 < r) :
    ∃ (i : Fin r) (R : List (Fin (r*r+1))) (Q : List (List (Fin (r*r+1)))),
      let G := colorGraph c hs i
      Bud G r S ∧ G.Bound S r ∧ Tur G r S ∧
      Packing G r S R Q ∧
      (∀ U T, Packing G r S U T → T.length≤Q.length) ∧
      R⊆S ∧ R.Nodup ∧ Tur G r R ∧ NoClique G r R ∧
      R.length+r*Q.length=r*r+1 := by
  obtain ⟨i,hi⟩ := rare_color hr c hs
  let G := colorGraph c hs i
  obtain ⟨R,Q,hQ,hmax⟩ := packing_max_exists G hr S
  have hn := List.nodup_finRange (r*r+1)
  have hR : R⊆S := fun _ hx => hQ.1.subset (List.mem_append_left _ hx)
  exact ⟨i,R,Q,hi,balanced_bounds hs hb i S,balanced_tur hs hb i S,hQ,hmax,hR,
    (List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)).1,
    tur_mono (balanced_tur hs hb i S) hR, packing_max_remainder_no_clique G hn hQ hmax,
    (by simpa using packing_length G hQ)⟩

end Entry

section CliqueVisibility
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem clique_external_at_most_one {Q : List (Fin (r*r+1))} (hQ : Clique G Q)
    (hQL : Q.length=r) {x : Fin (r*r+1)} (hx : x∉Q) :
    (colorGraph c hs i).deg Q x≤1 := by
  let L := G
  have hn : (x::Q).Nodup := List.nodup_cons.mpr ⟨hx,hQ.1⟩
  have hh := color_tur_cap_general hs hb i hn 1
  change L.edges2 (x::Q)≤_ at hh
  simp only [List.length_cons,hQL,Int.natCast_succ] at hh
  have he := edges2_partition L (List.Perm.refl ([x]++Q))
  rw [edges2_ind L (L.ind_single x),clique_edge_formula L hQ,hQL] at he
  rw [L.cross_cons,L.cross_nil_left] at he
  change L.edges2 (x::Q)=0+(r : Int)*((r : Int)-1)+2*((L.deg Q x : Int)+0) at he
  have hr : r≠0 := by have hi := i.isLt; omega
  have hrc : ((r-1 : Nat) : Int) = (r : Int)-1 := by omega
  rw [hrc] at hh
  have hcalc : ((r : Int)+1)*((r : Int)+1-1) - ((r : Int)-1)*(2*1*((r : Int)+1)-1*(1+1)*r) =
      (r : Int)*((r : Int)-1)+2 := by grind
  simp only [Int.natCast_zero, Int.zero_add] at hh
  rw [hcalc] at hh
  change L.deg Q x≤1
  omega
end CliqueVisibility

open EG617R12Parent
section DVLists
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem clique_available_list {Q I : List (Fin (r*r+1))} (hQ : Clique G Q)
    (hQL : Q.length=r) (hIQ : ∀ x∈I,x∉Q) :
    r≤((colorGraph c hs i).outside Q I).length+I.length := by
  let L := G
  have hd : ∀ x∈I,L.deg Q x≤1 := fun x hx=>clique_external_at_most_one hs hb i hQ hQL (hIQ x hx)
  have he := L.cross_le_of_deg I Q 1 hd
  have hdis : ∀ x∈Q,x∉I := fun x hx hxi=>hIQ x hxi hx
  have hh := EG617R14F41.outside_shore_lower L hdis
  change (Q.length : Int)-L.cross I Q≤(L.outside Q I).length at hh
  rw [hQL] at hh
  change r≤(L.outside Q I).length+I.length
  omega

end DVLists
section DVSaturation
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing_lists_exact {S R I : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hn : S.Nodup) (hQ : Packing G r S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=r+1) :
    ∀ A∈Q, ((colorGraph c hs i).outside A I).length=Q.length-1 := by
  let L := G
  let f (A : List (Fin (r*r+1))) := L.outside A I
  let T := Q.map f
  have hN := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have fsubset (A : List (Fin (r*r+1))) : f A⊆A := fun _ h=>(L.outside_mem.mp h).1
  have hdis (A : List (Fin (r*r+1))) (hA : A∈Q) (x : Fin (r*r+1)) (hx : x∈I) : x∉A :=
    fun h => hN.2.2 x (hIR hx) x (List.mem_flatten_of_mem hA h) rfl
  have hlow (A : List (Fin (r*r+1))) (hA : A∈Q) : Q.length-1≤(f A).length := by
    obtain ⟨hl,ha⟩:=hQ.2 A hA
    have hh := clique_available_list hs hb i ha hl (hdis A hA)
    change r≤(f A).length+I.length at hh
    omega
  have hsub (X : List (List (Fin (r*r+1)))) : (X.map f).flatten<+X.flatten := by
    induction X with
    | nil => simp
    | cons A X ih =>
      simp only [List.map_cons,List.flatten_cons]
      exact List.filter_sublist.append ih
  have hTn : T.flatten.Nodup := (hsub Q).nodup hN.2.1
  have hTlen : T.length=Q.length := by simp [T]
  have hTcross : ∀ A∈T,∀ B∈T,A≠B → ∀ x∈A,L.deg B x≤1 := by
    intro A ha B hb' hab x hx
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨W,hw,rfl⟩ := List.mem_map.mp hb'
    have hneq : U≠W := fun h=>hab (congrArg f h)
    have hxW : x∉W := fun h=>distinct_flatten_shores hN.2.1 hu hw hneq (fsubset U hx) h
    obtain ⟨hl,hc⟩:=hQ.2 W hw
    have hd := clique_external_at_most_one hs hb i hc hl hxW
    have hN' : (f W).Nodup := (List.filter_sublist ..).nodup hc.1
    exact Nat.le_trans (EG617Regular.deg_mono L hN' (fsubset W)) hd
  have hTlow (A : List (Fin (r*r+1))) (hA : A∈T) : T.length-1≤A.length := by
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hA
    rw [hTlen]
    exact hlow B hB
  intro A hA
  change (f A).length=Q.length-1
  have hAL := hlow A hA
  by_cases h : (f A).length=Q.length-1
  · exact h
  · exfalso
    have hA' : f A∈T := List.mem_map_of_mem hA
    obtain ⟨J,hJ,hJS,hJL⟩ := greedy_lists_one_long L hTn hTcross hTlow hA' (by omega)
    have hInd := L.ind_append hI hJ (fun x hx hj=>by
      obtain ⟨B,hB,hxB⟩:=List.mem_flatten.mp (hJS hj)
      obtain ⟨U,hU,rfl⟩:=List.mem_map.mp hB
      exact hdis U hU x hx (fsubset U hxB))
      (fun x hx y hy=>by
        obtain ⟨B,hB,hyB⟩:=List.mem_flatten.mp (hJS hy)
        obtain ⟨U,_,rfl⟩:=List.mem_map.mp hB
        exact (L.outside_mem.mp hyB).2.2 x hx)
    have hIS : I++J⊆S := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hQ.1.subset (List.mem_append_left _ (hIR hx))
      · exact hQ.1.subset (List.mem_append_right _ ((hsub Q).subset (hJS hx)))
    have hh := balanced_bounds hs hb i S (I++J) hIS hInd
    rw [List.length_append,hJL,hTlen,hIL] at hh
    omega

end DVSaturation
section DVContacts
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing_contacts_exact {S R I : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hn : S.Nodup) (hQ : Packing G r S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=r+1)
    {A : List (Fin (r*r+1))} (hA : A∈Q) :
    (colorGraph c hs i).cross I A=I.length ∧
      ∀ x∈I,(colorGraph c hs i).deg A x=1 := by
  let L := G
  have hn' := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have hAi : ∀ x∈I,x∉A := fun x hx hxa=>hn'.2.2 x (hIR hx) x (List.mem_flatten_of_mem hA hxa) rfl
  have hAd : ∀ a∈A,a∉I := fun a ha hi=>hAi a hi ha
  have ⟨hl,ha⟩:=hQ.2 A hA
  have hBound (x : Fin (r*r+1)) (hx : x∈I) : L.deg A x≤1 :=
    clique_external_at_most_one hs hb i ha hl (hAi x hx)
  have hU := L.cross_le_of_deg I A 1 hBound
  have hLo := EG617R14F41.outside_shore_lower L hAd
  have hExact := packing_lists_exact hs hb i hn hQ hIR hI hIL A hA
  change (L.outside A I).length=Q.length-1 at hExact
  rw [hExact,hl] at hLo
  have hp : 0<Q.length := List.length_pos_of_mem hA
  have hCross : L.cross I A=(I.length : Int) := by omega
  refine ⟨hCross,?_⟩
  intro x hx
  let T := I.erase x
  have ht := L.cross_perm_left (List.perm_cons_erase hx) A
  rw [L.cross_cons] at ht
  change L.cross I A=(L.deg A x : Int)+L.cross T A at ht
  have hT := L.cross_le_of_deg T A 1 (fun y hy=>hBound y (List.erase_sublist.subset hy))
  have hTL : T.length=I.length-1 := List.length_erase_of_mem hx
  rw [hTL] at hT
  have hp' : 0<I.length := List.length_pos_of_mem hx
  have hxD := hBound x hx
  change L.deg A x=1
  omega

end DVContacts
section ActualDV
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing_lists_cross_exact {S R I : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hn : S.Nodup) (hQ : Packing G r S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=r+1) :
    ∀ A∈Q,∀ B∈Q,A≠B → ∀ x∈(colorGraph c hs i).outside A I,
      (colorGraph c hs i).deg ((colorGraph c hs i).outside B I) x=1 := by
  let L := G
  let f (A : List (Fin (r*r+1))) := L.outside A I
  let T := Q.map f
  have hN := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have fsubset (A : List (Fin (r*r+1))) : f A⊆A := fun _ h=>(L.outside_mem.mp h).1
  have hdis (A : List (Fin (r*r+1))) (hA : A∈Q) (x : Fin (r*r+1)) (hx : x∈I) : x∉A :=
    fun h => hN.2.2 x (hIR hx) x (List.mem_flatten_of_mem hA h) rfl
  have hlow (A : List (Fin (r*r+1))) (hA : A∈Q) : Q.length-1≤(f A).length := by
    obtain ⟨hl,ha⟩:=hQ.2 A hA
    have hh := clique_available_list hs hb i ha hl (hdis A hA)
    change r≤(f A).length+I.length at hh
    omega
  have hsub (X : List (List (Fin (r*r+1)))) : (X.map f).flatten<+X.flatten := by
    induction X with
    | nil => simp
    | cons A X ih =>
      simp only [List.map_cons,List.flatten_cons]
      exact List.filter_sublist.append ih
  have hTn : T.flatten.Nodup := (hsub Q).nodup hN.2.1
  have hTlen : T.length=Q.length := by simp [T]
  have hTcross : ∀ A∈T,∀ B∈T,A≠B → ∀ x∈A,L.deg B x≤1 := by
    intro A ha B hb' hab x hx
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨W,hw,rfl⟩ := List.mem_map.mp hb'
    have hneq : U≠W := fun h=>hab (congrArg f h)
    have hxW : x∉W := fun h=>distinct_flatten_shores hN.2.1 hu hw hneq (fsubset U hx) h
    obtain ⟨hl,hc⟩:=hQ.2 W hw
    have hd := clique_external_at_most_one hs hb i hc hl hxW
    have hN' : (f W).Nodup := (List.filter_sublist ..).nodup hc.1
    exact Nat.le_trans (EG617Regular.deg_mono L hN' (fsubset W)) hd
  have hTlow (A : List (Fin (r*r+1))) (hA : A∈T) : T.length-1≤A.length := by
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hA
    rw [hTlen]
    exact hlow B hB
  intro A hA B hB hAB x hx
  have haT : f A∈T := List.mem_map_of_mem hA
  have hbT : f B∈T := List.mem_map_of_mem hB
  have hfAB : f A≠f B := fun h=>distinct_flatten_shores hN.2.1 hA hB hAB
    (fsubset A hx) (fsubset B (h ▸ hx))
  have hhi := hTcross (f A) haT (f B) hbT hfAB x hx
  change L.deg (f B) x=1
  by_cases hxB : L.deg (f B) x=0
  · exfalso
    obtain ⟨J,hJ,hJS,hJL⟩ := greedy_lists_missing_contact L hTn hTcross hTlow haT hbT hfAB hx hxB
    have hInd := L.ind_append hI hJ (fun x hx hj=>by
      obtain ⟨B,hB,hxB⟩:=List.mem_flatten.mp (hJS hj)
      obtain ⟨U,hU,rfl⟩:=List.mem_map.mp hB
      exact hdis U hU x hx (fsubset U hxB))
      (fun x hx y hy=>by
        obtain ⟨B,hB,hyB⟩:=List.mem_flatten.mp (hJS hy)
        obtain ⟨U,_,rfl⟩:=List.mem_map.mp hB
        exact (L.outside_mem.mp hyB).2.2 x hx)
    have hIS : I++J⊆S := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hQ.1.subset (List.mem_append_left _ (hIR hx))
      · exact hQ.1.subset (List.mem_append_right _ ((hsub Q).subset (hJS hx)))
    have hh := balanced_bounds hs hb i S (I++J) hIS hInd
    rw [List.length_append,hJL,hTlen,hIL] at hh
    omega
  · omega

end ActualDV
section DVNeighbours
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing_contact_reverse {S R I : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hn : S.Nodup) (hQ : Packing G r S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=r+1)
    {A : List (Fin (r*r+1))} (hA : A∈Q) :
    ∀ x∈A,(colorGraph c hs i).deg I x≤1 := by
  let L := G
  let W := A.filter (fun x=>I.any (fun y=>L.adj y x))
  let Z := L.outside A I
  have hn' := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have hdis : ∀ x∈A,x∉I := fun x hx hxI=>hn'.2.2 x (hIR hxI) x (List.mem_flatten_of_mem hA hx) rfl
  have ⟨hl,ha⟩:=hQ.2 A hA
  have hEq : A.filter (fun x=> !I.any (fun y=>L.adj y x))=Z := by
    apply List.filter_congr
    intro x hx
    simp [hdis x hx]
  have hP : W++Z~A := by rw [←hEq]; exact List.filter_append_perm _ _
  have hWn := (List.nodup_append.mp (hP.nodup_iff.mpr ha.1)).1
  have hWL := hP.length_eq
  rw [List.length_append] at hWL
  have hZ := packing_lists_exact hs hb i hn hQ hIR hI hIL A hA
  change Z.length=Q.length-1 at hZ
  have hp := List.length_pos_of_mem hA
  have hWLe : W.length=I.length := by omega
  have hsum' := (packing_contacts_exact hs hb i hn hQ hIR hI hIL hA).1
  change L.cross I A=(I.length : Int) at hsum'
  have hsum := L.cross_perm_left hP I
  rw [L.cross_append_left,L.cross_sym A I] at hsum
  have hpos (x : Fin (r*r+1)) (hx : x∈W) : 1≤L.deg I x := by
    obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,(L.symm x y).trans hxy⟩)
  intro x hx
  by_cases hxW : x∈W
  · let T := W.erase x
    have hT := L.cross_ge_of_deg T I 1 (fun y hy=>hpos y (List.erase_sublist.subset hy))
    have htLen : T.length=W.length-1 := List.length_erase_of_mem hxW
    have ht := L.cross_perm_left (List.perm_cons_erase hxW) I
    rw [L.cross_cons] at ht
    change L.cross W I=(L.deg I x : Int)+L.cross T I at ht
    have hzn := L.cross_nonneg Z I
    have hWpos : 0<W.length := List.length_pos_of_mem hxW
    change L.deg I x≤1
    omega
  · have hnot (y : Fin (r*r+1)) (hy : y∈I) : L.adj x y=false := by
      cases hxy : L.adj x y
      · rfl
      · exact False.elim (hxW (List.mem_filter.mpr ⟨hx,List.any_eq_true.mpr ⟨y,hy,(L.symm y x).trans hxy⟩⟩))
    have h0 : L.deg I x=0 := by
      unfold Graph.deg
      rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
      intro y hy
      simp [hnot y hy]
    exact Nat.le_trans (Nat.le_of_eq h0) (by decide)

end DVNeighbours
section DVLarge
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing_full_cross {S R I : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hn : S.Nodup) (hQ : Packing G r S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : r+2≤I.length+Q.length)
    (hp : Q.length≤r-1) :
    ∀ A∈Q,∀ B∈Q,A≠B → ∀ x∈A,(colorGraph c hs i).deg B x=1 := by
  let L := G
  let k := r+1-Q.length
  have hk2 : 2≤k := by have hi := i.isLt; dsimp [k]; omega
  have hkI : k+1≤I.length := by dsimp [k]; omega
  have hRDis := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  intro A hA B hB hAB x hx
  have hRev : L.deg I x≤1 := by
    by_cases h : L.deg I x≤1
    · exact h
    · exfalso
      let F := I.filter (L.adj x)
      have hF : 2≤F.length := by change 2≤L.deg I x; omega
      let J := F.take 2
      have hJ : J.length=2 := by simp [J,List.length_take,Nat.min_eq_left hF]
      have hJS : J⊆I := fun _ hz=>(List.mem_filter.mp ((List.take_sublist ..).subset hz)).1
      have hJN : J.Nodup := (List.take_sublist ..).nodup ((List.filter_sublist ..).nodup hI.1)
      obtain ⟨D,hDi,hDI,hJD,hDL⟩ := ind_extend_within L hI hJN hJS
        (show J.length≤k by omega) (show k≤I.length by omega)
      have hOne := packing_contact_reverse hs hb i hn hQ (fun _ hz=>hIR (hDI hz)) hDi
        (by dsimp [k] at hDL; omega) hA x hx
      have hh : J⊆D.filter (L.adj x) := fun _ hz=>List.mem_filter.mpr
        ⟨hJD hz,(List.mem_filter.mp ((List.take_sublist ..).subset hz)).2⟩
      have hTwo := hJN.length_le_of_subset hh
      change J.length≤L.deg D x at hTwo
      change L.deg D x≤1 at hOne
      omega
  let Z := I.filter (fun y=> !L.adj x y)
  have hZlen : k≤Z.length := by
    have hh := (List.filter_append_perm (L.adj x) I).length_eq
    rw [List.length_append] at hh
    change L.deg I x+Z.length=I.length at hh
    omega
  let J := Z.take k
  have hJL : J.length=k := by simp [J,List.length_take,Nat.min_eq_left hZlen]
  have hJZ : J⊆Z := (List.take_sublist ..).subset
  have hJI : J⊆I := fun _ hz=>(List.mem_filter.mp (hJZ hz)).1
  have hJn : J.Nodup := (List.take_sublist ..).nodup ((List.filter_sublist ..).nodup hI.1)
  have hJin := ind_restrict L hI hJn hJI
  have hJA : x∈L.outside A J := by
    apply L.outside_mem.mpr
    refine ⟨hx,fun hxJ=>hRDis.2.2 x (hIR (hJI hxJ)) x (List.mem_flatten_of_mem hA hx) rfl,?_⟩
    intro y hy
    have hxy : L.adj x y=false := by simpa using (List.mem_filter.mp (hJZ hy)).2
    exact (L.symm y x).trans hxy
  have hEdge := packing_lists_cross_exact hs hb i hn hQ (fun _ hz=>hIR (hJI hz)) hJin
    (by dsimp [k] at hJL; omega) A hA B hB hAB x hJA
  have hsub : L.outside B J⊆B := fun _ h=>(L.outside_mem.mp h).1
  obtain ⟨hBL,hBc⟩:=hQ.2 B hB
  have hZBn : (L.outside B J).Nodup := (List.filter_sublist ..).nodup hBc.1
  have hLower := EG617Regular.deg_mono L hZBn hsub (x:=x)
  have hxB : x∉B := fun hz=>distinct_flatten_shores hRDis.2.1 hA hB hAB hx hz
  have hUpper := clique_external_at_most_one hs hb i hBc hBL hxB
  change L.deg (L.outside B J) x=1 at hEdge
  change L.deg B x≤1 at hUpper
  change L.deg B x=1
  omega

end DVLarge
section DVCliqueBudget
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem packing_internal_cross_budget (hr : 0<r) {Q : List (List V)} (hn : Q.flatten.Nodup)
    (hQ : ∀ A∈Q,A.length=r ∧ Clique L A) {m : Int}
    (hM : ∀ A∈Q,∀ B∈Q,A≠B → m≤L.cross A B) :
    ((r : Int)*((r : Int)-1))*(Q.length : Int)+m*Q.length*((Q.length : Int)-1)≤L.edges2 Q.flatten := by
  induction Q with
  | nil => simp [Graph.edges2,Graph.cross]
  | cons A Q ih =>
    have hsplit := List.nodup_append.mp (show (A++Q.flatten).Nodup from hn)
    obtain ⟨hAL,hAc⟩:=hQ A (by simp)
    have hBe := ih hsplit.2.1 (fun B hB=>hQ B (List.mem_cons_of_mem _ hB))
      (fun B hb D hd=>hM B (List.mem_cons_of_mem _ hb) D (List.mem_cons_of_mem _ hd))
    have hAn : A≠[] := by intro h; simp [h] at hAL; omega
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A hAn
    have hc (B : List V) (hb : B∈Q) : m≤L.cross A B := hM A (by simp) B (List.mem_cons_of_mem _ hb)
      (fun he=>hsplit.2.2 a ha a (List.mem_flatten_of_mem hb (he ▸ ha)) rfl)
    have hcross : ∀ T : List (List V), (∀ B∈T,m≤L.cross A B) → m*T.length≤L.cross A T.flatten := by
      intro T ht
      induction T with
      | nil => rw [L.cross_sym]; simp [Graph.cross]
      | cons B T ih =>
        have hb := ht B (by simp)
        have htail := ih (fun U hu=>ht U (List.mem_cons_of_mem _ hu))
        simp only [List.flatten_cons,List.length_cons,Int.natCast_succ]
        rw [L.cross_sym A (B++T.flatten),L.cross_append_left,L.cross_sym B A,L.cross_sym T.flatten A,Int.mul_add]
        omega
    have hce := hcross Q hc
    have he := edges2_partition L (List.Perm.refl (A++Q.flatten))
    have hA := clique_edge_formula L hAc
    rw [hAL] at hA
    change ((r : Int)*((r : Int)-1))*(Q.length : Int)+m*Q.length*((Q.length : Int)-1)≤L.edges2 Q.flatten at hBe
    simp only [List.length_cons,Int.natCast_succ,List.flatten_cons]
    have halg : ((r : Int)*((r : Int)-1))*((Q.length : Int)+1)+m*((Q.length : Int)+1)*((Q.length : Int)+1-1) =
        (((r : Int)*((r : Int)-1))*(Q.length : Int)+m*Q.length*((Q.length : Int)-1))+((r : Int)*((r : Int)-1))+2*(m*Q.length) := by grind
    rw [halg,he]
    omega

end DVCliqueBudget


section Card
variable {V : Type} {L : Graph V} {r : Nat} {S R : List V} {Q : List (List V)}

theorem packing_card_le (hr : 2≤r) (hSL : S.length=r*r+1) (hQ : Packing L r S R Q) :
    Q.length≤r ∧ R.length=r*(r-Q.length)+1 := by
  have hp := packing_length L hQ
  rw [hSL] at hp
  have hb : Q.length≤r := by
    by_cases h : Q.length≤r
    · exact h
    have hh := Nat.mul_le_mul_left r (show r+1≤Q.length by omega)
    rw [Nat.mul_succ] at hh
    omega
  have hsplit : r*(r-Q.length)+r*Q.length=r*r := by rw [←Nat.mul_add,Nat.sub_add_cancel hb]
  exact ⟨hb, by omega⟩
end Card
section DVArithmetic
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing_large_ind_edges2 {S R I : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hr : 2≤r) (hn : S.Nodup) (hSL : S.length=r*r+1) (hQ : Packing G r S R Q) (hIR : I⊆R)
    (a : Nat) (hI : (colorGraph c hs i).Alpha R a) (hi : (colorGraph c hs i).Ind I)
    (hIL : I.length=a) (ha : r-Q.length<a) (k0 : Nat) :
    let p : Int := Q.length
    let m : Int := if a=r+1-Q.length then p-1 else (r : Int)
    ((r : Int)*((r : Int)-1))*p+m*p*(p-1)+2*(p*a)+
     
      2*(k0 : Int)*(R.length : Int)-(k0 : Int)*((k0 : Int)+1)*a≤
        (colorGraph c hs i).edges2 S := by
  let L := G
  let s := r-Q.length
  let k := r+1-Q.length
  let m : Int := if a=k then (Q.length : Int)-1 else (r : Int)
  let U := Q.flatten
  have hN := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have hpos : 0<r := Nat.zero_lt_of_lt i.isLt
  have hp : Q.length≤r := (packing_card_le hr hSL hQ).1
  have hsI : k=s+1 := by dsimp [k,s]; omega
  have hka : k≤a := by dsimp [k,s] at *; omega
  have haBound : a≤r := by
    have hh := balanced_bounds hs hb i S I (fun _ hx=>hQ.1.subset (List.mem_append_left _ (hIR hx))) hi
    omega
  have hScore := score_nonneg L k0 a R hN.1 hI.1
  unfold score at hScore
  have hDegree (J : List (Fin (r*r+1))) (hJR : J⊆R) (hJ : L.Ind J)
      (hJL : k≤J.length) (x : Fin (r*r+1)) (hx : x∈J) : L.deg U x=Q.length := by
    obtain ⟨B,hBi,hBJ,hxB,hBL⟩ := ind_extend_within L hJ (by simp : [x].Nodup)
      (by simpa using hx : [x]⊆J) (show [x].length≤k by simp; omega) hJL
    exact packed_degree_eq L x (fun A hA=>
      (packing_contacts_exact hs hb i hn hQ (fun _ hz=>hJR (hBJ hz)) hBi
        (by dsimp [k] at hBL; omega) hA).2 x (hxB (by simp)))
  have hpairs (A : List (Fin (r*r+1))) (hA : A∈Q) (B : List (Fin (r*r+1))) (hB : B∈Q)
      (hAB : A≠B) : m≤L.cross A B := by
    by_cases h : a=k
    · let F := L.outside A I
      have hSize := packing_lists_exact hs hb i hn hQ hIR hi (by dsimp [k] at h; omega) A hA
      have hF : F⊆A := fun _ h=>(L.outside_mem.mp h).1
      have hFn : F.Nodup := (List.filter_sublist ..).nodup (hQ.2 A hA).2.1
      have hDeg (x : Fin (r*r+1)) (hx : x∈F) : 1≤L.deg B x := by
        have hOne := packing_lists_cross_exact hs hb i hn hQ hIR hi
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
    · have hp' : Q.length≤r-1 := by
        have hcap := hi.1.length_le_of_subset hIR
        have hRlen := (packing_card_le hr hSL hQ).2
        dsimp [k] at h hka
        by_cases hp' : Q.length = r
        · rw [hp'] at h hka hRlen
          simp [hIL] at hRlen hcap ⊢
          omega
        omega
      have hh := packing_full_cross hs hb i hn hQ hIR hi (by dsimp [k] at hka h; omega)
        hp' A hA B hB hAB
      have hLow := L.cross_ge_of_deg A B 1 (fun x hx=>Nat.le_of_eq (hh x hx).symm)
      have hLen := (hQ.2 A hA).1
      rw [hLen] at hLow
      simpa [m,h] using hLow
  have hPU := packing_internal_cross_budget L hpos hN.2.1 hQ.2 hpairs
  change _ ≤ L.edges2 U at hPU

  have hcIR := L.cross_ge_of_deg I U Q.length (fun x hx=>Nat.le_of_eq (hDegree I hIR hi (by omega) x hx).symm)
  have hcR := cross_mono_left L hi.1 hN.1 hIR (W:=U)
  have hSplit := edges2_partition L hQ.1
  rw [hIL, Int.mul_comm] at hcIR
  change L.edges2 S=L.edges2 R+L.edges2 U+2*L.cross R U at hSplit
  change ((r : Int)*((r : Int)-1))*Q.length+m*Q.length*((Q.length : Int)-1)+
    2*((Q.length : Int)*a)+2*(k0 : Int)*(R.length : Int)-(k0 : Int)*((k0 : Int)+1)*a ≤ L.edges2 S
  omega

end DVArithmetic


/-- Only small arithmetic profiles p,a are checked here, not graphs.
    The weaker graph inequality above is sufficient once FD gives p≥6. -/
def dvCost (r p a : Nat) : Int :=
  let n := r*(r-p)+1
  let k := n/a
  let m : Int := if a=r+1-p then (p : Int)-1 else (r : Int)
  (r : Int)*((r : Int)-1)*p+m*p*((p : Int)-1)+2*((p : Int)*a)+
    2*(k : Int)*(n : Int)-(k : Int)*((k : Int)+1)*a

theorem dvCost_checked :
    ([10,11].all fun r => (List.range 12).all fun p => (List.range 12).all fun a =>
      decide (6≤p ∧ p≤r ∧ r-p<a ∧ a≤r ∧ a≤r*(r-p)+1 →
        (r : Int)*((r : Int)*r+1)+8≤dvCost r p a)) = true := by
  decide +kernel

theorem dvCost_lower {r p a : Nat} (hr : r=10 ∨ r=11) (hp : 6≤p) (hpu : p≤r)
    (ha : r-p<a) (hau : a≤r) (han : a≤r*(r-p)+1) :
    (r : Int)*((r : Int)*r+1)+8≤dvCost r p a := by
  have hR : r∈([10,11] : List Nat) := by rcases hr with h|h <;> simp [h]
  have h1 := List.all_eq_true.mp dvCost_checked r hR
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 a (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h3 ⟨hp,hpu,ha,hau,han⟩

/-- DV in the two target cases, with p≥6 (the consequence of S4 on the parent).
    Does not assume S4 or the no-full-clique condition on the remainder. -/
theorem dv_bound_of_six {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c) (i : Fin r)
    {S R : List (Fin (r*r+1))} {Q : List (List (Fin (r*r+1)))}
    (hr : r=10 ∨ r=11) (hn : S.Nodup) (hSL : S.length=r*r+1)
    (hQ : Packing (colorGraph c hs i) r S R Q) (hP : 6≤Q.length)
    (hE : Bud (colorGraph c hs i) r S) : (colorGraph c hs i).Bound R (r-Q.length) := by
  let L := colorGraph c hs i
  have hr' : 2≤r := by omega
  obtain ⟨hpU, hnR⟩ := packing_card_le hr' hSL hQ
  obtain ⟨a,hal,ha⟩ := L.alpha_exists_of_bound R r (balanced_bounds hs hb i R)
  by_cases h : a≤r-Q.length
  · exact fun I hI hi=>Nat.le_trans (ha.1 I hI hi) h
  · exfalso
    obtain ⟨I,hIR,hi,hIL⟩ := ha.2
    have han := hi.1.length_le_of_subset hIR
    rw [hIL,hnR] at han
    have he := packing_large_ind_edges2 hs hb i hr' hn hSL hQ hIR a ha hi hIL
      (show r-Q.length<a by omega) (R.length/a)
    rw [hnR] at he
    change dvCost r Q.length a≤L.edges2 S at he
    have hlo := dvCost_lower hr hP hpU (show r-Q.length<a by omega) hal han
    unfold Bud at hE
    change L.edges2 S≤(r : Int)*((r : Int)*r+1) at hE
    omega

#print axioms dv_bound_of_six
#print axioms packing_large_ind_edges2
#print axioms balanced_rare_packing
#print axioms packing_edge_budget
#print axioms packing_full_cross
end EG617SmallShared

