import Erdos617_R13_R16_Etap73
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section DVLists
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem clique12_available_list {Q I : List (Fin 145)} (hQ : Clique G Q)
    (hQL : Q.length=12) (hIQ : ∀ x∈I,x∉Q) :
    12≤((colorGraph c hs i).outside Q I).length+I.length := by
  let L := G
  have hd : ∀ x∈I,L.deg Q x≤1 := fun x hx=>clique12_external_at_most_one hs hb i hQ hQL (hIQ x hx)
  have he := L.cross_le_of_deg I Q 1 hd
  have hdis : ∀ x∈Q,x∉I := fun x hx hxi=>hIQ x hxi hx
  have hh := EG617R14F41.outside_shore_lower L hdis
  change (Q.length : Int)-L.cross I Q≤(L.outside Q I).length at hh
  rw [hQL] at hh
  change 12≤(L.outside Q I).length+I.length
  omega

end DVLists
#print axioms clique12_available_list

section GreedyReorder
variable {V : Type} (L : Graph V)

theorem greedy_lists_one_long {Q : List (List V)}
    (hn : Q.flatten.Nodup)
    (hcross : ∀ A∈Q,∀ B∈Q,A≠B → ∀ x∈A,L.deg B x≤1)
    (hQ : ∀ A∈Q,Q.length-1≤A.length) {E : List V} (he : E∈Q) (hE : Q.length≤E.length) :
    ∃ I : List V, L.Ind I ∧ I⊆Q.flatten ∧ I.length=Q.length := by
  classical
  let T := Q.erase E
  have hp : T++[E]~Q := by
    exact (List.perm_append_comm : T++[E]~[E]++T).trans (List.perm_cons_erase he).symm
  have hpf : T.flatten++E~Q.flatten := by
    have hh := hp.flatten
    simpa using hh
  have hN := hpf.nodup_iff.mpr hn
  have hTL := hp.length_eq
  simp only [List.length_append,List.length_singleton] at hTL
  obtain ⟨I,hI,hIS,hIL⟩ := greedy_lists_last L hN
    (fun A hA B hB => hcross A (hp.subset hA) B (hp.subset hB))
    (by omega) (fun A hA=>by have hh:=hQ A (hp.subset (List.mem_append_left _ hA)); omega)
  exact ⟨I,hI,fun _ hx=>hpf.subset (hIS hx),by omega⟩

end GreedyReorder

section DVSaturation
theorem distinct_flatten_shores {V : Type} {Qs : List (List V)}
    (hn : Qs.flatten.Nodup) {A B : List V} (ha : A∈Qs) (hb : B∈Qs) (hab : A≠B)
    {x : V} (hx : x∈A) (hy : x∈B) : False := by
  induction Qs with
  | nil => simp at ha
  | cons T Ts ih =>
    have h := List.nodup_append.mp (show (T++Ts.flatten).Nodup from hn)
    rcases List.mem_cons.mp ha with hEqA|hAt <;> rcases List.mem_cons.mp hb with hEqB|hBt
    · exact hab (hEqA.trans hEqB.symm)
    · exact h.2.2 x (hEqA ▸ hx) x (List.mem_flatten_of_mem hBt hy) rfl
    · exact h.2.2 x (hEqB ▸ hy) x (List.mem_flatten_of_mem hAt hx) rfl
    · exact ih h.2.1 hAt hBt

variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing12_lists_exact {S R I : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hQ : Packing12 G S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=13) :
    ∀ A∈Q, ((colorGraph c hs i).outside A I).length=Q.length-1 := by
  let L := G
  let f (A : List (Fin 145)) := L.outside A I
  let T := Q.map f
  have hN := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have fsubset (A : List (Fin 145)) : f A⊆A := fun _ h=>(L.outside_mem.mp h).1
  have hdis (A : List (Fin 145)) (hA : A∈Q) (x : Fin 145) (hx : x∈I) : x∉A :=
    fun h => hN.2.2 x (hIR hx) x (List.mem_flatten_of_mem hA h) rfl
  have hlow (A : List (Fin 145)) (hA : A∈Q) : Q.length-1≤(f A).length := by
    obtain ⟨hl,ha⟩:=hQ.2 A hA
    have hh := clique12_available_list hs hb i ha hl (hdis A hA)
    change 12≤(f A).length+I.length at hh
    omega
  have hsub (X : List (List (Fin 145))) : (X.map f).flatten<+X.flatten := by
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
    have hd := clique12_external_at_most_one hs hb i hc hl hxW
    have hN' : (f W).Nodup := (List.filter_sublist ..).nodup hc.1
    exact Nat.le_trans (EG617Regular.deg_mono L hN' (fsubset W)) hd
  have hTlow (A : List (Fin 145)) (hA : A∈T) : T.length-1≤A.length := by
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
#print axioms packing12_lists_exact
end EG617R12Parent
