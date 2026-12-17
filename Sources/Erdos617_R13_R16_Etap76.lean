import Erdos617_R13_R16_Etap75
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section MissingContact
variable {V : Type} (L : Graph V)

theorem greedy_lists_missing_contact {Q : List (List V)}
    (hn : Q.flatten.Nodup)
    (hcross : ∀ A∈Q,∀ B∈Q,A≠B → ∀ x∈A,L.deg B x≤1)
    (hQ : ∀ A∈Q,Q.length-1≤A.length) {A B : List V} (ha : A∈Q) (hb : B∈Q)
    (hab : A≠B) {x : V} (hx : x∈A) (hxB : L.deg B x=0) :
    ∃ I : List V, L.Ind I ∧ I⊆Q.flatten ∧ I.length=Q.length := by
  classical
  let T := Q.erase A
  let f (D : List V) := D.filter (fun y=> !L.adj x y)
  let Ts := T.map f
  have hp : Q~A::T := List.perm_cons_erase ha
  have hpF : Q.flatten~A++T.flatten := hp.flatten
  have hpL := hp.length_eq
  change Q.length=T.length+1 at hpL
  have hN := List.nodup_append.mp (hpF.nodup_iff.mp hn)
  have hsub {D : List V} (hd : D∈T) : D∈Q := hp.symm.subset (List.mem_cons_of_mem _ hd)
  have hApart : x∉T.flatten := fun h=>hN.2.2 x hx x h rfl
  have hFiltered (W : List (List V)) : (W.map f).flatten<+W.flatten := by
    induction W with
    | nil => simp
    | cons D W ih =>
      simp only [List.map_cons,List.flatten_cons]
      exact List.filter_sublist.append ih
  have hTsn : Ts.flatten.Nodup := (hFiltered T).nodup hN.2.1
  have hTsl : Ts.length=T.length := by simp [Ts]
  have hSub (D : List V) : f D⊆D := (List.filter_sublist ..).subset
  have hTcross : ∀ P∈Ts,∀ W∈Ts,P≠W → ∀ y∈P,L.deg W y≤1 := by
    intro P hP W hW he y hy
    obtain ⟨P',hP',rfl⟩:=List.mem_map.mp hP
    obtain ⟨W',hW',rfl⟩:=List.mem_map.mp hW
    have hh := hcross P' (hsub hP') W' (hsub hW') (fun hg=>he (congrArg f hg)) y (hSub P' hy)
    have hWn := (List.sublist_flatten_of_mem (List.mem_map_of_mem hW' : f W'∈Ts)).nodup hTsn
    exact Nat.le_trans (EG617Regular.deg_mono L hWn (hSub W')) hh
  have hlen (D : List V) : L.deg D x+(f D).length=D.length := by
    have h := (List.filter_append_perm (L.adj x) D).length_eq
    simpa only [List.length_append,Graph.deg,f] using h
  have hTq : ∀ D∈Ts,Ts.length-1≤D.length := by
    intro D hD
    obtain ⟨D',hD',rfl⟩ := List.mem_map.mp hD
    have hne : A≠D' := fun h=>hApart (List.mem_flatten_of_mem hD' (h ▸ hx))
    have hg := hcross A ha D' (hsub hD') hne x hx
    have hDsize := hQ D' (hsub hD')
    have hlenD := hlen D'
    omega
  have hBT : B∈T := List.mem_erase_of_ne (Ne.symm hab) |>.mpr hb
  have hBTs : f B∈Ts := List.mem_map_of_mem hBT
  have hBl : Ts.length≤(f B).length := by
    have hh := hQ B hb
    have he := hlen B
    omega
  obtain ⟨I,hI,hIt,hIL⟩:=greedy_lists_one_long L hTsn hTcross hTq hBTs hBl
  have hxI : x∉I := fun hy=>hApart ((hFiltered T).subset (hIt hy))
  have hxy (y : V) (hy : y∈I) : L.adj x y=false := by
    obtain ⟨D,hD,hy'⟩:=List.mem_flatten.mp (hIt hy)
    obtain ⟨D',_,rfl⟩:=List.mem_map.mp hD
    simpa using (List.mem_filter.mp hy').2
  refine ⟨x::I,L.ind_cons hI hxI hxy,?_,?_⟩
  · intro y hy
    apply hpF.symm.subset
    rcases List.mem_cons.mp hy with rfl|hy
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ ((hFiltered T).subset (hIt hy))
  · simp only [List.length_cons]
    omega

end MissingContact
#print axioms greedy_lists_missing_contact
section ActualDV
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing12_lists_cross_exact {S R I : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hQ : Packing12 G S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=13) :
    ∀ A∈Q,∀ B∈Q,A≠B → ∀ x∈(colorGraph c hs i).outside A I,
      (colorGraph c hs i).deg ((colorGraph c hs i).outside B I) x=1 := by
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
#print axioms packing12_lists_cross_exact
end EG617R12Parent
