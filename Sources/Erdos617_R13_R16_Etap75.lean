import Erdos617_R13_R16_Etap74
namespace EG617R12Parent
open List EG617Core EG617Local EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section DVContacts
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem packing12_contacts_exact {S R I : List (Fin 145)} {Q : List (List (Fin 145))}
    (hn : S.Nodup) (hQ : Packing12 G S R Q) (hIR : I⊆R)
    (hI : (colorGraph c hs i).Ind I) (hIL : I.length+Q.length=13)
    {A : List (Fin 145)} (hA : A∈Q) :
    (colorGraph c hs i).cross I A=I.length ∧
      ∀ x∈I,(colorGraph c hs i).deg A x=1 := by
  let L := G
  have hn' := List.nodup_append.mp (hQ.1.nodup_iff.mpr hn)
  have hAi : ∀ x∈I,x∉A := fun x hx hxa=>hn'.2.2 x (hIR hx) x (List.mem_flatten_of_mem hA hxa) rfl
  have hAd : ∀ a∈A,a∉I := fun a ha hi=>hAi a hi ha
  have ⟨hl,ha⟩:=hQ.2 A hA
  have hBound (x : Fin 145) (hx : x∈I) : L.deg A x≤1 :=
    clique12_external_at_most_one hs hb i ha hl (hAi x hx)
  have hU := L.cross_le_of_deg I A 1 hBound
  have hLo := EG617R14F41.outside_shore_lower L hAd
  have hExact := packing12_lists_exact hs hb i hn hQ hIR hI hIL A hA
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
#print axioms packing12_contacts_exact
end EG617R12Parent
