import Erdos617_R13_R16_Etap80
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher
set_option maxHeartbeats 0

section PackProof
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

def PartialPacking12 {V : Type} (L : Graph V) (S : List V) (Q : List (List V)) : Prop :=
  Q.flatten.Nodup ∧ Q.flatten⊆S ∧ ∀ A∈Q,A.length=12 ∧ Clique L A

include hb in
theorem pack35_positive (S : List (Fin 145)) (b : Nat) (hn : S.Nodup)
    (hBnd : (colorGraph c hs i).Bound S b) :
    ∃ Q : List (List (Fin 145)), PartialPacking12 G S Q ∧
      0≤(colorGraph c hs i).edges2 S-35*(S.length : Int)+275*(b : Int)+13*(Q.length : Int) := by
  let L := G
  by_cases hem : S=[]
  · subst S
    refine ⟨[],⟨by simp,by simp,by simp⟩,?_⟩
    simp [Graph.edges2,Graph.cross]
    omega
  · obtain ⟨v,hv,hm⟩ := Graph.argmin_list (L.deg S) S hem
    let C := L.closed S v
    let F := L.outside S [v]
    have hCF : C++F~S := L.closed_perm S v
    have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
    have hCS : C⊆S := (List.filter_sublist ..).subset
    have hFS : F⊆S := fun _ hx=>(L.outside_mem.mp hx).1
    have hCL : C.length=L.deg S v+1 := L.closed_length hn hv
    have hCB : F.length<S.length := L.outside_strict (show v∈[v] by simp) (by simpa using hv)
    have hlen := hCF.length_eq
    simp only [List.length_append] at hlen
    have h1b : 1≤b := hBnd [v] (by simpa using hv) (L.ind_single v)
    have hfb : L.Bound F (b-1) := L.outside_bound hBnd (L.ind_single v) (by simpa using hv)
    have hmin (x : Fin 145) (hx : x∈C) : C.length-1≤L.deg S x := by
      have hh := hm x (hCS hx)
      omega
    have close_step (hcost : 35*(C.length : Int)-275≤L.edges2 S-L.edges2 F) :
        ∃ Q : List (List (Fin 145)), PartialPacking12 L S Q ∧
          0≤L.edges2 S-35*(S.length : Int)+275*(b : Int)+13*(Q.length : Int) := by
      obtain ⟨Q,hQ,hPos⟩ := pack35_positive F (b-1) hN.2.1 hfb
      refine ⟨Q,⟨hQ.1,fun _ hz=>hFS (hQ.2.1 hz),hQ.2.2⟩,?_⟩
      change 0≤L.edges2 F-35*(F.length : Int)+275*((b-1 : Nat) : Int)+13*(Q.length : Int) at hPos
      omega
    have clique_step {A : List (Fin 145)} (hAC : A⊆C) (hAL : A.length=12)
        (hA : Clique L A) (hcost : 35*(C.length : Int)-275-13≤L.edges2 S-L.edges2 F) :
        ∃ Q : List (List (Fin 145)), PartialPacking12 L S Q ∧
          0≤L.edges2 S-35*(S.length : Int)+275*(b : Int)+13*(Q.length : Int) := by
      obtain ⟨Q,hQ,hPos⟩ := pack35_positive F (b-1) hN.2.1 hfb
      refine ⟨A::Q,⟨List.nodup_append.mpr ⟨hA.1,hQ.1,fun x hx y hy=>hN.2.2 x (hAC hx) y (hQ.2.1 hy)⟩,?_,?_⟩,?_⟩
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun h=>hCS (hAC h)) (fun h=>hFS (hQ.2.1 h))
      · intro T ht
        exact (List.mem_cons.mp ht).elim (fun h=>h.symm ▸ ⟨hAL,hA⟩) (fun h=>hQ.2.2 T h)
      · change 0≤L.edges2 F-35*(F.length : Int)+275*((b-1 : Nat) : Int)+13*(Q.length : Int) at hPos
        simp only [List.length_cons]
        omega
    have pair_step {q d : Nat} (hShort : ShortPair L S C q)
        (hSmall : (q≤19 ∧ 11≤d) ∨ (q≤20 ∧ 12≤d)) (hD : ∀ x∈S,d≤L.deg S x) :
        ∃ Q : List (List (Fin 145)), PartialPacking12 L S Q ∧
          0≤L.edges2 S-35*(S.length : Int)+275*(b : Int)+13*(Q.length : Int) := by
      obtain ⟨x,hx,y,hy,hne,hxy,hq⟩ := hShort
      let J := [x,y]
      have hJ := ind_pair L hne hxy
      have hJS : J⊆S := by simp [J,hCS hx,hCS hy]
      let Z := L.outside S J
      let W := diff S Z
      obtain ⟨hWZ,hWn,hZn,hWS,hZS,_⟩ := deletion_indep_part L hn hJS
      change W++Z~S at hWZ
      have hWlen := hWZ.length_eq
      rw [List.length_append] at hWlen
      change W.length+Z.length=S.length at hWlen
      change S.length≤Z.length+q at hq
      have hZlt : Z.length<S.length := L.outside_strict (show x∈J by simp [J]) hJS
      have hZb : L.Bound Z (b-2) := L.outside_bound hBnd hJ hJS
      have hb2 := hBnd J hJS hJ
      change 2≤b at hb2
      have hcost : 35*(W.length : Int)-550≤L.edges2 S-L.edges2 Z := by
        apply pack35_pair_cost hs hb i hWZ hWn
        rcases hSmall with h|h
        · exact Or.inl ⟨by omega,fun x hx=>Nat.le_trans h.2 (hD x (hWS hx))⟩
        · exact Or.inr ⟨by omega,fun x hx=>Nat.le_trans h.2 (hD x (hWS hx))⟩
      obtain ⟨Q,hQ,hPos⟩ := pack35_positive Z (b-2) hZn hZb
      refine ⟨Q,⟨hQ.1,fun _ hx=>hZS (hQ.2.1 hx),hQ.2.2⟩,?_⟩
      change 0≤L.edges2 Z-35*(Z.length : Int)+275*((b-2 : Nat) : Int)+13*(Q.length : Int) at hPos
      omega
    by_cases h : C.length≤11 ∨ 14≤C.length
    · exact close_step (pack35_closed_cost hs hb i hCF hN.1 (by omega) hmin h)
    · have hq : C.length=12 ∨ C.length=13 := by omega
      by_cases hK : NoRed12 L C
      · rcases hq with h12|h13
        · have hlo : ∀ x∈S,11≤L.deg S x := fun x hx=>by have hh:=hm x hx; omega
          rcases pack35_q12 hs i hn hCF h12 (fun x hx=>hlo x (hCS hx)) hK with hC|hP
          · change _≤L.edges2 S-L.edges2 F at hC
            exact close_step (by omega)
          · exact pair_step hP (d:=11) (Or.inl ⟨by decide,by decide⟩) hlo
        · have hlo : ∀ x∈S,12≤L.deg S x := fun x hx=>by have hh:=hm x hx; omega
          rcases pack35_q13 hs hb i hn hCF h13 (fun x hx=>hlo x (hCS hx)) hK with hC|hP
          · change _≤L.edges2 S-L.edges2 F at hC
            exact close_step (by omega)
          · exact pair_step hP (d:=12) (Or.inr ⟨by decide,by decide⟩) hlo
      · have hex : ∃ A : List (Fin 145), A⊆C ∧ Clique L A ∧ A.length=12 := by
          apply Classical.byContradiction
          intro h
          exact hK (fun A hs hc hl=>h ⟨A,hs,hc,hl⟩)
        obtain ⟨A,hAC,hA,hAL⟩ := hex
        have h1 := L.removed_closed_bound S C F hCF hmin (by omega)
        have h2 := deletion_min_degree_lower L hCF hmin
        have h3 := color_tur_cap_general hs hb i hN.1 1
        change L.edges2 C≤_ at h3
        apply clique_step hAC hAL hA
        rcases hq with h12|h13
        · rw [h12] at h1 ⊢
          omega
        · rw [h13] at h2 h3 ⊢
          omega
termination_by S.length
decreasing_by
  all_goals first | exact hCB | exact hZlt

include hb in
theorem rare_color_three_cliques (S : List (Fin 145)) (hn : S.Nodup) (hS : S.length=145)
    (hE : (colorGraph c hs i).edges2 S≤1740) :
    ∃ Q : List (List (Fin 145)), PartialPacking12 G S Q ∧ 3≤Q.length := by
  obtain ⟨Q,hQ,h⟩ := pack35_positive hs hb i S 12 hn (balanced_bounds hs hb i S)
  rw [hS] at h
  exact ⟨Q,hQ,by omega⟩

end PackProof
#print axioms pack35_positive
#print axioms rare_color_three_cliques
end EG617R12Parent
