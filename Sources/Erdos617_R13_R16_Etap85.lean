import Erdos617_R13_R16_Etap84
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues EG617R12Local EG617R15Sharp EG617Higher EG617H66 EG617R14F41 EG617R14F27
set_option maxHeartbeats 0

section FD13Saturation
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem fd_two_pairs_saturated {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=13) {q : Nat} (hFL : F.length=q+11)
    (hmin : ∀ x∈C,12≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q)
    (hEQ : L.edges2 R-L.edges2 F=192) :
    let U := [a,b,c,d]
    let W := diff C U
    L.cross [a,b] [c,d]=2 ∧
    ((L.adj a c=false ∧ L.adj b d=false) ∨ (L.adj a d=false ∧ L.adj b c=false)) ∧
    L.cross [a,b] F=11 ∧ L.cross [c,d] F=11 ∧
    L.outside C [a,b]=[] ∧ L.outside C [c,d]=[] ∧
    (∀ x∈W,L.deg R x=12) ∧ Clique L W := by
  let A := [a,b]
  let B := [c,d]
  let U := A++B
  have hUC : U⊆C := hU
  have hUn : U.Nodup := hN
  have hAs : A⊆C := fun _ hz => hUC (List.mem_append_left _ hz)
  have hBs : B⊆C := fun _ hz => hUC (List.mem_append_right _ hz)
  have nad : a≠b ∧ c≠d := by simp at hN; grind
  have hAb := hout a (hAs (by simp [A])) b (hAs (by simp [A])) nad.1 hab
  have hBb := hout c (hBs (by simp [B])) d (hBs (by simp [B])) nad.2 hcd
  have hnCF := hCF.nodup_iff.mpr hR
  have hnC := (List.nodup_append.mp hnCF).1
  have hnUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,(List.nodup_append.mp hnCF).2.1,
      fun x hx y hy => (List.nodup_append.mp hnCF).2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun _ hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hdis (I : List V) (hs : I⊆C) : ∀ x∈F,x∉I := fun x hx hI =>
    (List.nodup_append.mp hnCF).2.2 x (hs hI) x hx rfl
  have hA := outside_charge_general L hnUF hUFS (hdis A hAs) hAb
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L hN
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB
  have hE := edges2_partition L (List.Perm.refl (A++B))
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2 hcd)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-12≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B)=_ at hE
  have hABeq : L.cross A B+(L.outside A B).length+(L.outside B A).length=2 := by omega
  have hABd := pair_matrix_eq L hN hABeq
  have hABopp := pair_matrix_opposite_matching L hN hABeq
  change L.cross A B=2 ∧ L.outside A B=[] ∧ L.outside B A=[] at hABd
  have hAp : L.cross A F=11 := by omega
  have hBp : L.cross B F=11 := by omega
  have hDom (I : List V) (hs : I⊆C) (hCross : L.cross I F=11) (hOut : (L.outside R I).length≤q) :
      L.outside C I=[] := by
    have hLo := outside_shore_lower L (hdis I hs)
    have hOut' := outside_perm_length L (I:=I) hCF
    rw [outside_append_pair,List.length_append] at hOut'
    have hlen : (L.outside C I).length=0 := by omega
    exact List.length_eq_zero_iff.mp hlen
  have hOA := hDom A hAs hAp hAb
  have hOB := hDom B hBs hBp hBb
  let W := diff C U
  have hWn : W.Nodup := diff_nodup hnC
  have hWC : W⊆C := diff_sub
  have hSlack := cut_slack_exact L hCF hnC hUn hUC
  change L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1)-
      (2*L.cross U F+L.edges2 U-12)=
      2*(L.cross W R-(W.length : Int)*((C.length : Int)-1))+
      ((W.length : Int)*((W.length : Int)-1)-L.edges2 W) at hSlack
  rw [hCL,hEQ] at hSlack
  simp only [U,Graph.cross_append_left] at hSlack
  have hWd := L.cross_ge_of_deg W R 12 (fun z hz => hmin z (hWC hz))
  have hWmax := L.cross_self_bound W
  have hWde : L.cross W R=(W.length : Int)*12 := by omega
  have hWcl : Clique L W := by
    by_cases h : Clique L W
    · exact h
    · have h' := missing_one_ordered L h hWn
      omega
  exact ⟨hABd.1,hABopp,hAp,hBp,hOA,hOB,
    degree_sum_exact L hWn 12 (fun x hx=>hmin x (hWC hx)) hWde,hWcl⟩

end FD13Saturation
#print axioms fd_two_pairs_saturated
end EG617R12Parent
