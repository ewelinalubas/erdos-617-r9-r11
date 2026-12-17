import Erdos617_R13_R16_Etap61
namespace EG617R12Parent
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher EG617R14F41 EG617R14F27 EG617Residues
set_option maxHeartbeats 0

section LocalR34
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem r34_outside_charge {R F U I : List V}
    (hN : (U++F).Nodup) (hRS : U++F⊆R)
    (hdis : ∀ z∈F,z∉I) (hFL : F.length=22) (hr : (L.outside R I).length≤11) :
    (11 : Int)+(L.outside U I).length≤L.cross I F := by
  have h := outside_length_mono L hN (I:=I) hRS
  rw [outside_append_pair, List.length_append] at h
  have hz := outside_shore_lower L hdis
  rw [hFL] at hz
  omega

theorem r34_two_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=22)
    (hmin : ∀ x∈C,11≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤11) :
    L.edges2 R-L.edges2 F≥168 := by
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
  have hA := r34_outside_charge L hnUF hUFS (hdis A hAs) hFL hAb
  have hB := r34_outside_charge L hnUF hUFS (hdis B hBs) hFL hBb
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L hN
  change (11 : Int)+(L.outside U A).length≤L.cross A F at hA
  change (11 : Int)+(L.outside U B).length≤L.cross B F at hB
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB
  have hE := edges2_partition L (List.Perm.refl (A++B))
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2 hcd)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-12≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B)=_ at hE
  omega

theorem r34_three_ind_charge {R C F U : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=12) (hFL : F.length=22)
    (hmin : ∀ x∈C,11≤L.deg R x)
    (hU : U⊆C) (hUI : L.Ind U) (hUL : U.length=3)
    (hBnd : L.Bound R 3) : L.edges2 R-L.edges2 F≥170 := by
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hR)
  have hRS : U⊆R := fun _ hx => hCF.subset (List.mem_append_left _ (hU hx))
  have hB := L.outside_bound hBnd hUI hRS
  rw [hUL] at hB
  have hO : L.outside R U=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hh := hB [x] (by simpa using hx) (L.ind_single x)
    simp at hh
  have hOF : L.outside F U=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨h1,h2,h3⟩ := L.outside_mem.mp hx
    have hh := L.outside_mem.mpr ⟨hCF.subset (List.mem_append_right _ h1),h2,h3⟩
    rw [hO] at hh
    exact List.not_mem_nil hh
  have ht := outside_shore_lower L (fun x hx hxU => hN.2.2 x (hU hxU) x hx rfl)
  rw [hOF,hFL] at ht
  have hc := cut_cost L hCF hN.1 hUI.1 hU (by simpa [hCL] using hmin) (by omega)
  rw [edges2_ind L hUI,hCL,hUL] at hc
  simp at ht
  omega
theorem r34_star_complement {C : List V} (hn : C.Nodup)
    {a b : V} (ha : a∈C) (hb : b∈C) (hab : a≠b) (hf : L.adj a b=false)
    (noTwo : ∀ {p q x y : V}, [p,q,x,y].Nodup → [p,q,x,y]⊆C →
      L.adj p q=false → L.adj x y=false → False)
    (noThree : ∀ {p q x : V}, [p,q,x]⊆C → L.Ind [p,q,x] → False) :
    ∃ z∈C, Clique L (diff C [z]) := by
  by_cases hA : Clique L (diff C [a])
  · exact ⟨a,ha,hA⟩
  refine ⟨b,hb,diff_nodup hn,?_⟩
  have hedge {x y : V} (hx : x∈C) (hy : y∈C) (hne : x≠y)
      (hxA : x≠a) (hyA : y≠a) (hxB : x≠b) (hyB : y≠b) : L.adj x y=true := by
    cases hh : L.adj x y
    · exfalso
      exact noTwo (p:=a) (q:=b) (x:=x) (y:=y) (by simp [hab, Ne.symm hxA, Ne.symm hyA,
        Ne.symm hxB, Ne.symm hyB, hne]) (by simp [ha,hb,hx,hy]) hf hh
    · rfl
  have hB : ∃ t∈C, t≠a ∧ t≠b ∧ L.adj b t=false := by
    apply Classical.byContradiction
    intro ht
    apply hA
    refine ⟨diff_nodup hn,?_⟩
    intro x hx y hy hxy
    obtain ⟨hx,hxa⟩ := mem_diff.mp hx
    obtain ⟨hy,hya⟩ := mem_diff.mp hy
    have hxa' : x≠a := by simpa using hxa
    have hya' : y≠a := by simpa using hya
    have hbtrue {z : V} (hz : z∈C) (hza : z≠a) (hzb : z≠b) : L.adj b z=true := by
      cases he : L.adj b z
      · exact False.elim (ht ⟨z,hz,hza,hzb,he⟩)
      · rfl
    by_cases hxb : x=b
    · subst x
      exact hbtrue hy hya' (Ne.symm hxy)
    by_cases hyb : y=b
    · subst y
      exact (L.symm x b).trans (hbtrue hx hxa' hxy)
    exact hedge hx hy hxy hxa' hya' hxb hyb
  obtain ⟨t,ht,hta,htb,hbt⟩ := hB
  have hatrue {z : V} (hz : z∈C) (hza : z≠a) (hzb : z≠b) : L.adj a z=true := by
    cases he : L.adj a z
    · exfalso
      by_cases hzt : z=t
      · subst z
        exact noThree (p:=a) (q:=b) (x:=t) (by simp [ha,hb,ht])
          (ind_triple L hab (Ne.symm hta) (Ne.symm htb) hf he hbt)
      · exact noTwo (p:=a) (q:=z) (x:=b) (y:=t)
          (by simp [Ne.symm hza,hab,Ne.symm hta,hzb,hzt,Ne.symm htb])
          (by simp [ha,hz,hb,ht]) he hbt
    · rfl
  intro x hx y hy hxy
  obtain ⟨hx,hxb⟩ := mem_diff.mp hx
  obtain ⟨hy,hyb⟩ := mem_diff.mp hy
  have hxb' : x≠b := by simpa using hxb
  have hyb' : y≠b := by simpa using hyb
  by_cases hxa : x=a
  · subst x
    exact hatrue hy (Ne.symm hxy) hyb'
  by_cases hya : y=a
  · subst y
    exact (L.symm x a).trans (hatrue hx hxy hxb')
  exact hedge hx hy hxy hxa hya hxb' hyb'
end LocalR34

section R34Centres
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem r34_min_centre_clique {R : List (Fin 145)} (hn : R.Nodup) (hR : R.length=34)
    (hBnd : (colorGraph c hs i).Bound R 3) (hK : K2 G R)
    (hE : (colorGraph c hs i).edges2 R≤384)
    {v : Fin 145} (hv : v∈R) (hvD : (colorGraph c hs i).deg R v=11) :
    ∃ Q : List (Fin 145), Q⊆R ∧ Q.length=11 ∧ Clique G Q ∧ v∈Q := by
  let L := G
  let C := L.closed R v
  let F := L.outside R [v]
  have hCF : C++F~R := L.closed_perm R v
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hCS : C⊆R := fun _ hx => hCF.subset (List.mem_append_left _ hx)
  have hCL : C.length=12 := by rw [L.closed_length hn hv]; exact congrArg (·+1) hvD
  have hFL : F.length=22 := by
    have hh := hCF.length_eq
    simp only [List.length_append,hCL,hR] at hh
    omega
  have hFB : L.Bound F 2 := L.outside_bound hBnd (L.ind_single v) (by simpa using hv)
  have hLo := score_nonneg L 11 2 F hN.2.1 hFB
  unfold score at hLo
  rw [hFL] at hLo
  have hLoss : L.edges2 R-L.edges2 F≤164 := by
    change L.edges2 R≤384 at hE
    omega
  have hmin : ∀ x∈C,11≤L.deg R x := fun x hx =>
    (r34_many_min_centres hs hb i hn hR hBnd hK hE).1 x (hCS hx)
  have hout (x : Fin 145) (hx : x∈C) (y : Fin 145) (hy : y∈C) (hne : x≠y)
      (hf : L.adj x y=false) : (L.outside R [x,y]).length≤11 := by
    have hi := ind_pair L hne hf
    have hsR : [x,y]⊆R := by simp [hCS hx,hCS hy]
    have hB : L.Bound (L.outside R [x,y]) 1 := L.outside_bound hBnd hi hsR
    have hn' : (L.outside R [x,y]).Nodup := (List.filter_sublist ..).nodup hn
    exact clique_len_le11_k2 hs i hK (bound_one_clique L hn' hB)
      (fun _ hx => (L.outside_mem.mp hx).1)
  have noTwo {p q x y : Fin 145} (hN' : [p,q,x,y].Nodup) (hU : [p,q,x,y]⊆C)
      (hpq : L.adj p q=false) (hxy : L.adj x y=false) : False := by
    have h := r34_two_pairs_charge L hn hCF hCL hFL hmin hN' hU hpq hxy hout
    omega
  have noThree {p q x : Fin 145} (hU : [p,q,x]⊆C) (hI : L.Ind [p,q,x]) : False := by
    have h := r34_three_ind_charge L hn hCF hCL hFL hmin hU hI (by simp) hBnd
    omega
  have hnot : ¬Clique L C := fun h => no_clique12_of_K2 hK hCS h hCL
  have hex : ∃ a∈C, ∃ b∈C, a≠b ∧ L.adj a b=false := by
    apply Classical.byContradiction
    intro h
    apply hnot
    refine ⟨hN.1,?_⟩
    intro a ha b hb' he
    cases hh : L.adj a b
    · exact False.elim (h ⟨a,ha,b,hb',he,hh⟩)
    · rfl
  obtain ⟨a,ha,b,hb',hab,hf⟩ := hex
  obtain ⟨z,hz,hQ⟩ := r34_star_complement L hN.1 ha hb' hab hf noTwo noThree
  have hzv : z≠v := by
    intro he
    subst z
    have hAdj {x : Fin 145} (hx : x∈C) (hxv : x≠v) : L.adj v x=true := by
      have hh := (List.mem_filter.mp hx).2
      simpa [hxv] using hh
    have haz : a≠v := fun h => by
      subst a
      have h := hAdj hb' (Ne.symm hab)
      rw [h] at hf
      contradiction
    have hbz : b≠v := fun h => by
      subst b
      have h := (L.symm a v).trans (hAdj ha hab)
      rw [h] at hf
      contradiction
    have h := hQ.2 a (mem_diff.mpr ⟨ha,by simpa using haz⟩)
      b (mem_diff.mpr ⟨hb',by simpa using hbz⟩) hab
    rw [h] at hf
    contradiction
  have hlen := diff_len (S:=C) (I:=[z]) hN.1 (by simp) (by simpa using hz)
  have hvC : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  refine ⟨diff C [z],fun _ hx => hCS (mem_diff.mp hx).1,?_,hQ,?_⟩
  · simp only [List.length_singleton,hCL] at hlen
    omega
  · exact mem_diff.mpr ⟨hvC,by simpa using Ne.symm hzv⟩
end R34Centres
#print axioms r34_min_centre_clique
end EG617R12Parent
