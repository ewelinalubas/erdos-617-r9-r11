import Erdos617_R13_R16_Etap37
import Erdos617_R13_R16_Etap32
namespace EG617R12G35
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R14F41 EG617R14F55 EG617R14F27 EG617R15 EG617SmallCases EG617R12Local EG617R13Finish
open EG617R14Boundary EG617R14End EG617R14Terminal EG617Regular6
section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem private_length {H I : List V} (hn : H.Nodup) {x : V} :
    (leafBlock G H I x).length + G.deg (shared G H I) x = G.deg H x+1 := by
  let N := H.filter (G.adj x)
  let D := shared G H I
  let A := N.filter (fun z => D.contains z)
  let B := diff N D
  have hnN : N.Nodup := (List.filter_sublist ..).nodup hn
  have hnD : D.Nodup := (List.filter_sublist ..).nodup (diff_nodup hn)
  have heq : A ~ D.filter (G.adj x) := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hnN)
      ((List.filter_sublist ..).nodup hnD)).mpr ?_
    intro z
    constructor
    · intro hz
      have ⟨hzN,hzD⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp hzD,(List.mem_filter.mp hzN).2⟩
    · intro hz
      have ⟨hzD,hzA⟩ := List.mem_filter.mp hz
      have hzH := ((mem_shared G).mp hzD).1
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hzH,hzA⟩,
        List.contains_iff_mem.mpr hzD⟩
  have hA := heq.length_eq
  change A.length = G.deg D x at hA
  have hAB := (List.filter_append_perm (fun z => D.contains z) N).length_eq
  simp only [List.length_append] at hAB
  change A.length+B.length=G.deg H x at hAB
  change B.length+1+G.deg D x=G.deg H x+1
  omega

theorem private_clique35 {H I : List V} (hn : H.Nodup) (hHL : H.length=35)
    (hb : G.Bound H 3) (hi : G.Ind I) (hIS : I⊆H) (hL : I.length=3)
    {d k : Nat} (hd : ∀ x∈I,G.deg H x≤d) (hnum : d+k≤23) :
    ∃ B : List V, B⊆H ∧ Clique G B ∧ k≤B.length := by
  let U := diff H I
  let D := shared G H I
  let V' := diff U D
  have hU : U.length = 32 := by
    have h := diff_len hn hi.1 hIS
    change U.length+I.length=H.length at h
    omega
  have hun : U.Nodup := diff_nodup hn
  have hdn : D.Nodup := (List.filter_sublist ..).nodup hun
  have hdU : D ⊆ U := (List.filter_sublist ..).subset
  have hhp : V'++D ~ U := diff_perm hun hdn hdU
  have hlen := hhp.length_eq
  simp only [List.length_append] at hlen
  have hpos : ∀ z ∈ U, 1 ≤ G.deg I z := by
    intro z hz
    by_cases hz' : G.deg I z = 0
    · have hInfo := mem_diff.mp hz
      have hi' := G.ind_cons hi hInfo.2 (fun _ hx => deg_zero G hz' hx)
      have hs : z::I ⊆ H := by
        intro w hw
        exact (List.mem_cons.mp hw).elim (fun h => h ▸ hInfo.1) (fun h => hIS h)
      have h := hb _ hs hi'
      simp only [List.length_cons] at h
      omega
    · omega
  have heI : G.edges2 I = 0 := edges2_ind G hi
  have eIH := G.cross_le_of_deg I H d hd
  rw [hL] at eIH
  have eUI : G.cross U I = G.cross I H := by
    have hp : U++I ~ H := diff_perm hn hi.1 hIS
    rw [G.cross_sym I H, ← G.cross_perm_left hp I, G.cross_append_left]
    change G.cross U I = G.cross U I+G.edges2 I
    rw [heI]
    omega
  have eU : G.cross V' I + G.cross D I = G.cross I H := by
    rw [← G.cross_append_left, G.cross_perm_left hhp I, eUI]
  have hA := G.cross_ge_of_deg V' I 1 (fun z hz => hpos z (mem_diff.mp hz).1)
  have hB := G.cross_ge_of_deg D I 2 (fun z hz => ((mem_shared G).mp hz).2.2)
  have hD : G.cross I D ≤ 2*(G.cross I H-32) := by
    rw [G.cross_sym I D]
    omega
  have hx : ∃ x∈I,k≤(leafBlock G H I x).length := by
    apply Classical.byContradiction
    intro hno
    have eq (z : V) (_ : z∈I) :
        (G.deg D z : Int)+(leafBlock G H I z).length=(G.deg H z : Int)+1 := by
      have hh := private_length G hn (I:=I) (x:=z)
      change (leafBlock G H I z).length+G.deg D z=G.deg H z+1 at hh
      omega
    have hs := sumOn_eq_of_mem (fun z => (G.deg D z : Int)+(leafBlock G H I z).length)
      (fun z => (G.deg H z : Int)+1) I eq
    rw [sumOn_add,sumOn_add] at hs
    have ht := sumOn_ge (fun z => -((leafBlock G H I z).length : Int)) I (1-(k : Int))
      (fun z hz => by have h : ¬k≤(leafBlock G H I z).length := fun h => hno ⟨z,hz,h⟩; omega)
    have hplus := sumOn_add (fun z => (leafBlock G H I z).length) (fun z => -((leafBlock G H I z).length : Int)) I
    have hconst (j : List V) (b : Int) : sumOn (fun _ : V => b) j=(j.length : Int)*b := by
      induction j with
      | nil => simp [sumOn]
      | cons x j ih =>
        change b+sumOn (fun _ : V => b) j=((j.length : Int)+1)*b
        rw [ih,Int.add_mul,Int.one_mul,Int.add_comm]
    have hz : sumOn (fun z => ((leafBlock G H I z).length : Int)+ -((leafBlock G H I z).length : Int)) I =
        sumOn (fun _ : V => (0 : Int)) I :=
      sumOn_eq_of_mem _ _ I (fun z _ => by omega)
    rw [hz,hconst] at hplus
    rw [hconst,hL] at hs
    change G.cross I D+_ = G.cross I H+3 at hs
    rw [hL] at ht
    omega
  obtain ⟨x,hx,hxK⟩ := hx
  obtain ⟨hC,hCH,_⟩ := leafBlock_properties3 G hn hi hIS hb hL hx
  exact ⟨_,hCH,hC,hxK⟩

end Generic
section Colour
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem large_clique_g35 {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hB : (colorGraph c hs i).Bound S 3)
    {d k budget : Nat} (hd : 12≤d) (hnum : d+k≤23)
    (hbe : budget<(d-11)*13)
    (he : (colorGraph c hs i).edges2 S≤420+budget) :
    ∃ B : List (Fin 145), B⊆S ∧ Clique G B ∧ k≤B.length := by
  let L := G
  let F := S.filter (fun z => decide (L.deg S z≤d))
  let C := S.filter (fun z => !decide (L.deg S z≤d))
  have hFS : F⊆S := (List.filter_sublist ..).subset
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hn
  have hF (z : Fin 145) (hz : z∈F) : L.deg S z≤d := by
    simpa using (List.mem_filter.mp hz).2
  have hp : F++C~S := List.filter_append_perm _ _
  have hmin (z : Fin 145) (hz : z∈S) : 12≤L.deg S z := by
    have hh := k2_bound_three_min_degree hs hb i hn hK hB hz
    change S.length≤L.deg S z+23 at hh
    omega
  have hcard : 23≤F.length := by
    apply Classical.byContradiction
    intro hno
    have hlen := hp.length_eq
    simp only [List.length_append] at hlen
    let T := C.take 13
    have hTC : T⊆C := (List.take_sublist ..).subset
    have hTn : T.Nodup := (List.take_sublist ..).nodup hCn
    have htL : T.length=13 := by simp [T,List.length_take,Nat.min_eq_left (show 13≤C.length by omega)]
    have lo := L.cross_ge_of_deg T S (d+1) (fun z hz => by
      have hh : ¬L.deg S z≤d := by simpa using (List.mem_filter.mp (hTC hz)).2
      omega)
    have hE : L.edges2 S≤12*(S.length : Int)+budget := by rw [hS]; exact he
    have hi := spend_of_excess L hn (d:=12) (e:=budget) hE hmin hTn (fun _ hz => hCS (hTC hz))
    rw [htL] at lo hi
    have hh : budget<(d-11)*13 := hbe
    simp only [Nat.sub_mul] at hh
    omega
  have hno : ¬L.Bound F 2 := fun h => by
    have hh := k2_bound_two hs hb i hFn (k2_mono hK hFS) h
    omega
  obtain ⟨I,hIF,hI,hIL⟩ := exact_ind L (b:=3) hno (by decide)
  exact private_clique35 L hn hS hB hI (fun _ hz => hFS (hIF hz)) hIL
    (fun z hz => hF z (hIF hz)) hnum

include hb in
theorem g35_max_clique {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hB : (colorGraph c hs i).Bound S 3) (he : (colorGraph c hs i).edges2 S≤436) :
    ∃ B : List (Fin 145), B⊆S ∧ Clique G B ∧ 10≤B.length ∧ B.length≤11 ∧
      ((colorGraph c hs i).edges2 S≤432 → B.length=11) ∧
      ∀ P : List (Fin 145), P⊆S → Clique G P → P.length≤B.length := by
  let L := G
  obtain ⟨A,hAS,hA,hAL⟩ := large_clique_g35 hs hb i hn hS hK hB (d:=13) (k:=10) (budget:=16)
    (by decide) (by decide) (by decide) he
  by_cases h : ∃ B : List (Fin 145), B⊆S ∧ Clique L B ∧ B.length=11
  · obtain ⟨B,hBS,hBc,hBL⟩ := h
    exact ⟨B,hBS,hBc,by omega,by omega,fun _ => hBL,fun P hp hP => by
      have hh := clique_len_le11_k2 hs i hK hP hp
      omega⟩
  have maxA (P : List (Fin 145)) (hp : P⊆S) (hP : Clique L P) : P.length≤10 := by
    have hh := clique_len_le11_k2 hs i hK hP hp
    have hh' : P.length≠11 := fun e => h ⟨P,hp,hP,e⟩
    omega
  refine ⟨A,hAS,hA,hAL,by have := maxA A hAS hA; omega,?_,fun P hp hP => by have := maxA P hp hP; omega⟩
  intro hh
  obtain ⟨Q,hQS,hQ,hQL⟩ := large_clique_g35 hs hb i hn hS hK hB (d:=12) (k:=11) (budget:=12)
    (by decide) (by decide) (by decide) hh
  have hQcap := maxA Q hQS hQ
  omega

end Colour
section Cuts
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

def isMaximum (L : Graph (Fin 145)) (S B : List (Fin 145)) : Prop :=
  ∀ P : List (Fin 145), P⊆S → Clique L P → P.length≤B.length

theorem g35_partner {S B : List (Fin 145)} (hn : S.Nodup) (hS : S.length=35)
    (hBnd : (colorGraph c hs i).Bound S 3) (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B)
    {x y : Fin 145} (hx : x∈S) (hy : y∈B) (hxB : x∉B) (hxy : (colorGraph c hs i).adj x y=false) :
    ((colorGraph c hs i).deg B x : Int)≤(B.length : Int)+((colorGraph c hs i).deg S x : Int)+(colorGraph c hs i).deg S y-33 := by
  let L := G
  have hne : x≠y := fun e => hxB (e ▸ hy)
  let T := L.outside S [x,y]
  have hTS : T⊆S := fun _ hz => (L.outside_mem.mp hz).1
  have hTB := L.outside_bound hBnd (ind_pair L hne hxy) (by simpa using And.intro hx (hBS hy))
  have hcl := bound_one_clique L (show T.Nodup from (List.filter_sublist ..).nodup hn) hTB
  have hT := hmax T hTS hcl
  have h := outside_pair_common L hn hx (hBS hy) hne hxy
  change T.length+2+L.deg S x+L.deg S y=S.length+_ at h
  have hh := clique_neighbour_common L hB hBS hy hxy
  change (L.deg B x : Int)≤(B.length : Int)+(L.deg S x : Int)+L.deg S y-33
  omega

theorem g35_max_external {S B : List (Fin 145)} (hB : Clique G B) (hBS : B⊆S)
    (hmax : isMaximum G S B) {x : Fin 145} (hx : x∈S) (hxB : x∉B) :
    (colorGraph c hs i).deg B x<B.length := by
  let L := G
  apply Classical.byContradiction
  intro h
  have he : ∀ z∈B,L.adj x z=true := by
    intro z hz
    cases hh : L.adj x z
    · exfalso
      let F := B.filter (L.adj x)
      have hF : F⊆B.erase z := fun w hw => by
        obtain ⟨hwB,hwx⟩ := List.mem_filter.mp hw
        have hne : w≠z := fun e => by subst w; rw [hh] at hwx; contradiction
        exact (List.mem_erase_of_ne hne).mpr hwB
      have hh' := ((List.filter_sublist ..).nodup hB.1 : F.Nodup).length_le_of_subset hF
      rw [List.length_erase_of_mem hz] at hh'
      change L.deg B x≤B.length-1 at hh'
      have hpos := List.length_pos_of_mem hz
      change ¬L.deg B x<B.length at h
      omega
    · rfl
  have hCx : Clique L (x::B) := by
    refine ⟨List.nodup_cons.mpr ⟨hxB,hB.1⟩,?_⟩
    intro a ha b hb' hne
    rcases List.mem_cons.mp ha with ha|ha <;> rcases List.mem_cons.mp hb' with hb'|hb'
    · exact False.elim (hne (ha.trans hb'.symm))
    · rw [ha]; exact he _ hb'
    · rw [hb']; exact (L.symm _ _).trans (he _ ha)
    · exact hB.2 _ ha _ hb' hne
  have hh := hmax _ (show x::B⊆S from fun _ hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hx) (fun h => hBS h)) hCx
  simp at hh
  omega

omit hb in
theorem g35_k11_external {S B : List (Fin 145)} (hK : K2 G S)
    (hB : Clique G B) (hBS : B⊆S) (hL : B.length=11)
    {x : Fin 145} (hx : x∈S) (hxB : x∉B) : (colorGraph c hs i).deg B x≤8 := by
  let L := G
  have hh := hK (x::B) (List.nodup_cons.mpr ⟨hxB,hB.1⟩)
    (fun _ hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hx) (fun h => hBS h)) (by simp [hL])
  have he := L.removed_vertex (x::B) B x (List.Perm.refl _)
  have he' : L.deg (x::B) x=L.deg B x := by simp [Graph.deg,L.loopless]
  rw [he',clique11_edges L hB hL] at he
  change L.edges2 (x::B)≤126 at hh
  change L.deg B x≤8
  omega

include hb in
theorem g35_profile_accounting {S B : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    (hB : Clique G B) (hBS : B⊆S) :
    let L := G
    let O := diff S B
    let h := L.cross B S-12*(B.length : Int)
    0≤h ∧ h≤L.edges2 S-420 ∧
      L.cross O B=(B.length : Int)*(13-(B.length : Int))+h ∧
      L.cross O S-12*(O.length : Int)=L.edges2 S-420-h := by
  let L := G
  let O := diff S B
  have hd : ∀ z∈S,12≤L.deg S z := by
    intro z hz
    have hh := k2_bound_three_min_degree hs hb i hn hK hBnd hz
    change S.length≤L.deg S z+23 at hh
    omega
  have hlen := diff_len hn hB.1 hBS
  change O.length+B.length=S.length at hlen
  have hp := diff_perm hn hB.1 hBS
  change O++B~S at hp
  have hcross := L.cross_perm_left hp S
  rw [L.cross_append_left] at hcross
  change L.cross O S+L.cross B S=L.edges2 S at hcross
  have hOB := L.cross_perm_left hp B
  rw [L.cross_append_left,L.cross_sym S B] at hOB
  change L.cross O B+L.edges2 B=L.cross B S at hOB
  rw [EG617R15Sharp.clique_edge_formula L hB] at hOB
  have hbmin := L.cross_ge_of_deg B S 12 (fun z hz => hd z (hBS hz))
  have homin := L.cross_ge_of_deg O S 12 (fun z hz => hd z (mem_diff.mp hz).1)
  change 0≤L.cross B S-12*(B.length : Int) ∧ L.cross B S-12*(B.length : Int)≤L.edges2 S-420 ∧
    L.cross O B=(B.length : Int)*(13-(B.length : Int))+(L.cross B S-12*(B.length : Int)) ∧
    L.cross O S-12*(O.length : Int)=L.edges2 S-420-(L.cross B S-12*(B.length : Int))
  have hh : (B.length : Int)*(13-(B.length : Int))=12*(B.length : Int)-(B.length : Int)*((B.length : Int)-1) := by grind
  rw [hh]
  omega

include hb in
theorem g35_budget_of_nonneighbours {S B : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B)
    {x : Fin 145} (hx : x∈S) (hxB : x∉B) :
    let L := G
    let k : Int := B.length
    let d : Int := L.deg B x
    let a : Int := (L.deg S x : Int)-12
    (k-d)*max 0 (d-(k-9)-a)≤L.cross B S-12*k := by
  let L := G
  let C := L.outside B [x]
  let k : Int := B.length
  let d : Int := L.deg B x
  let a : Int := (L.deg S x : Int)-12
  let b := max 0 (d-(k-9)-a)
  have hCS : C⊆B := (List.filter_sublist ..).subset
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hB.1
  have hl := one_candidates L hxB
  change C.length+L.deg B x=B.length at hl
  have hl' : (C.length : Int)=k-d := by dsimp [k,d]; omega
  have hd : ∀ z∈B,12≤L.deg S z := by
    intro z hz
    have hh := k2_bound_three_min_degree hs hb i hn hK hBnd (hBS hz)
    change S.length≤L.deg S z+23 at hh
    omega
  have hlow : ∀ z∈C,(L.deg S z : Int)≥12+b := by
    intro z hz
    obtain ⟨hzB,_,hz0⟩ := L.outside_mem.mp hz
    have hh := g35_partner hs i hn hS hBnd hB hBS hmax hx hzB hxB (hz0 x (by simp))
    change (L.deg B x : Int)≤(B.length : Int)+(L.deg S x : Int)+L.deg S z-33 at hh
    have hdz := hd z hzB
    dsimp [b,a,d,k]
    omega
  have he := L.cross_ge_of_deg C S (Int.toNat (12+b)) (fun z hz => by
    have hh := hlow z hz
    omega)
  have heq : (Int.toNat (12+b) : Int)=12+b := by dsimp [b]; omega
  rw [heq,Int.mul_add,Int.mul_comm (C.length : Int) 12] at he
  have hh := EG617R15Last.cross_slack_mono L (R:=S) hCn hB.1 hCS (d:=12) hd
  change (k-d)*b≤L.cross B S-12*k
  change L.cross C S-(C.length : Int)*12≤L.cross B S-(B.length : Int)*12 at hh
  rw [← hl']
  dsimp [k]
  omega

end Cuts
section Filters
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem triple_covers_clique_g35 {S B J : List (Fin 145)}
    (hBnd : (colorGraph c hs i).Bound S 3) (hBS : B⊆S)
    (hJ : (colorGraph c hs i).Ind J) (hJS : J⊆S) (hJL : J.length=3)
    (hBJ : ∀ u∈B,u∉J) :
    (B.length : Int)≤(colorGraph c hs i).cross J B := by
  let L := G
  have hh := outside_shore_lower L hBJ
  change (B.length : Int)-L.cross J B≤(L.outside B J).length at hh
  have h0 : (L.outside B J).length=0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(L.outside B J).length)
    obtain ⟨hyB,hyJ,hy0⟩ := L.outside_mem.mp hy
    have hc := hBnd (y::J) (fun _ hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hBS hyB) (fun h => hJS h))
      (L.ind_cons hJ hyJ (fun z hz => (L.symm _ _).trans (hy0 z hz)))
    simp [hJL] at hc
  change (B.length : Int)≤L.cross J B
  omega

include hb in
theorem g35_triple_avoiding {S B : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    (hB : Clique G B) (hBS : B⊆S) (hBL : B.length≤11) (x : Fin 145) :
    ∃ J : List (Fin 145), J⊆(diff S B).erase x ∧ (colorGraph c hs i).Ind J ∧ J.length=3 ∧
      (B.length : Int)≤(colorGraph c hs i).cross J B := by
  let L := G
  let O := diff S B
  let T := O.erase x
  have hp := diff_len hn hB.1 hBS
  change O.length+B.length=S.length at hp
  have hLen : 23≤T.length := by
    by_cases h : x∈O
    · change 23≤(O.erase x).length
      rw [List.length_erase_of_mem h]
      omega
    · change 23≤(O.erase x).length
      rw [List.erase_of_not_mem h]
      omega
  have hTn : T.Nodup := List.erase_sublist.nodup (diff_nodup hn)
  have hTS : T⊆S := fun _ hz => (mem_diff.mp (List.erase_sublist.subset hz)).1
  have hNo : ¬L.Bound T 2 := fun h => by
    have hh := k2_bound_two hs hb i hTn (k2_mono hK hTS) h
    omega
  obtain ⟨J,hJT,hJ,hJL⟩ := exact_ind L (b:=3) hNo (by decide)
  have hBJ : ∀ u∈B,u∉J := fun u hu huv => (mem_diff.mp (List.erase_sublist.subset (hJT huv))).2 hu
  exact ⟨J,hJT,hJ,hJL,triple_covers_clique_g35 hs i hBnd hBS hJ (fun _ hz => hTS (hJT hz)) hJL hBJ⟩

include hb in
theorem g35_filterI {B J : List (Fin 145)} (hB : Clique G B)
    (hJn : J.Nodup) (hJB : ∀ z∈J,z∉B) (q : Nat) :
    2*(colorGraph c hs i).cross J B≤
      ((B.length : Int)+(J.length : Int))*((B.length : Int)+(J.length : Int)-1)
      -11*(2*(q : Int)*((B.length : Int)+(J.length : Int))-(q : Int)*(q+1)*12)
      -(B.length : Int)*((B.length : Int)-1) := by
  let L := G
  have hN : (J++B).Nodup := List.nodup_append.mpr ⟨hJn,hB.1,fun a ha b hb' he => hJB a ha (he ▸ hb')⟩
  have hcap := color_tur_cap_general hs hb i hN q
  change L.edges2 (J++B)≤_ at hcap
  have hEdges := edges2_partition L (List.Perm.refl (J++B))
  change L.edges2 (J++B)=L.edges2 J+L.edges2 B+2*L.cross J B at hEdges
  rw [EG617R15Sharp.clique_edge_formula L hB] at hEdges
  have hNon := L.cross_nonneg J J
  change 0≤L.edges2 J at hNon
  simp only [List.length_append,Int.natCast_add] at hcap
  change 2*L.cross J B≤_
  simp only [Int.add_comm (B.length : Int) (J.length : Int)]
  omega

theorem g35_filterIV_pair {S B : List (Fin 145)} (hBnd : (colorGraph c hs i).Bound S 3)
    (hBS : B⊆S) {x y z : Fin 145}
    (hx : x∈diff S B) (hy : y∈(colorGraph c hs i).outside (diff S B) [x])
    (hz : z∈(colorGraph c hs i).outside (diff S B) [x]) (hne : y≠z) :
    (colorGraph c hs i).deg B x+(colorGraph c hs i).deg B y+(colorGraph c hs i).deg B z<B.length → (colorGraph c hs i).adj y z=true := by
  let L := G
  intro hlow
  cases h0 : L.adj y z
  · exfalso
    obtain ⟨hyO,hyx,hy0⟩ := L.outside_mem.mp hy
    obtain ⟨hzO,hzx,hz0⟩ := L.outside_mem.mp hz
    have hxy : x≠y := fun e => hyx (by simp [e])
    have hxz : x≠z := fun e => hzx (by simp [e])
    have hI := ind_triple L hxy hxz hne (hy0 x (by simp)) (hz0 x (by simp)) h0
    have hI' : [x,y,z]⊆diff S B := by simpa using And.intro hx (And.intro hyO hzO)
    have hBJ : ∀ u∈B,u∉[x,y,z] := fun u hu hv => (mem_diff.mp (hI' hv)).2 hu
    have hh := triple_covers_clique_g35 hs i hBnd hBS hI (fun _ hz => (mem_diff.mp (hI' hz)).1) rfl hBJ
    change (B.length : Int)≤L.cross [x,y,z] B at hh
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hh
    change L.deg B x+L.deg B y+L.deg B z<B.length at hlow
    omega
  · rfl

end Filters
#print axioms private_clique35
#print axioms g35_max_clique
#print axioms g35_profile_accounting
#print axioms g35_budget_of_nonneighbours
#print axioms g35_triple_avoiding
#print axioms g35_filterI
#print axioms g35_filterIV_pair
end EG617R12G35
