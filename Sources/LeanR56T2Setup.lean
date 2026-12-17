import LeanR56ChildFloors
import LeanR56Floor43Close
import Erdos617_R13_R16_Etap84

/-! Initial accounting for GU §4.2 (the degree-12 branch only). -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617SmallCases EG617Regular EG617Residues
open EG617Pivot EG617R12Local EG617R15Sharp EG617Higher EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

section FourCharge
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem r56_four_pairs_charge {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=13) {q : Nat}
    (hmin : ∀ x∈C,12≤L.deg R x)
    {a b c d e f g h : V} (hN : [a,b,c,d,e,f,g,h].Nodup) (hU : [a,b,c,d,e,f,g,h]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false) (hgh : L.adj g h=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.edges2 R-L.edges2 F≥124+8*((F.length : Int)-q) := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  let E := [g,h]
  let U := A++B++D++E
  have hUC : U⊆C := hU
  have hUn : U.Nodup := hN
  have hneq := hN
  simp at hneq
  have hNCF := List.nodup_append.mp (hCF.nodup_iff.mpr hR)
  have hnUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,hNCF.2.1,fun x hx y hy => hNCF.2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun _ hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hsA : A⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnA : a≠b := by grind
  have hnAf : ∀ z∈F,z∉A := fun z hz hz'=>hNCF.2.2 z (hsA hz') z hz rfl
  have hA := outside_charge_general L hnUF hUFS hnAf
    (hout a (hsA (by simp [A])) b (hsA (by simp [A])) hnA hab)
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  have hsB : B⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnB : c≠d := by grind
  have hnBf : ∀ z∈F,z∉B := fun z hz hz'=>hNCF.2.2 z (hsB hz') z hz rfl
  have hB := outside_charge_general L hnUF hUFS hnBf
    (hout c (hsB (by simp [B])) d (hsB (by simp [B])) hnB hcd)
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  have hsD : D⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnD : e≠f := by grind
  have hnDf : ∀ z∈F,z∉D := fun z hz hz'=>hNCF.2.2 z (hsD hz') z hz rfl
  have hD := outside_charge_general L hnUF hUFS hnDf
    (hout e (hsD (by simp [D])) f (hsD (by simp [D])) hnD hef)
  change ((F.length : Int)-q)+(L.outside U D).length≤L.cross D F at hD
  have hsE : E⊆C := fun _ hz=>hUC (by simp [U,A,B,D,E] at hz ⊢; grind)
  have hnE : g≠h := by grind
  have hnEf : ∀ z∈F,z∉E := fun z hz hz'=>hNCF.2.2 z (hsE hz') z hz rfl
  have hE := outside_charge_general L hnUF hUFS hnEf
    (hout g (hsE (by simp [E])) h (hsE (by simp [E])) hnE hgh)
  change ((F.length : Int)-q)+(L.outside U E).length≤L.cross E F at hE
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.cons h (List.Sublist.slnil)))))))) : [a,b,c,d]<+U))
  have hAD : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons_cons e (List.Sublist.cons_cons f (List.Sublist.cons g (List.Sublist.cons h (List.Sublist.slnil)))))))) : [a,b,e,f]<+U))
  have hAE : 2≤L.cross A E+(L.outside A E).length+(L.outside E A).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons_cons g (List.Sublist.cons_cons h (List.Sublist.slnil)))))))) : [a,b,g,h]<+U))
  have hBD : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons_cons e (List.Sublist.cons_cons f (List.Sublist.cons g (List.Sublist.cons h (List.Sublist.slnil)))))))) : [c,d,e,f]<+U))
  have hBE : 2≤L.cross B E+(L.outside B E).length+(L.outside E B).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons_cons c (List.Sublist.cons_cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons_cons g (List.Sublist.cons_cons h (List.Sublist.slnil)))))))) : [c,d,g,h]<+U))
  have hDE : 2≤L.cross D E+(L.outside D E).length+(L.outside E D).length :=
    pair_matrix_bound L (hUn.sublist (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons_cons e (List.Sublist.cons_cons f (List.Sublist.cons_cons g (List.Sublist.cons_cons h (List.Sublist.slnil)))))))) : [e,f,g,h]<+U))
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB hD hE
  have hABDE := edges2_partition L (List.Perm.refl U)
  change L.edges2 U=L.edges2 (A++B++D)+L.edges2 E+2*L.cross (A++B++D) E at hABDE
  have hABD := EG617Critical.edges2_three_parts L A B D
  rw [edges2_ind L (ind_pair L hnE hgh)] at hABDE
  rw [edges2_ind L (ind_pair L hnA hab),edges2_ind L (ind_pair L hnB hcd),edges2_ind L (ind_pair L hnD hef)] at hABD
  simp only [Graph.cross_append_left] at hABDE
  have hcut := cut_cost L hCF hNCF.1 hUn hUC (by simpa [hCL] using hmin) (by omega)
  change 2*L.cross U F+L.edges2 U-56≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  rw [hCL] at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B++D)=_ at hABD
  change L.edges2 (A++B++D++E)=_ at hABDE
  omega


end FourCharge

section Setup
variable {V : Type} [DecidableEq V] (G : Graph V)

structure R56T2Setup (S C F : List V) (v : V) : Prop where
  hn : S.Nodup
  whole : C++F~S
  cn : C.Nodup
  cs : C⊆S
  cl : C.length=13
  fl : F.length=43
  vc : v∈C
  iso : ∀ x∈C,(opposite G).adj v x=false
  min : ∀ x∈S,12≤G.deg S x
  short : ∀ x∈C,∀ y∈C,x≠y → G.adj x y=false → (G.outside S [x,y]).length≤32
  cost : G.edges2 S-G.edges2 F≤206
  gapMass : 40≤(opposite G).edges2 C
  k1 : K1_11 G S
  has3 : matching3_on (opposite G) C
  no4 : ¬matching4_on (opposite G) C

theorem r56_t2_setup {S : List V} (mn : G.MinCore 11 S 5)
    (sl : S.length=56) (no : NoK11 G S) (tur : Tur G 11 S)
    (bud : G.edges2 S≤682) (lo : ∀ x∈S,12≤G.deg S x)
    {v : V} (vs : v∈S) (dv : G.deg S v=12)
    :
    R56T2Setup G S (G.closed S v) (G.outside S [v]) v := by
  let C := G.closed S v
  let F := G.outside S [v]
  have hn := mn.1
  have p : C++F~S := G.closed_perm S v
  have cn : C.Nodup := (List.filter_sublist ..).nodup hn
  have cs : C⊆S := (List.filter_sublist ..).subset
  have cl : C.length=13 := by
    change (G.closed S v).length=13
    rw [G.closed_length hn vs,dv]
  have fl : F.length=43 := by
    have hh := p.length_eq
    change (C++F).length=S.length at hh
    rw [List.length_append,cl,sl] at hh
    omega
  have fn : F.Nodup := (List.filter_sublist ..).nodup hn
  have fs : F⊆S := (List.filter_sublist ..).subset
  have kv := r56_k1 G mn sl tur
  have vc : v∈C := List.mem_filter.mpr ⟨vs,by simp⟩
  have iso (x : V) (hx : x∈C) : (opposite G).adj v x=false := by
    by_cases h : v=x
    · simp [h,(opposite G).loopless]
    · have h' : x≠v := Ne.symm h
      have hh := (List.mem_filter.mp hx).2
      have ha : G.adj v x=true := by simpa [h'] using hh
      simp [opposite,h,ha]
  have small : G.Bound F 4 := G.outside_bound mn.2.1.1 (G.ind_single v) (by simpa using vs)
  have fLow := r56_alpha4_K1_floor43 G fn fl small (k1_11_mono G kv fs) (tur11_mono G tur fs)
  have cost : G.edges2 S-G.edges2 F≤206 := by omega
  have gapMass : 40≤(opposite G).edges2 C := by
    have h := tur C cn cs 1
    have eq := complement_edges G cn
    rw [cl] at h eq
    omega
  have bC : (opposite G).Bound C 10 := by
    intro I iC ii
    apply Classical.byContradiction
    intro h
    let T := I.take 11
    have ht : T<+I := List.take_sublist ..
    have lT : T.length=11 := by simp [T,List.length_take,Nat.min_eq_left (show 11≤I.length by omega)]
    exact no T (ht.subset.trans (iC.trans cs))
      (red_clique_of_opposite G (ind_restrict (opposite G) ii (ht.nodup ii.1) ht.subset)) lT
  have has3 : matching3_on (opposite G) C :=
    EG617SmallShared.matching3_of_r_plus_two (opposite G) (r0:=11) (by decide)
      cn cl bC vc iso gapMass
  have short (x : V) (hx : x∈C) (y : V) (hy : y∈C) (xy : x≠y) (notAdj : G.adj x y=false) :
      (G.outside S [x,y]).length≤32 :=
    r56_pair_outside_caps G hn sl mn.2.1.1 no tur bud (cs hx) (cs hy) xy notAdj lo (Or.inr rfl)
  have no4 : ¬matching4_on (opposite G) C := by
    rintro ⟨a,b,c,d,e,f,g,h,hN,hU,ab,cd,ef,gh⟩
    have p4 := r56_four_pairs_charge G hn p cl (fun x hx=>lo x (cs hx)) hN hU
      (opp_split G ab).2 (opp_split G cd).2 (opp_split G ef).2 (opp_split G gh).2 short
    rw [fl] at p4
    omega
  exact ⟨hn,p,cn,cs,cl,fl,vc,iso,lo,short,cost,gapMass,kv,has3,no4⟩

end Setup
end EG617R11

#print axioms EG617R11.r56_four_pairs_charge
#print axioms EG617R11.r56_t2_setup
