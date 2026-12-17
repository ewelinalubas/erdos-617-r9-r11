
import Erdos617_R13_R16_Etap30
namespace EG617R15Sharp
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish EG617Higher
open EG617R14F55 EG617R14F41 EG617R14F27 EG617R15 EG617R15Small EG617R15Large EG617R15End EG617Regular6
section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem clique_edge_formula {P : List V} (hP : Clique L P) :
    L.edges2 P=(P.length : Int)*((P.length : Int)-1) := by
  by_cases h : P.length=0
  · have hh := List.length_eq_zero_iff.mp h
    subst P
    simp [Graph.edges2,Graph.cross]
  · have he : ∀ x∈P, L.deg P x=P.length-1 := fun x hx => clique_deg_eq L hP hx
    have hl := L.cross_ge_of_deg P P (P.length-1) (fun x hx => Nat.le_of_eq (he x hx).symm)
    have hu := L.cross_le_of_deg P P (P.length-1) (fun x hx => Nat.le_of_eq (he x hx))
    have hc : ((P.length-1 : Nat) : Int)=(P.length : Int)-1 := by omega
    rw [hc] at hl hu
    change _≤L.edges2 P at hl
    change L.edges2 P≤_ at hu
    omega

theorem union_clique_edges {A B : List V} (hA : Clique L A) (hB : Clique L B) :
    let T := A.filter B.contains
    let W := diff A T ++ B
    W.Nodup ∧ (∀ x, x∈W ↔ x∈A ∨ x∈B) ∧ W.length+T.length=A.length+B.length ∧
      (A.length : Int)*((A.length : Int)-1)+(B.length : Int)*((B.length : Int)-1)-
        (T.length : Int)*((T.length : Int)-1) ≤ L.edges2 W := by
  let T := A.filter B.contains
  let D := diff A T
  let W := D++B
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hA.1
  have hTA : T⊆A := (List.filter_sublist ..).subset
  have hTB : T⊆B := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hT {x : V} : x∈T ↔ x∈A ∧ x∈B := by simp [T]
  have hD {x : V} : x∈D ↔ x∈A ∧ x∉B := by simp [D,mem_diff,hT]; grind
  have hn := List.nodup_append.mpr ⟨diff_nodup hA.1,hB.1,
    fun x hx y hy he => (hD.mp hx).2 (he ▸ hy)⟩
  have hmem : ∀ x, x∈W ↔ x∈A ∨ x∈B := by intro x; simp [W,hD]; grind
  have hp := diff_perm hA.1 hTN hTA
  have hlen := diff_len hA.1 hTN hTA
  change D.length+T.length=A.length at hlen
  have hlen' : W.length+T.length=A.length+B.length := by simp [W]; omega
  have hC := clique_edge_formula L (show Clique L T from
    ⟨hTN,fun x hx y hy hne => hA.2 x (hTA hx) y (hTA hy) hne⟩)
  have heA := edges2_partition L hp
  change L.edges2 A=L.edges2 D+L.edges2 T+2*L.cross D T at heA
  have heW := edges2_partition L (List.Perm.refl W)
  change L.edges2 W=L.edges2 D+L.edges2 B+2*L.cross D B at heW
  have heB := clique_edge_formula L hB
  have heA' := clique_edge_formula L hA
  have hc : L.cross D T≤L.cross D B := by
    rw [L.cross_sym D T,L.cross_sym D B]
    have h := L.cross_perm_left (diff_perm hB.1 hTN hTB) D
    rw [L.cross_append_left] at h
    have h' := L.cross_nonneg (diff B T) D
    omega
  refine ⟨hn,hmem,hlen',?_⟩
  change (A.length : Int)*((A.length : Int)-1)+(B.length : Int)*((B.length : Int)-1)-
    (T.length : Int)*((T.length : Int)-1)≤L.edges2 W
  omega

end Generic
section Colour
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
local notation "G" => colorGraph c hs i

include hb in
theorem clique14_overlap_H91 {H A B : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hA : Clique G A) (hB : Clique G B) (hAH : A⊆H) (hBH : B⊆H)
    (hAL : A.length=14) (hBL : B.length=14) (hne : ¬A~B) :
    (A.filter B.contains).length≤1 := by
  let T := A.filter B.contains
  let W := diff A T ++ B
  obtain ⟨hn,hm,hL,hE⟩ := union_clique_edges G hA hB
  change W.Nodup at hn
  change ∀ x, x∈W ↔ x∈A ∨ x∈B at hm
  change W.length+T.length=A.length+B.length at hL
  change (A.length : Int)*((A.length : Int)-1)+(B.length : Int)*((B.length : Int)-1)-
    (T.length : Int)*((T.length : Int)-1)≤(colorGraph c hs i).edges2 W at hE
  rw [hAL,hBL] at hL hE
  have hWH : W⊆H := fun x hx => (hm x).mp hx |>.elim (hAH ·) (hBH ·)
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hA.1
  have hTA : T⊆A := (List.filter_sublist ..).subset
  have hTB : T⊆B := fun _ ht => List.contains_iff_mem.mp (List.mem_filter.mp ht).2
  have ht : T.length≤13 := by
    by_cases h : T.length≤13
    · exact h
    · have hA' := hTN.length_le_of_subset hTA
      have ht' : T.length=14 := by omega
      have hAS := subset_of_equal_size hTN hA.1 hTA (by omega)
      have hBS := subset_of_equal_size hTN hB.1 hTB (by omega)
      have hh := (List.perm_ext_iff_of_nodup hA.1 hB.1).mpr
        (fun x => ⟨fun hx => hTB (hAS hx),fun hx => hTA (hBS hx)⟩)
      exact False.elim (hne hh)
  change T.length≤1
  by_cases h : T.length≤1
  · exact h
  · by_cases h13 : T.length=13
    · have hW : W.length=15 := by omega
      have hu := core91_no_dense15 hs hb i hc hn hWH hW
      rw [h13] at hE
      omega
    · have hu := color_tur_cap_general hs hb i hn 1
      change (colorGraph c hs i).edges2 W≤_ at hu
      have hd : T.length=2 ∨ T.length=3 ∨ T.length=4 ∨ T.length=5 ∨
          T.length=6 ∨ T.length=7 ∨ T.length=8 ∨ T.length=9 ∨ T.length=10 ∨
          T.length=11 ∨ T.length=12 := by omega
      rcases hd with hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd
      all_goals
        have hw : W.length=28-T.length := by omega
        rw [hw,hd] at hu
        rw [hd] at hE
        omega

include hb in
theorem f43_tight_star_regular {H S : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6) (hn : S.Nodup) (hSH : S⊆H)
    (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=43)
    (hD : ∀ x∈S,14≤(colorGraph c hs i).deg S x)
    {v : Fin 226} (hv : v∈S) (hvd : (colorGraph c hs i).deg S v=14)
    (hE : (colorGraph c hs i).edges2 S=626)
    (hZ : (colorGraph c hs i).edges2 ((colorGraph c hs i).outside S [v])=390)
    {x : Fin 226} (hx : x∈(colorGraph c hs i).closed S v)
    (hP : Clique G (((colorGraph c hs i).closed S v).erase x)) :
    let P := ((colorGraph c hs i).closed S v).erase x
    let Z := (colorGraph c hs i).outside S [v]
    (∀ y∈P,(colorGraph c hs i).deg S y=14) ∧ (colorGraph c hs i).deg Z x=13 ∧
      (∀ y∈P, (colorGraph c hs i).adj x y=false → (colorGraph c hs i).deg Z y=1) := by
  let C := (colorGraph c hs i).closed S v
  let Z := (colorGraph c hs i).outside S [v]
  let P := C.erase x
  have hp : C++Z~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hxP : x∉P := hCN.not_mem_erase
  have hPS : P⊆S := fun _ hz => hCS (List.erase_sublist.subset hz)
  have hPp : [x]++P~C := (List.perm_cons_erase hx).symm
  have hCL : C.length=15 := by rw [show C=(colorGraph c hs i).closed S v from rfl,(colorGraph c hs i).closed_length hn hv,hvd]
  have hPL : P.length=14 := by
    change (C.erase x).length=14
    rw [List.length_erase_of_mem hx,hCL]
  have hZL : Z.length=28 := by
    have hh := hp.length_eq
    simp only [List.length_append,hCL,hL] at hh
    omega
  have hNo : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
  have hxext := ext_clique14_H91 hs hb i hc hP hPL (fun _ hz => hSH (hPS hz)) (hSH (hCS hx)) hxP
  have hAZ : (colorGraph c hs i).cross P S+((colorGraph c hs i).deg Z x : Int)=209 := by
    have hcut := (colorGraph c hs i).removed_exact S C Z hp
    have h1 := (colorGraph c hs i).cross_perm_left hPp S
    change (colorGraph c hs i).cross (x::P) S=_ at h1
    rw [Graph.cross_cons] at h1
    have h2 := edges2_partition G hPp
    rw [((colorGraph c hs i).deg_self_single x),clique_edges14 G hP hPL,Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h2
    have hdec := deg_split G hp x
    have hxC := deg_split G hPp x
    rw [show (colorGraph c hs i).deg [x] x=0 from by simp [Graph.deg,(colorGraph c hs i).loopless]] at hxC
    change (colorGraph c hs i).edges2 Z=390 at hZ
    omega
  have lower (y : Fin 226) (hy : y∈P) (hy0 : (colorGraph c hs i).adj x y=false) :
      27≤((colorGraph c hs i).deg S y : Int)+(colorGraph c hs i).deg Z x ∧
      ∀ w∈P,w≠y → (colorGraph c hs i).deg S w=14 := by
    have hxy : x≠y := fun e => hxP (e ▸ hy)
    have hyC := List.erase_sublist.subset hy
    have hyP := clique_deg_eq G hP hy
    rw [hPL] at hyP
    change (colorGraph c hs i).deg P y=13 at hyP
    have hyS := deg_split G hp y
    have hyC' := deg_split G hPp y
    have hyx : (colorGraph c hs i).adj y x=false := ((colorGraph c hs i).symm _ _).trans hy0
    rw [show (colorGraph c hs i).deg [x] y=0 from by simp [Graph.deg,hyx]] at hyC'
    have hpair := cut_dom15 G hn hp hB hNo (ind_pair G hxy hy0)
      (show [x,y]⊆C from by simpa using And.intro hx hyC) (Or.inl rfl) hZL
    change 14≤(colorGraph c hs i).cross [x,y] Z at hpair
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hpair
    have hyBound : 27≤((colorGraph c hs i).deg S y : Int)+(colorGraph c hs i).deg Z x := by omega
    constructor
    · exact hyBound
    · intro w hw hwy
      let U := diff P [y,w]
      have hN : ([y,w] : List (Fin 226)).Nodup := by simp [Ne.symm hwy]
      have hSub : [y,w]⊆P := by simpa using And.intro hy hw
      have hUn : U.Nodup := diff_nodup hP.1
      have hUS : U⊆S := fun _ hz => hPS (mem_diff.mp hz).1
      have hUL := diff_len hP.1 hN hSub
      change U.length+2=P.length at hUL
      have hEx := (colorGraph c hs i).cross_ge_of_deg U S 14 (fun z hz => hD z (hUS hz))
      have he := (colorGraph c hs i).cross_perm_left (diff_perm hP.1 hN hSub) S
      change (colorGraph c hs i).cross (U++[y,w]) S=(colorGraph c hs i).cross P S at he
      rw [Graph.cross_append_left] at he
      simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at he
      have hd := hD w (hPS hw)
      omega
  let Q := (colorGraph c hs i).outside P [x]
  have hQn : Q.Nodup := (List.filter_sublist ..).nodup hP.1
  have hnQ := outside_shore_lower G (K:=P) (I:=[x]) (fun y hy hy' => hxP
    (by
      have he : y=x := by simpa using hy'
      exact he ▸ hy))
  rw [hPL,Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at hnQ
  change _≤(Q.length : Int) at hnQ
  change (colorGraph c hs i).deg P x≤11 at hxext
  have htwo : 2≤Q.length := by omega
  obtain ⟨y,hy,z,hz,hyz⟩ := two_members hQn htwo
  obtain ⟨hyP,_,hy0⟩ := (colorGraph c hs i).outside_mem.mp hy
  obtain ⟨hzP,_,hz0⟩ := (colorGraph c hs i).outside_mem.mp hz
  have hyf := (lower y hyP (hy0 x (by simp))).2
  have hzf := (lower z hzP (hz0 x (by simp))).2
  have hreg : ∀ w∈P,(colorGraph c hs i).deg S w=14 := by
    intro w hw
    by_cases h : w=y
    · exact hzf w hw (fun h' => hyz (h.symm.trans h'))
    · exact hyf w hw h
  have heLo := (colorGraph c hs i).cross_ge_of_deg P S 14 (fun w hw => Nat.le_of_eq (hreg w hw).symm)
  have heHi := (colorGraph c hs i).cross_le_of_deg P S 14 (fun w hw => Nat.le_of_eq (hreg w hw))
  rw [hPL] at heLo heHi
  change (∀ y∈P,(colorGraph c hs i).deg S y=14) ∧ (colorGraph c hs i).deg Z x=13 ∧ _
  refine ⟨hreg,by omega,?_⟩
  intro w hw hw0
  have h1 := deg_split G hp w
  have h2 := deg_split G hPp w
  have h3 := clique_deg_eq G hP hw
  rw [hPL] at h3
  have hwx : (colorGraph c hs i).adj w x=false := ((colorGraph c hs i).symm _ _).trans hw0
  rw [show (colorGraph c hs i).deg [x] w=0 from by simp [Graph.deg,hwx]] at h2
  change (colorGraph c hs i).deg P w=13 at h3
  change (colorGraph c hs i).deg Z w=1
  have hh := hreg w hw
  omega

include hb in
theorem no_two_regular14_F43 {H S A B : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6) (hn : S.Nodup) (hSH : S⊆H)
    (hL : S.length=43) (hE : 626≤(colorGraph c hs i).edges2 S)
    (hA : Clique G A) (hB : Clique G B) (hAL : A.length=14) (hBL : B.length=14)
    (hAS : A⊆S) (hBS : B⊆S) (hdis : ∀ x∈A,x∉B)
    (hregA : ∀ x∈A,(colorGraph c hs i).deg S x=14) (hregB : ∀ x∈B,(colorGraph c hs i).deg S x=14) : False := by
  let K := A++B
  let U := diff S K
  have hKn : K.Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun x hx y hy he => hdis x hx (he ▸ hy)⟩
  have hKS : K⊆S := fun _ hz => (List.mem_append.mp hz).elim (fun h => hAS h) (fun h => hBS h)
  have hUL : U.length=15 := by
    have hh := diff_len hn hKn hKS
    change U.length+K.length=S.length at hh
    simp [K,hAL,hBL,hL] at hh
    omega
  have hcap := core91_no_dense15 hs hb i hc (diff_nodup hn)
    (fun z hz => hSH (mem_diff.mp hz).1) hUL
  have hPart := edges2_partition G (List.Perm.refl K)
  rw [clique_edges14 G hA hAL,clique_edges14 G hB hBL] at hPart
  have hNon := (colorGraph c hs i).cross_nonneg A B
  have hsum := (colorGraph c hs i).cross_le_of_deg K S 14 (fun x hx =>
    (List.mem_append.mp hx).elim (fun h => Nat.le_of_eq (hregA x h)) (fun h => Nat.le_of_eq (hregB x h)))
  have hK28 : K.length=28 := by simp [K,hAL,hBL]
  rw [hK28] at hsum
  have hrem := (colorGraph c hs i).removed_exact S K U (List.perm_append_comm.trans (diff_perm hn hKn hKS))
  change (colorGraph c hs i).edges2 U≤204 at hcap
  omega

include hb in
theorem f43_leaf_witness {H S : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6) (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3)
    {v x y : Fin 226} (hv : v∈S) (hvd : (colorGraph c hs i).deg S v=14) (hL : S.length=43)
    (hx : x∈(colorGraph c hs i).closed S v) (hy : y∈((colorGraph c hs i).closed S v).erase x) (hxy : (colorGraph c hs i).adj x y=false)
    (hxZ : (colorGraph c hs i).deg ((colorGraph c hs i).outside S [v]) x=13) (hyZ : (colorGraph c hs i).deg ((colorGraph c hs i).outside S [v]) y=1) :
    let Z := (colorGraph c hs i).outside S [v]
    let T := (colorGraph c hs i).outside Z [x]
    ∃ z∈T, (colorGraph c hs i).adj y z=true ∧ T.length=15 ∧ Clique G (T.erase z) ∧ (T.erase z).length=14 ∧
       ∀ w∈Z, (colorGraph c hs i).adj y w=true → w=z := by
  let C := (colorGraph c hs i).closed S v
  let Z := (colorGraph c hs i).outside S [v]
  let T := (colorGraph c hs i).outside Z [x]
  have hp : C++Z~S := (colorGraph c hs i).closed_perm S v
  have hZN : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hZL : Z.length=28 := by
    have hh := hp.length_eq
    simp only [List.length_append] at hh
    change C.length+Z.length=S.length at hh
    have hCL : C.length=15 := by rw [show C=(colorGraph c hs i).closed S v from rfl,(colorGraph c hs i).closed_length hn hv,hvd]
    omega
  have hyC : y∈C := List.erase_sublist.subset hy
  have hdis : ∀ w∈Z,w∉C := fun _ hz hw =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ hw _ hz rfl
  have hxy' : x≠y := fun e => (List.filter_sublist ..).nodup hn |>.not_mem_erase (e ▸ hy)
  have hUZ := one_candidates G (P:=Z) (x:=x) (fun h => hdis _ h hx)
  change T.length+(colorGraph c hs i).deg Z x=Z.length at hUZ
  change (colorGraph c hs i).deg Z x=13 at hxZ
  change (colorGraph c hs i).deg Z y=1 at hyZ
  have hTL : T.length=15 := by omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp
    (show (Z.filter ((colorGraph c hs i).adj y)).length=1 from hyZ)
  have hzZ : z∈Z := (List.mem_filter.mp (by rw [hz]; simp)).1
  have hzy : (colorGraph c hs i).adj y z=true := (List.mem_filter.mp (by rw [hz]; simp)).2
  have unique : ∀ w∈Z,(colorGraph c hs i).adj y w=true → w=z := by
    intro w hw h
    have hh := List.mem_filter.mpr ⟨hw,h⟩
    rw [hz] at hh
    simpa using hh
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hZN
  have hTS : T⊆S := fun _ hz => (List.mem_filter.mp (List.mem_filter.mp hz).1).1
  let U := (colorGraph c hs i).outside Z [x,y]
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hZN
  have hUS : U⊆S := fun _ hz => (List.mem_filter.mp (List.mem_filter.mp hz).1).1
  have hInd := remainder_ind G hp hB
    (show [x,y]⊆C from by simpa using And.intro hx hyC) (ind_pair G hxy' hxy)
  have hcl := bound_one_clique G hUn (show (colorGraph c hs i).Bound U 1 from hInd)
  have hlen := clique_len_le14 G hcl hUS (fun Q hQ hC hL => noK15_H91 hs hb i hc Q
    (fun _ hw => hSH (hQ hw)) hC hL)
  have hmem {w : Fin 226} : w∈U ↔ w∈T ∧ w≠z := by
    constructor
    · intro hw
      obtain ⟨hwZ,hwn,hw0⟩ := (colorGraph c hs i).outside_mem.mp hw
      refine ⟨(colorGraph c hs i).outside_mem.mpr ⟨hwZ,fun h => hwn (List.mem_cons.mpr (Or.inl (by simpa using h))),fun q hq => hw0 q (List.mem_cons.mpr (Or.inl (by simpa using hq)))⟩,?_⟩
      intro he
      subst w
      have hh := hw0 y (by simp)
      rw [hzy] at hh
      contradiction
    · rintro ⟨hwT,hwz⟩
      obtain ⟨hwZ,hwx,hw0⟩ := (colorGraph c hs i).outside_mem.mp hwT
      have hwy : w≠y := fun e => hdis w hwZ (e.symm ▸ hyC)
      have he : w≠x := by simpa using hwx
      refine (colorGraph c hs i).outside_mem.mpr ⟨hwZ,by simp [he,hwy],?_⟩
      intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with he'|he'
      · rw [he']; exact hw0 _ (by simp)
      · rw [he']
        cases hh : (colorGraph c hs i).adj y w
        · rfl
        · exact False.elim (hwz (unique w hwZ hh))
  have hzT : z∈T := by
    by_cases hz' : z∈T
    · exact hz'
    · have hTU : T⊆U := fun w hw => hmem.mpr ⟨hw,fun e => hz' (e ▸ hw)⟩
      have ht := hTn.length_le_of_subset hTU
      omega
  have hTe : (T.erase z).length=14 := by rw [List.length_erase_of_mem hzT,hTL]
  have hTeU : T.erase z⊆U := by
    intro q hq
    exact hmem.mpr ⟨List.erase_sublist.subset hq,fun e => hTn.not_mem_erase (e ▸ hq)⟩
  have hTC : Clique G (T.erase z) :=
    ⟨List.erase_sublist.nodup hTn,fun a ha b hb he => hcl.2 a (hTeU ha) b (hTeU hb) he⟩
  exact ⟨z,hzT,hzy,hTL,hTC,hTe,unique⟩

include hb in
theorem erase_clique_unique_H91 {H T : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (htn : T.Nodup) (hTH : T⊆H) (htl : T.length=15)
    {x y : Fin 226} (hx : x∈T) (hy : y∈T)
    (hX : Clique G (T.erase x)) (hY : Clique G (T.erase y)) : x=y := by
  by_cases h : x=y
  · exact h
  · exfalso
    have hXL : (T.erase x).length=14 := by rw [List.length_erase_of_mem hx,htl]
    have hYL : (T.erase y).length=14 := by rw [List.length_erase_of_mem hy,htl]
    have hxY : x∈T.erase y := List.mem_erase_of_ne h |>.mpr hx
    have hxyN : ¬T.erase x ~ T.erase y := fun he => htn.not_mem_erase (he.mem_iff.mpr hxY)
    have hcap := clique14_overlap_H91 hs hb i hc hX hY
      (fun _ hz => hTH (List.erase_sublist.subset hz))
      (fun _ hz => hTH (List.erase_sublist.subset hz)) hXL hYL hxyN
    let V := (T.erase x).erase y
    have hyX : y∈T.erase x := List.mem_erase_of_ne (Ne.symm h) |>.mpr hy
    have hVL : V.length=13 := by
      change ((T.erase x).erase y).length=13
      rw [List.length_erase_of_mem hyX,hXL]
    have hVs : V⊆(T.erase x).filter (T.erase y).contains := by
      intro q hq
      have hqx := List.erase_sublist.subset hq
      have hqT := List.erase_sublist.subset hqx
      have hqy : q≠y := fun e => (List.erase_sublist.nodup htn).not_mem_erase (e ▸ hq)
      exact List.mem_filter.mpr ⟨hqx,List.contains_iff_mem.mpr ((List.mem_erase_of_ne hqy).mpr hqT)⟩
    have h := (List.erase_sublist.nodup (List.erase_sublist.nodup htn)).length_le_of_subset hVs
    change V.length≤_ at h
    omega

include hb in
theorem f43_star_excess {H S : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6) (hn : S.Nodup) (hSH : S⊆H)
    (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=43)
    (hD : ∀ x∈S,14≤(colorGraph c hs i).deg S x)
    {v : Fin 226} (hv : v∈S) (hvd : (colorGraph c hs i).deg S v=14)
    (hE : (colorGraph c hs i).edges2 S=626)
    (hZ : (colorGraph c hs i).edges2 ((colorGraph c hs i).outside S [v])=390)
    {x : Fin 226} (hx : x∈(colorGraph c hs i).closed S v)
    (hP : Clique G (((colorGraph c hs i).closed S v).erase x)) :
    let P := ((colorGraph c hs i).closed S v).erase x
    ∃ z∈(colorGraph c hs i).outside S [v], (colorGraph c hs i).adj x z=false ∧
      (∀ y∈P,(colorGraph c hs i).deg S y=14) ∧ ((colorGraph c hs i).deg S x : Int)+(colorGraph c hs i).deg S z≥40 := by
  let C := (colorGraph c hs i).closed S v
  let Z := (colorGraph c hs i).outside S [v]
  let P := C.erase x
  let T := (colorGraph c hs i).outside Z [x]
  have hp : C++Z~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hPS : P⊆S := fun _ hz => hCS (List.erase_sublist.subset hz)
  have hCL : C.length=15 := by rw [show C=(colorGraph c hs i).closed S v from rfl,(colorGraph c hs i).closed_length hn hv,hvd]
  have hPL : P.length=14 := by
    change (C.erase x).length=14
    rw [List.length_erase_of_mem hx,hCL]
  have hxP : x∉P := hCN.not_mem_erase
  have hxext := ext_clique14_H91 hs hb i hc hP hPL (fun _ hz => hSH (hPS hz)) (hSH (hCS hx)) hxP
  change (colorGraph c hs i).deg P x≤11 at hxext
  obtain ⟨hreg,hxZ,hleaves⟩ := f43_tight_star_regular hs hb i hc hn hSH hB hL hD hv hvd hE hZ hx hP
  have hxCand := one_candidates G (P:=P) (x:=x) hxP
  rw [hPL] at hxCand
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp
    (by omega : 0<((colorGraph c hs i).outside P [x]).length)
  have hyP := ((colorGraph c hs i).outside_mem.mp hy).1
  have hy0 := ((colorGraph c hs i).outside_mem.mp hy).2.2 x (by simp)
  obtain ⟨z,hz,hzy,hTL,hTC,hTe,_⟩ := f43_leaf_witness hs hb i hc hn hSH hB hv hvd hL
    hx hyP hy0 hxZ (hleaves y hyP hy0)
  have hzZ := ((colorGraph c hs i).outside_mem.mp hz).1
  have hz0 := ((colorGraph c hs i).outside_mem.mp hz).2.2 x (by simp)
  have hzS := ((colorGraph c hs i).outside_mem.mp hzZ).1
  have hZC : ∀ w∈Z,w∉C := fun _ hz hw =>
    (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2 _ hw _ hz rfl
  have hzP : z∉P := fun h => hZC _ hzZ (List.erase_sublist.subset h)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup hn)
  have hTH : T⊆H := fun _ hz => hSH ((colorGraph c hs i).outside_mem.mp ((colorGraph c hs i).outside_mem.mp hz).1).1
  have cover : ∀ q∈P, (colorGraph c hs i).adj x q=false → (colorGraph c hs i).adj z q=true := by
    intro q hq hq0
    obtain ⟨w,hw,hqw,hTL',hTC',_,_⟩ := f43_leaf_witness hs hb i hc hn hSH hB hv hvd hL
      hx hq hq0 hxZ (hleaves q hq hq0)
    have hwz := erase_clique_unique_H91 hs hb i hc hTn hTH hTL hw hz hTC' hTC
    exact ((colorGraph c hs i).symm _ _).trans (hwz ▸ hqw)
  have hsz : ((colorGraph c hs i).outside P [x])⊆P.filter ((colorGraph c hs i).adj z) := fun q hq =>
    let ht := (colorGraph c hs i).outside_mem.mp hq
    List.mem_filter.mpr ⟨ht.1,cover q ht.1 (ht.2.2 x (by simp))⟩
  have hcount := ((List.filter_sublist ..).nodup hP.1).length_le_of_subset hsz
  change ((colorGraph c hs i).outside P [x]).length≤(colorGraph c hs i).deg P z at hcount
  have hzext := ext_clique14_H91 hs hb i hc hP hPL (fun _ hw => hSH (hPS hw)) (hSH hzS) hzP
  change (colorGraph c hs i).deg P z≤11 at hzext
  have hh := one_candidates G (P:=P) (x:=z) hzP
  rw [hPL] at hh
  obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp
    (by omega : 0<((colorGraph c hs i).outside P [z]).length)
  have hwP := ((colorGraph c hs i).outside_mem.mp hw).1
  have hw0 := ((colorGraph c hs i).outside_mem.mp hw).2.2 z (by simp)
  have hzw : z≠w := fun he => hzP (he ▸ hwP)
  have hK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ he => hSH (hQ he)) hC hL
  have hu := bound_common15 G hn hB hK hzS (hPS hwP) hzw hw0
  have hSub : P.filter ((colorGraph c hs i).adj z) ⊆ S.filter (fun q => (colorGraph c hs i).adj z q && (colorGraph c hs i).adj w q) := by
    intro q hq
    obtain ⟨hqP,hzq⟩ := List.mem_filter.mp hq
    have hwq : w≠q := fun he => by subst q; rw [hw0] at hzq; contradiction
    exact List.mem_filter.mpr ⟨hPS hqP,by simp [hzq,hP.2 _ hwP _ hqP hwq]⟩
  have hle := ((List.filter_sublist ..).nodup hP.1).length_le_of_subset hSub
  change (colorGraph c hs i).deg P z≤_ at hle
  have hdw := hreg w hwP
  have hpx : [x]++P~C := (List.perm_cons_erase hx).symm
  have heC := deg_split G hpx x
  rw [show (colorGraph c hs i).deg [x] x=0 from by simp [Graph.deg,(colorGraph c hs i).loopless]] at heC
  have heS := deg_split G hp x
  change (colorGraph c hs i).deg Z x=13 at hxZ
  change ((colorGraph c hs i).outside P [x]).length+(colorGraph c hs i).deg P x=14 at hxCand
  refine ⟨z,hzZ,hz0,hreg,?_⟩
  omega

include hb in
theorem clique14_shared_low_forces_perm {H S A B : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6) (hSH : S⊆H)
    (hA : Clique G A) (hB : Clique G B) (hAS : A⊆S) (hBS : B⊆S)
    (hAL : A.length=14) (hBL : B.length=14)
    {x : Fin 226} (hxA : x∈A) (hxB : x∈B) (hxD : (colorGraph c hs i).deg S x≤25) : A~B := by
  by_cases hh : A~B
  · exact hh
  · exfalso
    let T := A.filter B.contains
    let W := diff A T ++ B
    obtain ⟨hn,hm,hL,_⟩ := union_clique_edges G hA hB
    change W.Nodup at hn
    change ∀ x, x∈W ↔ x∈A ∨ x∈B at hm
    change W.length+T.length=A.length+B.length at hL
    have hc' := clique14_overlap_H91 hs hb i hc hA hB
      (fun _ hz => hSH (hAS hz)) (fun _ hz => hSH (hBS hz)) hAL hBL hh
    change T.length≤1 at hc'
    have hxW : x∈W := (hm x).mpr (Or.inl hxA)
    have hsub : W.erase x⊆S.filter ((colorGraph c hs i).adj x) := by
      intro q hq
      have hqx : x≠q := fun he => hn.not_mem_erase (he ▸ hq)
      have hqW := List.erase_sublist.subset hq
      rcases (hm q).mp hqW with h|h
      · exact List.mem_filter.mpr ⟨hAS h,hA.2 _ hxA _ h hqx⟩
      · exact List.mem_filter.mpr ⟨hBS h,hB.2 _ hxB _ h hqx⟩
    have he := (List.erase_sublist.nodup hn).length_le_of_subset hsub
    rw [List.length_erase_of_mem hxW] at he
    change W.length-1≤(colorGraph c hs i).deg S x at he
    omega

end Colour

def ThreeDisjoint14 (G : Graph (Fin 226)) (S : List (Fin 226)) : Prop :=
  ∃ A B C : List (Fin 226), Clique G A ∧ Clique G B ∧ Clique G C ∧
    A.length=14 ∧ B.length=14 ∧ C.length=14 ∧
    (A++B++C).Nodup ∧ A++B++C⊆S

section Colour
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)

local notation "G" => colorGraph c hs i

include hb in
theorem f43_sharp_of_no_three {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=43)
    (hNo : ¬ThreeDisjoint14 (colorGraph c hs i) S) : 628≤(colorGraph c hs i).edges2 S := by
  let L := colorGraph c hs i
  change 628≤L.edges2 S
  apply Classical.byContradiction
  intro hlow
  have he : L.edges2 S≤626 := by have hp := L.edges2_even S; change ¬628≤L.edges2 S at hlow; omega
  have hD : ∀ x∈S,14≤L.deg S x := fun x hx => by
    have hK : ∀ Q : List (Fin 226), Q⊆S → Clique L Q → Q.length=15 → False :=
      fun Q hQ hC hL => noK15_H91 hs hb i hc Q (fun _ hz => hSH (hQ hz)) hC hL
    let T := L.outside S [x]
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
    have hTH : T⊆H := fun _ hz => hSH (L.outside_mem.mp hz).1
    have hTB := L.outside_bound hB (L.ind_single x) (by simpa using hx)
    have hCap := length_cap L hTN hTB (n:=29) (fun Q hQn hQT hQL hQB =>
      core91_no_b29 hs hb i hc hQn (fun _ hz => hTH (hQT hz)) hQL hQB)
    have hp := (L.closed_perm S x).length_eq
    simp only [List.length_append,L.closed_length hn hx,hL] at hp
    change L.deg S x+1+T.length=43 at hp
    omega
  have hv : ∃ v∈S,L.deg S v=14 := by
    apply Classical.byContradiction
    intro hno
    have hd : ∀ x∈S,15≤L.deg S x := fun x hx => by
      have h := hD x hx
      have hh : L.deg S x≠14 := fun e => hno ⟨x,hx,e⟩
      omega
    have hh := L.cross_ge_of_deg S S 15 hd
    change (S.length : Int)*15≤L.edges2 S at hh
    omega
  let TypeD := fun v : Fin 226 => ∃ A B : List (Fin 226), Clique L A ∧ Clique L B ∧
    A.length=14 ∧ B.length=14 ∧ A++B~L.outside S [v]
  have noD {P : List (Fin 226)} {v : Fin 226} (hp : Clique L P)
      (hPS : P⊆S) (hPL : P.length=14) (hvP : v∈P) : ¬TypeD v := by
    intro hd
    obtain ⟨A,B,hA,hB,hAL,hBL,hab⟩ := hd
    have hnZ : (L.outside S [v]).Nodup := (List.filter_sublist ..).nodup hn
    have habN := hab.nodup_iff.mpr hnZ
    have hdis : ∀ z∈A++B,z∉P := by
      intro z hz hzp
      obtain ⟨_,hzn,hz0⟩ := L.outside_mem.mp (hab.mem_iff.mp hz)
      have hne : v≠z := fun h => hzn (by simp [h])
      have hh := hp.2 v hvP z hzp hne
      rw [hz0 v (by simp)] at hh
      contradiction
    apply hNo
    exact ⟨A,B,P,hA,hB,hp,hAL,hBL,hPL,
      List.nodup_append.mpr ⟨habN,hp.1,fun a ha b hb he => hdis a ha (he ▸ hb)⟩,
      fun z hz => (List.mem_append.mp hz).elim (fun h => (L.outside_mem.mp (hab.mem_iff.mp h)).1) (fun h => hPS h)⟩
  have someRegular {P : List (Fin 226)} (hPn : P.Nodup) (hPS : P⊆S) (hPL : 25≤P.length) :
      ∃ v∈P,L.deg S v=14 := by
    apply Classical.byContradiction
    intro hno
    have hd : ∀ z∈P,15≤L.deg S z := fun z hz => by
      have h := hD z (hPS hz)
      have hh : L.deg S z≠14 := fun e => hno ⟨z,hz,e⟩
      omega
    have hhi := spend_of_excess L hn (show L.edges2 S≤(14:Int)*S.length+24 by omega) hD hPn hPS
    have heP := L.cross_ge_of_deg P S 15 hd
    change L.cross P S≤14*(P.length : Int)+24 at hhi
    omega
  have someN : ∃ v∈S,L.deg S v=14 ∧ ¬TypeD v := by
    obtain ⟨v,hv,hd⟩ := hv
    by_cases h : TypeD v
    · obtain ⟨A,B,hA,hB,hAL,hBL,hab⟩ := h
      have hAB : A++B⊆S := fun _ hz => (L.outside_mem.mp (hab.mem_iff.mp hz)).1
      obtain ⟨w,hw,hwd⟩ := someRegular (hab.nodup_iff.mpr ((List.filter_sublist ..).nodup hn))
        hAB (by simp [hAL,hBL])
      have hnd : ¬TypeD w := by
        rcases List.mem_append.mp hw with hh|hh
        · exact noD hA (fun x hx => hAB (List.mem_append.mpr (Or.inl hx))) hAL hh
        · exact noD hB (fun x hx => hAB (List.mem_append.mpr (Or.inr hx))) hBL hh
      exact ⟨w,hAB hw,hwd,hnd⟩
    · exact ⟨v,hv,hd,h⟩
  have getN {w : Fin 226} (hw : w∈S) (hwd : L.deg S w=14) (hnd : ¬TypeD w) :
      L.edges2 S=626 ∧ L.edges2 (L.outside S [w])=390 ∧
      ∃ x∈L.closed S w,Clique L ((L.closed S w).erase x) := by
    rcases f43_regular_dichotomy hs hb i hc hn hSH hB hL he hD hw hwd with ha|hb
    · exact False.elim (hnd ha)
    · exact hb
  obtain ⟨v,hv,hvd,hnd⟩ := someN
  obtain ⟨hE,hZ,x,hx,hP⟩ := getN hv hvd hnd
  let P := (L.closed S v).erase x
  have hPL : P.length=14 := by
    change ((L.closed S v).erase x).length=14
    rw [List.length_erase_of_mem hx,L.closed_length hn hv,hvd]
  have hPS : P⊆S := fun _ hz => (List.mem_filter.mp (List.erase_sublist.subset hz)).1
  obtain ⟨z,hz,hxz,hreg,hex⟩ := f43_star_excess hs hb i hc hn hSH hB hL hD hv hvd hE hZ hx hP
  let U := diff S P
  have hUn : U.Nodup := diff_nodup hn
  have hUS : U⊆S := diff_sub
  have hUL := diff_len hn hP.1 hPS
  change U.length+P.length=S.length at hUL
  obtain ⟨y,hy,hyd⟩ := someRegular hUn hUS (by omega)
  obtain ⟨hyS,hyP⟩ := mem_diff.mp hy
  have hregP : ∀ q∈P,L.deg S q=14 := hreg
  have disjP {R : List (Fin 226)} (hR : Clique L R) (hRS : R⊆S) (hRL : R.length=14)
      (hNe : ¬P~R) : ∀ q∈P,q∉R := by
    intro q hq hqR
    have hh := clique14_shared_low_forces_perm hs hb i hc hSH hP hR hPS hRS hPL hRL
      hq hqR (by change L.deg S q≤25; have he := hregP q hq; omega)
    exact hNe hh
  have hRex : ∃ R : List (Fin 226), Clique L R ∧ R⊆S ∧ R.length=14 ∧ (∀ q∈P,q∉R) := by
    by_cases hd : TypeD y
    · obtain ⟨A,B,hA,hB,hAL,hBL,hab⟩ := hd
      have hAB : A++B⊆S := fun _ hz => (L.outside_mem.mp (hab.mem_iff.mp hz)).1
      have hAS : A⊆S := fun _ hz => hAB (List.mem_append.mpr (Or.inl hz))
      have hBS : B⊆S := fun _ hz => hAB (List.mem_append.mpr (Or.inr hz))
      by_cases hPA : P~A
      · have hPB : ¬P~B := by
          intro hPB
          obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<P.length)
          have hAn := hab.nodup_iff.mpr ((List.filter_sublist ..).nodup hn)
          exact (List.nodup_append.mp hAn).2.2 _ (hPA.mem_iff.mp hw) _ (hPB.mem_iff.mp hw) rfl
        exact ⟨B,hB,hBS,hBL,disjP hB hBS hBL hPB⟩
      · exact ⟨A,hA,hAS,hAL,disjP hA hAS hAL hPA⟩
    · obtain ⟨hev,hez,p,hp,hC⟩ := getN hyS hyd hd
      let R := (L.closed S y).erase p
      have hRL : R.length=14 := by
        change ((L.closed S y).erase p).length=14
        rw [List.length_erase_of_mem hp,L.closed_length hn hyS,hyd]
      have hRS : R⊆S := fun _ hz => (List.mem_filter.mp (List.erase_sublist.subset hz)).1
      have hpy : p≠y := by
        intro he
        subst p
        have hCn : (L.closed S y).Nodup := (List.filter_sublist ..).nodup hn
        have hyR' : y∉R := hCn.not_mem_erase
        have hx := ext_clique14_H91 hs hb i hc hC hRL (fun _ hz => hSH (hRS hz)) (hSH hyS) hyR'
        change L.deg R y≤11 at hx
        have hf : R.filter (L.adj y)=R := by
          apply List.filter_eq_self.mpr
          intro z hz
          have hne : z≠y := fun e => hyR' (e ▸ hz)
          have hh := List.mem_filter.mp (List.erase_sublist.subset hz)
          simpa [hne] using hh.2
        change (R.filter (L.adj y)).length≤11 at hx
        rw [hf,hRL] at hx
        omega
      have hyR : y∈R := (List.mem_erase_of_ne (Ne.symm hpy)).mpr (by simp [Graph.closed,hyS])
      have hpR : ¬P~R := fun he => hyP (he.mem_iff.mpr hyR)
      exact ⟨R,hC,hRS,hRL,disjP hC hRS hRL hpR⟩
  obtain ⟨R,hR,hRS,hRL,hPR⟩ := hRex
  have hxr : x∈S := (List.mem_filter.mp hx).1
  have hzr : z∈S := (List.mem_filter.mp hz).1
  change L.edges2 S=626 at hE
  change (L.deg S x : Int)+L.deg S z≥40 at hex
  have hne : x≠z := by
    intro he
    have hh := List.mem_filter.mp (show z∈L.closed S v from he ▸ hx)
    have hvz := (L.outside_mem.mp hz).2.2 v (by simp)
    have hzv : z≠v := fun h => (L.outside_mem.mp hz).2.1 (by simp [h])
    simpa [hzv,hvz] using hh.2
  have hRreg : ∃ w∈R,L.deg S w=14 := by
    apply Classical.byContradiction
    intro hno
    let I := [x,z]
    let V := diff R I
    have hVn : V.Nodup := diff_nodup hR.1
    have hVS : V⊆S := fun _ hz => hRS (mem_diff.mp hz).1
    have hIR : ¬(x∈R ∧ z∈R) := fun h => by
      have hh := hR.2 _ h.1 _ h.2 hne
      rw [hxz] at hh
      contradiction
    have hVlen : 13≤V.length := by
      have hk := (List.filter_append_perm (fun w => I.contains w) R).length_eq
      simp only [List.length_append] at hk
      let W := R.filter (fun w => I.contains w)
      change W.length+V.length=R.length at hk
      have hWn : W.Nodup := (List.filter_sublist ..).nodup hR.1
      have hWI : W⊆I := fun _ hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2
      have hWR : W⊆R := (List.filter_sublist ..).subset
      have hc : W.length≤1 := by
        by_cases hx : x∈R
        · have hh : W⊆[x] := by
            intro w hw
            have h := hWI hw
            simp [I] at h
            rcases h with h|h
            · simp [h]
            · exact False.elim (hIR ⟨hx,h ▸ hWR hw⟩)
          have hl := hWn.length_le_of_subset hh
          simpa using hl
        · have hh : W⊆[z] := by
            intro w hw
            have h := hWI hw
            simp [I] at h
            rcases h with h|h
            · exact False.elim (hx (h ▸ hWR hw))
            · simp [h]
          have hl := hWn.length_le_of_subset hh
          simpa using hl
      omega
    have hI : I.Nodup := by simp [I,hne]
    have hvD : ∀ q∈V,15≤L.deg S q := fun q hq => by
      have h := hD q (hVS hq)
      have hh : L.deg S q≠14 := fun he => hno ⟨q,(mem_diff.mp hq).1,he⟩
      omega
    have hn' := List.nodup_append.mpr ⟨hVn,hI,
      fun q hq w hw e => (mem_diff.mp hq).2 (e ▸ hw)⟩
    have he' := spend_of_excess L hn (show L.edges2 S≤(14:Int)*S.length+24 by omega) hD hn'
      (show V++I⊆S from fun q hq => (List.mem_append.mp hq).elim (fun h => hVS h)
        (fun h => (show I⊆S from by simpa [I] using And.intro hxr hzr) h))
    rw [Graph.cross_append_left] at he'
    simp only [I,Graph.cross_cons,Graph.cross_nil_left,Int.add_zero,List.length_append,
      List.length_cons,List.length_nil] at he'
    have heV := L.cross_ge_of_deg V S 15 hvD
    change (L.deg S x : Int)+L.deg S z≥40 at hex
    omega
  obtain ⟨w,hw,hwd⟩ := hRreg
  obtain ⟨hev,hez,p,hp,hC⟩ := getN (hRS hw) hwd (noD hR hRS hRL hw)
  obtain ⟨hR',_,_⟩ := f43_tight_star_regular hs hb i hc hn hSH hB hL hD (hRS hw) hwd hev hez hp hC
  let V := (L.closed S w).erase p
  have hVS : V⊆S := fun _ hz => (List.mem_filter.mp (List.erase_sublist.subset hz)).1
  have hVL : V.length=14 := by
    change ((L.closed S w).erase p).length=14
    rw [List.length_erase_of_mem hp,L.closed_length hn (hRS hw),hwd]
  have hwV : w∈V := by
    by_cases h : w=p
    · subst p
      have hh := ext_clique14_H91 hs hb i hc hC hVL (fun _ hz => hSH (hVS hz))
        (hSH (hRS hw)) (by
          have hCn : (L.closed S w).Nodup := (List.filter_sublist ..).nodup hn
          exact hCn.not_mem_erase)

      change L.deg V w≤11 at hh
      have hf : V.filter (L.adj w)=V := by
        apply List.filter_eq_self.mpr
        intro z hz
        have hCn : (L.closed S w).Nodup := (List.filter_sublist ..).nodup hn
        have hne : z≠w := fun he => hCn.not_mem_erase (he ▸ hz)
        have hq := List.mem_filter.mp (List.erase_sublist.subset hz)
        simpa [hne] using hq.2
      change (V.filter (L.adj w)).length≤11 at hh
      rw [hf,hVL] at hh
      omega
    · exact (List.mem_erase_of_ne h).mpr (by simp [Graph.closed,hRS hw])
  have hrV := clique14_shared_low_forces_perm hs hb i hc hSH hR hC hRS hVS hRL hVL
    hw hwV (by change L.deg S w≤25; omega)
  exact no_two_regular14_F43 hs hb i hc hn hSH hL (Int.le_of_eq hE.symm) hP hR hPL hRL hPS hRS hPR
    hregP (fun q hq => hR' q (hrV.mem_iff.mp hq))

include hb in
theorem candidate_cross_cap_H91 {H A B : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hA : Clique G A) (hB : Clique G B) (hAH : A⊆H) (hBH : B⊆H)
    (hAL : A.length=14) (hBL : B.length=14) (hdis : ∀ x∈A,x∉B)
    {x : Fin 226} (hx : x∈H) (hxA : x∉A) (hxB : x∉B) :
    let U := (colorGraph c hs i).outside A [x]
    let V := (colorGraph c hs i).outside B [x]
    3≤U.length ∧ 3≤V.length ∧ (colorGraph c hs i).cross U V≤(U.length : Int)+V.length := by
  let U := (colorGraph c hs i).outside A [x]
  let V := (colorGraph c hs i).outside B [x]
  let P := A++B
  have hnP : P.Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,
    fun a ha b hb he => hdis a ha (he ▸ hb)⟩
  have hxP : x∉P := by simp [P,hxA,hxB]
  have hPlen : (x::P).length=29 := by simp [P,hAL,hBL]
  have hcap := color_tur_cap_general hs hb i (List.nodup_cons.mpr ⟨hxP,hnP⟩) 1
  rw [hPlen] at hcap
  have hrem := (colorGraph c hs i).removed_vertex (x::P) P x (List.Perm.refl _)
  have he := edges2_partition G (List.Perm.refl P)
  change (colorGraph c hs i).edges2 P=(colorGraph c hs i).edges2 A+(colorGraph c hs i).edges2 B+2*(colorGraph c hs i).cross A B at he
  rw [clique_edges14 G hA hAL,clique_edges14 G hB hBL] at he
  have hDeg : (colorGraph c hs i).deg (x::P) x=(colorGraph c hs i).deg A x+(colorGraph c hs i).deg B x := by
    change ((x::(A++B)).filter ((colorGraph c hs i).adj x)).length=_
    simp [Graph.deg,(colorGraph c hs i).loopless]
  rw [hDeg] at hrem
  have hU := one_candidates G hxA
  have hV := one_candidates G hxB
  change U.length+(colorGraph c hs i).deg A x=A.length at hU
  change V.length+(colorGraph c hs i).deg B x=B.length at hV
  have hAx := ext_clique14_H91 hs hb i hc hA hAL hAH hx hxA
  have hBx := ext_clique14_H91 hs hb i hc hB hBL hBH hx hxB
  have hUsub : U⊆A := (List.filter_sublist ..).subset
  have hVsub : V⊆B := (List.filter_sublist ..).subset
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hA.1
  have hVn : V.Nodup := (List.filter_sublist ..).nodup hB.1
  have hleft := (colorGraph c hs i).cross_perm_left (diff_perm hA.1 hUn hUsub) B
  have hright := (colorGraph c hs i).cross_perm_left (diff_perm hB.1 hVn hVsub) U
  rw [Graph.cross_append_left] at hleft hright
  rw [(colorGraph c hs i).cross_sym B U,(colorGraph c hs i).cross_sym V U] at hright
  have h0 := (colorGraph c hs i).cross_nonneg (diff A U) B
  have h1 := (colorGraph c hs i).cross_nonneg (diff B V) U
  change 3≤U.length ∧ 3≤V.length ∧ (colorGraph c hs i).cross U V≤(U.length : Int)+V.length
  exact ⟨by omega,by omega,by omega⟩

end Colour

section Cross
variable {V : Type} [DecidableEq V] (L : Graph V)

def BinaryGaps (A B : List V) : Prop :=
  ∃ x∈A, ∃ y∈B, ∃ p∈A, ∃ q∈B,
    x≠p ∧ y≠q ∧ L.adj x y=false ∧ L.adj p q=false

omit [DecidableEq V] in
theorem candidate_gap {A B : List V} (ha : 3≤A.length) (hb : 3≤B.length)
    (hcap : L.cross A B≤(A.length : Int)+B.length) :
    ∃ x∈A, ∃ y∈B, L.adj x y=false := by
  apply Classical.byContradiction
  intro h
  have he := L.cross_ge_of_deg A B B.length (fun x hx => by
    have hh : B.filter (L.adj x)=B := List.filter_eq_self.mpr (fun y hy => by
      cases h' : L.adj x y
      · exact False.elim (h ⟨x,hx,y,hy,h'⟩)
      · rfl)
    change B.length≤(B.filter (L.adj x)).length
    simp [hh])
  have hp := Int.mul_nonneg (a := (A.length : Int)-3) (b := (B.length : Int)-3) (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub] at hp
  omega

theorem bipartite_star_cross {A B : List V}
    (hA : Clique L A) (hB : Clique L B) (hdis : ∀ x∈A,x∉B)
    (ha : 3≤A.length) (hb : 3≤B.length)
    (hNo : ¬BinaryGaps L A B) : (A.length : Int)+B.length ≤ L.cross A B := by
  let W := A++B
  let G := opposite L
  have hn : W.Nodup := List.nodup_append.mpr ⟨hA.1,hB.1,fun x hx y hy he => hdis x hx (he ▸ hy)⟩
  have opposite_cross {x y : V} (hx : x∈W) (hy : y∈W) (hxy : G.adj x y=true) :
      (x∈A ∧ y∈B) ∨ (x∈B ∧ y∈A) := by
    have ⟨hne,h0⟩ := opp_split L hxy
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · exact False.elim (by rw [hA.2 x hx y hy hne] at h0; contradiction)
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
    · exact False.elim (by rw [hB.2 x hx y hy hne] at h0; contradiction)
  have ht : TriangleFreeOn G W := by
    intro x hx y hy z hz hxy hxz hyz
    have ha := opposite_cross hx hy hxy
    have hb := opposite_cross hx hz hxz
    have hc := opposite_cross hy hz hyz
    grind
  have hcover : ∃ q∈W, G.Ind (W.erase q) := by
    apply Classical.byContradiction
    intro hno
    have hm : ∀ q∈W, ¬G.Ind (W.erase q) := fun q hq hI => hno ⟨q,hq,hI⟩
    obtain ⟨x,y,p,q,hn',hS,hxy,hpq⟩ := disjoint_or_star G hn
      (by simp [W]; omega) hm ht
    have hx : x∈W := hS (by simp)
    have hy : y∈W := hS (by simp)
    have hp : p∈W := hS (by simp)
    have hq : q∈W := hS (by simp)
    have hh : x≠p ∧ x≠q ∧ y≠p ∧ y≠q := by simp at hn'; grind
    have hxy' := (opp_split L hxy).2
    have hpq' := (opp_split L hpq).2
    have hyx' := (L.symm _ _).trans hxy'
    have hqp' := (L.symm _ _).trans hpq'
    apply hNo
    unfold BinaryGaps
    have h1 := opposite_cross hx hy hxy
    have h2 := opposite_cross hp hq hpq
    grind
  obtain ⟨q,hq,hI⟩ := hcover
  have full {a b : V} (ha : a∈A) (hb : b∈B) (haq : a≠q) (hbq : b≠q) :
      L.adj a b=true := by
    have hne : a≠b := fun he => hdis a ha (he ▸ hb)
    have haW := (List.mem_erase_of_ne haq).mpr (show a∈W from List.mem_append.mpr (Or.inl ha))
    have hbW := (List.mem_erase_of_ne hbq).mpr (show b∈W from List.mem_append.mpr (Or.inr hb))
    exact (red_clique_of_opposite L hI).2 _ haW _ hbW hne
  rcases List.mem_append.mp hq with hqA|hqB
  · have hqB := hdis q hqA
    have he := L.cross_ge_of_deg (A.erase q) B B.length (fun a ha => by
      have haq : a≠q := fun e => hA.1.not_mem_erase (e ▸ ha)
      have hh : B.filter (L.adj a)=B := List.filter_eq_self.mpr
        (fun b hb => full (List.erase_sublist.subset ha) hb haq (fun h => hqB (h ▸ hb)))
      change B.length≤(B.filter (L.adj a)).length
      simp [hh])
    rw [List.length_erase_of_mem hqA] at he
    have hcast : ((A.length-1 : Nat) : Int)=(A.length : Int)-1 := by omega
    rw [hcast] at he
    have hsum := L.cross_perm_left (List.perm_cons_erase hqA) B
    rw [Graph.cross_cons] at hsum
    have hpol := Int.mul_nonneg (a:=(A.length : Int)-3) (b:=(B.length : Int)-3) (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub] at hpol he
    omega
  · have hqA : q∉A := fun hh => hdis q hh hqB
    have he := L.cross_ge_of_deg (B.erase q) A A.length (fun b hb => by
      have hbq : b≠q := fun e => hB.1.not_mem_erase (e ▸ hb)
      have hh : A.filter (L.adj b)=A := List.filter_eq_self.mpr
        (fun a ha => (L.symm _ _).trans (full ha (List.erase_sublist.subset hb) (fun h => hqA (h ▸ ha)) hbq))
      change A.length≤(A.filter (L.adj b)).length
      simp [hh])
    rw [List.length_erase_of_mem hqB] at he
    have hcast : ((B.length-1 : Nat) : Int)=(B.length : Int)-1 := by omega
    rw [hcast] at he
    have hsum := L.cross_perm_left (List.perm_cons_erase hqB) A
    rw [Graph.cross_cons,L.cross_sym B A] at hsum
    have hpol := Int.mul_nonneg (a:=(A.length : Int)-3) (b:=(B.length : Int)-3) (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub] at hpol he
    rw [Int.mul_comm (B.length : Int) (A.length : Int)] at he
    omega

end Cross

section Cross
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem candidate_total {A B C : List V}
    (hA : Clique L A) (hB : Clique L B) (hC : Clique L C)
    (hab : ∀ a∈A,a∉B) (hac : ∀ a∈A,a∉C) (hbc : ∀ b∈B,b∉C)
    (ha : 3≤A.length) (hb : 3≤B.length) (hc : 3≤C.length)
    (hAB : L.cross A B≤(A.length : Int)+B.length)
    (hBC : L.cross B C≤(B.length : Int)+C.length)
    (hCA : L.cross C A≤(C.length : Int)+A.length)
    (hTri : ∀ a∈A, ∀ b∈B, ∀ c∈C,
      L.adj a b=false → L.adj b c=false → L.adj c a=false → False) :
    (A.length : Int)+B.length+C.length≤L.cross A B+L.cross B C+L.cross C A := by
  have one (A B C : List V) (ha : 3≤A.length) (hb : 3≤B.length)
      (hAB : L.cross A B≤(A.length : Int)+B.length)
      (hits : ∀ a∈A, ∀ b∈B, ∀ c∈C, L.adj a b=false → L.adj c a=true ∨ L.adj c b=true) :
      (C.length : Int)≤L.cross C A+L.cross C B := by
    obtain ⟨x,hx,y,hy,hxy⟩ := candidate_gap L ha hb hAB
    have hh := L.cross_ge_of_deg C (A++B) 1 (fun z hz => by
      rcases hits x hx y hy z hz hxy with hh|hh
      · exact deg_pos L (List.mem_append.mpr (Or.inl hx)) hh
      · exact deg_pos L (List.mem_append.mpr (Or.inr hy)) hh)
    rw [Graph.cross_append_right] at hh
    omega
  have two (A B C : List V) (hdis : ∀ a∈A,a∉B) (hg : BinaryGaps L A B)
      (hits : ∀ a∈A, ∀ b∈B, ∀ c∈C, L.adj a b=false → L.adj c a=true ∨ L.adj c b=true) :
      2*(C.length : Int)≤L.cross C A+L.cross C B := by
    obtain ⟨x,hx,y,hy,p,hp,q,hq,hxp,hyq,hxy,hpq⟩ := hg
    have hh := L.cross_ge_of_deg C (A++B) 2 (fun z hz => by
      rcases hits x hx y hy z hz hxy with h1|h1 <;> rcases hits p hp q hq z hz hpq with h2|h2
      · exact deg_two L (List.mem_append.mpr (Or.inl hx)) (List.mem_append.mpr (Or.inl hp)) hxp h1 h2
      · exact deg_two L (List.mem_append.mpr (Or.inl hx)) (List.mem_append.mpr (Or.inr hq))
          (fun he => hdis x hx (he ▸ hq)) h1 h2
      · exact deg_two L (List.mem_append.mpr (Or.inr hy)) (List.mem_append.mpr (Or.inl hp))
          (fun he => hdis p hp (he ▸ hy)) h1 h2
      · exact deg_two L (List.mem_append.mpr (Or.inr hy)) (List.mem_append.mpr (Or.inr hq)) hyq h1 h2)
    rw [Graph.cross_append_right] at hh
    omega
  have hitsAB : ∀ a∈A, ∀ b∈B, ∀ c∈C, L.adj a b=false → L.adj c a=true ∨ L.adj c b=true := by
    intro a ha b hb c hc hab
    cases h1 : L.adj c a <;> cases h2 : L.adj c b <;> simp
    exact hTri a ha b hb c hc hab ((L.symm _ _).trans h2) h1
  have hitsBC : ∀ b∈B, ∀ c∈C, ∀ a∈A, L.adj b c=false → L.adj a b=true ∨ L.adj a c=true := by
    intro b hb c hc a ha hbc
    cases h1 : L.adj a b <;> cases h2 : L.adj a c <;> simp
    exact hTri a ha b hb c hc h1 hbc ((L.symm _ _).trans h2)
  have hitsCA : ∀ c∈C, ∀ a∈A, ∀ b∈B, L.adj c a=false → L.adj b c=true ∨ L.adj b a=true := by
    intro c hc a ha b hb hca
    cases h1 : L.adj b c <;> cases h2 : L.adj b a <;> simp
    exact hTri a ha b hb c hc ((L.symm _ _).trans h2) h1 hca
  by_cases habG : BinaryGaps L A B
  · by_cases hbcG : BinaryGaps L B C
    · by_cases hcaG : BinaryGaps L C A
      · have h1 := two A B C hab habG hitsAB
        have h2 := two B C A hbc hbcG hitsBC
        have h3 := two C A B (fun c hc h => hac c h hc) hcaG hitsCA
        rw [L.cross_sym C B] at h1
        rw [L.cross_sym A C] at h2
        rw [L.cross_sym B A] at h3
        omega
      · have h1 := bipartite_star_cross L hC hA (fun c hc h => hac c h hc) hc ha hcaG
        have h2 := one C A B hc ha hCA hitsCA
        rw [L.cross_sym B A] at h2
        omega
    · have h1 := bipartite_star_cross L hB hC hbc hb hc hbcG
      have h2 := one B C A hb hc hBC hitsBC
      rw [L.cross_sym A C] at h2
      omega
  · have h1 := bipartite_star_cross L hA hB hab ha hb habG
    have h2 := one A B C ha hb hAB hitsAB
    rw [L.cross_sym C B] at h2
    omega

end Cross

section Final
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
local notation "G" => colorGraph c hs i

include hb in
theorem no_three14_F43 {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=43)
    (he : (colorGraph c hs i).edges2 S≤626) : ¬ThreeDisjoint14 G S := by
  intro hh
  obtain ⟨A,B,C,hA,hBc,hC,hAL,hBL,hCL,hKn,hKS⟩ := hh
  let K := A++B++C
  have hKL : K.length=42 := by simp [K,hAL,hBL,hCL]
  have hAS : A⊆S := fun _ hz => hKS (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hz))))
  have hBS : B⊆S := fun _ hz => hKS (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hz))))
  have hCS : C⊆S := fun _ hz => hKS (List.mem_append.mpr (Or.inr hz))
  have hsn := List.nodup_append.mp hKn
  have hab : ∀ w∈A,w∉B := fun w hw hb => (List.nodup_append.mp hsn.1).2.2 _ hw _ hb rfl
  have hac : ∀ w∈A,w∉C := fun w hw hc => hsn.2.2 _ (List.mem_append.mpr (Or.inl hw)) _ hc rfl
  have hbc : ∀ w∈B,w∉C := fun w hw hc => hsn.2.2 _ (List.mem_append.mpr (Or.inr hw)) _ hc rfl
  let D := diff S K
  have hDL : D.length=1 := by
    have h := diff_len hn hKn hKS
    change D.length+K.length=S.length at h
    omega
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hDL
  have hxD : x∈D := by simp [hx]
  obtain ⟨hxS,hxK⟩ := mem_diff.mp hxD
  have hxA : x∉A := fun h => hxK (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h))))
  have hxB : x∉B := fun h => hxK (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h))))
  have hxC : x∉C := fun h => hxK (List.mem_append.mpr (Or.inr h))
  let U := (colorGraph c hs i).outside A [x]
  let V := (colorGraph c hs i).outside B [x]
  let W := (colorGraph c hs i).outside C [x]
  have hUA : U⊆A := (List.filter_sublist ..).subset
  have hVB : V⊆B := (List.filter_sublist ..).subset
  have hWC : W⊆C := (List.filter_sublist ..).subset
  have hU : Clique G U := ⟨(List.filter_sublist ..).nodup hA.1,
    fun a ha b hb he => hA.2 _ (hUA ha) _ (hUA hb) he⟩
  have hV : Clique G V := ⟨(List.filter_sublist ..).nodup hBc.1,
    fun a ha b hb he => hBc.2 _ (hVB ha) _ (hVB hb) he⟩
  have hW : Clique G W := ⟨(List.filter_sublist ..).nodup hC.1,
    fun a ha b hb he => hC.2 _ (hWC ha) _ (hWC hb) he⟩
  have hXH := hSH hxS
  have ⟨hu,hv,huv⟩ := candidate_cross_cap_H91 hs hb i hc hA hBc
    (fun _ hz => hSH (hAS hz)) (fun _ hz => hSH (hBS hz)) hAL hBL hab hXH hxA hxB
  have ⟨_,hw,hvw⟩ := candidate_cross_cap_H91 hs hb i hc hBc hC
    (fun _ hz => hSH (hBS hz)) (fun _ hz => hSH (hCS hz)) hBL hCL hbc hXH hxB hxC
  have ⟨_,_,hwu⟩ := candidate_cross_cap_H91 hs hb i hc hC hA
    (fun _ hz => hSH (hCS hz)) (fun _ hz => hSH (hAS hz)) hCL hAL
      (fun z hz h => hac z h hz) hXH hxC hxA
  have ht := candidate_total G hU hV hW (fun z hz h => hab z (hUA hz) (hVB h))
    (fun z hz h => hac z (hUA hz) (hWC h)) (fun z hz h => hbc z (hVB hz) (hWC h))
    hu hv hw huv hvw hwu (by
      intro a ha b hb' d hd h1 h2 h3
      have aA := hUA ha
      have bB := hVB hb'
      have dC := hWC hd
      have hnab : a≠b := fun h => hab a aA (h ▸ bB)
      have hnad : a≠d := fun h => hac a aA (h ▸ dC)
      have hnbd : b≠d := fun h => hbc b bB (h ▸ dC)
      have hi := ind_triple G hnab hnad hnbd h1 (((colorGraph c hs i).symm _ _).trans h3) h2
      have hI := (colorGraph c hs i).ind_cons (v:=x) hi (by simp; exact ⟨fun h => hxA (h ▸ aA),
        fun h => hxB (h ▸ bB),fun h => hxC (h ▸ dC)⟩) (by
          intro y hy
          simp at hy
          rcases hy with rfl|rfl|rfl
          · exact ((colorGraph c hs i).outside_mem.mp ha).2.2 x (by simp)
          · exact ((colorGraph c hs i).outside_mem.mp hb').2.2 x (by simp)
          · exact ((colorGraph c hs i).outside_mem.mp hd).2.2 x (by simp))
      have hh := hB [x,a,b,d]
        (by simpa using And.intro hxS (And.intro (hAS aA) (And.intro (hBS bB) (hCS dC)))) hI
      simp at hh)
  have mono {A B U V : List (Fin 226)} (hA : A.Nodup) (hB : B.Nodup)
      (hUn : U.Nodup) (hVn : V.Nodup) (hu : U⊆A) (hv : V⊆B) : (colorGraph c hs i).cross U V≤(colorGraph c hs i).cross A B := by
    have hL := (colorGraph c hs i).cross_perm_left (diff_perm hA hUn hu) B
    have hR := (colorGraph c hs i).cross_perm_left (diff_perm hB hVn hv) U
    rw [Graph.cross_append_left] at hL hR
    rw [(colorGraph c hs i).cross_sym B U,(colorGraph c hs i).cross_sym V U] at hR
    have h1 := (colorGraph c hs i).cross_nonneg (diff A U) B
    have h2 := (colorGraph c hs i).cross_nonneg (diff B V) U
    omega
  have hm1 := mono hA.1 hBc.1 hU.1 hV.1 hUA hVB
  have hm2 := mono hBc.1 hC.1 hV.1 hW.1 hVB hWC
  have hm3 := mono hC.1 hA.1 hW.1 hU.1 hWC hUA
  have hcU := one_candidates G hxA
  have hcV := one_candidates G hxB
  have hcW := one_candidates G hxC
  change U.length+(colorGraph c hs i).deg A x=A.length at hcU
  change V.length+(colorGraph c hs i).deg B x=B.length at hcV
  change W.length+(colorGraph c hs i).deg C x=C.length at hcW
  have hPart := diff_perm hn hKn hKS
  change D++K~S at hPart
  rw [hx] at hPart
  have h1 := edges2_partition G hPart
  have h2 := edges2_partition G (List.Perm.refl K)
  change (colorGraph c hs i).edges2 K=(colorGraph c hs i).edges2 (A++B)+(colorGraph c hs i).edges2 C+2*(colorGraph c hs i).cross (A++B) C at h2
  have h3 := edges2_partition G (List.Perm.refl (A++B))
  change (colorGraph c hs i).edges2 (A++B)=(colorGraph c hs i).edges2 A+(colorGraph c hs i).edges2 B+2*(colorGraph c hs i).cross A B at h3
  rw [(colorGraph c hs i).deg_self_single,Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h1
  rw [Graph.cross_append_left,(colorGraph c hs i).cross_sym A C] at h2
  have hdeg : (colorGraph c hs i).deg K x=(colorGraph c hs i).deg A x+(colorGraph c hs i).deg B x+(colorGraph c hs i).deg C x := by simp [K,(colorGraph c hs i).deg_append,Nat.add_assoc]
  rw [hdeg] at h1
  rw [clique_edges14 G hC hCL] at h2
  rw [clique_edges14 G hA hAL,clique_edges14 G hBc hBL] at h3
  change (U.length : Int)+V.length+W.length≤(colorGraph c hs i).cross U V+(colorGraph c hs i).cross V W+(colorGraph c hs i).cross W U at ht
  omega

include hb in
theorem f43_sharp_H91 {H S : List (Fin 226)} (hc : (colorGraph c hs i).MinCore 15 H 6)
    (hn : S.Nodup) (hSH : S⊆H) (hB : (colorGraph c hs i).Bound S 3) (hL : S.length=43) : 628≤(colorGraph c hs i).edges2 S := by
  apply Classical.byContradiction
  intro h
  have hpar := (colorGraph c hs i).edges2_even S
  have he : (colorGraph c hs i).edges2 S≤626 := by omega
  exact h (f43_sharp_of_no_three hs hb i hc hn hSH hB hL (no_three14_F43 hs hb i hc hn hSH hB hL he))

end Final

/-- Only the 44-vertex sharp edge bound in H91 remains. -/
theorem erdos617_r15_of_sharp44
    (sharp44 : ∀ (c : Fin 226 → Fin 226 → Fin 15)
      (hs : ∀ x y, c x y=c y x) (_hb : EG617.Balanced 15 c) (i : Fin 15)
      (H S : List (Fin 226)), (colorGraph c hs i).MinCore 15 H 6 →
      (colorGraph c hs i).pot 15 H 6≤211 → S.Nodup → S⊆H →
      (colorGraph c hs i).Bound S 3 → S.length=44 → 682≤(colorGraph c hs i).edges2 S) :
    EG617.P 15 := by
  apply erdos617_r15_of_sharp91
  intro c hs hb i H hc hP S hn hSH hB
  exact ⟨f43_sharp_H91 hs hb i hc hn hSH hB,sharp44 c hs hb i H S hc hP hn hSH hB⟩

#print axioms clique14_overlap_H91
#print axioms f43_tight_star_regular
#print axioms f43_leaf_witness
#print axioms f43_star_excess
#print axioms no_three14_F43
#print axioms f43_sharp_H91
#print axioms erdos617_r15_of_sharp44
end EG617R15Sharp
