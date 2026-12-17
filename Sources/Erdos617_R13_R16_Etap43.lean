import Erdos617_R13_R16_Etap42
namespace EG617R12Triples
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem no_ind4 {S : List V} (hB : L.Bound S 3)
    {a b c d : V} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (hne : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d)
    (hab : L.adj a b=false) (hac : L.adj a c=false) (had : L.adj a d=false)
    (hbc : L.adj b c=false) (hbd : L.adj b d=false) (hcd : L.adj c d=false) : False := by
  obtain ⟨hn1,hn2,hn3,hn4,hn5,hn6⟩ := hne
  have ht := ind_triple L hn4 hn5 hn6 hbc hbd hcd
  have hI := L.ind_cons (v:=a) ht (by simp [hn1,hn2,hn3]) (by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl <;> assumption)
  have he := hB [a,b,c,d] (by simpa using And.intro ha (And.intro hb (And.intro hc hd))) hI
  simp at he

omit [DecidableEq V] in
theorem single_intersection_of_three {S A B C : List V} (hBnd : L.Bound S 3)
    (hA : Ind3 L S A) (hB : Ind3 L S B) (hC : Ind3 L S C)
    (hNone : ∀ z∈A,z∈B → z∉C)
    {p q r : V} (hpA : p∈A) (hpB : p∈B)
    (hqA : q∈A) (hqC : q∈C) (hrB : r∈B) (hrC : r∈C) :
    ∀ z∈A,z∈B → z=p := by
  intro z hzA hzB
  apply Classical.byContradiction
  intro hzp
  have hzC := hNone z hzA hzB
  have hpC := hNone p hpA hpB
  have hqB : q∉B := fun h => hNone q hqA h hqC
  have hrA : r∉A := fun h => hNone r h hrB hrC
  have hne : p≠z ∧ p≠q ∧ p≠r ∧ z≠q ∧ z≠r ∧ q≠r := by grind
  exact no_ind4 L hBnd (hA.1 hpA) (hA.1 hzA) (hA.1 hqA) (hB.1 hrB) hne
    (hA.2.1.2 p hpA z hzA) (hA.2.1.2 p hpA q hqA) (hB.2.1.2 p hpB r hrB)
    (hA.2.1.2 z hzA q hqA) (hB.2.1.2 z hzB r hrB) (hC.2.1.2 q hqC r hrC)

omit [DecidableEq V] in
theorem three_intersections_unique {S A B C : List V} (hBnd : L.Bound S 3)
    (hA : Ind3 L S A) (hB : Ind3 L S B) (hC : Ind3 L S C)
    (hNone : ∀ z∈A,z∈B → z∉C)
    {p q r : V} (hpA : p∈A) (hpB : p∈B)
    (hqA : q∈A) (hqC : q∈C) (hrB : r∈B) (hrC : r∈C) :
    (∀ z∈A,z∈B → z=p) ∧ (∀ z∈A,z∈C → z=q) ∧ (∀ z∈B,z∈C → z=r) := by
  refine ⟨single_intersection_of_three L hBnd hA hB hC hNone hpA hpB hqA hqC hrB hrC,?_,?_⟩
  · exact single_intersection_of_three L hBnd hA hC hB
      (fun z hz hzc hzb => hNone z hz hzb hzc) hqA hqC hpA hpB hrC hrB
  · exact single_intersection_of_three L hBnd hB hC hA
      (fun z hzb hzc hza => hNone z hza hzb hzc) hrB hrC hpB hpA hqC hqA

theorem third_vertex {T : List V} (hn : T.Nodup) (hL : T.length=3)
    {p q : V} (hp : p∈T) (hq : q∈T) (hne : p≠q) :
    ∃ z∈T, z≠p ∧ z≠q ∧ T~[p,q,z] := by
  let R := diff T [p,q]
  have hn' : [p,q].Nodup := by simp [hne]
  have hsub : [p,q]⊆T := by simpa using And.intro hp hq
  have hh := diff_len hn hn' hsub
  change R.length+2=T.length at hh
  have hRL : R.length=1 := by omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hRL
  have hzR : z∈R := by simp [hz]
  obtain ⟨hzT,hzN⟩ := mem_diff.mp hzR
  have he : z≠p ∧ z≠q := by simpa using hzN
  have hperm := (diff_perm hn hn' hsub).symm
  change T~R++[p,q] at hperm
  rw [hz] at hperm
  have hcomm : [z]++[p,q]~[p,q]++[z] := List.perm_append_comm
  exact ⟨z,hzT,he.1,he.2,hperm.trans hcomm⟩

/-- The non-disjoint case is represented by six distinct vertices in the
order used by the C2 arithmetic checker. -/
theorem c1_or_c2 {S : List V} (hBnd : L.Bound S 3) (hne : S≠[])
    (hAvoid : ∀ x∈S,∃ U : List V, Ind3 L S U ∧ x∉U) :
    (∃ A B : List V, Ind3 L S A ∧ Ind3 L S B ∧ ∀ x∈A,x∉B) ∨
    (∃ p q r a b c : V, [p,q,r,c,b,a].Nodup ∧ Ind3 L S [p,q,r] ∧
      Ind3 L S [q,r,c] ∧ Ind3 L S [p,r,b] ∧ Ind3 L S [p,q,a]) := by
  by_cases h : ∃ A B : List V, Ind3 L S A ∧ Ind3 L S B ∧ ∀ x∈A,x∉B
  · exact Or.inl h
  right
  have meet {A B : List V} (hA : Ind3 L S A) (hB : Ind3 L S B) :
      ∃ z∈A,z∈B := by
    apply Classical.byContradiction
    intro hn
    exact h ⟨A,B,hA,hB,fun x hx hy => hn ⟨x,hx,hy⟩⟩
  obtain ⟨A,B,C,hA,hB,hC,hNone⟩ := independent_family_empty L hBnd hne hAvoid
  obtain ⟨p,hpA,hpB⟩ := meet hA hB
  obtain ⟨q,hqA,hqC⟩ := meet hA hC
  obtain ⟨r,hrB,hrC⟩ := meet hB hC
  have hpC := hNone p hpA hpB
  have hqB : q∉B := fun h => hNone q hqA h hqC
  have hrA : r∉A := fun h => hNone r h hrB hrC
  have hpq : p≠q := fun e => hpC (e ▸ hqC)
  have hpr : p≠r := fun e => hpC (e ▸ hrC)
  have hqr : q≠r := fun e => hqB (e ▸ hrB)
  obtain ⟨u,huA,hup,huq,huP⟩ := third_vertex hA.2.1.1 hA.2.2 hpA hqA hpq
  obtain ⟨v,hvB,hvp,hvr,hvP⟩ := third_vertex hB.2.1.1 hB.2.2 hpB hrB hpr
  obtain ⟨w,hwC,hwq,hwr,hwP⟩ := third_vertex hC.2.1.1 hC.2.2 hqC hrC hqr
  obtain ⟨hAB,hAC,hBC⟩ := three_intersections_unique L hBnd hA hB hC hNone hpA hpB hqA hqC hrB hrC
  have huB : u∉B := fun h => hup (hAB u huA h)
  have huC : u∉C := fun h => huq (hAC u huA h)
  have hvA : v∉A := fun h => hvp (hAB v h hvB)
  have hvC : v∉C := fun h => hvr (hBC v hvB h)
  have hwA : w∉A := fun h => hwq (hAC w h hwC)
  have hwB : w∉B := fun h => hwr (hBC w h hwC)
  have hn' : [p,q,r,w,v,u].Nodup := by simp; grind
  have hTri : Ind3 L S [p,q,r] :=
    ⟨by simpa using And.intro (hA.1 hpA) (And.intro (hA.1 hqA) (hB.1 hrB)),
    ind_triple L hpq hpr hqr (hA.2.1.2 p hpA q hqA) (hB.2.1.2 p hpB r hrB)
      (hC.2.1.2 q hqC r hrC),rfl⟩
  have move {T P : List V} (hm : Ind3 L S T) (hp : T~P) : Ind3 L S P :=
    ⟨fun _ hz => hm.1 (hp.mem_iff.mpr hz),⟨hp.nodup_iff.mp hm.2.1.1,
      fun x hx y hy => hm.2.1.2 x (hp.mem_iff.mpr hx) y (hp.mem_iff.mpr hy)⟩,
      hp.length_eq.symm.trans hm.2.2⟩
  exact ⟨p,q,r,u,v,w,hn',hTri,move hC hwP,move hB hvP,move hA huP⟩

end Generic
#print axioms c1_or_c2
section G35
open EG617R12Local EG617R12G35
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)

include hb in
theorem g35_c1_or_c2 {S B : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 (colorGraph c hs i) S) (hBnd : (colorGraph c hs i).Bound S 3)
    (hB : Clique (colorGraph c hs i) B) (hBS : B⊆S) (hBL : B.length=11) :
    let L := colorGraph c hs i
    let O := diff S B
    (∃ J K : List (Fin 145), Ind3 L O J ∧ Ind3 L O K ∧ ∀ z∈J,z∉K) ∨
    (∃ p q r a b c : Fin 145, [p,q,r,c,b,a].Nodup ∧ Ind3 L O [p,q,r] ∧
      Ind3 L O [q,r,c] ∧ Ind3 L O [p,r,b] ∧ Ind3 L O [p,q,a]) := by
  let L := colorGraph c hs i
  let O := diff S B
  have hL := diff_len hn hB.1 hBS
  change O.length+B.length=S.length at hL
  have hne : O≠[] := by intro he; simp [he,hBL,hS] at hL
  have hAvoid (x : Fin 145) (_ : x∈O) : ∃ J : List (Fin 145), Ind3 L O J ∧ x∉J := by
    obtain ⟨J,hJ,hI,hJL,_⟩ :=
      g35_triple_avoiding hs hb i hn hS hK hBnd hB hBS (by omega) x
    refine ⟨J,⟨fun _ hz => List.erase_sublist.subset (hJ hz),hI,hJL⟩,?_⟩
    exact fun hx => (diff_nodup hn : O.Nodup).not_mem_erase (hJ hx)
  exact c1_or_c2 L (L.bound_mono hBnd diff_sub) hne hAvoid
end G35
#print axioms g35_c1_or_c2
end EG617R12Triples
