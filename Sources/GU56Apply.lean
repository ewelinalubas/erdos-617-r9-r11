import GUTransversal
import Erdos617_R13_R16_Etap6

namespace GUTransversal
open List EG617Core EG617Local EG617Regular EG617Small EG617Residues
set_option autoImplicit false
set_option maxHeartbeats 0

def LowClique {V : Type} (G : Graph V) (S B : List V) : Prop :=
  B⊆S ∧ Clique G B ∧ B.length=10 ∧ ∀ x∈B,G.deg S x≤13

section Geometry
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {S : List V}

theorem mem_closed_of {v x : V} (hx : x∈S) (he : x=v ∨ G.adj v x=true) :
    x∈G.closed S v := by
  apply List.mem_filter.mpr
  rcases he with rfl|he
  · simp [hx]
  · simp [hx,he]

theorem closed_of_clique {B : List V} (hB : B⊆S) (hC : Clique G B) {v : V} (hv : v∈B) :
    B⊆G.closed S v := by
  intro x hx
  by_cases hn : x=v
  · exact mem_closed_of G (hB hx) (Or.inl hn)
  · exact mem_closed_of G (hB hx) (Or.inr (hC.2 v hv x hx (Ne.symm hn)))

theorem pair_common_cap (hn : S.Nodup) {x y : V} {J : List V}
    (hJn : J.Nodup) (hJx : J⊆G.closed S x) (hJy : J⊆G.closed S y) :
    S.length+J.length ≤ (G.outside S [x,y]).length+
      (G.closed S x).length+(G.closed S y).length := by
  let F := G.outside S [x,y]
  let X := G.closed S x
  let Y := G.closed S y
  let Z := diff Y J
  have hYn : Y.Nodup := (List.filter_sublist ..).nodup hn
  have hz := diff_len hYn hJn hJy
  change Z.length+J.length=Y.length at hz
  have hSub : S⊆F++X++Z := by
    intro w hw
    by_cases hwX : w∈X
    · exact List.mem_append_left _ (List.mem_append_right _ hwX)
    · by_cases hwY : w∈Y
      · exact List.mem_append_right _ (mem_diff.mpr ⟨hwY,fun h=>hwX (hJx h)⟩)
      · have hnX : w≠x := fun h=>hwX (mem_closed_of G hw (Or.inl h))
        have hnY : w≠y := fun h=>hwY (mem_closed_of G hw (Or.inl h))
        have haX : G.adj x w=false := by
          cases h : G.adj x w
          · rfl
          · exact False.elim (hwX (mem_closed_of G hw (Or.inr h)))
        have haY : G.adj y w=false := by
          cases h : G.adj y w
          · rfl
          · exact False.elim (hwY (mem_closed_of G hw (Or.inr h)))
        have hwF : w∈F := G.outside_mem.mpr ⟨hw,by simp [hnX,hnY],by
          intro v hv
          rcases (show v=x ∨ v=y by simpa using hv) with rfl|rfl
          · exact haX
          · exact haY⟩
        exact List.mem_append_left _ (List.mem_append_left _ hwF)
  have hl := hn.length_le_of_subset hSub
  simp only [List.length_append] at hl
  change S.length+J.length ≤ F.length+X.length+Y.length
  omega

theorem low_clique_disjoint_of_new (hn : S.Nodup) (hSL : S.length=56)
    (hNo : ∀ A : List V, A⊆S → Clique G A → A.length=11 → False)
    (hPair : ∀ x∈S,∀ y∈S,x≠y → G.adj x y=false → (G.outside S [x,y]).length≤32)
    {A B : List V} (hA : LowClique G S A) (hB : LowClique G S B)
    {u : V} (huB : u∈B) (huA : u∉A) : ∀ w∈A,w∉B := by
  obtain ⟨hAS,hAC,hAL,hAD⟩ := hA
  obtain ⟨hBS,hBC,hBL,hBD⟩ := hB
  intro w hwA hwB
  let Z := diff B A
  let J := B.filter A.contains
  let U := A++Z
  have hJn : J.Nodup := (List.filter_sublist ..).nodup hBC.1
  have hJA : J⊆A := fun _ hz=>by simpa using (List.mem_filter.mp hz).2
  have hJB : J⊆B := (List.filter_sublist ..).subset
  have hJp : J++Z~B := List.filter_append_perm A.contains B
  have hJlen := hJp.length_eq
  simp only [List.length_append,hBL] at hJlen
  have hUn : U.Nodup := List.nodup_append.mpr
    ⟨hAC.1,diff_nodup hBC.1,fun v hv z hz e=>(mem_diff.mp hz).2 (e ▸ hv)⟩
  have hUS : U⊆S := fun _ hz=>(List.mem_append.mp hz).elim (fun h=>hAS h) (fun h=>hBS (diff_sub h))
  have hUC : U⊆G.closed S w := fun _ hz=>(List.mem_append.mp hz).elim
    (fun h=>closed_of_clique G hAS hAC hwA h) (fun h=>closed_of_clique G hBS hBC hwB (diff_sub h))
  have hUL := hUn.length_le_of_subset hUC
  have hwC := G.closed_length hn (hAS hwA)
  have hwD := hAD w hwA
  simp only [U,List.length_append] at hUL
  have hJ6 : 6≤J.length := by omega
  have hUP : 11≤U.length := by
    have hz : u∈Z := mem_diff.mpr ⟨huB,huA⟩
    have hp := List.length_pos_of_mem hz
    simp only [U,List.length_append]
    omega
  have hxEx : ∃ x∈A, ∃ y∈Z, x∉B ∧ G.adj x y=false := by
    by_cases h : ∃ x∈A, ∃ y∈Z, x∉B ∧ G.adj x y=false
    · exact h
    · exfalso
      have hCross (x : V) (hx : x∈A) (y : V) (hy : y∈Z) : G.adj x y=true := by
        have hya := (mem_diff.mp hy).2
        by_cases hxB : x∈B
        · exact hBC.2 x hxB y (diff_sub hy) (fun e=>hya (e ▸ hx))
        · cases he : G.adj x y
          · exact False.elim (h ⟨x,hx,y,hy,hxB,he⟩)
          · rfl
      have hU : Clique G U := by
        refine ⟨hUn,?_⟩
        intro x hx y hy hne
        rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
        · exact hAC.2 x hx y hy hne
        · exact hCross x hx y hy
        · exact (G.symm x y).trans (hCross y hy x hx)
        · exact hBC.2 x (diff_sub hx) y (diff_sub hy) hne
      let F := U.take 11
      have hfu : F⊆U := (List.take_sublist ..).subset
      have hFn : F.Nodup := (List.take_sublist ..).nodup hUn
      have hFL : F.length=11 := by simp [F,List.length_take,Nat.min_eq_left hUP]
      exact hNo F (fun _ hz=>hUS (hfu hz)) ⟨hFn,fun x hx y hy=>hU.2 x (hfu hx) y (hfu hy)⟩ hFL
  obtain ⟨x,hx,y,hy,hxB,hxy⟩ := hxEx
  have hyB := diff_sub hy
  have hne : x≠y := fun e=>hxB (e.symm ▸ hyB)
  have hc := pair_common_cap G hn hJn
    (fun _ hz=>closed_of_clique G hAS hAC hx (hJA hz))
    (fun _ hz=>closed_of_clique G hBS hBC hyB (hJB hz))
  have hF := hPair x (hAS hx) y (hBS hyB) hne hxy
  have hX := G.closed_length hn (hAS hx)
  have hY := G.closed_length hn (hBS hyB)
  have hdX := hAD x hx
  have hdY := hBD y hyB
  omega

end Geometry
#print axioms low_clique_disjoint_of_new

section Packing
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {S : List V}

def high12 (S A : List V) : List V := A.filter fun x => decide (12 < G.deg S x)

theorem high12_charge {A : List V} (hn : A.Nodup) (hD : ∀ x∈A,12≤G.deg S x) :
    12*(A.length : Int)+(high12 G S A).length≤G.cross A S := by
  let B := high12 G S A
  let C := diff A B
  have hnB : B.Nodup := (List.filter_sublist ..).nodup hn
  have hBs : B⊆A := (List.filter_sublist ..).subset
  have hP : C++B~A := diff_perm hn hnB hBs
  have hLL := hP.length_eq
  rw [List.length_append] at hLL
  have hc := G.cross_ge_of_deg C S 12 (fun x hx=>hD x (diff_sub hx))
  have hb := G.cross_ge_of_deg B S 13 (fun x hx=>of_decide_eq_true (List.mem_filter.mp hx).2)
  have he := G.cross_perm_left hP S
  rw [G.cross_append_left] at he
  change _+(B.length : Int)≤_
  omega

def LowPacking (S : List V) (Q : List (List V)) : Prop :=
  Q.flatten.Nodup ∧ ∀ A∈Q,LowClique G S A

omit [DecidableEq V] in
theorem low_pack_sub {Q : List (List V)} (h : LowPacking G S Q) : Q.flatten⊆S := by
  intro x hx
  obtain ⟨A,hA,hx⟩ := List.mem_flatten.mp hx
  exact (h.2 A hA).1 hx

omit [DecidableEq V] in
theorem low_pack_len {Q : List (List V)} (h : LowPacking G S Q) :
    Q.flatten.length=10*Q.length := by
  have hQ := h.2
  clear h
  induction Q with
  | nil => simp
  | cons A Q ih =>
    have hA := (hQ A (by simp)).2.2.1
    have hh := ih (fun B hB=>hQ B (List.mem_cons_of_mem _ hB))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem maximal_low_packing (hn : S.Nodup) (hSL : S.length=56)
    (hNo : ∀ A : List V, A⊆S → Clique G A → A.length=11 → False)
    (hPair : ∀ x∈S,∀ y∈S,x≠y → G.adj x y=false → (G.outside S [x,y]).length≤32)
    (hCover : ∀ v∈S,G.deg S v=12 → ∃ B, LowClique G S B ∧ v∈B) :
    ∃ Q, LowPacking G S Q ∧ ∀ v∈S,G.deg S v=12 → v∈Q.flatten := by
  obtain ⟨Q,hQ,hMax⟩ := minimize (LowPacking G S) (fun Q=>56-Q.flatten.length)
    (a:=[]) (by simp [LowPacking])
  refine ⟨Q,hQ,?_⟩
  intro x hx hdx
  by_cases h : x∈Q.flatten
  · exact h
  · exfalso
    obtain ⟨B,hB,hxB⟩ := hCover x hx hdx
    have hd (a : V) (ha : a∈Q.flatten) (b : V) (hb : b∈B) : a≠b := by
      obtain ⟨A,hA,ha⟩ := List.mem_flatten.mp ha
      have hxA : x∉A := fun hA'=>h (List.mem_flatten_of_mem hA hA')
      have hd' := low_clique_disjoint_of_new G hn hSL hNo hPair (hQ.2 A hA) hB hxB hxA a ha
      exact fun he=>hd' (he.symm ▸ hb)
    have hT : LowPacking G S (B::Q) := by
      refine ⟨List.nodup_append.mpr ⟨hB.2.1.1,hQ.1,fun b hb a ha h=>hd a ha b hb h.symm⟩,?_⟩
      intro A hA
      rcases List.mem_cons.mp hA with rfl|hA
      · exact hB
      · exact hQ.2 A hA
    have hTlen := hT.1.length_le_of_subset (low_pack_sub G hT)
    have hPos := List.length_pos_of_mem hxB
    have hBest := hMax _ hT
    simp only [List.flatten_cons,List.length_append,hSL] at hTlen hBest
    omega

theorem five_low_cliques (hn : S.Nodup) (hSL : S.length=56)
    (hD : ∀ x∈S,12≤G.deg S x) (hBud : G.edges2 S≤682)
    {Q : List (List V)} (hQ : LowPacking G S Q)
    (hCover : ∀ x∈S,G.deg S x=12 → x∈Q.flatten) :
    Q.length=5 := by
  let H := high12 G S S
  let A := diff S H
  have hHn : H.Nodup := (List.filter_sublist ..).nodup hn
  have hHS : H⊆S := (List.filter_sublist ..).subset
  have hAL := diff_len hn hHn hHS
  change A.length+H.length=S.length at hAL
  have hAn : A.Nodup := diff_nodup hn
  have hA : A⊆Q.flatten := by
    intro x hx
    obtain ⟨hxS,hxH⟩ := mem_diff.mp hx
    have hmin := hD x hxS
    have hn' : ¬12<G.deg S x := fun h=>hxH (List.mem_filter.mpr ⟨hxS,decide_eq_true h⟩)
    exact hCover x hxS (by omega)
  have hLa := hAn.length_le_of_subset hA
  have hLb := hQ.1.length_le_of_subset (low_pack_sub G hQ)
  have hEq := low_pack_len G hQ
  have he := high12_charge G hn hD
  change 12*(S.length : Int)+(H.length : Int)≤G.edges2 S at he
  omega

/-- Outside of five low cliques is a point of degree 13. At most four packed
    vertices have degree greater than 12. -/
theorem find_z (hn : S.Nodup) (hSL : S.length=56)
    (hD : ∀ x∈S,12≤G.deg S x) (hBud : G.edges2 S≤682)
    {Q : List (List V)} (hQ : LowPacking G S Q) (hQL : Q.length=5)
    (hCover : ∀ x∈S,G.deg S x=12 → x∈Q.flatten) :
    (∃ z∈S,z∉Q.flatten ∧ G.deg S z=13) ∧ (high12 G S Q.flatten).length≤4 := by
  let K := Q.flatten
  let E := diff S K
  have hKs : K⊆S := low_pack_sub G hQ
  have hP : E++K~S := diff_perm hn hQ.1 hKs
  have hKL : K.length=50 := by
    have h := low_pack_len G hQ
    change K.length=10*Q.length at h
    omega
  have heL := hP.length_eq
  rw [List.length_append,hSL] at heL
  have hEL : E.length=6 := by omega
  have hELo (x : V) (hx : x∈E) : 13≤G.deg S x := by
    obtain ⟨xs,xn⟩ := mem_diff.mp hx
    have hxd := hD x xs
    have hne : ¬G.deg S x=12 := fun h=>xn (hCover x xs h)
    omega
  have hCharge := high12_charge G hQ.1 (fun x hx=>hD x (hKs hx))
  change 12*(K.length : Int)+(high12 G S K).length≤G.cross K S at hCharge
  have hSplit := G.cross_perm_left hP S
  rw [G.cross_append_left] at hSplit
  change _=G.edges2 S at hSplit
  have hLoE := G.cross_ge_of_deg E S 13 hELo
  rw [hEL] at hLoE
  rw [hKL] at hCharge
  refine ⟨?_,by change (high12 G S K).length≤4; omega⟩
  by_cases h : ∃ z∈E,G.deg S z=13
  · obtain ⟨z,hz,hzd⟩ := h
    obtain ⟨hzs,hzK⟩ := mem_diff.mp hz
    exact ⟨z,hzs,hzK,hzd⟩
  · exfalso
    have hll : ∀ z∈E,14≤G.deg S z := fun z hz=>by
      have hh := hELo z hz
      have he : ¬G.deg S z=13 := fun he=>h ⟨z,hz,he⟩
      omega
    have hp := G.cross_ge_of_deg E S 14 hll
    rw [hEL] at hp
    omega

end Packing
#print axioms maximal_low_packing
#print axioms find_z


section Classes
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {S : List V}

theorem miss_at_least_seven (hn : S.Nodup) (hSL : S.length=56)
    (hNo : ∀ A : List V, A⊆S → Clique G A → A.length=11 → False)
    (hPair : ∀ x∈S,∀ y∈S,x≠y → G.adj x y=false → (G.outside S [x,y]).length≤32)
    (hD : ∀ x∈S,12≤G.deg S x)
    {K B : List V} (hB : LowClique G S B) (hBK : B⊆K)
    {z : V} (hzS : z∈S) (hzK : z∉K) (hzD : G.deg S z=13)
    (hHi : (high12 G S K).length≤4) :
    7≤(B.filter (fun x=> !G.adj z x)).length := by
  obtain ⟨hBS,hBC,hBL,hBD⟩ := hB
  let N := B.filter (G.adj z)
  let M := B.filter (fun x=> !G.adj z x)
  have hMN := (List.filter_append_perm (G.adj z) B).length_eq
  change (N++M).length=B.length at hMN
  rw [List.length_append,hBL] at hMN
  have hMS : M⊆B := (List.filter_sublist ..).subset
  have hMn : M.Nodup := (List.filter_sublist ..).nodup hBC.1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hBC.1
  have hzB : z∉B := fun h=>hzK (hBK h)
  have hMne : M≠[] := by
    intro he
    have hzAdj (x : V) (hx : x∈B) : G.adj z x=true := by
      cases h : G.adj z x
      · have hm : x∈M := List.mem_filter.mpr ⟨hx,by simp [h]⟩
        rw [he] at hm
        exact False.elim (List.not_mem_nil hm)
      · rfl
    have hZc : Clique G (z::B) := by
      refine ⟨List.nodup_cons.mpr ⟨hzB,hBC.1⟩,?_⟩
      intro x hx y hy hne
      rcases List.mem_cons.mp hx with hx|hx <;> rcases List.mem_cons.mp hy with hy|hy
      · exact False.elim (hne (hx.trans hy.symm))
      · rw [hx]; exact hzAdj y hy
      · rw [hy]; exact (G.symm x z).trans (hzAdj x hx)
      · exact hBC.2 x hx y hy hne
    exact hNo _ (fun _ hx=>(List.mem_cons.mp hx).elim (fun e=>e.symm ▸ hzS) (fun h=>hBS h))
      hZc (by simp [hBL])
  have hKey (y : V) (hy : y∈M) : N.length≤G.deg S y-9 := by
    have hyB := hMS hy
    have hyS := hBS hyB
    have hzy : z≠y := fun e=>hzB (e.symm ▸ hyB)
    have hza : G.adj z y=false := by simpa using (List.mem_filter.mp hy).2
    have hNX : N⊆G.closed S z := fun w hw=>
      mem_closed_of G (hBS (List.mem_filter.mp hw).1) (Or.inr (List.mem_filter.mp hw).2)
    have hNY : N⊆G.closed S y := fun _ hz=>closed_of_clique G hBS hBC hyB (List.mem_filter.mp hz).1
    have hCut := pair_common_cap G hn hNn hNX hNY
    have hCx := G.closed_length hn hzS
    have hCy := G.closed_length hn hyS
    have hF := hPair z hzS y hyS hzy hza
    omega
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hMne)
  have hyD := hBD y (hMS hy)
  have hN4 : N.length≤4 := by have hh := hKey y hy; omega
  have hLow : ∃ y∈M,G.deg S y=12 := by
    by_cases h : ∃ y∈M,G.deg S y=12
    · exact h
    · exfalso
      have hh : M⊆high12 G S K := by
        intro u hu
        have hUB := hMS hu
        have hU := hD u (hBS hUB)
        have hne : ¬G.deg S u=12 := fun he=>h ⟨u,hu,he⟩
        exact List.mem_filter.mpr ⟨hBK hUB,decide_eq_true (by omega)⟩
      have hlen := hMn.length_le_of_subset hh
      omega
  obtain ⟨u,hu,huD⟩ := hLow
  have hh := hKey u hu
  change 7≤M.length
  omega

end Classes
#print axioms miss_at_least_seven

section Labels
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem unique_shore {Q : List (List V)} (hn : Q.flatten.Nodup) {x : V}
    {i j : Nat} (hi : i<Q.length) (hj : j<Q.length)
    (hix : x∈Q[i]) (hjx : x∈Q[j]) : i=j := by
  induction Q generalizing i j with
  | nil => simp at hi
  | cons A Q ih =>
    have hn' := List.nodup_append.mp (show (A++Q.flatten).Nodup from hn)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        change x∈A at hix
        have hj' : j<Q.length := by simpa using hj
        have hxQ : x∈Q[j] := hjx
        exact False.elim (hn'.2.2 x hix x (List.mem_flatten_of_mem (List.getElem_mem hj') hxQ) rfl)
    | succ i =>
      cases j with
      | zero =>
        change x∈A at hjx
        have hi' : i<Q.length := by simpa using hi
        have hxQ : x∈Q[i] := hix
        exact False.elim (hn'.2.2 x hjx x (List.mem_flatten_of_mem (List.getElem_mem hi') hxQ) rfl)
      | succ j =>
        have hi' : i<Q.length := by simpa using hi
        have hj' : j<Q.length := by simpa using hj
        have hh := ih hn'.2.1 hi' hj' hix hjx
        omega

noncomputable def classIndex (Q : List (List V)) (x : V) : Nat := by
  classical
  exact if h : ∃ i : Fin Q.length, x∈Q[i.val]'i.isLt then (Classical.choose h).val else Q.length

theorem classIndex_valid {Q : List (List V)} {x : V} (hx : x∈Q.flatten) :
    ∃ h : classIndex Q x<Q.length, x∈Q[classIndex Q x]'h := by
  classical
  obtain ⟨A,hA,hxA⟩ := List.mem_flatten.mp hx
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hA
  have hh : ∃ i : Fin Q.length, x∈Q[i.val]'i.isLt := ⟨⟨i,hi⟩,he.symm ▸ hxA⟩
  let i' := Classical.choose hh
  have h : classIndex Q x=i'.val := dite_eq_left hh
  rw [h]
  exact ⟨i'.isLt,Classical.choose_spec hh⟩

theorem classIndex_of_mem {Q : List (List V)} (hQ : Q.flatten.Nodup)
    {x : V} {i : Nat} (hi : i<Q.length) (hx : x∈Q[i]) : classIndex Q x=i := by
  obtain ⟨hj,hjmem⟩ := classIndex_valid (List.mem_flatten_of_mem (List.getElem_mem hi) hx)
  exact unique_shore hQ hj hi hjmem hx

omit [DecidableEq V] in
theorem single_label_count {U : List V} {col : V → Nat} (hn : U.Nodup)
    {J : List Nat} (hJ : J.Nodup) (k : Nat)
    (hF : ∀ i∈J,k≤(U.filter (fun x=>decide (col x=i))).length) :
    k*J.length≤(U.filter (fun x=>decide (col x∈J))).length := by
  induction J with
  | nil => simp
  | cons i J ih =>
    let A := U.filter (fun x=>decide (col x=i))
    let B := U.filter (fun x=>decide (col x∈J))
    have hj := List.nodup_cons.mp hJ
    have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
    have hnB : B.Nodup := (List.filter_sublist ..).nodup hn
    have hnAB : (A++B).Nodup := by
      refine List.nodup_append.mpr ⟨hnA,hnB,?_⟩
      intro a ha b hb he
      subst b
      have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
      have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
      exact hj.1 (h1 ▸ h2)
    have hsub : A++B⊆U.filter (fun x=>decide (col x∈i::J)) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨hxu,hxi⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨hxu,decide_eq_true (List.mem_cons.mpr (Or.inl (of_decide_eq_true hxi)))⟩
      · obtain ⟨hxu,hxi⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨hxu,decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true hxi))⟩
    have hLen := hnAB.length_le_of_subset hsub
    rw [List.length_append] at hLen
    have hAi : k≤A.length := hF i (by simp)
    have hBi : k*J.length≤B.length := ih hj.2 (fun z hz=>hF z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons,Nat.mul_succ]
    omega

end Labels
#print axioms classIndex_valid
#print axioms single_label_count


section Final
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {S : List V}

omit [DecidableEq V] in
theorem label_neq_of_nodup {T : List V} {col : V → Nat} (hn : (T.map col).Nodup)
    {x y : V} (hx : x∈T) (hy : y∈T) (hne : x≠y) : col x≠col y := by
  classical
  have hp := (List.perm_cons_erase hx).map col
  have hn' := List.nodup_cons.mp (hp.nodup_iff.mp hn)
  have hy' := (List.mem_erase_of_ne (Ne.symm hne)).mpr hy
  exact fun h=>hn'.1 (h.symm ▸ List.mem_map_of_mem hy')

theorem r56_excludes_from_low_cliques (hn : S.Nodup) (hB : G.Bound S 5)
    (sl : S.length=56)
    (no : ∀ A : List V,A⊆S → Clique G A → A.length=11 → False)
    (bud : G.edges2 S≤682) (lo : ∀ x∈S,12≤G.deg S x)
    (cap : ∀ x∈S,∀ y∈S,x≠y → G.adj x y=false → (G.outside S [x,y]).length≤32)
    (cover : ∀ v∈S,G.deg S v=12 → ∃ B, B⊆S ∧ Clique G B ∧ B.length=10 ∧ v∈B ∧
        ∀ x∈B,G.deg S x≤13) : False := by
  have hCover (v : V) (hv : v∈S) (hd : G.deg S v=12) : ∃ B, LowClique G S B ∧ v∈B := by
    obtain ⟨B,hBs,hBc,hBl,hvB,hBd⟩ := cover v hv hd
    exact ⟨B,⟨hBs,hBc,hBl,hBd⟩,hvB⟩
  obtain ⟨Q,hQ,hCov⟩ := maximal_low_packing G hn sl no cap hCover
  have hQL := five_low_cliques G hn sl lo bud hQ hCov
  obtain ⟨⟨z,hzS,hzK,hzD⟩,hHi⟩ := find_z G hn sl lo bud hQ hQL hCov
  let K := Q.flatten
  change (high12 G S K).length≤4 at hHi
  let col := classIndex Q
  let U₀ := K.filter (fun x=> !G.adj z x)
  let U := U₀.filter (fun x=>decide (G.deg S x=12))
  let M : Graph V := ⟨fun x y=>G.adj x y && decide (col x≠col y),
    fun x y=>by rw [G.symm x y]; simp [ne_comm],
    fun x=>by simp [G.loopless]⟩
  have hKn : K.Nodup := hQ.1
  have hKsub : K⊆S := low_pack_sub G hQ
  have hU₀K : U₀⊆K := (List.filter_sublist ..).subset
  have hUU₀ : U⊆U₀ := (List.filter_sublist ..).subset
  have hUK : U⊆K := fun _ h=>hU₀K (hUU₀ h)
  have hUS : U⊆S := fun _ h=>hKsub (hUK h)
  have hU₀n : U₀.Nodup := (List.filter_sublist ..).nodup hKn
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hU₀n
  have hc (x : V) (hx : x∈U) : col x<5 := by
    obtain ⟨h,_⟩ := classIndex_valid (hUK hx)
    change col x<Q.length at h
    omega
  have hD (x : V) (hx : x∈U) : M.deg U x≤3 := by
    obtain ⟨hi,hxB⟩ := classIndex_valid (hUK hx)
    let B := Q[col x]'hi
    have lowB := hQ.2 B (List.getElem_mem hi)
    obtain ⟨hBS,hBC,hBL,hBD⟩ := lowB
    let W := diff S B
    have hWP : W++B~S := diff_perm hn hBC.1 hBS
    have hSplit := deg_split G hWP x
    have hBdeg := EG617Residues.clique_deg_eq G hBC hxB
    have hx12 : G.deg S x=12 := of_decide_eq_true (List.mem_filter.mp hx).2
    have hW3 : G.deg W x=3 := by omega
    let A := U.filter (M.adj x)
    have hAn : A.Nodup := (List.filter_sublist ..).nodup hUn
    have hSub : A⊆W.filter (G.adj x) := by
      intro y hy
      obtain ⟨hyU,he⟩ := List.mem_filter.mp hy
      change (G.adj x y && decide (col x≠col y))=true at he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      have hyB : y∉B := fun h=>he.2 (classIndex_of_mem hKn hi h).symm
      exact List.mem_filter.mpr ⟨mem_diff.mpr ⟨hUS hyU,hyB⟩,he.1⟩
    have hLe := hAn.length_le_of_subset hSub
    change M.deg U x≤G.deg W x at hLe
    omega
  have hFull (i : Nat) (hi : i<5) : 7≤(U₀.filter (fun x=>decide (col x=i))).length := by
    have hqi : i<Q.length := by omega
    let B := Q[i]'hqi
    have hBB : LowClique G S B := hQ.2 B (List.getElem_mem hqi)
    have hBK : B⊆K := fun _ hx=>List.mem_flatten_of_mem (List.getElem_mem hqi) hx
    let N := B.filter (fun x=> !G.adj z x)
    have hnN : N.Nodup := (List.filter_sublist ..).nodup hBB.2.1.1
    have hN := miss_at_least_seven G hn sl no cap lo hBB hBK hzS hzK hzD hHi
    change 7≤N.length at hN
    have hSub : N⊆U₀.filter (fun x=>decide (col x=i)) := by
      intro x hx
      obtain ⟨hxB,hxN⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBK hxB,hxN⟩,
        decide_eq_true (classIndex_of_mem hKn hqi hxB)⟩
    have hCmp := hnN.length_le_of_subset hSub
    omega
  have hLarge (I : List Nat) (hIn : I.Nodup) (hIne : I≠[]) (hIs : ∀ i∈I,i<5) :
      2*3*(I.length-1)<(U.filter (fun x=>decide (col x∈I))).length := by
    let C₀ := U₀.filter (fun x=>decide (col x∈I))
    let C := U.filter (fun x=>decide (col x∈I))
    let R := C₀.filter (fun x=> !decide (G.deg S x=12))
    have hC₀n : C₀.Nodup := (List.filter_sublist ..).nodup hU₀n
    have hRn : R.Nodup := (List.filter_sublist ..).nodup hC₀n
    have hRHi : R⊆high12 G S K := by
      intro x hx
      obtain ⟨hxC,hnD⟩ := List.mem_filter.mp hx
      have hex : ¬G.deg S x=12 := by simpa using hnD
      have hxK := hU₀K ((List.mem_filter.mp hxC).1)
      have hd := lo x (hKsub hxK)
      exact List.mem_filter.mpr ⟨hxK,decide_eq_true (by omega)⟩
    have hR4 := hRn.length_le_of_subset hRHi
    have hCF : C₀.filter (fun x=>decide (G.deg S x=12)) = C := by
      simp only [C₀,C,U,List.filter_filter, Bool.and_comm]
    have hP := (List.filter_append_perm (fun x=>decide (G.deg S x=12)) C₀).length_eq
    rw [hCF,List.length_append] at hP
    change C.length+R.length=C₀.length at hP
    have h7 := single_label_count hU₀n hIn 7 (fun i hi=>hFull i (hIs i hi))
    change 7*I.length≤C₀.length at h7
    have hIp := List.length_pos_iff.mpr hIne
    change 2*3*(I.length-1)<C.length
    omega
  obtain ⟨T,hTU,hIT,htCol⟩ := independent_transversal M U col 5 3 hUn hc hD hLarge
  have hColNo : (T.map col).Nodup := htCol.nodup_iff.mpr List.nodup_range
  have hIG : G.Ind T := by
    refine ⟨hIT.1,?_⟩
    intro x hx y hy
    by_cases h : x=y
    · subst y
      exact G.loopless x
    · have hne := label_neq_of_nodup hColNo hx hy h
      have hh := hIT.2 x hx y hy
      change (G.adj x y && decide (col x≠col y))=false at hh
      simpa [hne] using hh
  have hZno : z∉T := fun hz=>hzK (hUK (hTU hz))
  have hZadj (x : V) (hx : x∈T) : G.adj z x=false := by
    have hh := (List.mem_filter.mp (hUU₀ (hTU hx))).2
    simpa using hh
  have hJ := G.ind_cons hIG hZno hZadj
  have hJS : z::T⊆S := fun _ hx=>(List.mem_cons.mp hx).elim (fun h=>h.symm ▸ hzS) (fun h=>hUS (hTU h))
  have hBound := hB _ hJS hJ
  have hLen := htCol.length_eq
  simp only [List.length_map,List.length_range] at hLen
  simp only [List.length_cons] at hBound
  omega

end Final
#print axioms r56_excludes_from_low_cliques

end GUTransversal

