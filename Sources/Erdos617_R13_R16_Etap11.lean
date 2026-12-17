import Erdos617_R13_R16_Etap10
namespace EG617Critical
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem greedy_rep_step {A I : List V} (hi : G.Ind I)
    (hdis : ∀ x∈A, x∉I) (hdegs : ∀ x∈I, G.deg A x≤2)
    (hsize : 2*I.length<A.length) :
    ∃ x∈A, G.Ind (x::I) := by
  let D := G.outside A I
  have hD : D=A.filter (fun x => !(I.any (fun y => G.adj y x))) := by
    unfold D Graph.outside
    apply List.filter_congr
    intro x hx
    simp [hdis x hx]
  have hCross := G.cross_le_of_deg I A 2 hdegs
  have hDom := count_dominated_le_cross G A I
  have hSplit := (List.filter_append_perm (fun x => I.any (fun y => G.adj y x)) A).length_eq
  simp only [List.length_append] at hSplit
  rw [← hD] at hSplit
  have hpos : 0<D.length := by omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hpos)
  obtain ⟨hxA,hxI,hn⟩ := G.outside_mem.mp hx
  exact ⟨x,hxA,G.ind_cons hi hxI (fun y hy => (G.symm x y).trans (hn y hy))⟩

#print axioms greedy_rep_step

theorem critical51_spend {G : Graph (Fin 170)} {S U : List (Fin 170)}
    (hS : Critical51 G S) (hUN : U.Nodup) (hUS : U⊆S) :
    G.cross U S≤13*(U.length : Int)+7 := by
  let W := diff S U
  have hp := diff_perm hS.nodup hUN hUS
  have hl := diff_len hS.nodup hUN hUS
  change W.length+U.length=S.length at hl
  have hh := G.cross_ge_of_deg W S 13 (fun z hz => hS.min z ((List.mem_filter.mp hz).1))
  have he := G.cross_perm_left hp S
  rw [G.cross_append_left] at he
  change G.cross W S+G.cross U S=G.edges2 S at he
  have hL := hS.size
  have hB := hS.budget
  unfold Graph.pot at hB
  omega

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem critical51_candidates {S U K : List (Fin 170)}
    (hS : Critical51 (colorGraph c hs i) S)
    (hUn : U.Nodup) (hUS : U⊆S) (hUL : U.length=3)
    {x : Fin 170} (hx : x∈U)
    (hxMin : ∀ y∈U, (colorGraph c hs i).deg S x≤(colorGraph c hs i).deg S y)
    (hx14 : 14≤(colorGraph c hs i).deg S x)
    (hK : Clique (colorGraph c hs i) K) (hKL : K.length=12) (hKS : K⊆S)
    (hDis : ∀ z∈K, z∉U) :
    let G := colorGraph c hs i
    G.deg K x≤G.deg S x-11 ∧
    ∀ B : List (Fin 170), B.Nodup → B⊆S → (∀ z∈B, z∉U) →
      (∀ z∈B, 14≤G.deg S z) → B.length≤46-3*G.deg S x := by
  let G := colorGraph c hs i
  have hUs := critical51_spend hS hUn hUS
  change G.cross U S≤13*(U.length : Int)+7 at hUs
  have hLow := G.cross_ge_of_deg U S (G.deg S x) hxMin
  change 14≤G.deg S x at hx14
  have hx15 : G.deg S x≤15 := by rw [hUL] at hLow hUs; omega
  have hBound (B : List (Fin 170)) (hBn : B.Nodup) (hBS : B⊆S)
      (hd : ∀ z∈B, z∉U) (hReg : ∀ z∈B, 14≤G.deg S z) :
      B.length≤46-3*G.deg S x := by
    have hn : (B++U).Nodup := List.nodup_append.mpr
      ⟨hBn,hUn,fun z hz w hw he => hd z hz (he.symm ▸ hw)⟩
    have hh := critical51_spend hS hn (List.append_subset.mpr ⟨hBS,hUS⟩)
    rw [G.cross_append_left,List.length_append,hUL] at hh
    have hL := G.cross_ge_of_deg B S 14 hReg
    rw [hUL] at hLow
    omega
  refine ⟨?_,hBound⟩
  let r := G.deg K x
  let B := K.filter (fun y => !G.adj x y)
  have hh := (List.filter_append_perm (G.adj x) K).length_eq
  simp only [List.length_append] at hh
  change r+B.length=K.length at hh
  have hBK : B⊆K := (List.filter_sublist ..).subset
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hK.1
  have hxK : x∉K := fun h => hDis x h hx
  have hr11 : r≤11 := by
    by_cases h : r≤11
    · exact h
    · exfalso
      have hB0 : B=[] := List.length_eq_zero_iff.mp (by omega)
      have hCl : Clique G (x::K) := by
        refine ⟨List.nodup_cons.mpr ⟨hxK,hK.1⟩,?_⟩
        intro u hu w hw hn
        have hAdj (z : Fin 170) (hz : z∈K) : G.adj x z=true := by
          cases h' : G.adj x z
          · have hM : z∈B := List.mem_filter.mpr ⟨hz,by simp [h']⟩
            simp [hB0] at hM
          · rfl
        rcases List.mem_cons.mp hu with he|hu'
        · subst u
          rcases List.mem_cons.mp hw with he|hw'
          · exact False.elim (hn he.symm)
          · exact hAdj w hw'
        · rcases List.mem_cons.mp hw with he|hw'
          · subst w
            exact (G.symm _ _).trans (hAdj u hu')
          · exact hK.2 u hu' w hw' hn
      exact hS.noclique _ (by simpa using And.intro (hUS hx) hKS) hCl (by simp [hKL])
  change r≤G.deg S x-11
  by_cases h : r≤G.deg S x-11
  · exact h
  · exfalso
    have hBstrong : ∀ y∈B, r+24≤G.deg S x+G.deg S y := by
      intro y hy
      have hyK := hBK hy
      have hyS := hKS hyK
      have hxy : x≠y := fun e => hxK (e.symm ▸ hyK)
      have h0 : G.adj x y=false := by
        have h' := (List.mem_filter.mp hy).2
        simpa using h'
      have hSub : K.filter (G.adj x)⊆S.filter (fun z => G.adj x z && G.adj y z) := by
        intro z hz
        obtain ⟨hzK,hax⟩ := List.mem_filter.mp hz
        have hzy : y≠z := by intro e; subst z; rw [h0] at hax; contradiction
        have hay := hK.2 y hyK z hzK hzy
        refine List.mem_filter.mpr ⟨hKS hzK,?_⟩
        rw [hax,hay]
        rfl
      have hIncl := ((List.filter_sublist ..).nodup hK.1).length_le_of_subset hSub
      change r≤_ at hIncl
      have hC := critical51_pair_common hs hb i hS.nodup hS.size hS.indep hS.noclique (hUS hx) hyS hxy h0
      change ((S.filter (fun z => G.adj x z && G.adj y z)).length : Int)≤
        (G.deg S x : Int)+G.deg S y-24 at hC
      omega
    have hCross : (B.length : Int)*(r+24) ≤
        (B.length : Int)*G.deg S x+G.cross B S := by
      have hn : G.deg S x≤r+24 := by omega
      have hLow := G.cross_ge_of_deg B S (r+24-G.deg S x) (fun y hy => by
        have hh' := hBstrong y hy
        omega)
      rw [Int.ofNat_sub hn] at hLow
      have hCast : ((r+24 : Nat) : Int)=(r : Int)+24 := by simp
      rw [hCast,Int.mul_sub] at hLow
      omega
    have hBoth : G.cross (B++U) S≤13*((B++U).length : Int)+7 :=
      critical51_spend hS (List.nodup_append.mpr ⟨hBn,hUn,fun z hz w hw e => hDis z (hBK hz) (e.symm ▸ hw)⟩)
        (List.append_subset.mpr ⟨fun _ hz => hKS (hBK hz),hUS⟩)
    rw [G.cross_append_left,List.length_append,hUL] at hBoth
    rw [hUL] at hLow
    have hr : r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 := by omega
    have ha : G.deg S x=14 ∨ G.deg S x=15 := by omega
    rcases hr with hr|hr|hr|hr|hr|hr|hr|hr <;> rcases ha with ha|ha <;>
      rw [hr,ha] at hCross <;> omega

#print axioms critical51_candidates

section GreedyFour
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem greedy_four_slots (P : Fin 4 → List V)
    (hSize : ∀ j : Fin 4, 2*j.val < (P j).length)
    (hDis : ∀ j k : Fin 4, j≠k → ∀ x∈P j, x∉P k)
    (hDeg : ∀ j k : Fin 4, j≠k → ∀ x∈P j, G.deg (P k) x≤2) :
    ∃ a∈P 0, ∃ b∈P 1, ∃ d∈P 2, ∃ e∈P 3, G.Ind [e,d,b,a] := by
  obtain ⟨a,ha,hI0⟩ := greedy_rep_step G (A := P 0) (I := []) (G.ind_nil)
    (fun _ _ => by simp) (fun _ h => by simp at h) (hSize 0)
  obtain ⟨b,hb,hI1⟩ := greedy_rep_step G (A := P 1) (I := [a]) hI0
    (by
      intro z hz hzI
      simp at hzI
      subst z
      exact hDis 0 1 (by decide) a ha hz)
    (by
      intro z hzI
      simp at hzI
      subst z
      exact hDeg 0 1 (by decide) a ha)
    (hSize 1)
  obtain ⟨d,hd,hI2⟩ := greedy_rep_step G (A := P 2) (I := [b,a]) hI1
    (by
      intro z hz hzI
      simp at hzI
      rcases hzI with h|h <;> subst z
      · exact hDis 1 2 (by decide) b hb hz
      · exact hDis 0 2 (by decide) a ha hz)
    (by
      intro z hzI
      simp at hzI
      rcases hzI with h|h <;> subst z
      · exact hDeg 1 2 (by decide) b hb
      · exact hDeg 0 2 (by decide) a ha)
    (hSize 2)
  obtain ⟨e,he,hI3⟩ := greedy_rep_step G (A := P 3) (I := [d,b,a]) hI2
    (by
      intro z hz hzI
      simp at hzI
      rcases hzI with h|h|h <;> subst z
      · exact hDis 2 3 (by decide) d hd hz
      · exact hDis 1 3 (by decide) b hb hz
      · exact hDis 0 3 (by decide) a ha hz)
    (by
      intro z hzI
      simp at hzI
      rcases hzI with h|h|h <;> subst z
      · exact hDeg 2 3 (by decide) d hd
      · exact hDeg 1 3 (by decide) b hb
      · exact hDeg 0 3 (by decide) a ha)
    (hSize 3)
  exact ⟨a,ha,b,hb,d,hd,e,he,hI3⟩
end GreedyFour
#print axioms greedy_four_slots

include hb in
theorem critical51_impossible {S : List (Fin 170)} (hS : Critical51 (colorGraph c hs i) S) :
    False := by
  let G := colorGraph c hs i
  obtain ⟨A,B,C,D,hA,hB,hC,hD,hKA,hKB,hKC,hKD,hUn,hUS⟩ :=
    critical51_four_cliques hs hb i hS
  let K := fun j : Fin 4 => if j=0 then A else if j=1 then B else if j=2 then C else D
  let U := A++B++C++D
  let W := diff S U
  have hUn' : U.Nodup := hUn
  have hUS' : U⊆S := hUS
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hS.nodup
  have hWS : W⊆S := (List.filter_sublist ..).subset
  have hWU {z : Fin 170} : z∈W → z∉U := fun hz => by simpa [W,diff] using (List.mem_filter.mp hz).2
  have hWL : W.length=3 := by
    have hh := diff_len hS.nodup hUn' hUS'
    change W.length+U.length=S.length at hh
    have hL : U.length=48 := by simp [U,hA,hB,hC,hD]
    have hSL := hS.size
    omega
  have split (j : Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
    have h := j.isLt
    have e : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
    rcases e with e|e|e|e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inl (Fin.ext e))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))
  have hK (j : Fin 4) : Clique G (K j) ∧ (K j).length=12 ∧ K j⊆U := by
    rcases split j with rfl|rfl|rfl|rfl <;> simp [K,U,hA,hB,hC,hD] <;> grind
  have habcd := List.nodup_append.mp hUn
  have habc := List.nodup_append.mp habcd.1
  have hab := List.nodup_append.mp habc.1
  have hDis (j k : Fin 4) (hne : j≠k) (z : Fin 170) (hz : z∈K j) : z∉K k := by
    intro hz'
    rcases split j with rfl|rfl|rfl|rfl <;> rcases split k with rfl|rfl|rfl|rfl <;>
      simp [K] at hz hz' hne <;>
      simp only [List.mem_append] at habcd habc hab <;> grind
  have hW14 : ∀ z∈W, 14≤G.deg S z := by
    intro z hz
    have hmin := hS.min z (hWS hz)
    change 13≤G.deg S z at hmin
    by_cases h : G.deg S z=13
    · exfalso
      obtain ⟨J,hJC,hJL,hJ,hzJ⟩ := critical_center_has_k12 hs hb i hS (hWS hz) h
      have hJS : J⊆S := fun _ h => (List.mem_filter.mp (hJC h)).1
      have hJD : ∀ j : Fin 4, ∀ w∈K j, w∉J := by
        intro j w hw'
        obtain ⟨hj,hjl,hju⟩ := hK j
        have hn : ¬K j~J := fun hp => hWU hz (hju (hp.mem_iff.mpr hzJ))
        exact critical51_cliques_disjoint hs hb i hS.nodup hS.size hS.indep hS.noclique hS.budget
          hS.min hj hJ (fun _ hw => hUS' (hju hw)) hJS hjl hJL hn w hw'
      have hUJD : ∀ w∈U, w∉J := by
        intro w hw
        simp only [U,List.mem_append] at hw
        rcases hw with ((hw|hw)|hw)|hw
        · exact hJD 0 w (by simpa [K] using hw)
        · exact hJD 1 w (by simpa [K] using hw)
        · exact hJD 2 w (by simpa [K] using hw)
        · exact hJD 3 w (by simpa [K] using hw)
      have hn : (U++J).Nodup := List.nodup_append.mpr
        ⟨hUn',hJ.1,fun u hu w hw e => hUJD u hu (e.symm ▸ hw)⟩
      have hh := hn.length_le_of_subset (List.append_subset.mpr ⟨hUS',hJS⟩)
      simp [U,hA,hB,hC,hD,hJL,hS.size] at hh
    · omega
  obtain ⟨x,hx,hmin⟩ := Graph.argmin_list (G.deg S) W (by intro h; simp [h] at hWL)
  let P := fun j : Fin 4 => (K j).filter (fun z => !G.adj x z && G.deg S z==13)
  let E := fun j : Fin 4 => (K j).filter (fun z => !G.adj x z && !(G.deg S z==13))
  have hP (j : Fin 4) {z : Fin 170} (hz : z∈P j) :
      z∈K j ∧ G.adj x z=false ∧ G.deg S z=13 := by simpa [P] using hz
  have hE (j : Fin 4) {z : Fin 170} (hz : z∈E j) :
      z∈K j ∧ G.adj x z=false ∧ G.deg S z≠13 := by simpa [E] using hz
  have hx14 := hW14 x hx
  have counts (j : Fin 4) : G.deg (K j) x≤G.deg S x-11 ∧
      ∀ V' : List (Fin 170), V'.Nodup → V'⊆S → (∀ z∈V', z∉W) →
        (∀ z∈V', 14≤G.deg S z) → V'.length≤46-3*G.deg S x :=
    critical51_candidates hs hb i hS hWn hWS hWL hx hmin hx14 (hK j).1 (hK j).2.1
      (fun _ h => hUS' ((hK j).2.2 h)) (fun z hz h => hWU h ((hK j).2.2 hz))
  have hEn (j : Fin 4) : (E j).Nodup := (List.filter_sublist ..).nodup (hK j).1.1
  have hEU (j : Fin 4) : E j⊆U := fun _ h => (hK j).2.2 (hE j h).1
  have hE14 (j : Fin 4) : ∀ z∈E j, 14≤G.deg S z := fun z hz => by
    have hh := hS.min z (hUS' (hEU j hz))
    change 13≤G.deg S z at hh
    have hd := (hE j hz).2.2
    omega
  have hEp (j : Fin 4) : (E j).length≤46-3*G.deg S x :=
    (counts j).2 _ (hEn j) (fun _ hz => hUS' (hEU j hz))
      (fun _ hz hw => hWU hw (hEU j hz)) (hE14 j)
  have hLen (j : Fin 4) : (P j).length+(E j).length+G.deg (K j) x=12 := by
    let N := (K j).filter (fun z => !G.adj x z)
    have hLN := (List.filter_append_perm (G.adj x) (K j)).length_eq
    simp only [List.length_append] at hLN
    change G.deg (K j) x+N.length=(K j).length at hLN
    have hLP := (List.filter_append_perm (fun z => G.deg S z==13) N).length_eq
    simp only [List.length_append] at hLP
    have hP' : P j=N.filter (fun z => G.deg S z==13) := by simp [P,N,List.filter_filter,Bool.and_comm]
    have hE' : E j=N.filter (fun z => !(G.deg S z==13)) := by simp [E,N,List.filter_filter,Bool.and_comm]
    rw [← hP',← hE'] at hLP
    have hh := (hK j).2.1
    omega
  have hUbudget := critical51_spend hS hWn hWS
  have hX := G.cross_ge_of_deg W S (G.deg S x) hmin
  change G.cross W S≤13*(W.length : Int)+7 at hUbudget
  rw [hWL] at hUbudget hX
  have hx15 : G.deg S x≤15 := by omega
  have hP5 (j : Fin 4) : 5≤(P j).length := by
    have hh := (counts j).1
    have hl := hLen j
    have he := hEp j
    omega
  have hP7 : 7≤(P 2).length ∨ 7≤(P 3).length := by
    by_cases h : 7≤(P 2).length
    · exact Or.inl h
    · apply Or.inr
      by_cases h' : 7≤(P 3).length
      · exact h'
      · exfalso
        have hN : (E 2++E 3).Nodup := List.nodup_append.mpr ⟨hEn 2,hEn 3,
          fun z hz w hw eq => hDis 2 3 (by decide) z (hE 2 hz).1 (eq.symm ▸ (hE 3 hw).1)⟩
        have hS' : E 2++E 3⊆U := List.append_subset.mpr ⟨hEU 2,hEU 3⟩
        have hB := (counts 2).2 _ hN (fun _ hz => hUS' (hS' hz))
          (fun _ hz hw => hWU hw (hS' hz)) (fun z hz => (List.mem_append.mp hz).elim (hE14 2 z) (hE14 3 z))
        rw [List.length_append] at hB
        have h2 := hLen 2
        have h3 := hLen 3
        have h2' := (counts 2).1
        have h3' := (counts 3).1
        omega
  have hPDeg (j k : Fin 4) (hne : j≠k) (z : Fin 170) (hz : z∈P j) :
      G.deg (P k) z≤2 := by
    have hz' := hP j hz
    have hk (w : Fin 170) (hw : w∈P k) : w∉K j :=
      hDis k j (Ne.symm hne) w (hP k hw).1
    have hPN : (P k).Nodup := (List.filter_sublist ..).nodup (hK k).1.1
    have hp : (K j++P k).Nodup := List.nodup_append.mpr ⟨(hK j).1.1,hPN,
      fun u hu w hw e => hk w hw (e ▸ hu)⟩
    have hh := deg_mono G hp (x := z) (List.append_subset.mpr
      ⟨fun _ h => hUS' ((hK j).2.2 h),fun _ h => hUS' ((hK k).2.2 (hP k h).1)⟩)
    rw [G.deg_append,clique_deg_eq G (hK j).1 hz'.1,(hK j).2.1,hz'.2.2] at hh
    omega
  let f := fun j : Fin 4 => if 7≤(P 3).length then j else if j=2 then 3 else if j=3 then 2 else j
  have hf : ∀ j k : Fin 4, j≠k → f j≠f k := by
    intro j k hjk
    by_cases h : 7≤(P 3).length
    · simpa [f,h] using hjk
    · rcases split j with rfl|rfl|rfl|rfl <;> rcases split k with rfl|rfl|rfl|rfl <;>
        simp [f,h] at hjk ⊢
  let Q := fun j => P (f j)
  have hSize (j : Fin 4) : 2*j.val<(Q j).length := by
    have h5 := hP5 (f j)
    by_cases hj : j=3
    · subst j
      have h7 : 7≤(Q 3).length := by
        by_cases h : 7≤(P 3).length
        · simp [Q,f,h]
        · have hh := hP7.resolve_right h
          simpa [Q,f,h] using hh
      change 6 < (Q 3).length
      omega
    · rcases split j with rfl|rfl|rfl|rfl
      · change 0<(Q 0).length; exact Nat.lt_of_lt_of_le (by decide) h5
      · change 2<(Q 1).length; exact Nat.lt_of_lt_of_le (by decide) h5
      · change 4<(Q 2).length; exact Nat.lt_of_lt_of_le (by decide) h5
      · contradiction
  obtain ⟨u,hu,w,hw,y,hy,z,hz,hI⟩ := greedy_four_slots G Q hSize
    (fun j k hne t ht ht' => hDis (f j) (f k) (hf j k hne) t (hP (f j) ht).1 (hP (f k) ht').1)
    (fun j k hne t ht => hPDeg (f j) (f k) (hf j k hne) t ht)
  let I := [z,y,w,u]
  have hQ (j : Fin 4) {t : Fin 170} (ht : t∈Q j) : t∈U ∧ G.adj x t=false :=
    ⟨(hK (f j)).2.2 (hP (f j) ht).1,(hP (f j) ht).2.1⟩
  have hIU : I⊆U := by simp [I]; exact ⟨(hQ 3 hz).1,(hQ 2 hy).1,(hQ 1 hw).1,(hQ 0 hu).1⟩
  have hxI : x∉I := fun hxI => hWU hx (hIU hxI)
  have hInd : G.Ind (x::I) := by
    refine G.ind_cons hI hxI ?_
    intro t ht
    simp [I] at ht
    rcases ht with e|e|e|e <;> subst t
    · exact (hQ 3 hz).2
    · exact (hQ 2 hy).2
    · exact (hQ 1 hw).2
    · exact (hQ 0 hu).2
  have hSub : x::I⊆S := fun t ht => (List.mem_cons.mp ht).elim
    (fun he => he.symm ▸ hWS hx) (fun hi => hUS' (hIU hi))
  have hh := hS.indep (x::I) hSub hInd
  change 5≤4 at hh
  omega

#print axioms critical51_impossible

include hb in
theorem critical51_lower_73 {S : List (Fin 170)} (hn : S.Nodup) (hL : S.length=51)
    (hB : (colorGraph c hs i).Bound S 4)
    (hK : ∀ I : List (Fin 170), I⊆S → Clique (colorGraph c hs i) I → I.length=13 → False) :
    73≤(colorGraph c hs i).pot 13 S 4 := by
  let G := colorGraph c hs i
  by_cases hp : 73≤G.pot 13 S 4
  · exact hp
  · exfalso
    obtain ⟨z,hz,hzm⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at hL)
    by_cases h : G.deg S z=13
    · have hPar := pot_r13_parity G (b := 4) (d := 1) (S := S) (by simp [hL])
      have hBdg : G.pot 13 S 4≤71 := by omega
      exact critical51_impossible hs hb i ⟨hn,hL,hB,hK,
        fun x hx => Nat.le_trans (Nat.le_of_eq h.symm) (hzm x hx),hBdg⟩
    · have h79 := residue51_lower_except13 hs hb i hn hL hB hK hz h hzm
      change 79≤G.pot 13 S 4 at h79
      omega

include hb in
theorem exclude79_degree13 {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hp : (colorGraph c hs i).pot 13 H 6≤157)
    {v : Fin 170} (hv : v∈H) (hd : (colorGraph c hs i).deg H v=13) : False := by
  obtain ⟨w,_,_,_,hn,hL,hB,hK,hBudget,_⟩ :=
    core79_degree13_forces_critical51 hs hb i hc hp hv hd
  have hh := critical51_lower_73 hs hb i hn hL hB hK
  omega

#print axioms critical51_lower_73
#print axioms exclude79_degree13

include hb in
theorem h79_must_have_min14 {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hp : (colorGraph c hs i).pot 13 H 6≤157) :
    ∃ v∈H, (colorGraph c hs i).deg H v=14 ∧
      ∀ x∈H, 14≤(colorGraph c hs i).deg H x := by
  let G := colorGraph c hs i
  have hL : H.length=79 := G.min_length hc
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H (by intro h; simp [h] at hL)
  have hlo := G.min_degree hc hv
  have h14 : 14≤G.deg H v := by
    by_cases h : G.deg H v=13
    · exact False.elim (exclude79_degree13 hs hb i hc hp hv h)
    · omega
  have hge : ∀ x∈H, 14≤G.deg H x := fun x hx => Nat.le_trans h14 (hm x hx)
  refine ⟨v,hv,?_,hge⟩
  by_cases h : G.deg H v=14
  · exact h
  · exfalso
    have hh := G.cross_ge_of_deg H H 15 (fun x hx => by
      have hh := hm x hx
      omega)
    change (H.length : Int)*15≤G.edges2 H at hh
    change G.pot 13 H 6≤157 at hp
    unfold Graph.pot at hp
    rw [hL] at hp hh
    omega

include hb in
theorem r13_only_min14_cores :
    ∃ (j : Fin 13) (H : List (Fin 170)) (a : Nat),
      (a=5 ∨ a=6) ∧ (colorGraph c hs j).MinCore 13 H a ∧
      H.length=13*a+1 ∧ (colorGraph c hs j).pot 13 H a≤157 ∧
      ∃ v∈H, (colorGraph c hs j).deg H v=14 ∧
        ∀ x∈H, 14≤(colorGraph c hs j).deg H x := by
  obtain ⟨j,H,a,ha,hc,hL,hP⟩ := core13_only_5_or_6 hs hb
  refine ⟨j,H,a,ha,hc,hL,hP,?_⟩
  rcases ha with rfl|rfl
  · exact EG617H66.h66_must_have_min14 hs hb j hc
  · exact h79_must_have_min14 hs hb j hc hP

#print axioms h79_must_have_min14
#print axioms r13_only_min14_cores

end EG617Critical
