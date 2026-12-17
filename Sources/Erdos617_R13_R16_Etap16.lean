import Erdos617_R13_R16_Etap15
namespace EG617H79End
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical EG617Min14 EG617F64 EG617Regular6


section LowerCost
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem loss_from_completion_strong (b : Int) {H C F K : List V} (hp : C++F~H)
    (hCn : C.Nodup) (hCL : C.length=15)
    (hkN : K.Nodup) (hkC : K⊆C)
    (hd : ∀ z∈C, z∉K → (G.deg K z : Int)≤(G.deg H z : Int)-14+b) :
    210+2*((K.length : Int)-b)*(15-(K.length : Int)) +
      2*(G.cross K H-14*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
      ((15-(K.length : Int))*(15-(K.length : Int)-1)-G.edges2 (diff C K))
      ≤G.edges2 H-G.edges2 F := by
  let R := diff C K
  have hRN : R.Nodup := (List.filter_sublist ..).nodup hCn
  have hRC : R⊆C := (List.filter_sublist ..).subset
  have hRK : ∀ z∈R, z∉K := fun z hz => by simpa [R,diff] using (List.mem_filter.mp hz).2
  have hpart := diff_perm hCn hkN hkC
  have hL := diff_len hCn hkN hkC
  change R.length+K.length=C.length at hL
  have hBound : G.cross R K≤G.cross R H+(b-14)*(R.length : Int) := by
    have hh := ls_le (A := R) (f := fun z => (G.deg K z : Int))
      (g := fun z => 1*(G.deg H z : Int)+(b-14)) (fun z hz => by have h := hd z (hRC hz) (hRK z hz); omega)
    change G.cross R K≤ls R (fun z => 1*(G.deg H z : Int)+(b-14)) at hh
    rw [ls_lin] at hh
    change G.cross R K≤1*G.cross R H+(b-14)*(R.length : Int) at hh
    omega
  have hC := G.removed_exact H C F hp
  have hCross := G.cross_perm_left hpart H
  rw [G.cross_append_left] at hCross
  change G.cross R H+G.cross K H=G.cross C H at hCross
  have hCe := edges2_partition G hpart
  change G.edges2 C=G.edges2 R+G.edges2 K+2*G.cross R K at hCe
  have hRcap := G.cross_self_bound R
  change G.edges2 R≤_ at hRcap
  have hLI : (R.length : Int)=15-(K.length : Int) := by omega
  rw [hLI] at hBound hRcap
  have hAlg : 28*(K.length : Int)+(28-2*b)*(15-(K.length : Int)) -
      (K.length : Int)*((K.length : Int)-1) -
      (15-(K.length : Int))*(15-(K.length : Int)-1)
      =210+2*((K.length : Int)-b)*(15-(K.length : Int)) := by grind
  change 210+2*((K.length : Int)-b)*(15-(K.length : Int)) +
      2*(G.cross K H-14*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
      ((15-(K.length : Int))*(15-(K.length : Int)-1)-G.edges2 R) ≤ G.edges2 H-G.edges2 F
  have hLinear : 2*((b-14)*(15-(K.length : Int))) = -((28-2*b)*(15-(K.length : Int))) := by grind
  omega

end LowerCost
#print axioms loss_from_completion_strong

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)
include hb in

theorem core79_completion_data {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    ∃ Q B : List (Fin 170), Q⊆H ∧ B⊆H ∧ Clique G Q ∧
      6≤Q.length ∧ Q.length≤12 ∧ B.length≤2 ∧
      (Q++B).Nodup ∧ (Q++B).length≤13 ∧
      (∀ u∈Q, G.deg H u=14 ∧ Q++B⊆G.closed H u) ∧
      (∀ y∈H, y∉Q++B → (G.deg (Q++B) y : Int)≤(G.deg H y : Int)-12) ∧
      (∀ y∈H, y∉Q++B → ∃ u∈Q, G.adj y u=false) ∧
      (∀ y∈B, 15≤G.deg H y ∧ CompleteTo G Q y) ∧ (Q.length=12 → B=[]) := by
  let G := colorGraph c hs i
  obtain ⟨v,hv,hvX,K,hKH,hK,hKL,hvK,hK14⟩ := core79_regular_k6 hs hb i hc hP hm
  let X := H.filter (fun z => 14 < G.deg H z)
  let T := H.filter (fun z => G.deg H z==14)
  have hKsub : K⊆T := fun z hz => List.mem_filter.mpr ⟨hKH hz,by
    have hh : G.deg H z=14 := hK14 z hz
    simp [hh]⟩
  obtain ⟨Q,hQ,hQT,hKQ,hQL,hMax⟩ := maximal_clique_extension G hK hKsub
  have hQH : Q⊆H := fun _ hz => (List.mem_filter.mp (hQT hz)).1
  have hvQ := hKQ hvK
  have hQ14 : ∀ z∈Q, G.deg H z=14 := fun z hz => by simpa using (List.mem_filter.mp (hQT hz)).2
  have no13 : ∀ K : List (Fin 170), K⊆H → Clique G K → K.length=13 → False :=
    fun K hKH hK hKl => no_core_clique hs hb hc (by decide) (by decide) hK hKH hKl
  have hQ12 := clique_len_le12 G hQ hQH no13
  let B := H.filter (fun z => Q.all (G.adj z))
  have hBmem {z : Fin 170} : z∈B ↔ z∈H ∧ CompleteTo G Q z := by simp [B,CompleteTo]
  have hBH : B⊆H := fun _ hz => (hBmem.mp hz).1
  have hBQ : ∀ z∈B, z∉Q := by
    intro z hz hq
    have hh := (hBmem.mp hz).2 z hq
    rw [G.loopless] at hh
    contradiction
  have hBX : B⊆X := by
    intro z hz
    refine List.mem_filter.mpr ⟨hBH hz,?_⟩
    have h1 := hm z (hBH hz)
    change 14≤G.deg H z at h1
    by_cases h : G.deg H z=14
    · have hT : z∈T := List.mem_filter.mpr ⟨hBH hz,by simp [h]⟩
      exact False.elim (hBQ z hz (hMax z hT (hBmem.mp hz).2))
    · exact decide_eq_true (by omega)
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hc.1
  have hB2 : B.length≤2 := by
    have hsub : B⊆X.filter (G.adj v) := fun z hz =>
      List.mem_filter.mpr ⟨hBX hz,(G.symm _ _).trans ((hBmem.mp hz).2 v hvQ)⟩
    have h := hBn.length_le_of_subset hsub
    change B.length≤G.deg X v at h
    change G.deg X v≤2 at hvX
    omega
  have hQB : (Q++B).Nodup := List.nodup_append.mpr ⟨hQ.1,hBn,
    fun x hx y hy he => hBQ y hy (he ▸ hx)⟩
  have hQBC : ∀ u∈Q, Q++B⊆G.closed H u := by
    intro u hu z hz
    rcases List.mem_append.mp hz with hz|hz
    · refine List.mem_filter.mpr ⟨hQH hz,?_⟩
      by_cases he : z=u
      · simp [he]
      · simp [hQ.2 u hu z hz (Ne.symm he)]
    · exact List.mem_filter.mpr ⟨hBH hz,by simp [(G.symm u z).trans ((hBmem.mp hz).2 u hu)]⟩
  have hB0 (he : Q.length=12) : B=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        exact no13 _ (by simpa using And.intro (hBH hz) hQH)
          ⟨List.nodup_cons.mpr ⟨hBQ z hz,hQ.1⟩,fun x hx y hy hne => by
            rcases List.mem_cons.mp hx with hx|hx
            · subst x
              rcases List.mem_cons.mp hy with hy|hy
              · exact False.elim (hne hy.symm)
              · exact (hBmem.mp hz).2 y hy
            · rcases List.mem_cons.mp hy with hy|hy
              · subst y
                exact (G.symm _ _).trans ((hBmem.mp hz).2 x hx)
              · exact hQ.2 x hx y hy hne⟩ (by simp [he])
  have hQB13 : (Q++B).length≤13 := by
    rw [List.length_append]
    by_cases h : Q.length≤11
    · omega
    · simp [show Q.length=12 by omega,hB0 (by omega)]
  have hQ6 : 6≤Q.length := by omega
  refine ⟨Q,B,hQH,hBH,hQ,hQ6,hQ12,hB2,hQB,hQB13,(fun u hu => ⟨hQ14 u hu,hQBC u hu⟩),?_,?_,?_,hB0⟩
  · intro y hy hyK
    change (G.deg (Q++B) y : Int) ≤ (G.deg H y : Int)-12
    obtain ⟨u,hu,hu0⟩ : ∃ u∈Q, G.adj y u=false := by
      apply Classical.byContradiction
      intro hh
      have hComp : CompleteTo G Q y := by
        intro u hu
        cases he : G.adj y u
        · exact False.elim (hh ⟨u,hu,he⟩)
        · rfl
      exact hyK (List.mem_append.mpr (Or.inr (hBmem.mpr ⟨hy,hComp⟩)))
    have hyu : y≠u := fun h => hyK (List.mem_append.mpr (Or.inl (h.symm ▸ hu)))
    have hCommon := (core79_min14_pair hs hb i hc hP hm hy (hQH hu) hyu hu0).2
    change ((H.filter (fun z => G.adj y z && G.adj u z)).length : Int) ≤
      (G.deg H y : Int)+G.deg H u-26 at hCommon
    rw [hQ14 u hu] at hCommon
    have hNsub : (Q++B).filter (G.adj y)⊆H.filter (fun z => G.adj y z && G.adj u z) := by
      intro z hz
      obtain ⟨hz,hA⟩ := List.mem_filter.mp hz
      have hzC := List.mem_filter.mp (hQBC u hu hz)
      have hne : z≠u := by intro h; subst z; rw [hu0] at hA; contradiction
      have hh : G.adj u z=true := by simpa [Graph.closed,hne] using hzC.2
      exact List.mem_filter.mpr ⟨hzC.1,by simp [hA,hh]⟩
    have hh := ((List.filter_sublist ..).nodup hQB).length_le_of_subset hNsub
    change G.deg (Q++B) y≤_ at hh
    omega


  · intro y hy hyK
    apply Classical.byContradiction
    intro hh
    have hComp : CompleteTo G Q y := by
      intro u hu
      cases he : G.adj y u
      · exact False.elim (hh ⟨u,hu,he⟩)
      · rfl
    exact hyK (List.mem_append.mpr (Or.inr (hBmem.mpr ⟨hy,hComp⟩)))
  · intro y hy
    refine ⟨?_,(hBmem.mp hy).2⟩
    have hh := (List.mem_filter.mp (hBX hy)).2
    have hh' : 14<G.deg H y := by simpa using hh
    change 15≤G.deg H y
    omega


include hb in
theorem core79_tight_k12 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    ∃ Q : List (Fin 170), Q⊆H ∧ Clique G Q ∧ Q.length=12 ∧
      (∀ u∈Q, G.deg H u=14 ∧ Q⊆G.closed H u ∧
        ∀ x∈G.outside H [u], 13≤G.deg (G.outside H [u]) x) ∧
      (∀ y∈H, y∉Q → (G.deg Q y : Int)≤(G.deg H y : Int)-13) ∧
      ∀ u∈Q, let R := diff (G.closed H u) Q
        R.length=3 ∧ Clique G R ∧
          ∀ y∈R, (G.deg Q y : Int)=(G.deg H y : Int)-13 := by
  let G := colorGraph c hs i
  obtain ⟨Q,B,hQH,hBH,hQ,hQ6,hQ12,hB2,hn,hK13,hQC,hD,hMiss,hB15,hB0⟩ :=
    core79_completion_data hs hb i hc hP hm
  let K := Q++B
  have hKB : K⊆H := List.append_subset.mpr ⟨hQH,hBH⟩
  have hqn : Q.Nodup := hQ.1
  have hbn : B.Nodup := (List.nodup_append.mp hn).2.1
  have hK6 : 6≤K.length := by change 6≤(Q++B).length; simp only [List.length_append]; omega
  have hk13 : K.length≤13 := hK13
  have hloK := G.cross_ge_of_deg K H 14 (fun z hz => hm z (hKB hz))
  have hmissing : 0≤(K.length : Int)*((K.length : Int)-1)-G.edges2 K := by
    have hh := G.cross_self_bound K
    change G.edges2 K≤_ at hh
    omega
  have s13 : K.length=13 → 18 ≤ 2*(G.cross K H-14*(K.length : Int)) ∧
      2≤(K.length : Int)*((K.length : Int)-1)-G.edges2 K := by
    intro hk
    have hlen : Q.length+B.length=13 := by simpa [K] using hk
    have hQ11 : Q.length=11 := by
      by_cases h : Q.length=12
      · have hh := hB0 h
        simp [h,hh] at hlen
      · omega
    have hBlen : B.length=2 := by omega
    obtain ⟨p,q,hBeq⟩ : ∃ p q, B=[p,q] := by
      cases B with
      | nil => simp at hBlen
      | cons p B =>
        cases B with
        | nil => simp at hBlen
        | cons q R =>
          have he : R=[] := List.length_eq_zero_iff.mp
            (by simp only [List.length_cons] at hBlen; omega)
          exact ⟨p,q,by simp [he]⟩
    have hpB : p∈B := by simp [hBeq]
    have hqB : q∈B := by simp [hBeq]
    have hpqN : p≠q := by rw [hBeq] at hbn; simpa using hbn
    have hno : ¬Clique G K := fun h =>
      no_core_clique hs hb hc (by decide) (by decide) h hKB hk
    have hpq : G.adj p q=false := by
      cases h : G.adj p q
      · rfl
      · exfalso
        apply hno
        refine ⟨hn,?_⟩
        intro x hx y hy he
        change x∈Q++B at hx
        change y∈Q++B at hy
        rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
        · exact hQ.2 x hx y hy he
        · exact (G.symm _ _).trans ((hB15 y hy).2 x hx)
        · exact (hB15 x hx).2 y hy
        · rw [hBeq] at hx hy
          simp at hx hy
          rcases hx with e|e <;> rcases hy with f|f <;> subst x <;> subst y
          · exact False.elim (he rfl)
          · exact h
          · exact (G.symm _ _).trans h
          · exact False.elim (he rfl)
    have hCommon := (core79_min14_pair hs hb i hc hP hm (hBH hpB) (hBH hqB) hpqN hpq).2
    change ((H.filter (fun z => G.adj p z && G.adj q z)).length : Int) ≤
      (G.deg H p : Int)+G.deg H q-26 at hCommon
    have hsub : Q⊆H.filter (fun z => G.adj p z && G.adj q z) := fun z hz =>
      List.mem_filter.mpr ⟨hQH hz,by rw [(hB15 p hpB).2 z hz,(hB15 q hqB).2 z hz]; rfl⟩
    have hLl := hqn.length_le_of_subset hsub
    have hqE := G.cross_ge_of_deg Q H 14 (fun z hz => hm z (hQH hz))
    have hcross : G.cross K H=G.cross Q H+(G.deg H p : Int)+G.deg H q := by
      change G.cross (Q++B) H=_
      rw [G.cross_append_left,hBeq]
      simp [Graph.cross,Int.add_assoc]
    have hMiss2 := missing_one_ordered G hno hn
    change G.edges2 K≤(K.length : Int)*((K.length : Int)-1)-1 at hMiss2
    have hEven := G.edges2_even K
    rw [hk] at hMiss2
    change 18≤2*(G.cross K H-14*(K.length : Int)) ∧ 2≤(K.length : Int)*((K.length : Int)-1)-G.edges2 K
    rw [hk]
    exact ⟨by omega,by omega⟩
  have hcut (u : Fin 170) (hu : u∈Q) (b : Int)
      (hnew : ∀ y∈H, y∉K → (G.deg K y : Int)≤(G.deg H y : Int)-14+b) :
      let C := G.closed H u
      let F := G.outside H [u]
      210+2*((K.length : Int)-b)*(15-(K.length : Int)) +
        2*(G.cross K H-14*(K.length : Int))+((K.length : Int)*((K.length : Int)-1)-G.edges2 K) +
        ((15-(K.length : Int))*(15-(K.length : Int)-1)-G.edges2 (diff C K)) ≤
          G.edges2 H-G.edges2 F := by
    have huH := hQH hu
    have he := hQC u hu
    let C := G.closed H u
    let F := G.outside H [u]
    have hCn : C.Nodup := (List.filter_sublist ..).nodup hc.1
    have hCL : C.length=15 := (G.closed_length hc.1 huH).trans (by rw [he.1])
    have hperm : C++F~H := G.closed_perm H u
    exact loss_from_completion_strong G b hperm hCn hCL hn he.2
      (fun z hz hzK => hnew z ((List.mem_filter.mp hz).1) hzK)
  have nonnegR (u : Fin 170) (hu : u∈Q) :
      0≤(15-(K.length : Int))*(15-(K.length : Int)-1)-
        G.edges2 (diff (G.closed H u) K) := by
    let C := G.closed H u
    let R := diff C K
    have hCn : C.Nodup := (List.filter_sublist ..).nodup hc.1
    have hCL : C.length=15 := (G.closed_length hc.1 (hQH hu)).trans (by rw [(hQC u hu).1])
    have hLl := diff_len hCn hn (hQC u hu).2
    change R.length+K.length=C.length at hLl
    have hR : (R.length : Int)=15-(K.length : Int) := by omega
    have hh := G.cross_self_bound R
    change G.edges2 R≤_ at hh
    rw [hR] at hh
    change 0≤_-G.edges2 R
    omega
  have hK12 : 12≤K.length := by
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega : 0<Q.length))
    have hLo := hcut u hu 2 (fun y hy hyK => by have h := hD y hy hyK; change (G.deg K y : Int)≤(G.deg H y : Int)-12 at h; omega)
    have hHi := (core79_min14_center_cost hs hb i hc hP hm (hQH hu) (hQC u hu).1).2.1
    change G.edges2 H-G.edges2 (G.outside H [u])≤276 at hHi
    have hN := nonnegR u hu
    by_cases h : 12≤K.length
    · exact h
    · have hsmall : K.length=6 ∨ K.length=7 ∨ K.length=8 ∨ K.length=9 ∨ K.length=10 ∨ K.length=11 := by omega
      rcases hsmall with e|e|e|e|e|e <;> rw [e] at hLo hN hloK hmissing <;> omega
  have center13 (u : Fin 170) (hu : u∈Q) :
      ∀ y∈G.outside H [u], 13≤G.deg (G.outside H [u]) y := by
    let F := G.outside H [u]
    have hLo := hcut u hu 2 (fun y hy hyK => by have h := hD y hy hyK; change (G.deg K y : Int)≤(G.deg H y : Int)-12 at h; omega)
    have hN := nonnegR u hu
    have hCost : 269≤G.edges2 H-G.edges2 F := by
      change 269≤G.edges2 H-G.edges2 (G.outside H [u])
      by_cases h : K.length=12
      · rw [h] at hLo hN hloK hmissing
        omega
      · have h13 : K.length=13 := by omega
        have hS := s13 h13
        rw [h13] at hLo hN hS
        omega
    have hBudget := (core79_min14_center_cost hs hb i hc hP hm (hQH hu) (hQC u hu).1).2.2
    obtain ⟨_,_,_,⟨z,hz,hD,hmin⟩,_⟩ := core79_min14_residue64 hs hb i hc hP hm (hQH hu) (hQC u hu).1
    change z∈F at hz
    change G.deg F z=12 ∨ G.deg F z=13 at hD
    change (∀ x∈F, G.deg F z≤G.deg F x) at hmin
    change (∀ z∈F, G.deg F z=12 → G.edges2 H-G.edges2 F≤268) at hBudget
    intro y hy
    change 13≤G.deg F y
    rcases hD with he|he
    · have hh := hBudget z hz he
      omega
    · exact Nat.le_trans (Nat.le_of_eq he.symm) (hmin y hy)
  have new (y : Fin 170) (hy : y∈H) (hyK : y∉K) :
      (G.deg K y : Int)≤(G.deg H y : Int)-13 := by
    obtain ⟨u,hu,hu0⟩ := hMiss y hy hyK
    let C := G.closed H u
    let F := G.outside H [u]
    have hyu : y≠u := fun h => hyK (List.mem_append.mpr (Or.inl (h.symm ▸ hu)))
    have hyF : y∈F := by
      refine G.outside_mem.mpr ⟨hy,by simp [hyu],?_⟩
      intro z hz
      have hh : z=u := by simpa using hz
      subst z
      exact (G.symm _ _).trans hu0
    have hLo := center13 u hu y hyF
    change 13≤G.deg F y at hLo
    have hh := deg_split G (G.closed_perm H u) y
    change G.deg H y=G.deg C y+G.deg F y at hh
    have hKC : K⊆C := (hQC u hu).2
    have hD := deg_mono G (x := y) hn hKC
    change G.deg K y≤G.deg C y at hD
    omega
  have hEq (u : Fin 170) (hu : u∈Q) :=
    hcut u hu 1 (fun y hy h => by have hh := new y hy h; omega)
  have hSize : K.length=12 := by
    by_cases h : K.length=12
    · exact h
    · exfalso
      have h13 : K.length=13 := by omega
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega : 0<Q.length))
      have hlo := hEq u hu
      have hN := nonnegR u hu
      have hS := s13 h13
      have hHi := (core79_min14_center_cost hs hb i hc hP hm (hQH hu) (hQC u hu).1).2.1
      change G.edges2 H-G.edges2 (G.outside H [u])≤276 at hHi
      rw [h13] at hlo hN hS
      omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega : 0<Q.length))
  have hZero : G.cross K H=168 := by
    have hh := hEq u hu
    have hR := nonnegR u hu
    have hHi := (core79_min14_center_cost hs hb i hc hP hm (hQH hu) (hQC u hu).1).2.1
    change G.edges2 H-G.edges2 (G.outside H [u])≤276 at hHi
    rw [hSize] at hh hR hloK hmissing
    omega
  have hBE : B=[] := by
    by_cases he : B=[]
    · exact he
    · exfalso
      have hE := G.cross_append_left Q B H
      change G.cross K H=G.cross Q H+G.cross B H at hE
      have h1 := G.cross_ge_of_deg Q H 14 (fun z hz => hm z (hQH hz))
      have h2 := G.cross_ge_of_deg B H 15 (fun z hz => (hB15 z hz).1)
      have hlen : Q.length+B.length=12 := by simpa [K] using hSize
      have hpos := List.length_pos_iff.mpr he
      omega
  have hKQ : K=Q := by simp [K,hBE]
  rw [hKQ] at hSize new
  refine ⟨Q,hQH,hQ,hSize,?_,new,?_⟩
  · intro u hu
    have a := hQC u hu
    exact ⟨a.1,by simpa [hBE] using a.2,center13 u hu⟩
  · intro u hu
    let C := G.closed H u
    let R := diff C Q
    have hh := hEq u hu
    have hHi := (core79_min14_center_cost hs hb i hc hP hm (hQH hu) (hQC u hu).1).2.1
    change G.edges2 H-G.edges2 (G.outside H [u])≤276 at hHi
    have hC : C.length=15 := (G.closed_length hc.1 (hQH hu)).trans (by rw [(hQC u hu).1])
    have hN : C.Nodup := (List.filter_sublist ..).nodup hc.1
    have hQC' : Q⊆C := by simpa [hBE] using (hQC u hu).2
    have hl := diff_len hN hQ.1 hQC'
    change R.length+Q.length=C.length at hl
    have hR3 : R.length=3 := by omega
    rw [hZero,hKQ,hSize] at hh
    change 210+2*((12 : Int)-1)*(15-12)+2*(168-14*12)+((12 : Int)*(12-1)-G.edges2 Q)+
      ((15-12)*(15-12-1)-G.edges2 R)≤G.edges2 H-G.edges2 (G.outside H [u]) at hh
    have hQe := clique_edges2 G hQ
    rw [hSize] at hQe
    change R.length=3 ∧ Clique G R ∧ ∀ y∈R, (G.deg Q y : Int)=(G.deg H y : Int)-13
    refine ⟨hR3,?_,?_⟩
    have hEdges : 6≤G.edges2 R := by omega
    have hRn : R.Nodup := (List.filter_sublist ..).nodup hN
    · by_cases h : Clique G R
      · exact h
      · have hbad := missing_one_ordered G h hRn
        rw [hR3] at hbad
        omega
    · intro y hy
      have hyC := (List.mem_filter.mp hy).1
      have hyQ : y∉Q := by simpa [R,diff] using (List.mem_filter.mp hy).2
      have hyH : y∈H := (List.mem_filter.mp hyC).1
      have hY := new y hyH hyQ
      change (G.deg Q y : Int)≤(G.deg H y : Int)-13 at hY
      have hf : C++G.outside H [u]~H := G.closed_perm H u
      have hp := diff_perm hN hQ.1 hQC'
      have hPart := edges2_partition G hp
      change G.edges2 C=G.edges2 R+G.edges2 Q+2*G.cross R Q at hPart
      have hSplit := G.cross_perm_left hp H
      rw [G.cross_append_left] at hSplit
      change G.cross R H+G.cross Q H=G.cross C H at hSplit
      have hLoss := G.removed_exact H C _ hf
      have hRcap := G.cross_self_bound R
      change G.edges2 R≤_ at hRcap
      rw [hR3] at hRcap
      have hQzero : G.cross Q H=168 := by simpa [hKQ] using hZero
      have hGap : G.cross R H-39≤G.cross R Q := by omega
      let T := R.erase y
      have hTp : T++[y]~R := (List.perm_append_comm (l₁ := T) (l₂ := [y])).trans
        (List.perm_cons_erase hy).symm
      have hTL : T.length=2 := by rw [List.length_erase_of_mem hy,hR3]
      have hTS (z : Fin 170) (hz : z∈T) : (G.deg Q z : Int)≤(G.deg H z : Int)-13 := by
        have hR : z∈R := List.erase_sublist.subset hz
        obtain ⟨hC,hQ⟩ := List.mem_filter.mp hR
        have h := new z (List.mem_filter.mp hC).1 (by simpa using hQ)
        exact h
      have hs := ls_le (A := T) (f := fun z => (G.deg Q z : Int))
        (g := fun z => 1*(G.deg H z : Int)+(-13)) (fun z hz => by have h := hTS z hz; omega)
      rw [ls_lin] at hs
      change G.cross T Q≤1*G.cross T H+(-13)*(T.length : Int) at hs
      have e1 := G.cross_perm_left hTp H
      have e2 := G.cross_perm_left hTp Q
      rw [G.cross_append_left] at e1 e2
      change G.cross T H+(G.deg H y : Int)=G.cross R H at e1
      change G.cross T Q+(G.deg Q y : Int)=G.cross R Q at e2
      rw [hTL] at hs
      omega

#print axioms core79_tight_k12


include hb in
theorem exclude79_min14 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) : False := by
  let G := colorGraph c hs i
  obtain ⟨Q,hQH,hQ,hQL,hQC,hOut,hR⟩ := core79_tight_k12 hs hb i hc hP hm
  let W := diff H Q
  let Y := W.filter (fun y => Q.any (G.adj y))
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hc.1
  have hYn : Y.Nodup := (List.filter_sublist ..).nodup hWn
  have hY {y : Fin 170} : y∈Y ↔ y∈H ∧ y∉Q ∧ ∃ u∈Q, G.adj y u=true := by
    simp [Y,W,diff,List.any_eq_true]
    grind
  have hYH : Y⊆H := fun _ h => (hY.mp h).1
  have hYout : ∀ y∈Y, (G.deg Q y : Int)=(G.deg H y : Int)-13 := by
    intro y hy
    obtain ⟨hyH,hyQ,u,hu,he⟩ := hY.mp hy
    have hyC : y∈G.closed H u := List.mem_filter.mpr ⟨hyH,by simp [(G.symm _ _).trans he]⟩
    have hyR : y∈diff (G.closed H u) Q := List.mem_filter.mpr ⟨hyC,by simp [hyQ]⟩
    exact (hR u hu).2.2 y hyR
  have no_link {y z u : Fin 170} (hy : y∈Y) (hz : z∈Y) (hu : u∈Q)
      (hyu : G.adj y u=false) (hzu : G.adj z u=true) (hyz : G.adj y z=true) : False := by
    let C := G.closed H u
    let F := G.outside H [u]
    have hyne : y≠u := fun h => (hY.mp hy).2.1 (h.symm ▸ hu)
    have hyF : y∈F := by
      refine G.outside_mem.mpr ⟨hYH hy,by simp [hyne],?_⟩
      intro x hx
      have hh : x=u := by simpa using hx
      subst x
      exact (G.symm _ _).trans hyu
    have hyMin := (hQC u hu).2.2 y hyF
    change 13≤G.deg F y at hyMin
    have he := deg_split G (G.closed_perm H u) y
    change G.deg H y=G.deg C y+G.deg F y at he
    have hC : z∈C := List.mem_filter.mpr ⟨hYH hz,by simp [(G.symm _ _).trans hzu]⟩
    have hzQ := (hY.mp hz).2.1
    have hSub : z::(Q.filter (G.adj y))⊆C.filter (G.adj y) := by
      intro x hx
      rcases List.mem_cons.mp hx with e|hx
      · subst x
        exact List.mem_filter.mpr ⟨hC,hyz⟩
      · obtain ⟨hxQ,he⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨(hQC u hu).2.1 hxQ,he⟩
    have hn' : (z::(Q.filter (G.adj y))).Nodup := List.nodup_cons.mpr
      ⟨fun hh => hzQ (List.mem_filter.mp hh).1,(List.filter_sublist ..).nodup hQ.1⟩
    have hh := hn'.length_le_of_subset hSub
    change G.deg Q y+1≤G.deg C y at hh
    have hEq := hYout y hy
    omega
  have hYdeg (y : Fin 170) (hy : y∈Y) : G.deg Y y≤2 := by
    obtain ⟨_,_,u,hu,he⟩ := hY.mp hy
    let R := diff (G.closed H u) Q
    have hyR : y∈R := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hYH hy,by simp [(G.symm _ _).trans he]⟩,by simp [(hY.mp hy).2.1]⟩
    have hSub : Y.filter (G.adj y) ⊆ R.erase y := by
      intro z hz
      obtain ⟨hzY,hyz⟩ := List.mem_filter.mp hz
      have hzu : G.adj z u=true := by
        cases hh : G.adj z u
        · exact False.elim (no_link hzY hy hu hh he ((G.symm _ _).trans hyz))
        · rfl
      have hzR : z∈R := List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hYH hzY,by simp [(G.symm _ _).trans hzu]⟩,by simp [(hY.mp hzY).2.1]⟩
      have hzy : z≠y := by
        intro he
        subst z
        rw [G.loopless] at hyz
        contradiction
      exact (List.mem_erase_of_ne hzy).mpr hzR
    have hh := ((List.filter_sublist ..).nodup hYn).length_le_of_subset hSub
    rw [List.length_erase_of_mem hyR] at hh
    have hR3 : R.length=3 := (hR u hu).1
    rw [hR3] at hh
    exact hh
  have hQdeg : G.cross Q W=36 := by
    have e := G.cross_perm_left (diff_perm hc.1 hQ.1 hQH) Q
    rw [G.cross_append_left,G.cross_sym W Q,G.cross_sym H Q] at e
    change G.cross Q W+G.edges2 Q=G.cross Q H at e
    have hc' := clique_edges2 G hQ
    rw [hQL] at hc'
    have h1 := G.cross_ge_of_deg Q H 14 (fun z hz => Nat.le_of_eq ((hQC z hz).1).symm)
    have h2 := G.cross_le_of_deg Q H 14 (fun z hz => Nat.le_of_eq (hQC z hz).1)
    rw [hQL] at h1 h2
    omega
  have hyq : G.cross Y Q=36 := by
    let Z := diff W Y
    have hYN : Y⊆W := (List.filter_sublist ..).subset
    have e := G.cross_perm_left (diff_perm hWn hYn hYN) Q
    rw [G.cross_append_left,G.cross_sym W Q,hQdeg] at e
    change G.cross Z Q+G.cross Y Q=36 at e
    have hZdeg : ∀ z∈Z, G.deg Q z≤0 := by
      intro z hz
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hz
      have h2' : z∉Y := by simpa using h2
      have hn : Q.filter (G.adj z)=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx =>
        h2' (List.mem_filter.mpr ⟨h1,List.any_eq_true.mpr ⟨x,(List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩⟩))
      change (Q.filter (G.adj z)).length≤0
      rw [hn]
      simp
    have e0 := G.cross_le_of_deg Z Q 0 hZdeg
    have e1 := G.cross_nonneg Z Q
    omega
  have hYeq : G.cross Y Q=G.cross Y H-13*(Y.length : Int) := by
    have e := ls_congr (A := Y) (f := fun z => (G.deg Q z : Int))
      (g := fun z => 1*(G.deg H z : Int)+(-13)) (fun z hz => by have h := hYout z hz; omega)
    change G.cross Y Q=ls Y (fun z => 1*(G.deg H z : Int)+(-13)) at e
    rw [ls_lin] at e
    change G.cross Y Q=1*G.cross Y H+(-13)*(Y.length : Int) at e
    omega
  have hyUp : G.cross Y H≤14*(Y.length : Int)+12 := by
    let Z := diff H Y
    have hp := diff_perm hc.1 hYn hYH
    have hL := diff_len hc.1 hYn hYH
    change Z.length+Y.length=H.length at hL
    have hHL : H.length=79 := G.min_length hc
    have hLow := G.cross_ge_of_deg Z H 14 (fun z hz => hm z (List.mem_filter.mp hz).1)
    have he := G.cross_perm_left hp H
    rw [G.cross_append_left] at he
    change G.cross Z H+G.cross Y H=G.edges2 H at he
    change G.pot 13 H 6≤157 at hP
    unfold Graph.pot at hP
    omega
  have hY24 : 24≤Y.length := by omega
  obtain ⟨a,ha⟩ := G.alpha_exists Y
  obtain ⟨I,hIY,hI,hIL⟩ := ha.2
  have hI6 : I.length≤6 := hc.2.1.1 I (fun _ hz => hYH (hIY hz)) hI
  let Z := diff Y I
  have hzLen := diff_len hYn hI.1 hIY
  change Z.length+I.length=Y.length at hzLen
  have hZI : ∀ z∈Z, ∃ x∈I, G.adj x z=true := by
    intro z hz
    obtain ⟨hzY,hzI⟩ := List.mem_filter.mp hz
    have hNo : z∉I := by simpa using hzI
    apply Classical.byContradiction
    intro hn
    have hzAdj (x : Fin 170) (hx : x∈I) : G.adj z x=false := by
      cases he : G.adj z x
      · rfl
      · exact False.elim (hn ⟨x,hx,(G.symm _ _).trans he⟩)
    have hNew := G.ind_cons hI hNo hzAdj
    have e := ha.1 (z::I) (by simpa using And.intro hzY hIY) hNew
    simp at e
    omega
  have hSub : Z⊆Y.filter (fun z => I.any fun x => G.adj x z) :=
    fun z hz => List.mem_filter.mpr ⟨(List.mem_filter.mp hz).1,List.any_eq_true.mpr (hZI z hz)⟩
  have hLow := ((List.filter_sublist ..).nodup hYn).length_le_of_subset hSub
  change Z.length≤_ at hLow
  have hCross := count_dominated_le_cross G Y I
  have hUp := G.cross_le_of_deg I Y 2 (fun z hz => hYdeg z (hIY hz))
  omega

#print axioms exclude79_min14

include hb in
theorem r13_only_H66_min14 :
    ∃ (j : Fin 13) (H : List (Fin 170)),
      (colorGraph c hs j).MinCore 13 H 5 ∧ H.length=66 ∧
      (colorGraph c hs j).pot 13 H 5≤157 ∧
      ∃ v∈H, (colorGraph c hs j).deg H v=14 ∧
        ∀ x∈H, 14≤(colorGraph c hs j).deg H x := by
  obtain ⟨j,H,a,ha,hc,hL,hP,v,hv,hd,hm⟩ := r13_only_min14_cores hs hb
  rcases ha with rfl|rfl
  · exact ⟨j,H,hc,hL,hP,v,hv,hd,hm⟩
  · exact False.elim (exclude79_min14 hs hb j hc hP hm)
#print axioms r13_only_H66_min14

end EG617H79End
