import Erdos617_R13_R16_Etap14
namespace EG617Regular6
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617H66 EG617R13Finish EG617Critical EG617Min14 EG617F64

def ls (A : List V) (f : V → Int) : Int := (A.map f).sum

theorem ls_congr {A : List V} {f g : V → Int} (h : ∀ x∈A, f x=g x) : ls A f=ls A g := by
  unfold ls
  rw [List.map_congr_left h]

theorem ls_le {A : List V} {f g : V → Int} (h : ∀ x∈A, f x≤g x) : ls A f≤ls A g := by
  induction A with
  | nil => simp [ls]
  | cons x A ih =>
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := h x (by simp)
    change f x+ls A f≤g x+ls A g
    omega

theorem ls_add (A : List V) (f g : V → Int) :
    ls A (fun x => f x+g x)=ls A f+ls A g := by
  induction A with
  | nil => simp [ls]
  | cons x A ih =>
    change f x+g x+ls A (fun y => f y+g y)=f x+ls A f+(g x+ls A g)
    omega

theorem ls_zero (A : List V) : ls A (fun _ => 0)=0 := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    change 0+ls A (fun _ => 0)=0
    omega

theorem ls_comm (A : List V) (B : List W) (f : V → W → Int) :
    ls A (fun a => ls B (f a))=ls B (fun b => ls A (fun a => f a b)) := by
  induction A with
  | nil =>
    change 0=ls B (fun _ => 0)
    exact (ls_zero B).symm
  | cons a A ih =>
    change ls B (f a)+ls A (fun a => ls B (f a)) =
      ls B (fun b => f a b+ls A (fun a => f a b))
    rw [ls_add,ih]

theorem ls_filter (A : List V) (p : V → Bool) (f : V → Int) :
    ls (A.filter p) f=ls A (fun x => if p x then f x else 0) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    cases h : p x <;> simp [ls,h] at ih ⊢ <;> omega

theorem ls_ones (A : List V) : ls A (fun _ => 1)=A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    change 1+ls A (fun _ => 1)=((A.length+1 : Nat) : Int)
    omega

theorem ls_ones_filter (A : List V) (p : V → Bool) :
    ls A (fun x => if p x then 1 else 0)=(A.filter p).length := by
  rw [← ls_filter,ls_ones]

theorem ls_lin (A : List V) (f : V → Int) (a b : Int) :
    ls A (fun x => a*f x+b)=a*ls A f+b*A.length := by
  induction A with
  | nil => simp [ls]
  | cons x A ih =>
    have hCast : ((x::A).length : Int)=(A.length : Int)+1 := by simp
    rw [hCast]
    change a*f x+b+ls A (fun y => a*f y+b)=a*(f x+ls A f)+b*((A.length : Int)+1)
    rw [ih,Int.mul_add,Int.mul_add,Int.mul_one]
    omega

section Count
variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
theorem edges2_ls (A : List V) :
    G.edges2 A=ls A (fun x => ls A (fun y => if G.adj x y then 1 else 0)) := by
  unfold Graph.edges2 Graph.cross
  apply ls_congr
  intro x _
  rw [ls_ones_filter]
  rfl

theorem common_missing_double_count {J : List V} (hCommon : FewCommon G J) :
    ls J (fun z => (opposite G).edges2 (J.filter (G.adj z))) ≤ (opposite G).edges2 J := by
  let L := opposite G
  let f : V → V → V → Int := fun z x y =>
    if G.adj z x && G.adj z y && L.adj x y then 1 else 0
  have he (z : V) : L.edges2 (J.filter (G.adj z)) = ls J (fun x => ls J (f z x)) := by
    rw [edges2_ls L,ls_filter]
    apply ls_congr
    intro x _
    rw [ls_filter]
    cases h : G.adj z x
    · have h0 := ls_lin J (fun _ : V => (0 : Int)) 0 0
      have hh : ls J (f z x)=0 := by
        have h1 : f z x=(fun _ => (0 : Int)*0+0) := by funext y; simp [f,h]
        rw [h1,h0]
        simp
      simp [hh]
    · apply ls_congr
      intro y _
      cases h' : G.adj z y <;> simp [f,h,h'] 
  have h1 : ls J (fun z => L.edges2 (J.filter (G.adj z))) =
      ls J (fun z => ls J (fun x => ls J (f z x))) := ls_congr (fun z _ => he z)
  have h2 : ls J (fun z => ls J (fun x => ls J (f z x))) =
      ls J (fun x => ls J (fun y => ls J (fun z => f z x y))) := by
    rw [ls_comm J J (fun z x => ls J (f z x))]
    apply ls_congr
    intro x _
    exact ls_comm J J (fun z y => f z x y)
  rw [h1,h2,edges2_ls L]
  apply ls_le
  intro x hx
  apply ls_le
  intro y hy
  cases h : L.adj x y
  · have hh : ls J (fun z => f z x y)=0 := by
      rw [show (fun z => f z x y)=(fun _ => (0 : Int)) from by funext z; simp [f,h]]
      exact ls_zero J
    simp [hh]
  · have h' := opp_split G h
    have hh := hCommon x hx y hy h'.1 h'.2
    have he : (fun z => f z x y)=(fun z => if G.adj x z && G.adj y z then (1 : Int) else 0) := by
      funext z
      simp [f,h,G.symm z x,G.symm z y]
    rw [he,ls_ones_filter]
    simp
    omega

end Count
#print axioms common_missing_double_count

section Clique
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem clique5_of_dense_few_common {J : List V} (hn : J.Nodup)
    (hCommon : FewCommon G J) (h12 : 12≤J.length) (h14 : J.length≤14)
    (hDense : (J.length : Int)*((J.length : Int)-1)-66≤G.edges2 J) :
    ∃ K : List V, K⊆J ∧ Clique G K ∧ K.length=5 := by
  apply Classical.byContradiction
  intro hNo
  let L := opposite G
  have hD (z : V) (hz : z∈J) :
      7*(G.deg J z : Int)-25≤L.edges2 (J.filter (G.adj z)) := by
    let N := J.filter (G.adj z)
    have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
    have hg := G.cross_le_of_deg N N 2
      (neighborhood_internal_degree_le_two G hn hCommon
        (fun K hK hCl hL => hNo ⟨K,hK,hCl,hL⟩) hz)
    change G.edges2 N ≤ (N.length : Int)*2 at hg
    have he := complement_edges G hNn
    change G.edges2 N+L.edges2 N=_ at he
    have hs : 0≤((N.length : Int)-5)*((N.length : Int)-5) :=
      by
        by_cases h : 0≤(N.length : Int)-5
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hAlg : ((N.length : Int)-5)*((N.length : Int)-5) =
      (N.length : Int)*((N.length : Int)-1)-2*N.length-7*N.length+25 := by grind
    change 7*(N.length : Int)-25≤L.edges2 N
    omega
  have hLow := ls_le hD
  change ls J (fun z => 7*(G.deg J z : Int)+(-25))≤_ at hLow
  rw [ls_lin] at hLow
  change 7*G.edges2 J+(-25)*(J.length : Int) ≤
    ls J (fun z => L.edges2 (J.filter (G.adj z))) at hLow
  have hUp := common_missing_double_count G hCommon
  change ls J (fun z => L.edges2 (J.filter (G.adj z)))≤L.edges2 J at hUp
  have hEq := complement_edges G hn
  change G.edges2 J+L.edges2 J=_ at hEq
  have hm : J.length=12 ∨ J.length=13 ∨ J.length=14 := by omega
  rcases hm with he|he|he <;> rw [he] at hLow hEq hDense <;> omega
end Clique

variable {c : Fin 170 → Fin 170 → Fin 13}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 13 c) (i : Fin 13)

include hb in
theorem core79_regular_k6 {H : List (Fin 170)} (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    let X := H.filter (fun z => 14 < G.deg H z)
    ∃ v∈H, G.deg X v≤2 ∧ ∃ K : List (Fin 170), K⊆H ∧ Clique G K ∧ K.length=6 ∧
      v∈K ∧ ∀ z∈K, G.deg H z=14 := by
  let G := colorGraph c hs i
  obtain ⟨v,hv,hd,hN,h12,h14,hDense,hCommon⟩ := core79_regular_open_neighborhood hs hb i hc hP hm
  let J := H.filter (fun z => G.adj v z && G.deg H z==14)
  let X := H.filter (fun z => 14 < G.deg H z)
  have hAux (z : Fin 170) : z∈J ↔ z∈H ∧ G.adj v z=true ∧ G.deg H z=14 := by simp [J]
  obtain ⟨K,hKJ,hK,hKL⟩ := clique5_of_dense_few_common G (J := J) hN hCommon h12 h14 hDense
  have hvK : v∉K := fun h => by
    have hh := ((hAux v).mp (hKJ h)).2.1
    rw [G.loopless] at hh
    contradiction
  have hKI : Clique G (v::K) := ⟨List.nodup_cons.mpr ⟨hvK,hK.1⟩,fun x hx y hy he => by
    rcases List.mem_cons.mp hx with e|hx
    · subst x
      rcases List.mem_cons.mp hy with e|hy
      · exact False.elim (he e.symm)
      · exact ((hAux y).mp (hKJ hy)).2.1
    · rcases List.mem_cons.mp hy with e|hy
      · subst y
        exact (G.symm _ _).trans ((hAux x).mp (hKJ hx)).2.1
      · exact hK.2 x hx y hy he⟩
  have hXL : G.deg X v≤2 := by
    have hf := (List.filter_append_perm (fun z => G.deg H z==14) (H.filter (G.adj v))).length_eq
    simp only [List.length_append] at hf
    have he1 : (H.filter (G.adj v)).filter (fun z => G.deg H z==14)=J := by
      simp [J,List.filter_filter,Bool.and_comm]
    have he2 : (H.filter (G.adj v)).filter (fun z => !(G.deg H z==14))=X.filter (G.adj v) := by
      simp only [X,List.filter_filter]
      apply List.filter_congr
      intro z hz
      have hh := hm z hz
      change 14≤G.deg H z at hh
      by_cases h : G.deg H z=14
      · simp [h]
      · have h' : 14<G.deg H z := by omega
        simp [h,h']
    rw [he1,he2] at hf
    change J.length+G.deg X v=G.deg H v at hf
    change 12≤J.length at h12
    change G.deg H v=14 at hd
    omega
  refine ⟨v,hv,hXL,v::K,?_,hKI,by simp [hKL],by simp,?_⟩
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hv) (fun hz => ((hAux z).mp (hKJ hz)).1)
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hd) (fun hz => ((hAux z).mp (hKJ hz)).2.2)

#print axioms clique5_of_dense_few_common
#print axioms core79_regular_k6

section Maximal
variable {V : Type} [DecidableEq V] (G : Graph V)
def CompleteTo (Q : List V) (x : V) : Prop :=
  ∀ y∈Q, G.adj x y=true

theorem maximal_clique_extension {T K : List V} (hK : Clique G K) (hKT : K⊆T) :
    ∃ Q : List V, Clique G Q ∧ Q⊆T ∧ K⊆Q ∧ K.length≤Q.length ∧
      ∀ z∈T, CompleteTo G Q z → z∈Q := by
  by_cases hh : ∃ z∈T, z∉K ∧ CompleteTo G K z
  · obtain ⟨z,hz,hzK,hComp⟩ := hh
    have hK' : Clique G (z::K) := ⟨List.nodup_cons.mpr ⟨hzK,hK.1⟩,fun a ha b hb he => by
      rcases List.mem_cons.mp ha with h|ha
      · subst a
        rcases List.mem_cons.mp hb with h|hb
        · exact False.elim (he h.symm)
        · exact hComp b hb
      · rcases List.mem_cons.mp hb with h|hb
        · subst b
          exact (G.symm _ _).trans (hComp a ha)
        · exact hK.2 a ha b hb he⟩
    have hK'T : z::K⊆T := by simpa using And.intro hz hKT
    obtain ⟨Q,hQ,hQT,hKQ,hL,hM⟩ := maximal_clique_extension hK' hK'T
    exact ⟨Q,hQ,hQT,fun _ hz => hKQ (List.mem_cons_of_mem _ hz),by simp at hL; omega,hM⟩
  · exact ⟨K,hK,hKT,(fun _ hz => hz),Nat.le_refl _,fun z hz hc =>
      Classical.byContradiction (fun h => hh ⟨z,hz,h,hc⟩)⟩
termination_by T.length-K.length
decreasing_by
  have hh := hK'.1.length_le_of_subset hK'T
  simp at hh ⊢
  omega
end Maximal

include hb in
theorem core79_regular_clique_and_completion {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    ∃ Q B : List (Fin 170), Q⊆H ∧ B⊆H ∧ Clique G Q ∧
      6≤Q.length ∧ Q.length≤12 ∧ B.length≤2 ∧
      (Q++B).Nodup ∧ (Q++B).length≤13 ∧
      (∀ u∈Q, G.deg H u=14 ∧ Q++B⊆G.closed H u) ∧
      (∀ y∈H, y∉Q++B → (G.deg (Q++B) y : Int)≤(G.deg H y : Int)-12) := by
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
  have hQB13 : (Q++B).length≤13 := by
    rw [List.length_append]
    by_cases h : Q.length≤11
    · omega
    · have he : Q.length=12 := by omega
      have hB0 : B=[] := by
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
      simp [he,hB0]
  have hQ6 : 6≤Q.length := by omega
  refine ⟨Q,B,hQH,hBH,hQ,hQ6,hQ12,hB2,hQB,hQB13,(fun u hu => ⟨hQ14 u hu,hQBC u hu⟩),?_⟩
  intro y hy hyK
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

#print axioms maximal_clique_extension
#print axioms core79_regular_clique_and_completion

section LowerCost
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem loss_from_completion {H C F K : List V} (hp : C++F~H)
    (hCn : C.Nodup) (hCL : C.length=15)
    (hkN : K.Nodup) (hkC : K⊆C)
    (hmin : ∀ x∈C, 14≤G.deg H x)
    (hd : ∀ z∈C, z∉K → (G.deg K z : Int)≤(G.deg H z : Int)-12) :
    210+2*((K.length : Int)-2)*(15-(K.length : Int))≤G.edges2 H-G.edges2 F := by
  let R := diff C K
  have hRN : R.Nodup := (List.filter_sublist ..).nodup hCn
  have hRC : R⊆C := (List.filter_sublist ..).subset
  have hRK : ∀ z∈R, z∉K := fun z hz => by simpa [R,diff] using (List.mem_filter.mp hz).2
  have hpart := diff_perm hCn hkN hkC
  have hL := diff_len hCn hkN hkC
  change R.length+K.length=C.length at hL
  have hBound : G.cross R K≤G.cross R H-12*(R.length : Int) := by
    have hh := ls_le (A := R) (f := fun z => (G.deg K z : Int))
      (g := fun z => 1*(G.deg H z : Int)+(-12)) (fun z hz => by have h := hd z (hRC hz) (hRK z hz); omega)
    change G.cross R K≤ls R (fun z => 1*(G.deg H z : Int)+(-12)) at hh
    rw [ls_lin] at hh
    change G.cross R K≤1*G.cross R H+(-12)*(R.length : Int) at hh
    omega
  have hC := G.removed_exact H C F hp
  have hCross := G.cross_perm_left hpart H
  rw [G.cross_append_left] at hCross
  change G.cross R H+G.cross K H=G.cross C H at hCross
  have hKe := G.cross_ge_of_deg K H 14 (fun z hz => hmin z (hkC hz))
  have hCe := edges2_partition G hpart
  change G.edges2 C=G.edges2 R+G.edges2 K+2*G.cross R K at hCe
  have hRcap := G.cross_self_bound R
  change G.edges2 R≤_ at hRcap
  have hKcap := G.cross_self_bound K
  change G.edges2 K≤_ at hKcap
  have hLI : (R.length : Int)=15-(K.length : Int) := by omega
  rw [hLI] at hBound hRcap
  have hAlg : 28*(K.length : Int)+24*(15-(K.length : Int)) -
      (K.length : Int)*((K.length : Int)-1) -
      (15-(K.length : Int))*(15-(K.length : Int)-1)
      =210+2*((K.length : Int)-2)*(15-(K.length : Int)) := by grind
  omega

end LowerCost

include hb in
theorem core79_regular_completion_large {H : List (Fin 170)}
    (hc : (colorGraph c hs i).MinCore 13 H 6)
    (hP : (colorGraph c hs i).pot 13 H 6≤157)
    (hm : ∀ x∈H, 14≤(colorGraph c hs i).deg H x) :
    let G := colorGraph c hs i
    ∃ Q B : List (Fin 170), Q⊆H ∧ B⊆H ∧ Clique G Q ∧
      6≤Q.length ∧ Q.length≤12 ∧ B.length≤2 ∧
      (Q++B).Nodup ∧ (12≤(Q++B).length ∧ (Q++B).length≤13) ∧
      (∀ u∈Q, G.deg H u=14 ∧ Q++B⊆G.closed H u) ∧
      (∀ y∈H, y∉Q++B → (G.deg (Q++B) y : Int)≤(G.deg H y : Int)-12) := by
  let G := colorGraph c hs i
  obtain ⟨Q,B,hQH,hBH,hQ,hQ6,hQ12,hB2,hn,hK13,hQC,hD⟩ :=
    core79_regular_clique_and_completion hs hb i hc hP hm
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega : 0<Q.length))
  have huH := hQH hu
  have hh := hQC u hu
  let C := G.closed H u
  let F := G.outside H [u]
  have hcN : C.Nodup := (List.filter_sublist ..).nodup hc.1
  have hcL : C.length=15 := (G.closed_length hc.1 huH).trans (by rw [hh.1])
  have hp : C++F~H := G.closed_perm H u
  have hLo := loss_from_completion G hp hcN hcL hn hh.2
    (fun z hz => hm z ((List.mem_filter.mp hz).1))
    (fun z hz hzK => hD z ((List.mem_filter.mp hz).1) hzK)
  have hHi := (core79_min14_center_cost hs hb i hc hP hm huH hh.1).2.1
  change G.edges2 H-G.edges2 F≤276 at hHi
  have hk6 : 6≤(Q++B).length := by simp only [List.length_append]; omega
  have hkLarge : 12≤(Q++B).length := by
    by_cases h : 12≤(Q++B).length
    · exact h
    · have hsmall : (Q++B).length=6 ∨ (Q++B).length=7 ∨ (Q++B).length=8 ∨
          (Q++B).length=9 ∨ (Q++B).length=10 ∨ (Q++B).length=11 := by omega
      rcases hsmall with e|e|e|e|e|e <;> rw [e] at hLo <;> omega
  exact ⟨Q,B,hQH,hBH,hQ,hQ6,hQ12,hB2,hn,⟨hkLarge,hK13⟩,hQC,hD⟩

#print axioms loss_from_completion
#print axioms core79_regular_completion_large

end EG617Regular6
