import Erdos617_R13_R16_Etap5

namespace GUTransversal
open List EG617Core EG617Local EG617Regular
set_option autoImplicit false
set_option maxHeartbeats 0

def Trans {V : Type} (G : Graph V) (S : List V) (col : V → Nat) (I : List Nat) (T : List V) : Prop :=
  T⊆S ∧ G.Ind T ∧ T.map col ~ I

def Large {V : Type} (S : List V) (col : V → Nat) (D : Nat) (I : List Nat) : Prop :=
  ∀ J : List Nat, J.Nodup → J≠[] → J⊆I →
    2*D*(J.length-1) < (S.filter (fun v => decide (col v ∈ J))).length

def Matches {V : Type} (G : Graph V) (T : List V) (P : List (V × List V)) : Prop :=
  ∀ e∈P, ∀ w, w∈e.2 ↔ w∈T ∧ G.adj e.1 w=true

def blockers {V : Type} (P : List (V × List V)) : List V := (P.map Prod.snd).flatten

def chosen {V : Type} (P : List (V × List V)) : List V := P.map Prod.fst

/-- Newest challenge first. The minimum for a challenge is over transversals
    preserving all the exact earlier blocker sets. -/
def MinimalTrace {V : Type} (G : Graph V) (S : List V) (col : V → Nat)
    (I : List Nat) : List (V × List V) → Prop
  | [] => True
  | e::P => e.1∈S ∧ e.2≠[] ∧ MinimalTrace G S col I P ∧
      ∀ T, Trans G S col I T → Matches G T P → e.2.length ≤ G.deg T e.1

theorem minimize {A : Type} (good : A → Prop) (cost : A → Nat)
    {a : A} (ha : good a) : ∃ x, good x ∧ ∀ y, good y → cost x≤cost y := by
  have aux (n : Nat) :
      (∃ x, good x ∧ cost x≤n) → ∃ x, good x ∧ ∀ y, good y → cost x≤cost y := by
    induction n with
    | zero =>
      rintro ⟨x,hx,hx0⟩
      exact ⟨x,hx,fun y _=>by omega⟩
    | succ n ih =>
      intro h
      by_cases hg : ∃ x, good x ∧ cost x≤n
      · exact ih hg
      · obtain ⟨x,hx,hxn⟩ := h
        refine ⟨x,hx,fun y hy=>?_⟩
        have hn : ¬ cost y≤n := fun hle=>hg ⟨y,hy,hle⟩
        omega
  exact aux (cost a) ⟨a,ha,Nat.le_refl _⟩

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {S T : List V} {col : V → Nat} {I : List Nat}

omit [DecidableEq V] in
theorem block_mem {P : List (V × List V)} {e : V × List V} {x : V}
    (he : e∈P) (hx : x∈e.2) : x∈blockers P :=
  List.mem_flatten_of_mem (List.mem_map_of_mem he) hx

omit [DecidableEq V] in
theorem blockers_sub {P : List (V × List V)} (hm : Matches G T P) : blockers P⊆T := by
  intro x hx
  obtain ⟨B,hB,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB
  exact ((hm e he x).mp hx).1

omit [DecidableEq V] in
theorem trace_bound {P : List (V × List V)} (h : MinimalTrace G S col I P) :
    chosen P⊆S ∧ (chosen P).length≤(blockers P).length := by
  induction P with
  | nil => simp [chosen, blockers]
  | cons e P ih =>
    have h' : e.1∈S ∧ e.2≠[] ∧ MinimalTrace G S col I P ∧ _ := h
    obtain ⟨hs,hn,ht,_⟩ := h'
    have hh := ih ht
    have hp : 0<e.2.length := List.length_pos_iff.mpr hn
    refine ⟨?_,?_⟩
    · intro x hx
      rcases (show x=e.1 ∨ x∈chosen P by simpa [chosen] using hx) with rfl|hx
      · exact hs
      · exact hh.1 hx
    · simp [chosen,blockers] at hh ⊢
      omega

theorem replace_drops {P : List (V × List V)} {x y : V}
    (hI : I.Nodup) (hT : Trans G S col I T)
    (h : MinimalTrace G S col I P) (hM : Matches G T P) (hBn : (blockers P).Nodup)
    (hy : y∈blockers P) (hxS : x∈S) (hxy : col x=col y)
    (hFree : ∀ w∈T,G.adj x w=false)
    (hFree' : ∀ w∈chosen P,G.adj w x=false) : False := by
  induction P with
  | nil => simp [blockers] at hy
  | cons e P ih =>
    have h' : e.1∈S ∧ e.2≠[] ∧ MinimalTrace G S col I P ∧ _ := h
    obtain ⟨_,_,hTail,hMin⟩ := h'
    have htM : Matches G T P := fun u hu => hM u (List.mem_cons_of_mem _ hu)
    have hN := List.nodup_append.mp (show (e.2++blockers P).Nodup from hBn)
    by_cases hye : y∈e.2
    · have hyt := (hM e (by simp) y).mp hye
      let F := T.erase y
      let T' := x::F
      have hFS : F⊆T := List.erase_sublist.subset
      have hTperm : T ~ y::F := List.perm_cons_erase hyt.1
      have hnT' : ((y::F).map col).Nodup :=
        (hTperm.map col).nodup_iff.mp (hT.2.2.nodup_iff.mpr hI)
      have hxF : x∉F := by
        intro hx
        have hc := (List.nodup_cons.mp (show (col y::F.map col).Nodup from hnT')).1
        exact hc (hxy ▸ List.mem_map_of_mem hx)
      have hFI : G.Ind F := ind_restrict G hT.2.1 (List.erase_sublist.nodup hT.2.1.1) hFS
      have hT' : Trans G S col I T' := by
        refine ⟨?_,G.ind_cons hFI hxF (fun w hw=>hFree w (hFS hw)),?_⟩
        · intro w hw
          exact (List.mem_cons.mp hw).elim (fun e=>e.symm ▸ hxS) (fun hw=>hT.1 (hFS hw))
        · change col x::F.map col ~ I
          rw [hxy]
          exact (hTperm.map col).symm.trans hT.2.2
      have hNoY (u : V × List V) (hu : u∈P) : y∉u.2 :=
        fun h=>hN.2.2 y hye y (block_mem hu h) rfl
      have hM' : Matches G T' P := by
        intro u hu w
        have huv : G.adj u.1 x=false := hFree' u.1 (by simp only [chosen,List.map_cons,List.mem_cons]; exact Or.inr (List.mem_map_of_mem hu))
        constructor
        · intro hw
          obtain ⟨hwt,hwa⟩ := (htM u hu w).mp hw
          have hwy : w≠y := fun e=>hNoY u hu (e ▸ hw)
          exact ⟨List.mem_cons_of_mem _ ((List.mem_erase_of_ne hwy).mpr hwt),hwa⟩
        · rintro ⟨hw,hwa⟩
          rcases List.mem_cons.mp hw with rfl|hw
          · rw [huv] at hwa
            contradiction
          · exact (htM u hu w).mpr ⟨hFS hw,hwa⟩
      have hCount := (hTperm.filter (G.adj e.1)).length_eq
      simp only [List.filter_cons,hyt.2,ite_true,List.length_cons] at hCount
      have hAdjx : G.adj e.1 x=false := hFree' e.1 (by simp [chosen])
      have hTo : G.deg T' e.1 = G.deg F e.1 := by simp [T',Graph.deg,hAdjx]
      have hGn : (T.filter (G.adj e.1)).Nodup := (List.filter_sublist ..).nodup hT.2.1.1
      have hCnt : G.deg T e.1=e.2.length := by
        apply List.Perm.length_eq
        exact (List.perm_ext_iff_of_nodup hGn hN.1).mpr
          (fun w=>by simpa only [List.mem_filter] using (hM e (by simp) w).symm)
      have hR := hMin T' hT' hM'
      change G.deg T e.1=G.deg F e.1+1 at hCount
      omega
    · have hy' : y∈blockers P := by
        rcases List.mem_append.mp (show y∈e.2++blockers P from hy) with hye'|hP
        · exact False.elim (hye hye')
        · exact hP
      exact ih hTail htM hN.2.1 hy' (fun w hw=>hFree' w (List.mem_cons_of_mem _ hw))

end Generic
#print axioms replace_drops

section Extend
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {S : List V} {col : V → Nat} {I : List Nat} {i D : Nat}

/-- If an independent transversal of I exists, the hypotheses permit adding
    one class. The proof is the minimal-blocker argument in GU §4.3. -/
theorem extend_trans (hSn : S.Nodup) (hI : I.Nodup) (hi : i∉I)
    (hD : ∀ x∈S,G.deg S x≤D) (hLarge : Large S col D (i::I))
    (hBase : ∃ T, Trans G S col I T) : ∃ T, Trans G S col (i::I) T := by
  by_cases h : ∃ T, Trans G S col (i::I) T
  · exact h
  · exfalso
    let Good (P : List (V × List V)) := MinimalTrace G S col I P ∧ (blockers P).Nodup ∧
      ∃ T, Trans G S col I T ∧ Matches G T P
    have hEmpty : Good [] := by
      obtain ⟨T,hT⟩ := hBase
      exact ⟨True.intro,by simp [blockers],T,hT,by simp [Matches]⟩
    obtain ⟨P,⟨hTrace,hBn,T,hT,hMatch⟩,hBest⟩ :=
      minimize Good (fun P=>I.length-(blockers P).length) hEmpty
    let Y := blockers P
    let W := chosen P++Y
    have hYT : Y⊆T := blockers_sub G hMatch
    have hYS : Y⊆S := fun _ hz=>hT.1 (hYT hz)
    have hTraceBound := trace_bound G hTrace
    have hWS : W⊆S := fun _ hz=> (List.mem_append.mp hz).elim (fun h=>hTraceBound.1 h) (fun h=>hYS h)
    have hWlen : W.length≤2*Y.length := by
      have hh := hTraceBound.2
      change (chosen P).length≤Y.length at hh
      simp only [W,List.length_append]
      omega
    let J := i::Y.map col
    have hYTcol : Y.map col ⊆ I := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      exact hT.2.2.subset (List.mem_map_of_mem (hYT hx))
    have hCiN : (Y.map col).Nodup := by
      have hp := Graph.subset_perm T Y hT.2.1.1 hBn hYT
      have hh := (hp.map col).nodup_iff.mpr (hT.2.2.nodup_iff.mpr hI)
      rw [List.map_append] at hh
      exact (List.nodup_append.mp hh).2.1
    have hJn : J.Nodup := List.nodup_cons.mpr ⟨fun h=>hi (hYTcol h),hCiN⟩
    have hJS : J⊆i::I := by
      intro c hc
      exact (List.mem_cons.mp hc).elim (fun e=>List.mem_cons.mpr (Or.inl e))
        (fun h=>List.mem_cons_of_mem _ (hYTcol h))
    let C := S.filter (fun v => decide (col v ∈ J))
    let Cov := C.filter (fun z=>W.any (fun w=>G.adj w z))
    have hCn : C.Nodup := (List.filter_sublist ..).nodup hSn
    have hCS : C⊆S := (List.filter_sublist ..).subset
    have hL : 2*D*Y.length<C.length := by
      have hh := hLarge J hJn (by simp [J]) hJS
      simpa [C,J] using hh
    have hCov : Cov.length≤2*D*Y.length := by
      have hCL := count_dominated_le_cross G C W
      have hCC := G.cross_le_of_deg W C D (fun w hw=>Nat.le_trans
        (EG617Regular.deg_mono G hCn hCS) (hD w (hWS hw)))
      have hM := Nat.mul_le_mul_right D hWlen
      have hReorder : (2*Y.length)*D=2*D*Y.length := by ac_rfl
      rw [hReorder] at hM
      have hb : (Cov.length : Int)≤(W.length : Int)*D := Int.le_trans hCL hCC
      have he : (((W.length*D : Nat)) : Int)=(W.length : Int)*D := by simp
      omega
    have hxEx : ∃ x∈C,x∉Cov := by
      by_cases h : ∃ x∈C,x∉Cov
      · exact h
      · exfalso
        have hSub : C⊆Cov := fun x hx=>by
          by_cases hn : x∈Cov
          · exact hn
          · exact False.elim (h ⟨x,hx,hn⟩)
        have hh := hCn.length_le_of_subset hSub
        omega
    obtain ⟨x,hxC,hxCov⟩ := hxEx
    have hxS := hCS hxC
    have hxcol : col x∈J := of_decide_eq_true (List.mem_filter.mp hxC).2
    have havoid (w : V) (hw : w∈W) : G.adj w x=false := by
      cases h' : G.adj w x
      · rfl
      · exact False.elim (hxCov (List.mem_filter.mpr ⟨hxC,List.any_eq_true.mpr ⟨w,hw,h'⟩⟩))
    let Gd (A : List V) := Trans G S col I A ∧ Matches G A P
    obtain ⟨A,⟨hA,hMA⟩,hMin⟩ := minimize Gd (fun U=>G.deg U x) (show Gd T from ⟨hT,hMatch⟩)
    let B := A.filter (G.adj x)
    have hBne : B≠[] := by
      intro hE
      have hFree (w : V) (hw : w∈A) : G.adj x w=false := by
        cases hh : G.adj x w
        · rfl
        · have hb : w∈B := List.mem_filter.mpr ⟨hw,hh⟩
          rw [hE] at hb
          exact False.elim (List.not_mem_nil hb)
      rcases (List.mem_cons.mp hxcol) with hxi|hxi
      · have hxA : x∉A := fun hx=>hi (hxi ▸ hA.2.2.subset (List.mem_map_of_mem hx))
        apply h
        refine ⟨x::A,?_,G.ind_cons hA.2.1 hxA hFree,?_⟩
        · intro w hw
          exact (List.mem_cons.mp hw).elim (fun e=>e.symm ▸ hxS) (fun hw=>hA.1 hw)
        · change col x::A.map col ~ i::I
          rw [hxi]
          exact hA.2.2.cons i
      · obtain ⟨y,hy,hyc⟩ := List.mem_map.mp hxi
        exact replace_drops G hI hA hTrace hMA hBn hy hxS hyc.symm hFree
          (fun w hw=>havoid w (List.mem_append_left _ hw))
    let P' := (x,B)::P
    have hBnodup : B.Nodup := (List.filter_sublist ..).nodup hA.2.1.1
    have hBdis (z : V) (hz : z∈B) (y : V) (hy : y∈Y) : z≠y := by
      intro he
      have hZY := havoid y (List.mem_append_right _ hy)
      have hh := (List.mem_filter.mp hz).2
      rw [he,G.symm] at hh
      rw [hZY] at hh
      contradiction
    have hP'n : (blockers P').Nodup := List.nodup_append.mpr ⟨hBnodup,hBn,hBdis⟩
    have hP'm : Matches G A P' := by
      intro e he w
      rcases List.mem_cons.mp he with rfl|he
      · exact List.mem_filter
      · exact hMA e he w
    have hTrace' : MinimalTrace G S col I P' :=
      ⟨hxS,hBne,hTrace,fun U hU hUM=>hMin U ⟨hU,hUM⟩⟩
    have hGood' : Good P' := ⟨hTrace',hP'n,A,hA,hP'm⟩
    have hBd : (blockers P').length≤I.length := by
      have hsub := blockers_sub G hP'm
      have hh := hP'n.length_le_of_subset hsub
      have hel := hA.2.2.length_eq
      simp only [List.length_map] at hel
      omega
    have hP'len : (blockers P').length=B.length+Y.length := by
      change (B++Y).length=_
      exact List.length_append
    have hpositive : 0<B.length := List.length_pos_iff.mpr hBne
    have hc := hBest P' hGood'
    change I.length-Y.length≤I.length-(blockers P').length at hc
    omega

end Extend

section Main
variable {V : Type} [DecidableEq V] (G : Graph V) (S : List V) (col : V → Nat)

/-- The labelled, finite-list form for an arbitrary collection of classes. -/
theorem independent_transversal_on (hSn : S.Nodup) (D : Nat)
    (hD : ∀ x∈S,G.deg S x≤D) (I : List Nat) (hI : I.Nodup)
    (hLarge : Large S col D I) : ∃ T, Trans G S col I T := by
  induction I with
  | nil => exact ⟨[], by simp [Trans,G.ind_nil]⟩
  | cons i I ih =>
    obtain ⟨hi,hIn⟩ := List.nodup_cons.mp hI
    have ht : Large S col D I := fun J hn he hj=>hLarge J hn he (fun z hz=>List.mem_cons_of_mem _ (hj hz))
    exact extend_trans G hSn hIn hi hD hLarge (ih hIn ht)

/-- GU §4.3 with classes labelled 0,…,m−1. No finiteness of V outside U is
    needed. Intra-class edges may be masked before checking the degree bound. -/
theorem independent_transversal (m D : Nat) (hn : S.Nodup)
    (_ : ∀ x∈S,col x<m) (hD : ∀ x∈S,G.deg S x≤D)
    (hl : ∀ I : List Nat, I.Nodup → I≠[] → (∀ i∈I,i<m) →
      2*D*(I.length-1) < (S.filter (fun v => decide (col v ∈ I))).length) :
    ∃ T : List V, T⊆S ∧ G.Ind T ∧ T.map col ~ List.range m := by
  exact independent_transversal_on G S col hn D hD (List.range m) List.nodup_range
    (fun I hn he hsub=>hl I hn he (fun _ hx=>List.mem_range.mp (hsub hx)))

end Main
#print axioms independent_transversal
#print axioms independent_transversal_on
#print axioms extend_trans

end GUTransversal

