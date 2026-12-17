import R1011Shared
import Erdos617_R13_R16_Etap90

/-! Common FD-S4 induction and move calculation, separate from HH and II. -/
namespace EG617SmallShared
open List EG617Core EG617Local EG617R12Parent EG617Regular EG617Residues EG617R15Sharp EG617R12Local EG617Small EG617H66 EG617Higher EG617Critical EG617R14F41 EG617R14F27
set_option autoImplicit false
set_option maxHeartbeats 0

def fdU (r : Nat) : Int := 4*(r : Int)-6
def fdW (r : Nat) : Int := ((r : Int)-1)*(3*(r : Int)-4)
def fdP (r : Nat) : Int := 2*(r : Int)-4

def CliqueBonus {V : Type} (G : Graph V) (r : Nat) (S F : List V) (d : Nat) : Prop :=
  d=0 ∨ d=1 ∧ ∃ K : List V, K⊆S ∧ (∀ x∈K,x∉F) ∧ K.length=r ∧ Clique G K

def FDMove {V : Type} [DecidableEq V] (G : Graph V) (r : Nat) (S : List V) : Prop :=
  ∃ J : List V, J⊆S ∧ G.Ind J ∧ 0<J.length ∧
  ∃ d : Nat, CliqueBonus G r S (G.outside S J) d ∧
    fdU r*((S.length : Int)-(G.outside S J).length)-fdW r*(J.length : Int)-fdP r*d ≤
    G.edges2 S-G.edges2 (G.outside S J)

section Graph
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {r : Nat}

theorem packing_lift_bonus {S F U : List V} {Q T : List (List V)} {d : Nat}
    (hn : S.Nodup) (hFS : F⊆S) (hFn : F.Nodup)
    (hT : Packing G r F U T)
    (hM : ∀ A B, Packing G r S A B → B.length≤Q.length)
    (hD : CliqueBonus G r S F d) : T.length+d≤Q.length := by
  rcases hD with hd | ⟨hd,K,hKS,hKF,hKL,hK⟩
  · subst d
    have H := diff_perm hn hFn hFS
    have HP : Packing G r S (diff S F++U) T := by
      refine ⟨?_,hT.2⟩
      rw [List.append_assoc]
      exact ((List.Perm.refl _).append hT.1).trans H
    simpa using hM _ _ HP
  · subst d
    have hFK : (F++K).Nodup := List.nodup_append.mpr
      ⟨hFn,hK.1,fun x hx y hy he=>hKF y hy (he ▸ hx)⟩
    have hFKS : F++K⊆S := fun _ h => (List.mem_append.mp h).elim (fun h => hFS h) (fun h => hKS h)
    let A := diff S (F++K)
    have H : A++(F++K)~S := diff_perm hn hFK hFKS
    have hp : (A++U)++(K::T).flatten~S := by
      change (A++U)++(K++T.flatten)~S
      have hh : U++(K++T.flatten)~F++K := by
        exact ((List.Perm.refl U).append (List.perm_append_comm : K++T.flatten~T.flatten++K)).trans
          (by rw [←List.append_assoc]; exact hT.1.append_right K)
      rw [List.append_assoc]
      exact ((List.Perm.refl A).append hh).trans H
    have HP : Packing G r S (A++U) (K::T) := by
      refine ⟨hp,?_⟩
      intro L hL
      rcases List.mem_cons.mp hL with rfl|hL
      · exact ⟨hKL,hK⟩
      · exact hT.2 L hL
    simpa using hM _ _ HP

theorem fd_s4_of_moves (hr : 10≤r)
    (step : ∀ S : List V, S.Nodup → S≠[] → Tur G r S → FDMove G r S)
    {b : Nat} {S R : List V} {Q : List (List V)}
    (hn : S.Nodup) (ht : Tur G r S) (hb : G.Bound S b)
    (_ : Packing G r S R Q) (hm : ∀ U T, Packing G r S U T → T.length≤Q.length) :
    0≤S4 G r S b Q.length := by
  by_cases h : S=[]
  · subst S
    unfold S4
    simp [Graph.edges2,Graph.cross]
    have h1 : 0≤((r : Int)-1)*(3*(r : Int)-4)*b :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0≤(2*(r : Int)-4)*(Q.length : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  · obtain ⟨J,hJS,hJI,hJp,d,hd,hcost⟩ := step S hn h ht
    let F := G.outside S J
    have hFn : F.Nodup := (List.filter_sublist ..).nodup hn
    have hFS : F⊆S := fun _ hx => (G.outside_mem.mp hx).1
    have hFB : G.Bound F (b-J.length) := G.outside_bound hb hJI hJS
    obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp hJp
    have hshort : F.length<S.length := G.outside_strict hv hJS
    obtain ⟨A,T,hT,hmax⟩ := packing_max_exists G (show 0<r by omega) F
    have hQT := packing_lift_bonus G hn hFS hFn hT hm hd
    have hc := fd_s4_of_moves hr step hFn (tur_mono ht hFS) hFB hT hmax
    have hJb := hb J hJS hJI
    have hbp : ((b-J.length : Nat) : Int)=(b : Int)-J.length := by omega
    have hqc : 0≤(Q.length : Int)-((T.length : Int)+d) := by omega
    have hmon := Int.mul_nonneg (show 0≤fdP r by unfold fdP; omega) hqc
    change fdU r*((S.length : Int)-F.length)-fdW r*J.length-fdP r*d ≤ G.edges2 S-G.edges2 F at hcost
    unfold fdU fdW fdP at hcost
    unfold fdP at hmon
    unfold S4 at hc ⊢
    rw [hbp] at hc
    grind
termination_by S.length
decreasing_by exact hshort

theorem move_single {S : List V} {v : V} (hv : v∈S) {d : Nat}
    (hd : CliqueBonus G r S (G.outside S [v]) d)
    (hcost : fdU r*((G.closed S v).length : Int)-fdW r-fdP r*d ≤
      G.edges2 S-G.edges2 (G.outside S [v])) : FDMove G r S := by
  have h := (G.closed_perm S v).length_eq
  simp only [List.length_append] at h
  have hlen : (S.length : Int)-(G.outside S [v]).length=(G.closed S v).length := by omega
  exact ⟨[v],by simpa using hv,G.ind_single v,by simp,d,hd,by simpa [hlen] using hcost⟩

end Graph

#print axioms fd_s4_of_moves
#print axioms move_single

section Center
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {r : Nat} {S : List V} {v : V}

/-- FD (1), with the exact terms for successful ordinary moves and upper bounds
    on the three bad central orders. The neighborhood is measured in the parent. -/
theorem fd_center_cases (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (ht : Tur G r S)
    (hv : v∈S) (hm : ∀ x∈S,G.deg S v≤G.deg S x) :
    let C := G.closed S v
    let F := G.outside S [v]
    FDMove G r S ∨
      NoClique G r C ∧
        (C.length=r ∨ C.length=r+1 ∨ C.length=r+2) ∧
        G.edges2 S-G.edges2 F < fdU r*C.length-fdW r := by
  let C := G.closed S v
  let F := G.outside S [v]
  change FDMove G r S ∨ NoClique G r C ∧
    (C.length=r ∨ C.length=r+1 ∨ C.length=r+2) ∧
    G.edges2 S-G.edges2 F < fdU r*C.length-fdW r
  have hCF : C++F~S := G.closed_perm S v
  have hc := G.closed_length hn hv
  change C.length=G.deg S v+1 at hc
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hc1 : 0<C.length := by omega
  have hmC : ∀ x∈C,C.length-1≤G.deg S x := fun x hx=>by have h:=hm x (hCS hx); omega
  have hRaw := G.removed_closed_bound S C F hCF hmC (by omega)
  have hD := deletion_min_degree_lower G hCF hmC
  have hCap := ht C hCS hN.1 1
  have hsub : ((C.length-1 : Nat) : Int)=(C.length : Int)-1 := by omega
  rw [hsub] at hD
  have hrsub : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
  rw [hrsub] at hCap
  change G.edges2 C ≤ (C.length : Int)*((C.length : Int)-1)-
    ((r : Int)-1)*(2*(1 : Int)*C.length-(1 : Int)*(1+1)*r) at hCap
  have hTurCost : (C.length : Int)*((C.length : Int)-1)+2*((r : Int)-1)*((C.length : Int)-r)≤
      G.edges2 S-G.edges2 F := by
    have hc' : 2*(C.length : Int)*((C.length : Int)-1) -
        ((C.length : Int)*((C.length : Int)-1)-((r : Int)-1)*(2*(1 : Int)*C.length-(1 : Int)*(1+1)*r)) =
        (C.length : Int)*((C.length : Int)-1)+2*((r : Int)-1)*((C.length : Int)-r) := by grind
    rw [←hc']
    omega
  by_cases hnkr : NoClique G r C
  · by_cases hcost : fdU r*C.length-fdW r≤G.edges2 S-G.edges2 F
    · exact Or.inl (move_single G hv (d:=0) (Or.inl rfl)
        (by change fdU r*C.length-fdW r-fdP r*0 ≤ G.edges2 S-G.edges2 F; simpa using hcost))
    · right
      refine ⟨hnkr,?_,by omega⟩
      have hbad : G.edges2 S-G.edges2 F < fdU r*C.length-fdW r := by omega
      unfold fdU fdW at hbad
      have hCge : r≤C.length := by
        by_cases h : r≤C.length
        · exact h
        · have hnon := Int.mul_nonneg_of_nonpos_of_nonpos
            (show (C.length : Int)-((r : Int)-1)≤0 by omega)
            (show (C.length : Int)-(3*(r : Int)-4)≤0 by omega)
          have he : ((C.length : Int)-((r : Int)-1))*((C.length : Int)-(3*(r : Int)-4)) =
              (C.length : Int)*((C.length : Int)-1) -
              ((4*(r : Int)-6)*C.length-((r : Int)-1)*(3*(r : Int)-4)) := by grind
          rw [he] at hnon
          omega
      have hCle : C.length≤r+2 := by
        by_cases h : C.length≤r+2
        · exact h
        · let t : Int := (C.length : Int)-r
          have ht3 : 3≤t := by dsimp [t]; omega
          have hnon := Int.mul_nonneg (show 0≤t-3 by omega) (show 0≤t+6 by omega)
          have he : (t-3)*(t+6)+22-2*(r : Int) =
              (C.length : Int)*((C.length : Int)-1)+2*((r : Int)-1)*((C.length : Int)-r) -
              ((4*(r : Int)-6)*C.length-((r : Int)-1)*(3*(r : Int)-4)) := by dsimp [t]; grind
          omega
      omega
  · have hh : ∃ K : List V, K⊆C ∧ Clique G K ∧ K.length=r := by
      by_cases h : ∃ K : List V, K⊆C ∧ Clique G K ∧ K.length=r
      · exact h
      · exact False.elim (hnkr (fun K hK hk hl=>h ⟨K,hK,hk,hl⟩))
    obtain ⟨K,hK,hi,hl⟩ := hh
    have hlen := hi.1.length_le_of_subset hK
    have hbonus : CliqueBonus G r S F 1 := Or.inr
      ⟨rfl,K,fun _ hx=>hCS (hK hx),fun x hx hy=>hN.2.2 x (hK hx) x hy rfl,hl,hi⟩
    have hnon := Int.mul_nonneg (show 0≤(C.length : Int)-r by omega)
      (show 0≤(C.length : Int)-r+3 by omega)
    have he : ((C.length : Int)-r)*((C.length : Int)-r+3) =
        (C.length : Int)*((C.length : Int)-1)+2*((r : Int)-1)*((C.length : Int)-r) -
        (fdU r*C.length-fdW r-fdP r*1) := by unfold fdU fdW fdP; grind
    rw [he] at hnon
    exact Or.inl (move_single G hv hbonus (by
      change fdU r*C.length-fdW r-fdP r*1≤G.edges2 S-G.edges2 F
      omega))

end Center
#print axioms fd_center_cases


section Pair
variable {V : Type} [DecidableEq V] (G : Graph V)

def FDShort {V : Type} [DecidableEq V] (G : Graph V) (S C : List V) (q : Nat) : Prop :=
  ∃ x∈C, ∃ y∈C, x≠y ∧ G.adj x y=false ∧ S.length≤(G.outside S [x,y]).length+q

def pairCap (r q : Nat) : Int :=
  let n : Int := q
  if q≤r then n*(n-1)
  else if q≤2*r then n*(n-1)-2*((r : Int)-1)*(n-r)
  else n*(n-1)-((r : Int)-1)*(4*n-6*r)

omit [DecidableEq V] in
theorem pairCap_bound {r : Nat} {S W : List V} (hr : 0<r) (ht : Tur G r S)
    (hWS : W⊆S) (hWn : W.Nodup) : G.edges2 W≤pairCap r W.length := by
  unfold pairCap
  have hrsub : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
  split
  · have h := ht W hWS hWn 0
    simpa using h
  · split
    · have h := ht W hWS hWn 1
      rw [hrsub] at h
      change G.edges2 W≤(W.length : Int)*((W.length : Int)-1)-((r : Int)-1)*
        (2*(1 : Int)*W.length-(1 : Int)*(1+1)*r) at h
      grind
    · have h := ht W hWS hWn 2
      rw [hrsub] at h
      change G.edges2 W≤(W.length : Int)*((W.length : Int)-1)-((r : Int)-1)*
        (2*(2 : Int)*W.length-(2 : Int)*(2+1)*r) at h
      grind

/-- Arithmetic only: local short-pair cut costs for t=0,1,2. -/
theorem fdPairArithmetic :
    ([10,11].all fun r => (List.range 24).all fun q => decide (
      (q≤2*r-2 → (fdU r-2*((r : Int)-1))*q+pairCap r q≤2*fdW r) ∧
      (q≤2*r-1 → (fdU r-2*(r : Int))*q+pairCap r q≤2*fdW r) ∧
      (q≤2*r+1 → (fdU r-2*((r : Int)+1))*q+pairCap r q≤2*fdW r))) = true := by
  decide +kernel

theorem fd_move_short {r : Nat} {S C : List V} {q δ : Nat}
    (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (ht : Tur G r S) (hCS : C⊆S)
    (hShort : FDShort G S C q)
    (hSmall : (q≤2*r-2 ∧ r-1≤δ) ∨ (q≤2*r-1 ∧ r≤δ) ∨ (q≤2*r+1 ∧ r+1≤δ))
    (hD : ∀ x∈S,δ≤G.deg S x) : FDMove G r S := by
  obtain ⟨x,hx,y,hy,hne,hxy,hq⟩ := hShort
  let J := [x,y]
  have hJ := ind_pair G hne hxy
  have hJS : J⊆S := by simp [J,hCS hx,hCS hy]
  let F := G.outside S J
  let W := diff S F
  obtain ⟨hWF,hWn,_,hWS,_,_⟩ := deletion_indep_part G hn hJS
  change W++F~S at hWF
  have hLen := hWF.length_eq
  simp only [List.length_append] at hLen
  have hq' : W.length≤q := by change S.length≤F.length+q at hq; omega
  have hSmallq : q≤23 := by rcases hSmall with h|h|h <;> omega
  have hR : r∈([10,11] : List Nat) := by rcases hr with h|h <;> simp [h]
  have hInner := List.all_eq_true.mp fdPairArithmetic r hR
  have hTab := of_decide_eq_true (List.all_eq_true.mp hInner W.length (List.mem_range.mpr (by omega)))
  have hCap := pairCap_bound G (show 0<r by omega) ht hWS hWn
  have hcost : fdU r*(W.length : Int)-2*fdW r≤G.edges2 S-G.edges2 F := by
    rcases hSmall with h|h|h
    · have hd := deletion_min_degree_lower G hWF
        (fun z hz => Nat.le_trans h.2 (hD z (hWS hz)))
      have ha := hTab.1 (by omega)
      have hrsub : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
      rw [hrsub] at hd
      grind
    · have hd := deletion_min_degree_lower G hWF
        (fun z hz => Nat.le_trans h.2 (hD z (hWS hz)))
      have ha := hTab.2.1 (by omega)
      grind
    · have hd := deletion_min_degree_lower G hWF
        (fun z hz => Nat.le_trans h.2 (hD z (hWS hz)))
      have ha := hTab.2.2 (by omega)
      rw [Int.natCast_succ] at hd
      grind
  have hlen : (S.length : Int)-F.length=W.length := by omega
  refine ⟨J,hJS,hJ,by simp [J],0,Or.inl rfl,?_⟩
  change fdU r*((S.length : Int)-F.length)-fdW r*2-fdP r*0≤G.edges2 S-G.edges2 F
  rw [hlen]
  omega

end Pair
#print axioms fd_move_short


section Tzero
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {r : Nat} {S : List V} {v : V}

/-- FD t=0. If the usual move fails, some actual pair removes ≤2r−2 vertices. -/
theorem fd_tzero (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (ht : Tur G r S)
    (hv : v∈S) (hm : ∀ x∈S,G.deg S v≤G.deg S x)
    (hCL : (G.closed S v).length=r) (hK : NoClique G r (G.closed S v))
    (hbad : G.edges2 S-G.edges2 (G.outside S [v]) < fdU r*r-fdW r) :
    FDMove G r S := by
  let C := G.closed S v
  let F := G.outside S [v]
  change C.length=r at hCL
  change G.edges2 S-G.edges2 F<fdU r*r-fdW r at hbad
  have hCF : C++F~S := G.closed_perm S v
  have hc := G.closed_length hn hv
  change C.length=G.deg S v+1 at hc
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hc1 : 0<C.length := by omega
  have hmC : ∀ x∈C,C.length-1≤G.deg S x := fun x hx=>by have h:=hm x (hCS hx); omega
  by_cases h : FDShort G S C (2*r-2)
  · exact fd_move_short G hr hn ht hCS h (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
      (fun x hx=>by have hs:=hm x hx; omega)
  · exfalso
    have H : ∃ a∈C,∃ b∈C,a≠b ∧ G.adj a b=false := by
      by_cases h : ∃ a∈C,∃ b∈C,a≠b ∧ G.adj a b=false
      · exact h
      · exact False.elim (hK C (fun _ x=>x) ⟨hN.1,fun a ha b hb hn=>by
          cases he : G.adj a b
          · exact False.elim (h ⟨a,ha,b,hb,hn,he⟩)
          · rfl⟩ hCL)
    obtain ⟨a,ha,b,hb,hne,hf⟩ := H
    let U := [a,b]
    have hUC : U⊆C := by simp [U,ha,hb]
    have hUn : U.Nodup := (ind_pair G hne hf).1
    have hUF : (U++F).Nodup := List.nodup_append.mpr
      ⟨hUn,hN.2.1,fun z hz y hy => hN.2.2 z (hUC hz) y hy⟩
    have hUFS : U++F⊆S := fun _ hz => hCF.subset ((List.mem_append.mp hz).elim
      (fun hz => List.mem_append_left _ (hUC hz)) (fun hz => List.mem_append_right _ hz))
    have hd : ∀ z∈F,z∉U := fun z hz hu=>hN.2.2 z (hUC hu) z hz rfl
    have hLong : ¬S.length≤(G.outside S [a,b]).length+(2*r-2) :=
      fun hshort=>h ⟨a,ha,b,hb,hne,hf,hshort⟩
    have hOut : (G.outside S U).length≤S.length-(2*r-1) := by change (G.outside S [a,b]).length≤S.length-(2*r-1); omega
    have hS : 2*r-1≤S.length := by omega
    have hNeg := outside_charge_general G hUF hUFS hd hOut
    have hlen := hCF.length_eq
    simp only [List.length_append,hCL] at hlen
    change ((F.length : Int)-(S.length-(2*r-1) : Nat))+(G.outside U U).length≤G.cross U F at hNeg
    have hh := cut_cost G hCF hN.1 hUn hUC hmC hc1
    rw [edges2_ind G (ind_pair G hne hf),hCL] at hh
    change 2*G.cross U F+0-2≤G.edges2 S-G.edges2 F-(r : Int)*((r : Int)-1) at hh
    have ha : fdU r*r-fdW r=(r : Int)*((r : Int)-1)+2*(r : Int)-4 := by unfold fdU fdW; grind
    rw [ha] at hbad
    omega

end Tzero
#print axioms fd_tzero
section MatchT2
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem matching3_of_r_plus_two {r0 : Nat} (hr : 10≤r0) {C : List V}
    (hn : C.Nodup) (hL : C.length=r0+2) (hb : L.Bound C (r0-1))
    {v : V} (hv : v∈C) (hIso : ∀ x∈C,L.adj v x=false)
    (hE : 4*((r0 : Int)-1)≤L.edges2 C) : matching3_on L C := by
  apply Classical.byContradiction
  intro hn3
  have no13 : ∀ T : List V, T⊆C → L.Ind T → T.length=C.length-1 → False := fun T ht hind hlen => by
    have hh := hb T ht hind
    omega
  obtain ⟨a,b,c,d,hnU,hUC,hab,hcd⟩ := disjoint_edges_if_no_large_independent L hn (by omega) no13 (by omega)
  let U := [a,b,c,d]
  let W := diff C U
  have hUn : U.Nodup := hnU
  have hUsub : U⊆C := hUC
  have hWC : W⊆C := diff_sub
  have hWn : W.Nodup := diff_nodup hn
  have hWdis (x : V) (hx : x∈W) : x∉U := (mem_diff.mp hx).2
  have hp := diff_perm hn hUn hUsub
  have hh := hp.length_eq
  have hWL : W.length=r0-2 := by
    simp only [List.length_append,hL] at hh
    change W.length+4=r0+2 at hh
    omega
  have ha : a∈C := hUsub (by simp [U])
  have hb' : b∈C := hUsub (by simp [U])
  have hc : c∈C := hUsub (by simp [U])
  have hd : d∈C := hUsub (by simp [U])
  have hneh := hnU
  simp at hneh
  have hvW : v∈W := by
    refine mem_diff.mpr ⟨hv,?_⟩
    intro ht
    simp [U] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simp [hIso b hb'] at hab
    · have ha' := hIso a ha
      rw [L.symm] at ha'
      simp [ha'] at hab
    · simp [hIso d hd] at hcd
    · have hc' := hIso c hc
      rw [L.symm] at hc'
      simp [hc'] at hcd
  have notA : ∀ x∈W,∀ y∈W,L.adj a x=true → L.adj b y=true → x=y := by
    intro x hx y hy hax hby
    by_cases hxy : x=y
    · exact hxy
    · exfalso
      have hx' := hWdis x hx
      have hy' := hWdis y hy
      simp [U] at hx' hy'
      refine hn3 ⟨a,x,b,y,c,d,by simp; grind,?_,hax,hby,hcd⟩
      simp [ha,hb',hc,hd,hWC hx,hWC hy]
  have notB : ∀ x∈W,∀ y∈W,L.adj c x=true → L.adj d y=true → x=y := by
    intro x hx y hy hcx hdy
    by_cases hxy : x=y
    · exact hxy
    · exfalso
      have hx' := hWdis x hx
      have hy' := hWdis y hy
      simp [U] at hx' hy'
      refine hn3 ⟨a,b,c,x,d,y,by simp; grind,?_,hab,hcx,hdy⟩
      simp [ha,hb',hc,hd,hWC hx,hWC hy]
  have hIW : L.Ind W := by
    refine ⟨hWn,?_⟩
    intro x hx y hy
    cases hxy : L.adj x y
    · rfl
    · have hx' := hWdis x hx
      have hy' := hWdis y hy
      have hne : x≠y := fun e => by simp [e,L.loopless] at hxy
      simp [U] at hx' hy'
      exact False.elim (hn3 ⟨a,b,c,d,x,y,by simp; grind,by simp [ha,hb',hc,hd,hWC hx,hWC hy],hab,hcd,hxy⟩)
  have no_two_high : ¬(3≤L.cross [a,b] W ∧ 3≤L.cross [c,d] W) := by
    intro hhigh
    have orient' {p q : V} (hpq : 3≤L.cross [p,q] W)
        (hcond : ∀ x∈W,∀ y∈W,L.adj p x=true → L.adj q y=true → x=y) :
        ∃ x y, ([x,y] : List V)~[p,q] ∧ 3≤L.deg W x ∧ L.deg W y=0 := by
      rcases fork_active L hWn hcond hpq with h|h
      · exact ⟨p,q,List.Perm.refl _,h⟩
      · exact ⟨q,p,List.Perm.swap ..,h⟩
    obtain ⟨p,q,hpq,hp3,hq0⟩ := orient' hhigh.1 notA
    obtain ⟨r,s,hrs,hr3,hs0⟩ := orient' hhigh.2 notB
    have hpU : [p,q,r,s]~U := hpq.append hrs
    have hn' := hpU.nodup_iff.mpr hUn
    have hUs : [p,q,r,s]⊆C := fun _ hz => hUsub (hpU.subset hz)
    have hqn : q∉W := fun h => hWdis q h (hpU.subset (by simp))
    have hsn : s∉W := fun h => hWdis s h (hpU.subset (by simp))
    cases hqs : L.adj q s
    · have hI := L.ind_cons (v:=s) hIW hsn (fun x hx => deg_zero_adj L hs0 hx)
      have hI' := L.ind_cons (v:=q) hI (by simp at hn' ⊢; grind)
        (fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hqs) (deg_zero_adj L hq0))
      have hle := hb _ (by simp [hUs (show q∈[p,q,r,s] by simp),
        hUs (show s∈[p,q,r,s] by simp), List.subset_def] ; grind) hI'
      simp [hWL] at hle
      omega
    · obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<L.deg W p)
      obtain ⟨hxW,hpx⟩ := List.mem_filter.mp hx
      have hExists : ∃ y∈W.filter (L.adj r), y≠x := by
        apply Classical.byContradiction
        intro hnone
        have hsub : W.filter (L.adj r)⊆[x] := by
          intro z hz
          by_cases h : z=x
          · simp [h]
          · exact False.elim (hnone ⟨z,hz,h⟩)
        have hle := ((List.filter_sublist ..).nodup hWn : (W.filter (L.adj r)).Nodup).length_le_of_subset hsub
        change L.deg W r≤1 at hle
        omega
      obtain ⟨y,hy,hyx⟩ := hExists
      obtain ⟨hyW,hry⟩ := List.mem_filter.mp hy
      have hx' : x∉[p,q,r,s] := fun hx' => hWdis x hxW (hpU.subset hx')
      have hy' : y∉[p,q,r,s] := fun hy' => hWdis y hyW (hpU.subset hy')
      simp at hx' hy' hn'
      have hn6 : [p,x,r,y,q,s].Nodup := by simp; grind
      have hSix : [p,x,r,y,q,s]⊆C := by
        intro z hz
        simp at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
        · exact hUs (by simp)
        · exact hWC hxW
        · exact hUs (by simp)
        · exact hWC hyW
        · exact hUs (by simp)
        · exact hUs (by simp)
      exact hn3 ⟨p,x,r,y,q,s,hn6,hSix,hpx,hry,hqs⟩
  have ux : (L.cross [a,b] W≤(r0 : Int)-3) ∧ (L.cross [c,d] W≤(r0 : Int)-3) := by
    have h (x : V) (hx : x∈C) : L.adj x v=false := (L.symm _ _).trans (hIso x hx)
    have h1 := fork_upper_bound L hWn hvW (h a ha) (h b hb') notA
    have h2 := fork_upper_bound L hWn hvW (h c hc) (h d hd) notB
    rw [hWL] at h1 h2
    exact ⟨by omega,by omega⟩
  have hcross : L.cross U W≤(r0 : Int)-1 := by
    change L.cross ([a,b]++[c,d]) W≤(r0 : Int)-1
    rw [L.cross_append_left]
    by_cases hc : 3≤L.cross [a,b] W
    · have nh : ¬3≤L.cross [c,d] W := fun hc' => no_two_high ⟨hc,hc'⟩
      omega
    · omega
  have hUmax := L.cross_self_bound U
  change L.edges2 U≤4*(4-1) at hUmax
  have hpart := edges2_partition L (List.perm_append_comm.trans hp : U++W~C)
  rw [edges2_ind L hIW] at hpart
  omega

end MatchT2
#print axioms matching3_of_r_plus_two
section ThreeCharge
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem fd_three_pairs_charge_general {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : 0<C.length) {q : Nat}
    (hmin : ∀ x∈C,C.length-1≤L.deg R x)
    {a b c d e f : V} (hN : [a,b,c,d,e,f].Nodup) (hU : [a,b,c,d,e,f]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false) (hef : L.adj e f=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.edges2 R-L.edges2 F≥(C.length : Int)*((C.length : Int)-1)-18+6*((F.length : Int)-q) := by
  let A := [a,b]
  let B := [c,d]
  let D := [e,f]
  let U := A++B++D
  have hUC : U⊆C := hU
  have hUn : U.Nodup := hN
  have hAB : A++B⊆U := List.subset_append_left _ _
  have hAD : A++D⊆U := by simp [U,A,B,D]
  have hBD : B++D⊆U := by simp [U,A,B,D]
  have hAs : A⊆C := fun _ hz => hUC (hAB (List.mem_append_left _ hz))
  have hBs : B⊆C := fun _ hz => hUC (hAB (List.mem_append_right _ hz))
  have hDs : D⊆C := fun _ hz => hUC (List.mem_append_right _ hz)
  have nad : a≠b ∧ c≠d ∧ e≠f := by simp at hN; grind
  have hAb := hout a (hAs (by simp [A])) b (hAs (by simp [A])) nad.1 hab
  have hBb := hout c (hBs (by simp [B])) d (hBs (by simp [B])) nad.2.1 hcd
  have hDb := hout e (hDs (by simp [D])) f (hDs (by simp [D])) nad.2.2 hef
  have hCS : C⊆R := fun _ hz => hCF.subset (List.mem_append_left _ hz)
  have hnCF := hCF.nodup_iff.mpr hR
  have hnC := (List.nodup_append.mp hnCF).1
  have hnUF : (U++F).Nodup := List.nodup_append.mpr
    ⟨hUn,(List.nodup_append.mp hnCF).2.1,
      fun x hx y hy => (List.nodup_append.mp hnCF).2.2 x (hUC hx) y hy⟩
  have hUFS : U++F⊆R := fun x hx => hCF.subset ((List.mem_append.mp hx).elim
    (fun hx => List.mem_append_left _ (hUC hx)) (fun hx => List.mem_append_right _ hx))
  have hdis (I : List V) (hs : I⊆C) : ∀ x∈F,x∉I := fun x hx hI =>
    (List.nodup_append.mp hnCF).2.2 x (hs hI) x hx rfl
  have hA := outside_charge_general L hnUF hUFS (hdis A hAs) hAb
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  have hD := outside_charge_general L hnUF hUFS (hdis D hDs) hDb
  have hABm : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,c,d]<+U))
  have hADm : 2≤L.cross A D+(L.outside A D).length+(L.outside D A).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [a,b,e,f]<+U))
  have hBDm : 2≤L.cross B D+(L.outside B D).length+(L.outside D B).length :=
    pair_matrix_bound L (hUn.sublist (by simp [U,A,B,D] : [c,d,e,f]<+U))
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  change ((F.length : Int)-q)+(L.outside U D).length≤L.cross D F at hD
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB hD
  have hE := EG617Critical.edges2_three_parts L A B D
  change L.edges2 U=_ at hE
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2.1 hcd),
      edges2_ind L (ind_pair L nad.2.2 hef)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC hmin hCL
  change 2*L.cross U F+L.edges2 U-30≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B++D)=_ at hE
  omega

end ThreeCharge
#print axioms fd_three_pairs_charge_general


section Ttwo
variable {V : Type} [DecidableEq V] (G : Graph V)
variable {r : Nat} {S : List V} {v : V}

/-- FD t=2. Short-pair existence comes from the three disjoint missing pairs. -/
theorem fd_ttwo (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (ht : Tur G r S)
    (hv : v∈S) (hm : ∀ x∈S,G.deg S v≤G.deg S x)
    (hCL : (G.closed S v).length=r+2) (hK : NoClique G r (G.closed S v))
    (hbad : G.edges2 S-G.edges2 (G.outside S [v]) < fdU r*(r+2)-fdW r) :
    FDMove G r S := by
  let C := G.closed S v
  let F := G.outside S [v]
  change C.length=r+2 at hCL
  change G.edges2 S-G.edges2 F<fdU r*(r+2)-fdW r at hbad
  have hCF : C++F~S := G.closed_perm S v
  have hc := G.closed_length hn hv
  change C.length=G.deg S v+1 at hc
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hN := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hc1 : 0<C.length := by omega
  have hmC : ∀ x∈C,C.length-1≤G.deg S x := fun x hx=>by have h:=hm x (hCS hx); omega
  by_cases h : FDShort G S C (2*r+1)
  · exact fd_move_short G hr hn ht hCS h (Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩))
      (fun x hx=>by have hs:=hm x hx; omega)
  · exfalso
    have hcN := hN.1
    have hvC : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
    have hIso (x : V) (hx : x∈C) : (opposite G).adj v x=false := by
      by_cases h : v=x
      · simp [h,(opposite G).loopless]
      · have h' : x≠v := Ne.symm h
        have hh := (List.mem_filter.mp hx).2
        have ha : G.adj v x=true := by simpa [h'] using hh
        simp [opposite,h,ha]
    have hBC : (opposite G).Bound C (r-1) := by
      intro I hIC hi
      by_cases h : I.length≤r-1
      · exact h
      · exfalso
        let T := I.take r
        have hs' : T⊆I := (List.take_sublist ..).subset
        have hTL : T.length=r := by simp [T,List.length_take,Nat.min_eq_left (show r≤I.length by omega)]
        have hInd := ind_restrict (opposite G) hi ((List.take_sublist ..).nodup hi.1) hs'
        exact hK T (fun x hx=>hIC (hs' hx)) (red_clique_of_opposite G hInd) hTL
    have hCap := ht C hCS hcN 1
    have hrsub : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
    rw [hrsub,hCL] at hCap
    have hComp := complement_edges G hcN
    rw [hCL] at hComp
    have hE : 4*((r : Int)-1)≤(opposite G).edges2 C := by
      rcases hr with e|e <;> rw [e] at hCap hComp ⊢ <;> omega
    obtain ⟨a,b,c,d,e,f,hu,huC,hab,hcd,hef⟩ :=
      matching3_of_r_plus_two (opposite G) (show 10≤r by omega) hcN hCL hBC hvC hIso hE
    have hLong (x : V) (hx : x∈C) (y : V) (hy : y∈C) (hne : x≠y) (hxy : G.adj x y=false) :
        (G.outside S [x,y]).length≤S.length-(2*r+2) := by
      have hh : ¬S.length≤(G.outside S [x,y]).length+(2*r+1) :=
        fun he=>h ⟨x,hx,y,hy,hne,hxy,he⟩
      omega
    have hsLarge : 2*r+2≤S.length := by
      have hno : ¬S.length≤(G.outside S [a,b]).length+(2*r+1) :=
        fun he=>h ⟨a,huC (by simp),b,huC (by simp),(opp_split G hab).1,(opp_split G hab).2,he⟩
      omega
    have hCst := fd_three_pairs_charge_general G hn hCF hc1 hmC hu huC
      (opp_split G hab).2 (opp_split G hcd).2 (opp_split G hef).2 hLong
    have hLen := hCF.length_eq
    simp only [List.length_append,hCL] at hLen
    rw [hCL] at hCst
    rcases hr with e|e <;> rw [e] at hCst hbad hLen hsLarge <;> unfold fdU fdW at hbad <;> omega

end Ttwo
#print axioms fd_ttwo

section TwoCharge
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem fd_two_pairs_saturated_general {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) {q j : Nat} (hCL : 0<C.length) (hFL : F.length=q+j)
    (hmin : ∀ x∈C,C.length-1≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q)
    (hEQ : L.edges2 R-L.edges2 F=(C.length : Int)*((C.length : Int)-1)+4*(j : Int)-8) :
    let U := [a,b,c,d]
    let W := diff C U
    L.cross [a,b] [c,d]=2 ∧
    ((L.adj a c=false ∧ L.adj b d=false) ∨ (L.adj a d=false ∧ L.adj b c=false)) ∧
    L.cross [a,b] F=(j : Int) ∧ L.cross [c,d] F=(j : Int) ∧
    L.outside C [a,b]=[] ∧ L.outside C [c,d]=[] ∧
    (∀ x∈W,L.deg R x=C.length-1) ∧ Clique L W := by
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
  have hA := outside_charge_general L hnUF hUFS (hdis A hAs) hAb
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L hN
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB
  have hE := edges2_partition L (List.Perm.refl (A++B))
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2 hcd)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC hmin hCL
  change 2*L.cross U F+L.edges2 U-12≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B)=_ at hE
  have hABeq : L.cross A B+(L.outside A B).length+(L.outside B A).length=2 := by omega
  have hABd := pair_matrix_eq L hN hABeq
  have hABopp := pair_matrix_opposite_matching L hN hABeq
  change L.cross A B=2 ∧ L.outside A B=[] ∧ L.outside B A=[] at hABd
  have hAp : L.cross A F=(j : Int) := by omega
  have hBp : L.cross B F=(j : Int) := by omega
  have hDom (I : List V) (hs : I⊆C) (hCross : L.cross I F=(j : Int)) (hOut : (L.outside R I).length≤q) :
      L.outside C I=[] := by
    have hLo := outside_shore_lower L (hdis I hs)
    have hOut' := outside_perm_length L (I:=I) hCF
    rw [outside_append_pair,List.length_append] at hOut'
    have hlen : (L.outside C I).length=0 := by omega
    exact List.length_eq_zero_iff.mp hlen
  have hOA := hDom A hAs hAp hAb
  have hOB := hDom B hBs hBp hBb
  let W := diff C U
  have hWn : W.Nodup := diff_nodup hnC
  have hWC : W⊆C := diff_sub
  have hSlack := cut_slack_exact L hCF hnC hUn hUC
  change L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1)-
      (2*L.cross U F+L.edges2 U-12)=
      2*(L.cross W R-(W.length : Int)*((C.length : Int)-1))+
      ((W.length : Int)*((W.length : Int)-1)-L.edges2 W) at hSlack
  rw [hEQ] at hSlack
  simp only [U,Graph.cross_append_left] at hSlack
  have hWd := L.cross_ge_of_deg W R (C.length-1) (fun z hz => hmin z (hWC hz))
  have hWmax := L.cross_self_bound W
  have hcast : ((C.length-1 : Nat) : Int)=(C.length : Int)-1 := by omega
  rw [hcast] at hWd
  have hWde : L.cross W R=(W.length : Int)*((C.length : Int)-1) := by omega
  have hWcl : Clique L W := by
    by_cases h : Clique L W
    · exact h
    · have h' := missing_one_ordered L h hWn
      omega
  rw [←hcast] at hWde
  exact ⟨hABd.1,hABopp,hAp,hBp,hOA,hOB,
    degree_sum_exact L hWn (C.length-1) (fun x hx=>hmin x (hWC hx)) hWde,hWcl⟩


end TwoCharge
#print axioms fd_two_pairs_saturated_general
section FDShape
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

def FDOneCore (L : Graph V) (r : Nat) (R C F : List V) (a b c d : V) : Prop :=
  [a,b,c,d].Nodup ∧ [a,b,c,d]⊆C ∧ L.adj a b=false ∧ L.adj c d=false ∧
  L.adj a c=false ∧ L.adj b d=false ∧ L.adj a d=true ∧ L.adj b c=true ∧
  L.cross [a,b] F=(r : Int)-1 ∧ L.cross [c,d] F=(r : Int)-1 ∧ L.cross [a,c] F=(r : Int)-1 ∧ L.cross [b,d] F=(r : Int)-1 ∧
  L.outside C [a,b]=[] ∧ L.outside C [c,d]=[] ∧ L.outside C [a,c]=[] ∧ L.outside C [b,d]=[] ∧
  (∀ x∈diff C [a,b,c,d],L.deg R x=r) ∧ Clique L (diff C [a,b,c,d])

theorem fdonecore_exists (hr : 10≤r) {R C F : List V} (hR : R.Nodup) (hCF : C++F~R) (hCL : C.length=r+1)
    {q : Nat} (hFL : F.length=q+(r-1))
    (hmin : ∀ x∈C,r≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q)
    (hEQ : L.edges2 R-L.edges2 F=(r : Int)*(r+1)+4*((r : Int)-1)-8) :
    ∃ a b c d, FDOneCore L r R C F a b c d := by
  have build {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
      (hab : L.adj a b=false) (hcd : L.adj c d=false)
      (hac : L.adj a c=false) (hbd : L.adj b d=false) : FDOneCore L r R C F a b c d := by
    obtain ⟨hc,_,hF1,hF2,hC1,hC2,hWdeg,hW⟩ :=
      fd_two_pairs_saturated_general L hR hCF (by omega) hFL (by rw [hCL]; simpa using hmin) hN hU hab hcd hout (by
          have he : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
          have hf : ((r+1 : Nat) : Int)*(((r+1 : Nat) : Int)-1)=(r : Int)*(r+1) := by
            simp only [Int.natCast_succ]; grind
          simpa only [hCL,he,hf] using hEQ)
    have hP : [a,c,b,d]~[a,b,c,d] := (List.Perm.swap b c [d]).cons a
    obtain ⟨_,_,hF3,hF4,hC3,hC4,_⟩ :=
      fd_two_pairs_saturated_general L hR hCF (by omega) hFL (by rw [hCL]; simpa using hmin) (hP.nodup_iff.mpr hN)
        (fun _ hz=>hU (hP.subset hz)) hac hbd hout (by
          have he : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
          have hf : ((r+1 : Nat) : Int)*(((r+1 : Nat) : Int)-1)=(r : Int)*(r+1) := by
            simp only [Int.natCast_succ]; grind
          simpa only [hCL,he,hf] using hEQ)
    have hbc := fd13_matrix_other_edges L hac hbd hc
    have hj : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
    rw [hj] at hF1 hF2 hF3 hF4
    have hh : C.length-1=r := by omega
    rw [hh] at hWdeg
    exact ⟨hN,hU,hab,hcd,hac,hbd,hbc.1,hbc.2,hF1,hF2,hF3,hF4,hC1,hC2,hC3,hC4,hWdeg,hW⟩
  have hh := fd_two_pairs_saturated_general L hR hCF (by omega) hFL (by rw [hCL]; simpa using hmin) hN hU hab hcd hout (by
          have he : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
          have hf : ((r+1 : Nat) : Int)*(((r+1 : Nat) : Int)-1)=(r : Int)*(r+1) := by
            simp only [Int.natCast_succ]; grind
          simpa only [hCL,he,hf] using hEQ)
  rcases hh.2.1 with h|h
  · exact ⟨a,b,c,d,build hN hU hab hcd h.1 h.2⟩
  · have hp : [a,b,d,c]~[a,b,c,d] := ((List.Perm.swap c d []).cons b).cons a
    exact ⟨a,b,d,c,build (hp.nodup_iff.mpr hN) (fun _ hx=>hU (hp.subset hx)) hab
      ((L.symm d c).trans hcd) h.1 h.2⟩

theorem fdonecore_external_sums {R C F : List V} {a b c d : V}
    (h : FDOneCore L r R C F a b c d) :
    L.deg F a=L.deg F d ∧ L.deg F b=L.deg F c ∧ L.deg F a+L.deg F b=(r : Int)-1 := by
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := h
  simp only [L.cross_cons,L.cross_nil_left,Int.add_zero] at h1 h2 h3 h4
  omega

theorem no_short_F_degree_general {R C F : List V} (hR : R.Nodup) (hp : C++F~R)
    {q : Nat} (hlen : F.length=q+(r-1)) {x y : V} (hx : x∈C) (hy : y∈C)
    (hhi : (L.outside R [x,y]).length≤q) :
    r-1≤L.deg F x+L.deg F y := by
  have hn := List.nodup_append.mp (hp.nodup_iff.mpr hR)
  have hdis : ∀ z∈F,z∉[x,y] := by
    intro z hz hmem
    rcases (show z=x ∨ z=y by simpa using hmem) with rfl|rfl
    · exact hn.2.2 z hx z hz rfl
    · exact hn.2.2 z hy z hz rfl
  have hFR : F⊆R := fun _ hz=>hp.subset (List.mem_append_right _ hz)
  have h := outside_charge_general L (U:=[]) (I:=[x,y]) (by simpa using hn.2.1)
    (by simpa using hFR) hdis hhi
  simp only [Graph.outside,List.filter_nil,List.length_nil,Int.natCast_zero,Int.add_zero,
    Graph.cross_cons,Graph.cross_nil_left] at h
  omega

end FDShape
#print axioms fdonecore_exists
#print axioms fdonecore_external_sums

section FDShapeMore
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem fdonecore_swap {R C F : List V} {a b c d : V} (h : FDOneCore L r R C F a b c d) :
    FDOneCore L r R C F b a d c := by
  obtain ⟨hn,hs,hab,hcd,hac,hbd,had,hbc,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
  have hp : [b,a,d,c]~[a,b,c,d] := (List.Perm.swap a b []).append (List.Perm.swap c d [])
  have hW : diff C [b,a,d,c]=diff C [a,b,c,d] := by
    unfold diff
    apply List.filter_congr
    intro x _
    simp only [List.contains_eq_mem]
    simp only [hp.mem_iff]
  have hp1 : [b,a]~[a,b] := List.Perm.swap ..
  have hp2 : [d,c]~[c,d] := List.Perm.swap ..
  have ho1 : L.outside C [b,a]=L.outside C [a,b] := outside_pair_symm L C b a
  have ho2 : L.outside C [d,c]=L.outside C [c,d] := outside_pair_symm L C d c
  refine ⟨hp.nodup_iff.mpr hn,fun _ hz=>hs (hp.subset hz),(L.symm b a).trans hab,(L.symm d c).trans hcd,
    hbd,hac,hbc,had,?_,?_,h4,h3,ho1.trans h5,ho2.trans h6,h8,h7,?_,?_⟩
  · rw [L.cross_perm_left hp1,h1]
  · rw [L.cross_perm_left hp2,h2]
  · rw [hW]; exact h9
  · rw [hW]; exact h10

theorem fdone_w_degree (hr : 10≤r) {R C F : List V} {a b c d : V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) (h : FDOneCore L r R C F a b c d) :
    let U := [a,b,c,d]
    let W := diff C U
    ∀ x∈W, L.deg F x + L.deg U x =4 ∧ 2≤L.deg U x := by
  let U := [a,b,c,d]
  let W := diff C U
  obtain ⟨hU,hUC,_,_,_,_,_,_,_,_,_,_,h12,h34,_,_,hWd,hWc⟩:=h
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hWP : W++U~C := diff_perm hNC hU hUC
  have hWL := hWP.length_eq
  rw [List.length_append] at hWL
  change W.length+4=C.length at hWL
  have hW9 : W.length=r-3 := by omega
  change ∀ x∈W, L.deg F x + L.deg U x =4 ∧ 2≤L.deg U x
  intro x hx
  have hWx : L.deg W x=W.length-1 := clique_deg_eq L hWc hx
  have hCut := deg_cut_two L hCF x
  have hCW := deg_cut_two L hWP x
  have hR12 := hWd x hx
  have hxC : x∈C := (mem_diff.mp hx).1
  have hxU : x∉U := (mem_diff.mp hx).2
  have hv (p q : V) (hp : p∈U) (hq : q∈U) (he : L.outside C [p,q]=[]) :
      1≤L.deg [p,q] x := by
    by_cases h : L.deg [p,q] x=0
    · exfalso
      have hh : x∈L.outside C [p,q] := L.outside_mem.mpr ⟨hxC,
        (fun hx=>hxU ((show [p,q]⊆U by simp [hp,hq]) hx)),
        fun z hz=>(L.symm z x).trans (deg_zero L h hz)⟩
      rw [he] at hh
      exact List.not_mem_nil hh
    · omega
  have ha := hv a b (by simp [U]) (by simp [U]) h12
  have hb := hv c d (by simp [U]) (by simp [U]) h34
  have hD := L.deg_append [a,b] [c,d] x
  change L.deg U x=L.deg [a,b] x+L.deg [c,d] x at hD
  omega

theorem fdone_w_gap (hr : 10≤r) {R C F : List V} {a b c d : V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) (h : FDOneCore L r R C F a b c d) (hCE : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1)) :
    ∃ x∈diff C [a,b,c,d],∃ y∈[a,b,c,d],L.adj x y=false := by
  let U := [a,b,c,d]
  let W := diff C U
  have hUC : U⊆C := h.2.1
  have hUn : U.Nodup := h.1
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hWP : W++U~C := diff_perm hNC hUn hUC
  have hWL := hWP.length_eq
  rw [List.length_append] at hWL
  change W.length+4=C.length at hWL
  have hW9 : W.length=r-3 := by omega
  have hWcl : Clique L W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hWc⟩:=h
    exact hWc
  apply Classical.byContradiction
  intro hNo
  have hAll (x : V) (hx : x∈W) (y : V) (hy : y∈U) : L.adj x y=true := by
    cases he : L.adj x y
    · exact False.elim (hNo ⟨x,hx,y,hy,he⟩)
    · rfl
  have hDegree (x : V) (hx : x∈W) : 4≤L.deg U x := by
    have hs : U⊆U.filter (L.adj x) := fun y hy=>List.mem_filter.mpr ⟨hy,hAll x hx y hy⟩
    exact hUn.length_le_of_subset hs
  have hLow := L.cross_ge_of_deg W U 4 hDegree
  rw [hW9] at hLow
  have hw := clique_edge_formula L hWcl
  rw [hW9] at hw
  have hUE := L.cross_nonneg U U
  change 0≤L.edges2 U at hUE
  have he := edges2_partition L hWP
  have hc : ((r-3 : Nat) : Int)=(r : Int)-3 := by omega
  rw [hc] at hw hLow
  have halg : ((r : Int)-3)*((r : Int)-3-1)+8*((r : Int)-3) =
      (r : Int)*(r+1)-2*((r : Int)-1)+2*(r : Int)-14 := by grind
  omega

end FDShapeMore
#print axioms fdonecore_swap
#print axioms fdone_w_degree
#print axioms fdone_w_gap

section FDShapeExact
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem fdone_core_min_external (_hr : 10≤r) {R C F : List V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) (hmin : ∀ x∈C,r≤L.deg R x)
    {x y z : V} (hx : x∈C) (hy : y∈C) (hz : z∈C)
    (hne : y≠z) (hxy : x≠y) (hxz : x≠z)
    (hf1 : L.adj x y=false) (hf2 : L.adj x z=false) : 2≤L.deg F x := by
  let O := L.outside C [x]
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hh := deg_cut_two L hCF x
  have hSub : [y,z]⊆O := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl
    · exact L.outside_mem.mpr ⟨hy,by simp [Ne.symm hxy],by simpa using hf1⟩
    · exact L.outside_mem.mpr ⟨hz,by simp [Ne.symm hxz],by simpa using hf2⟩
  have hnB : [y,z].Nodup := by simp [hne]
  have hLo := hnB.length_le_of_subset hSub
  have hLen := (L.closed_perm C x).length_eq
  simp only [List.length_append,L.closed_length hNC hx,hCL] at hLen
  change L.deg C x+1+O.length=r+1 at hLen
  change 2≤O.length at hLo
  have hlo := hmin x hx
  omega

theorem fdone_shape_oriented_core (hr : 10≤r) {R C F : List V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) {q : Nat} (hFL : F.length=q+(r-1)) (hCE : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1))
    {a b c d : V} (h : FDOneCore L r R C F a b c d)
    (hOrder : L.deg F b≤L.deg F a) (hmin : ∀ x∈C,r≤L.deg R x)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.deg F a=r-3 ∧ L.deg F d=r-3 ∧ L.deg F b=2 ∧ L.deg F c=2 ∧
    ∀ x∈diff C [a,b,c,d], L.adj x b=true ∧ L.adj x c=true ∧
      ((L.adj x a=true ∧ L.adj x d=true ∧ L.deg F x=0) ∨
       (L.adj x a=false ∧ L.adj x d=false ∧ L.deg F x=2)) := by
  let U := [a,b,c,d]
  let W := diff C U
  have hSum := fdonecore_external_sums L h
  have hWdeg (x : V) (hx : x∈W) := fdone_w_degree L hr hCF hn hCL h x hx
  obtain ⟨z,hz,w,hw,hzw⟩:=fdone_w_gap L hr hCF hn hCL h hCE
  obtain ⟨hnU,hUC,hab,hcd,hac,hbd,had,hbc,_,_,_,_,_,_,_,_,hWr,hWc⟩:=h
  have hDistinct := hnU
  simp at hDistinct
  have haC : a∈C := hUC (by simp)
  have hbC : b∈C := hUC (by simp)
  have hcC : c∈C := hUC (by simp)
  have hdC : d∈C := hUC (by simp)
  have hWC : W⊆C := diff_sub
  have gw (x : V) (hx : x∈W) (y : V) (hy : y∈U) (he : L.adj x y=false) :
      r-1≤L.deg F x+L.deg F y := by
    have hne : x≠y := fun e=>(mem_diff.mp hx).2 (e ▸ hy)
    exact no_short_F_degree_general L hn hCF hFL (hWC hx) (hUC hy) (hout x (hWC hx) y (hUC hy) hne he)
  have hzwDeg := gw z hz w hw hzw
  have hzDeg := hWdeg z hz
  change L.deg F z+L.deg U z=4 ∧ 2≤L.deg U z at hzDeg
  have wHi : r-3≤L.deg F w := by omega
  have hdb : 2≤L.deg F b := fdone_core_min_external L hr hCF hn hCL hmin hbC haC hdC
    (by grind) (by grind) (by grind) ((L.symm b a).trans hab) hbd
  have ha9 : L.deg F a=r-3 := by
    have wMem : w=a ∨ w=b ∨ w=c ∨ w=d := by simpa [U] using hw
    rcases wMem with rfl|rfl|rfl|rfl <;> omega
  have hd9 : L.deg F d=r-3 := by omega
  have hb2 : L.deg F b=2 := by omega
  have hc2 : L.deg F c=2 := by omega
  refine ⟨ha9,hd9,hb2,hc2,?_⟩
  intro x hx
  have hh := hWdeg x hx
  change L.deg F x+L.deg U x=4 ∧ 2≤L.deg U x at hh
  have xb : L.adj x b=true := by
    cases he : L.adj x b
    · have hq := gw x hx b (by simp [U]) he
      omega
    · rfl
  have xc : L.adj x c=true := by
    cases he : L.adj x c
    · have hq := gw x hx c (by simp [U]) he
      omega
    · rfl
  refine ⟨xb,xc,?_⟩
  cases hxa : L.adj x a <;> cases hxd : L.adj x d
  · have hdu : L.deg U x=2 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    exact Or.inr ⟨rfl,rfl,by omega⟩
  · have hdu : L.deg U x=3 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    have hq := gw x hx a (by simp [U]) hxa
    omega
  · have hdu : L.deg U x=3 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    have hq := gw x hx d (by simp [U]) hxd
    omega
  · have hdu : L.deg U x=4 := by simp [Graph.deg,U,xb,xc,hxa,hxd]
    exact Or.inl ⟨rfl,rfl,by omega⟩

end FDShapeExact
#print axioms fdone_shape_oriented_core

section FDShapeClosure
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

def FDOneShape (L : Graph V) (r : Nat) (R C F X B P : List V) : Prop :=
  X++B~C ∧ X.length=2 ∧ B.length=r-1 ∧ Clique L X ∧ Clique L B ∧
  P⊆B ∧ P.Nodup ∧ 5≤P.length ∧
  (∀ x∈X,∀ y∈B,L.adj x y=false ↔ y∈P) ∧
  (∀ x∈X,L.deg F x=r-3 ∧ L.deg R x=2*r-3-P.length) ∧
  (∀ y∈B,L.deg R y=r ∧ L.deg F y=if y∈P then 2 else 0)

theorem fdone_shape_oriented (hr : 10≤r) {R C F : List V} (hCF : C++F~R) (hn : R.Nodup)
    (hCL : C.length=r+1) {q : Nat} (hFL : F.length=q+(r-1)) (hCE : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1))
    {a b c d : V} (h : FDOneCore L r R C F a b c d)
    (hOrder : L.deg F b≤L.deg F a) (hmin : ∀ x∈C,r≤L.deg R x)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    ∃ X B P, FDOneShape L r R C F X B P := by
  let U := [a,b,c,d]
  let W := diff C U
  let X := [a,d]
  let Y := [b,c]
  let B := Y++W
  let P := B.filter fun y=> !L.adj a y
  have ⟨haF,hdF,hbF,hcF,hProfile⟩:=fdone_shape_oriented_core L hr hCF hn hCL hFL hCE h hOrder hmin hout
  obtain ⟨hnU,hUC,hab,hcd,hac,hbd,had,hbc,_,_,_,_,_,_,_,_,hWr,hWc⟩:=h
  have hDist := hnU
  simp at hDist
  have hab' : b≠a := by grind
  have had' : a≠d := by grind
  have hbc' : b≠c := by grind
  have hNC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hCW : W++U~C := diff_perm hNC hnU hUC
  have hWU : U~X++Y := by
    refine (List.perm_ext_iff_of_nodup hnU ?_).mpr (fun x=>by simp [X,Y]; grind)
    simp [X,Y]; grind
  have hXB : X++B~C := by
    change X++(Y++W)~C
    rw [←List.append_assoc]
    exact (hWU.symm.append_right W).trans (List.perm_append_comm.trans hCW)
  have hBlen := hXB.length_eq
  rw [List.length_append] at hBlen
  change 2+B.length=C.length at hBlen
  have hB11 : B.length=r-1 := by omega
  have hXnB := List.nodup_append.mp (hXB.nodup_iff.mpr hNC)
  have hPsub : P⊆B := (List.filter_sublist ..).subset
  have hPn : P.Nodup := (List.filter_sublist ..).nodup hXnB.2.1
  have hXcl : Clique L X := by
    refine ⟨hXnB.1,?_⟩
    intro x hx y hy hne
    simp [X] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact False.elim (hne rfl)
    · exact had
    · exact (L.symm _ _).trans had
    · exact False.elim (hne rfl)
  have hBcl : Clique L B := by
    refine ⟨hXnB.2.1,?_⟩
    intro x hx y hy hne
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · simp [Y] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact False.elim (hne rfl)
      · exact hbc
      · exact (L.symm _ _).trans hbc
      · exact False.elim (hne rfl)
    · simp [Y] at hx
      rcases hx with rfl|rfl
      · exact (L.symm _ _).trans (hProfile _ hy).1
      · exact (L.symm _ _).trans (hProfile _ hy).2.1
    · simp [Y] at hy
      rcases hy with rfl|rfl
      · exact (hProfile _ hx).1
      · exact (hProfile _ hx).2.1
    · exact hWc.2 x hx y hy hne
  have hLink (x : V) (hx : x∈X) (y : V) (hy : y∈B) : L.adj x y=false ↔ y∈P := by
    have he (y : V) (hy : y∈B) : L.adj a y=L.adj d y := by
      rcases List.mem_append.mp hy with hy|hy
      · simp [Y] at hy
        rcases hy with rfl|rfl
        · exact hab.trans ((L.symm _ _).trans hbd).symm
        · exact hac.trans ((L.symm _ _).trans hcd).symm
      · rcases (hProfile _ hy).2.2 with ⟨hA,hD,_⟩|⟨hA,hD,_⟩
        · exact ((L.symm _ _).trans hA).trans ((L.symm _ _).trans hD).symm
        · exact ((L.symm _ _).trans hA).trans ((L.symm _ _).trans hD).symm
    have hP : y∈P ↔ L.adj a y=false := by simp [P,hy]
    simp [X] at hx
    rcases hx with rfl|rfl
    · exact hP.symm
    · rw [←he y hy]
      exact hP.symm
  have hDegXB (x : V) (hx : x∈X) : L.deg B x+P.length=B.length := by
    have eq : B.filter (fun y=> !L.adj x y)=P := by
      apply List.filter_congr
      intro y hy
      have ha := hLink x hx y hy
      have ha' := hLink a (by simp [X]) y hy
      cases h1 : L.adj x y <;> cases h2 : L.adj a y <;> simp_all [P]
    have hpar := (List.filter_append_perm (L.adj x) B).length_eq
    rw [List.length_append,eq] at hpar
    exact hpar
  have hXdeg (x : V) (hx : x∈X) : L.deg F x=r-3 ∧ L.deg R x=2*r-3-P.length := by
    have hXF : L.deg F x=r-3 := by
      simp [X] at hx
      rcases hx with rfl|rfl
      · exact haF
      · exact hdF
    have h1 := deg_cut_two L hXB x
    have h2 := deg_cut_two L hCF x
    have h3 := clique_deg_eq L hXcl hx
    change L.deg X x=1 at h3
    have h4 := hDegXB x hx
    exact ⟨hXF,by omega⟩
  have hBdeg (y : V) (hy : y∈B) : L.deg R y=r ∧ L.deg F y=if y∈P then 2 else 0 := by
    have hF : L.deg F y=if y∈P then 2 else 0 := by
      rcases List.mem_append.mp hy with hy'|hy'
      · simp [Y] at hy'
        rcases hy' with rfl|rfl
        · have hbP := (hLink a (by simp [X]) y hy).mp hab
          simp [hbP,hbF]
        · have hcP := (hLink a (by simp [X]) y hy).mp hac
          simp [hcP,hcF]
      · rcases (hProfile _ hy').2.2 with ⟨hA,_,hF⟩|⟨hA,_,hF⟩
        · have hnP : y∉P := fun hP=>by rw [←hLink a (by simp [X]) y hy,L.symm] at hP; rw [hA] at hP; contradiction
          simp [hnP,hF]
        · have hP := (hLink a (by simp [X]) y hy).mp ((L.symm _ _).trans hA)
          simp [hP,hF]
    have hX : L.deg X y=if y∈P then 0 else 2 := by
      have ha := hLink a (by simp [X]) y hy
      have hd := hLink d (by simp [X]) y hy
      by_cases hp : y∈P
      · have haa := (L.symm y a).trans (ha.mpr hp)
        have hdd := (L.symm y d).trans (hd.mpr hp)
        simp [Graph.deg,X,hp,haa,hdd]
      · have haa : L.adj y a=true := by
          cases he : L.adj y a
          · exact False.elim (hp (ha.mp ((L.symm _ _).trans he)))
          · rfl
        have hdd : L.adj y d=true := by
          cases he : L.adj y d
          · exact False.elim (hp (hd.mp ((L.symm _ _).trans he)))
          · rfl
        simp [Graph.deg,X,hp,haa,hdd]
    have h1 := deg_cut_two L hXB y
    have h2 := deg_cut_two L hCF y
    have h3 := clique_deg_eq L hBcl hy
    rw [hB11] at h3
    refine ⟨?_,hF⟩
    by_cases hp : y∈P <;> simp [hp] at hF hX <;> omega
  have hP6 : 5≤P.length := by
    have he := edges2_partition L hXB
    have hXeq := clique_edge_formula L hXcl
    have hBeq := clique_edge_formula L hBcl
    change L.edges2 X=2*1 at hXeq
    rw [hB11] at hBeq
    have hXa := hDegXB a (by simp [X])
    have hXd := hDegXB d (by simp [X])
    have hCr : L.cross X B=(L.deg B a : Int)+L.deg B d := by simp [X,L.cross_cons,L.cross_nil_left]
    rw [hB11] at hXa hXd
    have hbI : ((r-1 : Nat) : Int)=(r : Int)-1 := by omega
    rw [hbI] at hBeq
    have halg : ((r : Int)-1)*((r : Int)-1-1)+2+4*((r : Int)-1)=(r : Int)*(r+1) := by grind
    omega
  exact ⟨X,B,P,hXB,rfl,hB11,hXcl,hBcl,hPsub,hPn,hP6,hLink,hXdeg,hBdeg⟩

end FDShapeClosure
#print axioms fdone_shape_oriented


section TOneSetup
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem fd_two_pairs_lower_general {R C F : List V}
    (hR : R.Nodup) (hCF : C++F~R) (hCL : 0<C.length) {q : Nat}
    (hmin : ∀ x∈C,C.length-1≤L.deg R x)
    {a b c d : V} (hN : [a,b,c,d].Nodup) (hU : [a,b,c,d]⊆C)
    (hab : L.adj a b=false) (hcd : L.adj c d=false)
    (hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false → (L.outside R [x,y]).length≤q) :
    L.edges2 R-L.edges2 F≥(C.length : Int)*((C.length : Int)-1)-8+4*((F.length : Int)-q) := by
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
  have hA := outside_charge_general L hnUF hUFS (hdis A hAs) hAb
  have hB := outside_charge_general L hnUF hUFS (hdis B hBs) hBb
  have hAB : 2≤L.cross A B+(L.outside A B).length+(L.outside B A).length :=
    pair_matrix_bound L hN
  change ((F.length : Int)-q)+(L.outside U A).length≤L.cross A F at hA
  change ((F.length : Int)-q)+(L.outside U B).length≤L.cross B F at hB
  simp only [U,outside_append_pair,List.length_append,outside_same_empty,List.length_nil] at hA hB
  have hE := edges2_partition L (List.Perm.refl (A++B))
  rw [edges2_ind L (ind_pair L nad.1 hab),edges2_ind L (ind_pair L nad.2 hcd)] at hE
  have hcut := cut_cost L hCF hnC hUn hUC hmin hCL
  change 2*L.cross U F+L.edges2 U-12≤L.edges2 R-L.edges2 F-(C.length : Int)*((C.length : Int)-1) at hcut
  simp only [U,Graph.cross_append_left] at hcut
  change L.edges2 (A++B)=_ at hE
  omega



theorem fd_not_short {S C : List V} {q : Nat} (h : ¬FDShort L S C q) :
    ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false →
      (L.outside S [x,y]).length≤S.length-(q+1) := by
  intro x hx y hy hne hxy
  have hh : ¬S.length≤(L.outside S [x,y]).length+q :=
    fun hq=>h ⟨x,hx,y,hy,hne,hxy,hq⟩
  omega

theorem fdone_hard_shape {r : Nat} (hr : r=10 ∨ r=11) {R C F : List V}
    (hn : R.Nodup) (hCF : C++F~R) (hCL : C.length=r+1) (ht : Tur L r R)
    (hmin : ∀ x∈C,r≤L.deg R x) (hK : NoClique L r C)
    (hbad : L.edges2 R-L.edges2 F<fdU r*(r+1)-fdW r)
    (hshort : ¬FDShort L R C (2*r-1)) :
    ∃ X B P, FDOneShape L r R C F X B P := by
  have hCS : C⊆R := fun _ hz=>hCF.subset (List.mem_append_left _ hz)
  have hcN := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hCap := ht C hCS hcN 1
  rw [hCL] at hCap
  have hCap' : L.edges2 C≤(r : Int)*(r+1)-2*((r : Int)-1) := by
    rcases hr with h|h <;> rw [h] at hCap ⊢ <;> omega
  have hComp := complement_edges L hcN
  rw [hCL] at hComp
  have hGap : 6<(opposite L).edges2 C := by
    rcases hr with h|h <;> rw [h] at hCap' hComp <;> omega
  have hNo (I : List V) (hIC : I⊆C) (hI : (opposite L).Ind I) (hIL : I.length=C.length-1) : False :=
    hK I hIC (red_clique_of_opposite L hI) (by omega)
  obtain ⟨a,b,c,d,hu,huC,hab,hcd⟩ := disjoint_edges_if_no_large_independent (opposite L) hcN (by omega) hNo hGap
  have hout : ∀ x∈C,∀ y∈C,x≠y → L.adj x y=false →
      (L.outside R [x,y]).length≤R.length-2*r := by
    have hh := fd_not_short L hshort
    intro x hx y hy hn hxy
    have he := hh x hx y hy hn hxy
    omega
  have hS : 2*r≤R.length := by
    have hh : ¬R.length≤(L.outside R [a,b]).length+(2*r-1) :=
      fun h=>hshort ⟨a,huC (by simp),b,huC (by simp),(opp_split L hab).1,(opp_split L hab).2,h⟩
    omega
  have hlen := hCF.length_eq
  simp only [List.length_append,hCL] at hlen
  have hFL : F.length=(R.length-2*r)+(r-1) := by omega
  have hlow := fd_two_pairs_lower_general L hn hCF (by omega : 0<C.length)
    (by rw [hCL]; simpa using hmin) hu huC (opp_split L hab).2 (opp_split L hcd).2 hout
  rw [hCL] at hlow
  have hRpar := L.edges2_even R
  have hFpar := L.edges2_even F
  have hEQ : L.edges2 R-L.edges2 F=(r : Int)*(r+1)+4*((r : Int)-1)-8 := by
    rcases hr with h|h <;> rw [h] at hbad hlow hFL ⊢ <;> unfold fdU fdW at hbad <;> omega
  have hr' : 10≤r := by omega
  obtain ⟨a,b,c,d,h⟩ := fdonecore_exists L hr' hn hCF hCL hFL hmin hu huC
    (opp_split L hab).2 (opp_split L hcd).2 hout hEQ
  by_cases hh : L.deg F b≤L.deg F a
  · exact fdone_shape_oriented L hr' hCF hn hCL hFL hCap' h hh hmin hout
  · exact fdone_shape_oriented L hr' hCF hn hCL hFL hCap' (fdonecore_swap L h) (by omega) hmin hout

end TOneSetup
#print axioms fdone_hard_shape

section FD13NewCentre
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem fdone_change_centre {R C F X B P : List V} (hn : R.Nodup) (hCF : C++F~R)
    (hShape : FDOneShape L r R C F X B P) {y : V} (hy : y∈P) :
    let T := F.filter (L.adj y)
    T.length=2 ∧ L.deg R y=r ∧ L.closed R y~B++T := by
  let T := F.filter (L.adj y)
  obtain ⟨hXB,_,_,_,hBcl,hPS,_,_,hLink,_,hBdeg⟩:=hShape
  have hyB := hPS hy
  have hP : (X++B)++F~R := (hXB.append_right _).trans hCF
  have hN := List.nodup_append.mp (hP.nodup_iff.mpr hn)
  have hTn : T.Nodup := (List.filter_sublist ..).nodup hN.2.1
  have hNd : (B++T).Nodup := List.nodup_append.mpr
    ⟨hBcl.1,hTn,fun x hx z hz=>hN.2.2 x (List.mem_append_right _ hx) z (List.mem_filter.mp hz).1⟩
  have hC : L.closed R y~B++T := by
    apply (List.perm_ext_iff_of_nodup ((List.filter_sublist ..).nodup hn) hNd).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxR,hxadj⟩ := List.mem_filter.mp hx
      rcases List.mem_append.mp (hP.symm.subset hxR) with hx|hx
      · rcases List.mem_append.mp hx with hxX|hxB
        · exfalso
          have hnx : x≠y := (List.nodup_append.mp hN.1).2.2 x hxX y hyB
          have he : L.adj y x=false := (L.symm _ _).trans ((hLink x hxX y hyB).mpr hy)
          simp [hnx,he] at hxadj
        · exact List.mem_append_left _ hxB
      · have hnx : x≠y := fun e=>hN.2.2 y (List.mem_append_right _ hyB) x hx e.symm
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,by simpa [hnx] using hxadj⟩)
    · intro hx
      apply List.mem_filter.mpr
      rcases List.mem_append.mp hx with hxB|hxT
      · refine ⟨hP.subset (List.mem_append_left _ (List.mem_append_right _ hxB)),?_⟩
        by_cases e : x=y
        · simp [e]
        · simp [hBcl.2 y hyB x hxB (Ne.symm e)]
      · obtain ⟨hxF,hxy⟩:=List.mem_filter.mp hxT
        exact ⟨hP.subset (List.mem_append_right _ hxF),by simp [hxy]⟩
  have hDeg := hBdeg y hyB
  have hTF : T.length=2 := by change L.deg F y=2; simpa [hy] using hDeg.2
  exact ⟨hTF,hDeg.1,hC⟩

theorem fdone_new_high_side {R C F X B P B₀ T : List V} (hn : R.Nodup) (hCF : C++F~R)
    (hShape : FDOneShape L r R C F X B P) (hC : C~B₀++T)
    (hB₀ : Clique L B₀) (hT2 : T.length=2) :
    X~T ∧ B~B₀ := by
  obtain ⟨hXB,hX2,hB11',_,hB,hPB,hPn,hP6,hLink,_,_⟩:=hShape
  have hCn := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
  have hN := List.nodup_append.mp (hXB.nodup_iff.mpr hCn)
  have hN' := List.nodup_append.mp (hC.nodup_iff.mp hCn)
  have hXT : X⊆T := by
    intro x hxX
    have hxC := hXB.subset (List.mem_append_left _ hxX)
    rcases List.mem_append.mp (hC.subset hxC) with hxB₀|hxT
    · exfalso
      have hPT : P⊆T := by
        intro z hz
        have hzB := hPB hz
        have hzC := hXB.subset (List.mem_append_right _ hzB)
        rcases List.mem_append.mp (hC.subset hzC) with hzB₀|hzT
        · have hzN : x≠z := hN.2.2 x hxX z hzB
          have hf := (hLink x hxX z hzB).mpr hz
          rw [hB₀.2 x hxB₀ z hzB₀ hzN] at hf
          contradiction
        · exact hzT
      have hh := hPn.length_le_of_subset hPT
      omega
    · exact hxT
  have hTX := subset_of_equal_size hN.1 hN'.2.1 hXT (by omega)
  have hp := (List.perm_ext_iff_of_nodup hN.1 hN'.2.1).mpr (fun _=>⟨fun h=>hXT h,fun h=>hTX h⟩)
  have hperm := (hp.symm.append_right B).trans (hXB.trans hC)
  have hh : T++B~T++B₀ := hperm.trans List.perm_append_comm
  exact ⟨hp,List.perm_append_left_iff _ |>.mp hh⟩

end FD13NewCentre

section FD13Finish
variable {V : Type} [DecidableEq V] (L : Graph V) {r : Nat}

theorem fdone_pair_no_shared {R F : List V} (hFn : F.Nodup) (hFS : F⊆R) {q j : Nat} (hFL : F.length=q+j)
    {x y : V} (hne : x≠y) (hx : x∉F) (hy : y∉F)
    (hOut : (L.outside R [x,y]).length≤q) (hT : L.cross [x,y] F=(j : Int)) :
    ∀ z∈F, L.adj x z=true → L.adj y z=false := by
  intro z hz hzx
  cases hzy : L.adj y z
  · rfl
  · exfalso
    have hc := EG617R12Masks.covered_overlap L hFn (F:=[x,y]) (P:=[x,y]) (Z:=[z])
      (by simp [hne]) (fun _ hx => hx) (by simp) (by simpa using hz)
      (by
        intro w hw a ha
        obtain rfl := List.mem_singleton.mp hw
        rcases (show a=x ∨ a=y by simpa using ha) with rfl|rfl
        · exact (L.symm _ _).trans hzx
        · exact (L.symm _ _).trans hzy)
    have hdis : ∀ a∈F,a∉[x,y] := by
      intro a ha h
      rcases (show a=x ∨ a=y by simpa using h) with rfl|rfl
      · exact hx ha
      · exact hy ha
    have he : L.outside F [x,y] = F.filter (fun z => !([x,y].any (fun w => L.adj w z))) := by
      unfold Graph.outside
      apply List.filter_congr
      intro a ha
      simp [hdis a ha]
    have hpart := (List.filter_append_perm (fun z => [x,y].any (fun w => L.adj w z)) F).length_eq
    simp only [List.length_append,← he,hFL] at hpart
    change (touch L [x,y] F).length+(L.outside F [x,y]).length=q+j at hpart
    have hlo := outside_length_mono L (I:=[x,y]) hFn hFS
    change ((touch L [x,y] F).length : Int)+1≤L.cross [x,y] F at hc
    omega


theorem fdone_cross_block (hr : 10≤r) {R C F X B P : List V} (h : FDOneShape L r R C F X B P) :
    L.cross X B=2*((r : Int)-1-(P.length : Int)) := by
  obtain ⟨_,hXL,hBL,hXc,hBc,hPB,hPn,_,hLink,_,_⟩:=h
  have hdeg (x : V) (hx : x∈X) : L.deg B x=B.length-P.length := by
    have eq : B.filter (fun y=> !L.adj x y)=B.filter P.contains := by
      apply List.filter_congr
      intro y hy
      have hh := hLink x hx y hy
      cases he : L.adj x y <;> simp [he] at hh ⊢
      · exact hh
      · exact hh
    have hlen : (B.filter P.contains).length=P.length := by
      have hp := List.perm_ext_iff_of_nodup (show (B.filter P.contains).Nodup from (List.filter_sublist ..).nodup hBc.1) hPn
      exact (hp.mpr (by intro x; simp; exact fun h=>hPB h)).length_eq
    have hpart := (List.filter_append_perm (L.adj x) B).length_eq
    rw [List.length_append,eq,hlen] at hpart
    change L.deg B x+P.length=B.length at hpart
    omega
  have h1 := L.cross_ge_of_deg X B (B.length-P.length) (fun x hx=>Nat.le_of_eq (hdeg x hx).symm)
  have h2 := L.cross_le_of_deg X B (B.length-P.length) (fun x hx=>Nat.le_of_eq (hdeg x hx))
  have hh := hPn.length_le_of_subset hPB
  rw [hXL] at h1 h2
  rw [hBL] at hh h1 h2
  omega

end FD13Finish

section TOneFinalCost
variable {V : Type} [DecidableEq V] (L : Graph V)
theorem fdone_second_shape_pair_cost {r : Nat} (hr : r=10 ∨ r=11) {R C F X B P C' F' X' B' P' : List V}
    (hn : R.Nodup) (ht : Tur L r R) (hCF : C++F~R)
    (hmin : ∀ x∈R,r≤L.deg R x)
    (h : FDOneShape L r R C F X B P) (h' : FDOneShape L r R C' F' X' B' P')
    {x y : V} (hx : x∈X) (hy : y∈P)
    (hX' : X'~F.filter (L.adj y)) (hB' : B'~B)
    (hshort : ¬FDShort L R C (2*r-1)) :
    let Z := L.outside R [x,y]
    let D := diff R Z
    fdU r*(D.length : Int)-2*fdW r≤L.edges2 R-L.edges2 Z := by
  let Z := L.outside R [x,y]
  let D := diff R Z
  let U := F.filter (L.adj x)
  let T := F.filter (L.adj y)
  let Vv := X++U++T
  let W := B++Vv
  have hr' : 10≤r := by omega
  have hc := fdone_cross_block L hr' h
  have hc' := fdone_cross_block L hr' h'
  obtain ⟨hXB,hXL,hBL,hXc,hBc,hPB,hPN,hP6,hLink,hXdeg,hBdeg⟩:=h
  obtain ⟨_,hXL',hBL',_,_,hPB',hPN',hP6',_,hXdeg',_⟩:=h'
  have hP := (hXB.append_right F).trans hCF
  have hnP := List.nodup_append.mp (hP.nodup_iff.mpr hn)
  have hnXB := List.nodup_append.mp hnP.1
  have hFn := hnP.2.1
  have hFS : F⊆R := fun _ hz=>hP.subset (List.mem_append_right _ hz)
  have hXS : X⊆C := fun _ hz=>hXB.subset (List.mem_append_left _ hz)
  have hBS : B⊆C := fun _ hz=>hXB.subset (List.mem_append_right _ hz)
  have hyB := hPB hy
  have hxC := hXS hx
  have hxy : x≠y := hnXB.2.2 x hx y hyB
  have hxF : x∉F := fun hz=>hnP.2.2 x (List.mem_append_left _ hx) x hz rfl
  have hyF : y∉F := fun hz=>hnP.2.2 y (List.mem_append_right _ hyB) y hz rfl
  have hUL : U.length=r-3 := (hXdeg x hx).1
  have hTL : T.length=2 := by change L.deg F y=2; simpa [hy] using (hBdeg y hyB).2
  have hxOut : L.adj x y=false := (hLink x hx y hyB).mpr hy
  have hC13 := hXB.length_eq
  simp only [List.length_append,hXL,hBL] at hC13
  have hLen := hCF.length_eq
  simp only [List.length_append] at hLen
  have hR24 : 2*r≤R.length := by
    have hh : ¬R.length≤(L.outside R [x,y]).length+(2*r-1) :=
      fun he=>hshort ⟨x,hxC,y,hBS hyB,hxy,hxOut,he⟩
    omega
  have hFL : F.length=(R.length-2*r)+(r-1) := by omega
  have hNone (z : V) (hz : z∈B) (w : V) (hw : w∈U) : L.adj z w=false := by
    have ⟨hwF,hxw⟩:=List.mem_filter.mp hw
    by_cases hzp : z∈P
    · have hxz : x≠z := hnXB.2.2 x hx z hz
      have hzF : z∉F := fun ht=>hnP.2.2 z (List.mem_append_right _ hz) z ht rfl
      have hxz' : L.adj x z=false := (hLink x hx z hz).mpr hzp
      have hout : (L.outside R [x,z]).length≤R.length-2*r := by
        have hh := fd_not_short L hshort x hxC z (hBS hz) hxz hxz'
        omega
      have hCross : L.cross [x,z] F=((r-1 : Nat) : Int) := by
        have h1 := (hXdeg x hx).1
        have h2 := (hBdeg z hz).2
        simp [hzp] at h2
        change L.deg F x=r-3 at h1
        change L.deg F z=2 at h2
        simp only [L.cross_cons,L.cross_nil_left]
        omega
      exact fdone_pair_no_shared L hFn hFS hFL hxz hxF hzF hout hCross w hwF hxw
    · have h0 := (hBdeg z hz).2
      simp [hzp] at h0
      exact deg_zero L h0 hwF
  have hUS : U⊆F := (List.filter_sublist ..).subset
  have hTS : T⊆F := (List.filter_sublist ..).subset
  have hUTn : (U++T).Nodup := by
    refine List.nodup_append.mpr ⟨(List.filter_sublist ..).nodup hFn,(List.filter_sublist ..).nodup hFn,?_⟩
    intro w hw z hz he
    subst z
    have hF := hNone y hyB w hw
    rw [(List.mem_filter.mp hz).2] at hF
    contradiction
  have hCV : (B++X)++F~R := (List.perm_append_comm.append_right _).trans hP
  have hCB : (B++X).Nodup := (List.nodup_append.mp (hCV.nodup_iff.mpr hn)).1
  have hWn : W.Nodup := by
    have hNF := List.nodup_append.mp (hCV.nodup_iff.mpr hn)
    have h' : ((B++X)++(U++T)).Nodup := List.nodup_append.mpr
      ⟨hCB,hUTn,fun z hz w hw=>hNF.2.2 z hz w ((List.mem_append.mp hw).elim (fun h=>hUS h) (fun h=>hTS h))⟩
    simpa [W,Vv,List.append_assoc] using h'
  have hZR : Z⊆R := fun _ hz=>(L.outside_mem.mp hz).1
  have hZn : Z.Nodup := (List.filter_sublist ..).nodup hn
  have hZD : D++Z~R := diff_perm hn hZn hZR
  have hDn : D.Nodup := diff_nodup hn
  have hDC : ∀ z, z∈D ↔ z∈W := by
    intro z
    have hmiss : z∈Z ↔ z∈R ∧ z≠x ∧ z≠y ∧ L.adj x z=false ∧ L.adj y z=false := by
      unfold Z Graph.outside
      simp only [List.mem_filter,List.contains_eq_mem,List.mem_cons,List.mem_nil_iff,or_false,
        List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true]
      grind
    have hMemR : z∈R ↔ z∈X ∨ z∈B ∨ z∈F := by
      rw [←hP.mem_iff]
      simp only [List.mem_append]
      grind
    have hMemW : z∈W ↔ z∈B ∨ z∈X ∨ z∈U ∨ z∈T := by
      simp only [W,Vv,List.mem_append]
      grind
    have wC : z∈X ∨ z∈B → z∉Z := by
      intro hz
      rcases hz with hz|hz
      · intro hZ
        have hZ' := hmiss.mp hZ
        have ha := hXc.2 x hx z hz (Ne.symm hZ'.2.1)
        rw [ha] at hZ'
        exact Bool.noConfusion hZ'.2.2.2.1
      · intro hZ
        have hZ' := hmiss.mp hZ
        have ha := hBc.2 y hyB z hz (Ne.symm hZ'.2.2.1)
        rw [ha] at hZ'
        exact Bool.noConfusion hZ'.2.2.2.2
    have fNo (hz : z∈F) : z≠x ∧ z≠y := ⟨fun h=>hxF (h ▸ hz),fun h=>hyF (h ▸ hz)⟩
    rw [mem_diff,hMemW]
    constructor
    · intro ⟨hr,hz⟩
      rcases hMemR.mp hr with hx'|hb'|hf'
      · exact Or.inr (Or.inl hx')
      · exact Or.inl hb'
      · have hd := fNo hf'
        cases h1 : L.adj x z <;> cases h2 : L.adj y z
        · exact False.elim (hz (hmiss.mpr ⟨hr,hd.1,hd.2,h1,h2⟩))
        · exact Or.inr (Or.inr (Or.inr (List.mem_filter.mpr ⟨hf',h2⟩)))
        · exact Or.inr (Or.inr (Or.inl (List.mem_filter.mpr ⟨hf',h1⟩)))
        · exact Or.inr (Or.inr (Or.inl (List.mem_filter.mpr ⟨hf',h1⟩)))
    · intro he
      rcases he with hb'|hx'|hu|ht
      · exact ⟨hMemR.mpr (Or.inr (Or.inl hb')),wC (Or.inr hb')⟩
      · exact ⟨hMemR.mpr (Or.inl hx'),wC (Or.inl hx')⟩
      · obtain ⟨hf,ha⟩ := List.mem_filter.mp hu
        exact ⟨hFS hf,fun hz=>by have hh:=(hmiss.mp hz).2.2.2.1; rw [ha] at hh; contradiction⟩
      · obtain ⟨hf,ha⟩ := List.mem_filter.mp ht
        exact ⟨hFS hf,fun hz=>by have hh:=(hmiss.mp hz).2.2.2.2; rw [ha] at hh; contradiction⟩
  have hDW : D~W := (List.perm_ext_iff_of_nodup hDn hWn).mpr hDC
  have hWV : B++Vv~D := hDW.symm
  have hWL : W.length=2*r := by simp [W,Vv,hBL,hXL,hUL,hTL]; omega
  have hDL := hDW.length_eq.trans hWL
  have hVn : Vv.Nodup := (List.nodup_append.mp hWn).2.1
  have hVL : Vv.length=r+1 := by simp [Vv,hXL,hUL,hTL]; omega
  have hDR : D⊆R := diff_sub
  have hWS : W⊆R := fun _ hz=>hDR (hDW.symm.subset hz)
  have hVS : Vv⊆R := fun _ hz=>hWS (List.mem_append_right _ hz)
  have hCap := ht Vv hVS hVn 1
  rw [hVL] at hCap
  have hVcap : L.edges2 Vv≤(r : Int)*(r+1)-2*((r : Int)-1) := by
    rcases hr with h|h <;> rw [h] at hCap ⊢ <;> omega
  have hBeq := clique_edge_formula L hBc
  rw [hBL] at hBeq
  have hBT := L.cross_perm_left hX' B
  change L.cross X' B=L.cross T B at hBT
  have hBB := L.cross_perm_left hB' X'
  rw [L.cross_sym B' X',L.cross_sym B X'] at hBB
  have hcT : L.cross T B=2*((r : Int)-1-(P'.length : Int)) := by
    change L.cross X' B'=2*((r : Int)-1-(P'.length : Int)) at hc'
    omega
  have hcU : L.cross B U=0 := cross_zero_of_no_edges L hNone
  have hWVcount := edges2_partition L hWV
  have hBv : L.cross B Vv=L.cross X B+L.cross B U+L.cross T B := by
    change L.cross B (X++U++T)=_
    rw [L.cross_sym B (X++U++T)]
    simp only [L.cross_append_left,L.cross_sym U B]
  have hDcap : L.edges2 D≤ ((r : Int)-1)*((r : Int)-2)+((r : Int)*(r+1)-2*((r : Int)-1))+
      4*((r : Int)-1-(P.length : Int))+4*((r : Int)-1-(P'.length : Int)) := by
    have hcst : ((r-1 : Nat) : Int)= (r : Int)-1 := by omega
    rw [hcst] at hBeq
    have he : ((r : Int)-1)*((r : Int)-1-1)=((r : Int)-1)*((r : Int)-2) := by grind
    rw [he] at hBeq
    omega
  have hDsum := L.cross_perm_left hDW R
  change L.cross D R=L.cross (B++(X++U++T)) R at hDsum
  simp only [L.cross_append_left] at hDsum
  have hUR : U⊆R := fun _ hz=>hFS (hUS hz)
  have hBsum := L.cross_ge_of_deg B R r (fun z hz=>Nat.le_of_eq (hBdeg z hz).1.symm)
  have hXsum := L.cross_ge_of_deg X R (2*r-3-P.length) (fun z hz=>Nat.le_of_eq (hXdeg z hz).2.symm)
  have hTsum := L.cross_ge_of_deg T R (2*r-3-P'.length) (fun z hz=>Nat.le_of_eq (hXdeg' z (hX'.symm.subset hz)).2.symm)
  have hUsum := L.cross_ge_of_deg U R r (fun z hz=>hmin z (hUR hz))
  rw [hBL] at hBsum
  rw [hXL] at hXsum
  rw [hTL] at hTsum
  rw [hUL] at hUsum
  have hDsumLo : 2*(r : Int)*r+2*((r : Int)-3-(P.length : Int))+2*((r : Int)-3-(P'.length : Int))≤
      L.cross D R := by
    have hPcap := hPN.length_le_of_subset hPB
    have hPcap' := hPN'.length_le_of_subset hPB'
    rcases hr with h|h <;> rw [h] at hBL hBL' hBsum hXsum hTsum hUsum ⊢ <;> omega
  have hFloss := edges2_partition L hZD
  have hDCross := L.cross_perm_left hZD D
  rw [L.cross_append_left,L.cross_sym R D,L.cross_sym Z D] at hDCross
  change L.edges2 D+L.cross D Z=L.cross D R at hDCross
  change fdU r*(D.length : Int)-2*fdW r≤L.edges2 R-L.edges2 Z
  rw [hDL]
  rcases hr with h|h <;> rw [h] at hDcap hDsumLo ⊢ <;> unfold fdU fdW <;> omega


end TOneFinalCost
#print axioms fdone_second_shape_pair_cost

section TOneAndFinish
variable {V : Type} [DecidableEq V] (L : Graph V)
variable {r : Nat} {S : List V} {v : V}

/-- FD t=1, including the hard q = 2r branch via a second minimum center. -/
theorem fd_tone (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (ht : Tur L r S)
    (hv : v∈S) (hm : ∀ x∈S,L.deg S v≤L.deg S x)
    (hCL : (L.closed S v).length=r+1) (hK : NoClique L r (L.closed S v))
    (hbad : L.edges2 S-L.edges2 (L.outside S [v]) < fdU r*(r+1)-fdW r) :
    FDMove L r S := by
  let C := L.closed S v
  let F := L.outside S [v]
  have hCF : C++F~S := L.closed_perm S v
  have hc := L.closed_length hn hv
  change C.length=L.deg S v+1 at hc
  change C.length=r+1 at hCL
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hD (x : V) (hx : x∈S) : r≤L.deg S x := by have h := hm x hx; omega
  by_cases hshort : FDShort L S C (2*r-1)
  · exact fd_move_short L hr hn ht hCS hshort (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)) hD
  · obtain ⟨X,B,P,hS⟩ := fdone_hard_shape L hr hn hCF hCL ht (fun x hx=>hD x (hCS hx)) hK hbad hshort
    have hP5 : 5≤P.length := hS.2.2.2.2.2.2.2.1
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<P.length)
    have hXB : X++B~C := hS.1
    have hyB : y∈B := hS.2.2.2.2.2.1 hy
    have hyS := hCS (hXB.subset (List.mem_append_right _ hyB))
    obtain ⟨hTy,hdY,hCY⟩ := fdone_change_centre L hn hCF hS hy
    let C' := L.closed S y
    let F' := L.outside S [y]
    have hCF' : C'++F'~S := L.closed_perm S y
    have hNon : ∀ z∈S,L.deg S y≤L.deg S z := fun z hz=>by rw [hdY]; exact hD z hz
    rcases fd_center_cases L hr hn ht hyS hNon with hm'|⟨hK',_,hbad'⟩
    · exact hm'
    · have hCS' : C'⊆S := (List.filter_sublist ..).subset
      by_cases hshort' : FDShort L S C' (2*r-1)
      · exact fd_move_short L hr hn ht hCS' hshort'
          (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)) hD
      · have hCL' : C'.length=r+1 := by rw [show C'=L.closed S y from rfl,L.closed_length hn hyS,hdY]
        have hbad'' : L.edges2 S-L.edges2 F'<fdU r*(r+1)-fdW r := by
          change L.edges2 S-L.edges2 F'<fdU r*C'.length-fdW r at hbad'
          simpa only [hCL',Int.natCast_succ] using hbad'
        obtain ⟨X',B',P',hS'⟩ := fdone_hard_shape L hr hn hCF' hCL' ht
          (fun x hx=>hD x (hCS' hx)) hK' hbad'' hshort'
        have hBc : Clique L B := hS.2.2.2.2.1
        obtain ⟨hXT,hBB⟩ := fdone_new_high_side L hn hCF' hS' hCY hBc hTy
        have hX2 : X.length=2 := hS.2.1
        obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<X.length)
        have hxC := hXB.subset (List.mem_append_left _ hx)
        have hyC := hXB.subset (List.mem_append_right _ hyB)
        have hNd := List.nodup_append.mp (hXB.nodup_iff.mpr ((List.filter_sublist ..).nodup hn))
        have hne := hNd.2.2 x hx y hyB
        have hadj := (hS.2.2.2.2.2.2.2.2.1 x hx y hyB).mpr hy
        let J := [x,y]
        have hJS : J⊆S := by simp [J, hCS hxC,hyS]
        have hj := ind_pair L hne hadj
        let Z := L.outside S J
        let D := diff S Z
        obtain ⟨hDZ,_,_,_,_,_⟩ := deletion_indep_part L hn hJS
        have hlen := hDZ.length_eq
        change (D++Z).length=S.length at hlen
        rw [List.length_append] at hlen
        have hcost := fdone_second_shape_pair_cost L hr hn ht hCF hD hS hS' hx hy hXT hBB hshort
        change fdU r*(D.length : Int)-2*fdW r≤L.edges2 S-L.edges2 Z at hcost
        refine ⟨J,hJS,hj,by simp [J],0,Or.inl rfl,?_⟩
        change fdU r*((S.length : Int)-Z.length)-fdW r*2-fdP r*0≤L.edges2 S-L.edges2 Z
        have hlen' : (S.length : Int)-Z.length=D.length := by omega
        rw [hlen']
        omega

theorem fd_moves_10_11 (hr : r = 10 ∨ r = 11) (S : List V)
    (hn : S.Nodup) (hne : S≠[]) (ht : Tur L r S) : FDMove L r S := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (L.deg S) S hne
  rcases fd_center_cases L hr hn ht hv hm with hm'|⟨hK,hCL,hbad⟩
  · exact hm'
  · rcases hCL with hCL|hCL|hCL
    · exact fd_tzero L hr hn ht hv hm hCL hK (by rwa [hCL] at hbad)
    · exact fd_tone L hr hn ht hv hm hCL hK (by rwa [hCL] at hbad)
    · exact fd_ttwo L hr hn ht hv hm hCL hK (by rwa [hCL] at hbad)

/-- Full FD-S₄, for all finite graphs with hereditary TUR at r = 10 or 11.
    The input packing is maximum by cardinality, not merely inclusion-maximal. -/
theorem fd_s4_10_11 (hr : r = 10 ∨ r = 11) {b : Nat} {R : List V} {Q : List (List V)}
    (hn : S.Nodup) (ht : Tur L r S) (hb : L.Bound S b)
    (hp : Packing L r S R Q)
    (hm : ∀ U T, Packing L r S U T → T.length≤Q.length) :
    0≤S4 L r S b Q.length :=
  fd_s4_of_moves L (by omega) (fd_moves_10_11 L hr) hn ht hb hp hm

end TOneAndFinish
#print axioms fd_tone
#print axioms fd_s4_10_11


section Remainder
variable {V : Type} [DecidableEq V] (L : Graph V)
variable {r b : Nat} {S R : List V} {Q : List (List V)}

theorem fd_s4_no_clique (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (ht : Tur L r S)
    (hb : L.Bound S b) (hK : NoClique L r S) : 0≤S4 L r S b 0 := by
  have hp : Packing L r S S [] := ⟨by simp,by simp⟩
  have hm (U : List V) (T : List (List V)) (h : Packing L r S U T) : T.length≤([ ] : List (List V)).length := by
    cases T with
    | nil => simp
    | cons A T =>
      exact False.elim (hK A (fun x hx=>h.1.subset
        (List.mem_append_right _ (List.mem_flatten_of_mem (by simp) hx)))
        (h.2 A (by simp)).2 (h.2 A (by simp)).1)
  exact fd_s4_10_11 L hr hn ht hb hp hm

theorem fd_s4_parent_six (hr : r = 10 ∨ r = 11) (hn : S.Nodup) (hSL : S.length=r*r+1)
    (ht : Tur L r S) (hB : L.Bound S r) (hBud : Bud L r S)
    (hQ : Packing L r S R Q) (hM : ∀ U T, Packing L r S U T → T.length≤Q.length) :
    6≤Q.length := by
  have hFD := fd_s4_10_11 L hr hn ht hB hQ hM
  unfold S4 at hFD
  unfold Bud at hBud
  rw [hSL] at hFD
  rcases hr with h|h <;> rw [h] at hFD hBud <;> omega

theorem fd_s4_min_remainder_alpha (hr : r = 10 ∨ r = 11)
    (hSL : S.length=r*r+1) (hBud : Bud L r S)
    (hQ : Packing L r S R Q) (hnR : R.Nodup) (htR : Tur L r R) (hK : NoClique L r R)
    (hB : L.Bound R (r-Q.length)) : L.Alpha R (r-Q.length) := by
  have ⟨hP,hLen⟩ := packing_card_le (show 2≤r by omega) hSL hQ
  obtain ⟨a,ha,hA⟩ := L.alpha_exists_of_bound R (r-Q.length) hB
  have hfd := fd_s4_no_clique L hr hnR htR hA.1 hK
  have hE := packing_edge_budget L hQ
  have hEquality : a=r-Q.length := by
    unfold S4 at hfd
    unfold Bud at hBud
    rw [hLen] at hfd
    rcases hr with h|h <;> rw [h] at ha hP hfd hE hBud ⊢ <;> omega
  rwa [hEquality] at hA

theorem fd_small_remainder_four (hr : r = 10 ∨ r = 11)
    (hn : S.Nodup) (ht : Tur L r S) (hK : NoClique L r S)
    {s : Nat} (hL : S.length=r*s+1) (hB : L.Bound S s) : 4≤s := by
  by_cases h : s≥4
  · exact h
  · have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    rcases hs with hs|hs|hs|hs
    · exfalso
      have hN : 0<S.length := by rw [hL,hs]; simp
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hN
      have he := hB [x] (by simpa using hx) (L.ind_single x)
      simp [hs] at he
    · exfalso
      let K := S.take r
      have hKS : K⊆S := (List.take_sublist ..).subset
      have hKL : K.length=r := by
        have hle : r≤S.length := by rw [hL,hs]; omega
        simp [K,List.length_take,Nat.min_eq_left hle]
      have hB1 : L.Bound K 1 := by rw [hs] at hB; exact L.bound_mono hB hKS
      exact hK K hKS (bound_one_clique L ((List.take_sublist ..).nodup hn) hB1) hKL
    · exfalso
      have hFD := fd_s4_no_clique L hr hn ht hB hK
      have hC := ht S (fun _ x=>x) hn 2
      unfold S4 at hFD
      rw [hL,hs] at hFD hC
      rcases hr with h|h <;> rw [h] at hFD hC <;> omega
    · exfalso
      have hFD := fd_s4_no_clique L hr hn ht hB hK
      have hC := ht S (fun _ x=>x) hn 3
      unfold S4 at hFD
      rw [hL,hs] at hFD hC
      rcases hr with h|h <;> rw [h] at hFD hC <;> omega

end Remainder
#print axioms fd_s4_no_clique
#print axioms fd_s4_parent_six
#print axioms fd_s4_min_remainder_alpha
#print axioms fd_small_remainder_four


section Output
variable {r : Nat} {c : Fin (r*r+1) → Fin (r*r+1) → Fin r}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced r c)

include hb in
/-- Common endpoint used before the HH and II terminal arguments. -/
theorem balanced_fd_remainder_10_11 (hr : r = 10 ∨ r = 11) :
    ∃ (i : Fin r) (R : List (Fin (r*r+1))) (s : Nat),
      let G := colorGraph c hs i
      R⊆List.finRange (r*r+1) ∧ R.Nodup ∧ Tur G r R ∧ NoClique G r R ∧
      R.length=r*s+1 ∧ G.Alpha R s ∧ 4≤s ∧ s≤r-6 ∧
      G.edges2 R ≤ (r : Int)*((r : Int)*r+1)-((r : Int)*((r : Int)-1))*((r-s : Nat) : Int) := by
  let S := List.finRange (r*r+1)
  have hn := List.nodup_finRange (r*r+1)
  have hSL : S.length=r*r+1 := List.length_finRange
  obtain ⟨i,R,Q,hBud,hB,hTur,hQ,hM,hRS,hRn,hTr,hK,hLen⟩ :=
    balanced_rare_packing hs hb (show 0<r by omega)
  let L := colorGraph c hs i
  have hp := fd_s4_parent_six L hr hn hSL hTur hB hBud hQ hM
  have hBR := dv_bound_of_six hs hb i hr hn hSL hQ hp hBud
  have hAR := fd_s4_min_remainder_alpha L hr hSL hBud hQ hRn hTr hK hBR
  have hSP := packing_card_le (show 2≤r by omega) hSL hQ
  let s := r-Q.length
  have hlo := fd_small_remainder_four L hr hRn hTr hK hSP.2 hBR
  have hE := packing_edge_budget L hQ
  have hEq : r-s=Q.length := by dsimp [s]; omega
  change L.edges2 R+((r : Int)*((r : Int)-1))*Q.length≤L.edges2 S at hE
  unfold Bud at hBud
  change L.edges2 S≤(r : Int)*((r : Int)*r+1) at hBud
  refine ⟨i,R,s,hRS,hRn,hTr,hK,hSP.2,hAR,hlo,(by dsimp [s]; omega),?_⟩
  rw [hEq]
  change L.edges2 R≤(r : Int)*((r : Int)*r+1)-((r : Int)*((r : Int)-1))*Q.length
  omega

end Output
#print axioms balanced_fd_remainder_10_11

end EG617SmallShared


