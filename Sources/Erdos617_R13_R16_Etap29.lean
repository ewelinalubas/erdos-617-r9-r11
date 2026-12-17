import Erdos617_R13_R16_Etap28
namespace EG617R15Large
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617R13Finish EG617Higher
open EG617R14F55 EG617R15 EG617R15Small

section Generic
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem cost_zero_from_no15 {H S : List V} {a b : Nat} {d : Int} {v : V}
    (hc : G.MinCore 15 H a)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 15 → False)
    (hs : S.Nodup) (hSH : S ⊆ H) (hL : (S.length : Int) = 15*(b : Int)-d)
    (hB : G.Bound S b) (hv : v ∈ S)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hm : G.deg S v = 14) :
    28-2*d + G.pot 15 (G.outside S [v]) (b-1) ≤ G.pot 15 S b := by
  classical
  let C := G.closed S v
  let F := G.outside S [v]
  have hCL : C.length = 15 := by
    change (G.closed S v).length = 15
    rw [G.closed_length hs hv, hm]
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hs
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hp : C++F ~ S := G.closed_perm S v
  have Hmiss : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.adj x y = false := by
    apply Classical.byContradiction
    intro hn
    apply no14 C (fun _ hx => hSH (hCS hx)) ⟨hCN, ?_⟩ hCL
    intro x hx y hy hxy
    cases h : G.adj x y
    · exact False.elim (hn ⟨x,hx,y,hy,hxy,h⟩)
    · rfl
  obtain ⟨x,hx,y,hy,hxy,hgap⟩ := Hmiss
  have hind : G.Ind [x,y] := G.ind_cons (G.ind_single y) (by simpa using hxy)
    (by simpa using hgap)
  have hui : [x,y] ⊆ C := by simpa using And.intro hx hy
  have hmin' : ∀ w ∈ C, C.length-1 ≤ G.deg S w := by
    intro w hw
    have hh := hmin w (hCS hw)
    omega
  have hcost := cut_cost G hp hCN hind.1 hui hmin' (by omega)
  have hdom := cut_domination G hc hs hSH hB hp hui hind (by simp)
  have hflen := hp.length_eq
  simp only [List.length_append] at hflen
  change C.length+F.length=S.length at hflen
  have hb : 2 ≤ b := by
    have hh := hB [x,y] (fun _ hz => hCS (hui hz)) hind
    simpa using hh
  have hcast : ((b-1 : Nat) : Int) = (b : Int)-1 := by omega
  have hcast2 : ((b-2 : Nat) : Int) = (b : Int)-2 := by omega
  simp only [List.length_cons, List.length_nil] at hcost hdom
  change (F.length : Int)-15*((b-2 : Nat) : Int) ≤ G.cross [x,y] F at hdom
  rw [hcast2] at hdom
  have hfE : G.edges2 [x,y] = 0 := by
    simp [Graph.edges2, Graph.cross, Graph.deg, G.loopless, hgap, (G.symm y x).trans hgap]
  rw [hCL, hfE] at hcost
  change 28-2*d + G.pot 15 F (b-1) ≤ G.pot 15 S b
  unfold Graph.pot
  rw [hcast]
  omega

theorem cost_one_from_no15 {H S : List V} {a b : Nat} {d : Int} {v : V}
    (hc : G.MinCore 15 H a)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 15 → False)
    (hs : S.Nodup) (hSH : S ⊆ H) (hL : (S.length : Int) = 15*(b : Int)-d)
    (hB : G.Bound S b) (hv : v ∈ S)
    (hmin : ∀ x ∈ S, G.deg S v ≤ G.deg S x) (hm : G.deg S v = 15)
    (hd : -1 ≤ d) :
    49-4*d + G.pot 15 (G.outside S [v]) (b-1) ≤ G.pot 15 S b := by
  classical
  let C := G.closed S v
  let F := G.outside S [v]
  have hCL : C.length = 16 := by
    change (G.closed S v).length = 16
    rw [G.closed_length hs hv, hm]
  have hCN : C.Nodup := (List.filter_sublist ..).nodup hs
  have hCS : C ⊆ S := (List.filter_sublist ..).subset
  have hCH : C ⊆ H := fun _ h => hSH (hCS h)
  have hp : C++F ~ S := G.closed_perm S v
  have hmin' : ∀ w ∈ C, C.length-1 ≤ G.deg S w := by
    intro w hw
    have hh := hmin w (hCS hw)
    omega
  have hflen := hp.length_eq
  simp only [List.length_append] at hflen
  have hCLpos : 0 < C.length := by omega
  by_cases htri : ∃ I : List V, I ⊆ C ∧ I.length = 3 ∧ G.Ind I
  · obtain ⟨I,hIC,hIL,hInd⟩ := htri
    have hb : 3 ≤ b := by
      have hh := hB I (fun _ hz => hCS (hIC hz)) hInd
      omega
    have hcst := cut_cost G hp hCN hInd.1 hIC hmin' hCLpos
    have hd0 := cut_domination G hc hs hSH hB hp hIC hInd
      (by intro h; simp [h] at hIL)
    rw [hCL, hIL, edges2_ind G hInd] at hcst
    rw [hIL, Int.ofNat_sub hb] at hd0
    change 49-4*d + G.pot 15 F (b-1) ≤ G.pot 15 S b
    unfold Graph.pot
    rw [Int.ofNat_sub (show 1 ≤ b by omega)]
    omega
  · have hnot : ¬ Clique G C := by
      intro h
      exact no14 (C.erase v) (fun _ hx => hCH (List.erase_sublist.subset hx))
        ⟨List.erase_sublist.nodup hCN, fun x hx y hy => h.2 x (List.erase_sublist.subset hx)
          y (List.erase_sublist.subset hy)⟩ (by
            have hev : v ∈ C := by simp [C,Graph.closed,hv]
            rw [List.length_erase_of_mem hev,hCL])
    obtain ⟨x,hx,y,hy,hxy,hgap⟩ := has_gap G hnot hCN
    have hag (z : V) (hz : z ∈ C) :
        ∃ u ∈ C, ∃ w ∈ C, u ≠ z ∧ w ≠ z ∧ u ≠ w ∧ G.adj u w = false := by
      have hn : (C.erase z).Nodup := List.erase_sublist.nodup hCN
      have hno : ¬Clique G (C.erase z) := fun h =>
        no14 _ (fun _ hh => hCH (List.erase_sublist.subset hh)) h (by
          rw [List.length_erase_of_mem hz, hCL])
      obtain ⟨u,hu,w,hw,huw,hg⟩ := has_gap G hno hn
      have huz : u ≠ z := fun h => hCN.not_mem_erase (h ▸ hu)
      have hwz : w ≠ z := fun h => hCN.not_mem_erase (h ▸ hw)
      exact ⟨u,List.erase_sublist.subset hu,w,List.erase_sublist.subset hw,huz,hwz,huw,hg⟩
    have disjointPair : ∃ x' y' z w : V,
        [x',y',z,w].Nodup ∧ [x',y',z,w] ⊆ C ∧
        G.adj x' y' = false ∧ G.adj z w = false := by
      obtain ⟨u,hu,w,hw,hux,hwx,huw,hg⟩ := hag x hx
      by_cases hUy : u = y
      · subst u
        obtain ⟨s,hS,t,hT,hsy,hty,hst,hg'⟩ := hag y hy
        by_cases hsx : s = x
        · subst s
          have htw : t ≠ w := by
            intro hh
            subst t
            apply htri
            exact ⟨[x,y,w],by simpa using And.intro hx (And.intro hy hw),rfl,
              ind_triple G hxy (Ne.symm hwx) huw hgap hg' hg⟩
          exact ⟨x,t,y,w,by simp [hst,hxy,Ne.symm hwx,hty,htw,huw],
            by simpa using And.intro hx (And.intro hT (And.intro hy hw)),hg',hg⟩
        · by_cases htx : t = x
          · subst t
            have hsw : s ≠ w := by
              intro hh
              subst s
              apply htri
              exact ⟨[x,y,w],by simpa using And.intro hx (And.intro hy hw),rfl,
                ind_triple G hxy (Ne.symm hwx) huw hgap
                  ((G.symm _ _).trans hg') hg⟩
            exact ⟨x,s,y,w,by simp [Ne.symm hst,hxy,Ne.symm hwx,hsy,hsw,huw],
              by simpa using And.intro hx (And.intro hS (And.intro hy hw)),
              (G.symm _ _).trans hg',hg⟩
          · exact ⟨x,y,s,t,by simp [hxy,Ne.symm hsx,Ne.symm htx,Ne.symm hsy,Ne.symm hty,hst],
              by simpa using And.intro hx (And.intro hy (And.intro hS hT)),hgap,hg'⟩
      · by_cases hWy : w = y
        · subst w
          obtain ⟨s,hS,t,hT,hsy,hty,hst,hg'⟩ := hag y hy
          by_cases hsx : s = x
          · subst s
            have htu : t ≠ u := by
              intro hh
              subst t
              apply htri
              exact ⟨[x,y,u],by simpa using And.intro hx (And.intro hy hu),rfl,
                ind_triple G hxy (Ne.symm hux) (Ne.symm huw) hgap hg'
                  ((G.symm _ _).trans hg)⟩
            exact ⟨x,t,y,u,by simp [hst,hxy,Ne.symm hux,hty,htu,Ne.symm huw],
              by simpa using And.intro hx (And.intro hT (And.intro hy hu)),hg',
              (G.symm _ _).trans hg⟩
          · by_cases htx : t = x
            · subst t
              have hsu : s ≠ u := by
                intro hh
                subst s
                apply htri
                exact ⟨[x,y,u],by simpa using And.intro hx (And.intro hy hu),rfl,
                  ind_triple G hxy (Ne.symm hux) (Ne.symm huw) hgap
                    ((G.symm _ _).trans hg') ((G.symm _ _).trans hg)⟩
              exact ⟨x,s,y,u,by simp [Ne.symm hst,hxy,Ne.symm hux,hsy,hsu,Ne.symm huw],
                by simpa using And.intro hx (And.intro hS (And.intro hy hu)),
                (G.symm _ _).trans hg',(G.symm _ _).trans hg⟩
            · exact ⟨x,y,s,t,by simp [hxy,Ne.symm hsx,Ne.symm htx,Ne.symm hsy,Ne.symm hty,hst],
                by simpa using And.intro hx (And.intro hy (And.intro hS hT)),hgap,hg'⟩
        · exact ⟨x,y,u,w,by simp [hxy,Ne.symm hux,Ne.symm hwx,Ne.symm hUy,Ne.symm hWy,huw],
            by simpa using And.intro hx (And.intro hy (And.intro hu hw)),hgap,hg⟩
    obtain ⟨p,q,z,w,hU,hUC,hpq,hzw⟩ := disjointPair
    have hxC : p ∈ C ∧ q ∈ C ∧ z ∈ C ∧ w ∈ C := by simpa using hUC
    have hneq : p ≠ q ∧ p ≠ z ∧ p ≠ w ∧ q ≠ z ∧ q ≠ w ∧ z ≠ w := by
      simp at hU
      grind
    have hI : G.Ind [p,q] := ind_pair G hneq.1 hpq
    have hJ : G.Ind [z,w] := ind_pair G hneq.2.2.2.2.2 hzw
    have hIC : [p,q] ⊆ C := by simpa using And.intro hxC.1 hxC.2.1
    have hJC : [z,w] ⊆ C := by simpa using And.intro hxC.2.2.1 hxC.2.2.2
    have hb : 2 ≤ b := by
      have hh := hB [p,q] (fun _ hz => hCS (hIC hz)) hI
      simpa using hh
    have hDz := cut_domination G hc hs hSH hB hp hIC hI (by simp)
    have hDw := cut_domination G hc hs hSH hB hp hJC hJ (by simp)
    have hcut := cut_cost G hp hCN hU hUC hmin' hCLpos
    have haud (u : V) (hu : u ∈ C) (hpu : p ≠ u) (hqu : q ≠ u) :
        1 ≤ G.deg [p,q] u := by
      by_cases hx : G.adj u p = true
      · simp [Graph.deg,hx]
      · by_cases hy : G.adj u q = true
        · cases h : G.adj u p <;> simp [Graph.deg,hy,h]
        · have hx' : G.adj u p = false := by cases h : G.adj u p <;> simp_all
          have hy' : G.adj u q = false := by cases h : G.adj u q <;> simp_all
          exfalso
          apply htri
          refine ⟨[p,q,u], ?_, rfl, ind_triple G hneq.1 hpu hqu hpq
            ((G.symm _ _).trans hx') ((G.symm _ _).trans hy')⟩
          simpa using And.intro hxC.1 (And.intro hxC.2.1 hu)
    have hzwpq := G.cross_ge_of_deg [z,w] [p,q] 1 (by
      intro u h
      simp at h
      rcases h with h | h
      · rw [h]; exact haud z hxC.2.2.1 hneq.2.1 hneq.2.2.2.1
      · rw [h]; exact haud w hxC.2.2.2 hneq.2.2.1 hneq.2.2.2.2.1)
    have hquad : 4 ≤ G.edges2 [p,q,z,w] := by
      change 4 ≤ G.edges2 ([p,q]++[z,w])
      unfold Graph.edges2
      simp only [Graph.cross_append_left, Graph.cross_append_right]
      rw [G.cross_sym [p,q] [z,w]]
      have hb₁ := G.cross_nonneg [p,q] [p,q]
      have hb₂ := G.cross_nonneg [z,w] [z,w]
      simp at hzwpq
      omega
    have hcross : G.cross [p,q,z,w] F = G.cross [p,q] F+G.cross [z,w] F :=
      G.cross_append_left [p,q] [z,w] F
    simp only [List.length_cons, List.length_nil] at hcut hDz hDw
    rw [hCL,hcross] at hcut
    rw [Int.ofNat_sub hb] at hDz hDw
    change 49-4*d + G.pot 15 F (b-1) ≤ G.pot 15 S b
    unfold Graph.pot
    rw [Int.ofNat_sub (show 1 ≤ b by omega)]
    omega


theorem r15_residual_induction {H : List V} {a : Nat} (hc : G.MinCore 15 H a)
    (no14 : ∀ C : List V, C ⊆ H → Clique G C → C.length = 15 → False)
    (base0 : ∀ S : List V, S.Nodup → S ⊆ H → G.Bound S 6 →
      S.length = 90 → 168 ≤ G.pot 15 S 6)
    (base1 : ∀ S : List V, S.Nodup → S ⊆ H → G.Bound S 6 →
      S.length = 89 → 119 ≤ G.pot 15 S 6) (k : Nat) :
    (∀ S : List V, S.Nodup → S ⊆ H → G.Bound S (k+6) →
      S.length = 15*(k+6) → 168 ≤ G.pot 15 S (k+6)) ∧
    (∀ S : List V, S.Nodup → S ⊆ H → G.Bound S (k+6) →
      S.length+1 = 15*(k+6) → 119 ≤ G.pot 15 S (k+6)) := by
  induction k with
  | zero =>
    exact ⟨fun S hn hsub hB hL => base0 S hn hsub hB (by omega),
      fun S hn hsub hB hL => base1 S hn hsub hB (by omega)⟩
  | succ k ih =>
    let b := k+6+1
    have hb : 1 ≤ b := by dsimp [b]; omega
    have reduced : b-1 = k+6 := by dsimp [b]
    constructor
    · intro S hn hsub hB hL
      change G.Bound S b at hB
      change S.length = 15*b at hL
      change 168 ≤ G.pot 15 S b
      have hne : S ≠ [] := by intro hf; simp [hf] at hL
      obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S hne
      let F := G.outside S [v]
      have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
      have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
      have hFH : F ⊆ H := fun _ h => hsub (hFS h)
      have hBF : G.Bound F (b-1) := G.outside_bound hB (G.ind_single v) (by simpa using hv)
      have hdom := G.min_outside hc hn hsub hB (G.ind_single v) (by simpa using hv) (by simp : v ∈ [v])
      change F.length ≤ 15*(b-1) at hdom
      have hsplit := (G.closed_perm S v).length_eq
      simp only [List.length_append, G.closed_length hn hv] at hsplit
      change G.deg S v+1+F.length=S.length at hsplit
      have hred : G.Bound F (k+6) := by simpa only [reduced] using hBF
      rcases (show G.deg S v = 14 ∨ G.deg S v = 15 ∨ 16 ≤ G.deg S v by omega) with hz|hz|hz
      · have hchild := ih.1 F hFN hFH hred (by omega)
        have hstep := cost_zero_from_no15 G hc no14 hn hsub (b := b) (d := 0)
          (by omega) hB hv hm hz
        change 28-2*0 + G.pot 15 F (b-1) ≤ _ at hstep
        rw [reduced] at hstep
        omega
      · have hchild := ih.2 F hFN hFH hred (by omega)
        have hstep := cost_one_from_no15 G hc no14 hn hsub (b := b) (d := 0)
          (by omega) hB hv hm hz (by decide)
        change 49-4*0 + G.pot 15 F (b-1) ≤ _ at hstep
        rw [reduced] at hstep
        omega
      · have hE := G.cross_ge_of_deg S S 16 (fun x hx => Nat.le_trans hz (hm x hx))
        change (S.length : Int)*16 ≤ G.edges2 S at hE
        unfold Graph.pot
        dsimp [b] at *
        omega
    · intro S hn hsub hB hL
      change G.Bound S b at hB
      change S.length+1 = 15*b at hL
      change 119 ≤ G.pot 15 S b
      have hne : S ≠ [] := by intro hf; simp [hf] at hL; omega
      obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg S) S hne
      let F := G.outside S [v]
      have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
      have hFS : F ⊆ S := fun _ h => (G.outside_mem.mp h).1
      have hFH : F ⊆ H := fun _ h => hsub (hFS h)
      have hBF : G.Bound F (b-1) := G.outside_bound hB (G.ind_single v) (by simpa using hv)
      have hdom := G.min_outside hc hn hsub hB (G.ind_single v) (by simpa using hv) (by simp : v ∈ [v])
      change F.length ≤ 15*(b-1) at hdom
      have hsplit := (G.closed_perm S v).length_eq
      simp only [List.length_append, G.closed_length hn hv] at hsplit
      change G.deg S v+1+F.length=S.length at hsplit
      have hred : G.Bound F (k+6) := by simpa only [reduced] using hBF
      have hstep := drop_closed G 15 b S hn hv hm hb
      change G.pot 15 F (b-1) + _ ≤ _ at hstep
      rw [reduced] at hstep
      rcases (show G.deg S v = 13 ∨ G.deg S v = 14 ∨ 15 ≤ G.deg S v by omega) with hz|hz|hz
      · have hchild := ih.1 F hFN hFH hred (by omega)
        rw [hz] at hstep
        omega
      · have hchild := ih.2 F hFN hFH hred (by omega)
        rw [hz] at hstep
        omega
      · have hE := G.cross_ge_of_deg S S 15 (fun x hx => Nat.le_trans hz (hm x hx))
        change (S.length : Int)*15 ≤ G.edges2 S at hE
        unfold Graph.pot
        dsimp [b] at *
        omega


theorem degree_deficit15 {H S : List V} {a b d : Nat} (hc : G.MinCore 15 H a)
    (hn : S.Nodup) (hSH : S⊆H) (hB : G.Bound S b) (hL : S.length+d=15*b)
    {x : V} (hx : x∈S) : 14≤G.deg S x+d := by
  have hh := G.min_outside hc hn hSH hB (G.ind_single x) (by simpa using hx) (by simp : x∈[x])
  have he := (G.closed_perm S x).length_eq
  simp only [List.length_append,G.closed_length hn hx] at he
  change (G.outside S [x]).length≤15*(b-1) at hh
  have hb : 1≤b := hB [x] (by simpa using hx) (G.ind_single x)
  omega

end Generic

theorem core76_budget {c : Fin 226 → Fin 226 → Fin 15} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 15 c) (i : Fin 15) {H : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 5) : (colorGraph c hs i).edges2 H ≤ 1248 := by
  let G := colorGraph c hs i
  have hL : H.length = 76 := G.min_length hc
  have he : ∀ j : Fin 15, j ≠ i → 318 ≤ (colorGraph c hs j).edges2 H := by
    intro j hj
    have hn : NoSix (colorGraph c hs j) H := by
      intro C hCH hC hCL
      have hh := hc.2.1.1 C hCH (color_clique_independent hs hj hC)
      omega
    have h := score5_no_six (colorGraph c hs j) H 15 hc.1 (by omega)
      (balanced_bounds hs hb j H) hn
    unfold score at h
    rw [hL] at h
    omega
  have hu := red_edge_cap hs i hc.1 318 he
  rw [hL] at hu
  omega

/-- Excludes the four-independent core once the 45-vertex threshold
of manuscript 44, §4, has been established. Does not use Kang–Pikhurko. -/
theorem r15_no_core_a4 {c : Fin 226 → Fin 226 → Fin 15} (hs : ∀ x y, c x y = c y x)
    (hb : EG617.Balanced 15 c) (i : Fin 15) {H : List (Fin 226)}
    (hc : (colorGraph c hs i).MinCore 15 H 4)
    (no42 : ∀ S : List (Fin 226), S.Nodup → S ⊆ H →
      (colorGraph c hs i).Bound S 3 → S.length = 45 → False) : False := by
  let G := colorGraph c hs i
  have hL : H.length = 61 := G.min_length hc
  have hne : H ≠ [] := by intro hf; simp [hf] at hL
  have hu : G.edges2 H ≤ 972 := by
    have hc' : ∀ j : Fin 15, j ≠ i → 192 ≤ (colorGraph c hs j).edges2 H := by
      intro j hj
      have hN : NoFive (colorGraph c hs j) H := by
        intro C hCH hK hCL
        have h := hc.2.1.1 C hCH (color_clique_independent hs hj hK)
        omega
      have h := score4_no_five (colorGraph c hs j) H 15 hc.1 (by omega)
        (balanced_bounds hs hb j H) hN
      unfold score at h
      rw [hL] at h
      omega
    have h := red_edge_cap hs i hc.1 192 hc'
    rw [hL] at h
    change G.edges2 H ≤ _ at h
    omega
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list (G.deg H) H hne
  have hmin := G.min_degree hc hv
  have hD : G.deg H v = 15 := by
    apply Classical.byContradiction
    intro h
    have hl := G.cross_ge_of_deg H H 16 (fun x hx =>
      Nat.le_trans (show 16 ≤ G.deg H v by omega) (hm x hx))
    change (H.length : Int)*16 ≤ G.edges2 H at hl
    rw [hL] at hl
    omega
  let F := G.outside H [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFH : F ⊆ H := fun _ h => (G.outside_mem.mp h).1
  have hBF : G.Bound F 3 := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have he := (G.closed_perm H v).length_eq
  simp only [List.length_append, G.closed_length hc.1 hv, hD, hL] at he
  have hFL : F.length = 45 := by
    change 15+1+F.length=61 at he
    omega
  exact no42 F hFN hFH hBF hFL


section Colours
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)
local notation "G" => colorGraph c hs i

include hb in
theorem f73_potential_without_b29 {S : List (Fin 226)}
    (hn : S.Nodup) (hL : S.length=73) (hB : (colorGraph c hs i).Bound S 5)
    (hK : ∀ Q : List (Fin 226), Q⊆S → Clique G Q → Q.length=15 → False)
    (hNo : NoB29 G S) (hD : ∀ z∈S,12≤(colorGraph c hs i).deg S z) : 96≤(colorGraph c hs i).pot 15 S 5 := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S (by intro h; simp [h] at hL)
  let C := (colorGraph c hs i).closed S v
  let F := (colorGraph c hs i).outside S [v]
  have hp : C++F~S := (colorGraph c hs i).closed_perm S v
  have hCS : C⊆S := (List.filter_sublist ..).subset
  have hFS : F⊆S := fun _ h => ((colorGraph c hs i).outside_mem.mp h).1
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hBF : (colorGraph c hs i).Bound F 4 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hKF : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => hK Q (fun _ hx => hFS (hQ hx)) hC hL
  have hCL : C.length=(colorGraph c hs i).deg S v+1 := (colorGraph c hs i).closed_length hn hv
  have hFL := hp.length_eq
  simp only [List.length_append,hCL,hL] at hFL
  have hmin := hD v hv
  have hstep := drop_closed G 15 5 S hn hv hm (by decide)
  change (colorGraph c hs i).pot 15 F 4+(((colorGraph c hs i).deg S v : Int)+1-15)*(((colorGraph c hs i).deg S v : Int)+1-15)≤_ at hstep
  rcases (show (colorGraph c hs i).deg S v=12 ∨ (colorGraph c hs i).deg S v=13 ∨ (colorGraph c hs i).deg S v=14 ∨ 15≤(colorGraph c hs i).deg S v by omega) with h|h|h|h
  · have hh := f60_potential hs hb i hFN (by omega) hBF hKF
    rw [h] at hstep
    omega
  · obtain ⟨w,hw,hwm⟩ := Graph.argmin_list ((colorGraph c hs i).deg F) F (by intro he; simp [he] at hFL; omega)
    have hh := (f59_potential hs hb i hFN (by omega) hBF hKF hw hwm).1
    rw [h] at hstep
    omega
  · have hh := f58_potential_without_b29 hs hb i hFN (by omega) hBF hKF
      (noB29_mono G hNo hFS)
    have hcut := alpha5_fifteen_cut15 hs hb i hn hp (by omega)
      (fun z hz => by have ht := hm z (hCS hz); omega) hB hK
    have hF58 : F.length=58 := by omega
    rw [hF58] at hcut
    unfold Graph.pot at hh ⊢
    rw [hL]
    omega
  · have hE := (colorGraph c hs i).cross_ge_of_deg S S 15 (fun z hz => Nat.le_trans h (hm z hz))
    change (S.length : Int)*15≤(colorGraph c hs i).edges2 S at hE
    unfold Graph.pot
    rw [hL] at hE ⊢
    omega

include hb in
theorem f89_potential {H S : List (Fin 226)} {a : Nat}
    (hc : (colorGraph c hs i).MinCore 15 H a) (hn : S.Nodup) (hSH : S⊆H) (hL : S.length=89)
    (hB : (colorGraph c hs i).Bound S 6)
    (hK : ∀ Q : List (Fin 226), Q⊆H → Clique G Q → Q.length=15 → False) :
    141≤(colorGraph c hs i).pot 15 S 6 := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S (by intro h; simp [h] at hL)
  let F := (colorGraph c hs i).outside S [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFS : F⊆S := fun _ h => ((colorGraph c hs i).outside_mem.mp h).1
  have hFH : F⊆H := fun _ h => hSH (hFS h)
  have hBF : (colorGraph c hs i).Bound F 5 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hKF : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => hK Q (fun _ hx => hFH (hQ hx)) hC hL
  have hp := ((colorGraph c hs i).closed_perm S v).length_eq
  simp only [List.length_append,(colorGraph c hs i).closed_length hn hv,hL] at hp
  change (colorGraph c hs i).deg S v+1+F.length=89 at hp
  have hmin := degree_deficit15 G (d:=1) hc hn hSH hB (by omega) hv
  have hstep := drop_closed G 15 6 S hn hv hm (by decide)
  change (colorGraph c hs i).pot 15 F 5+(((colorGraph c hs i).deg S v : Int)+1-15)*(((colorGraph c hs i).deg S v : Int)+1-15)≤_ at hstep
  rcases (show (colorGraph c hs i).deg S v=13 ∨ (colorGraph c hs i).deg S v=14 ∨ (colorGraph c hs i).deg S v=15 ∨ 16≤(colorGraph c hs i).deg S v by omega) with h|h|h|h
  · have hh := f75_potential hs hb i hFN (by omega) hBF hKF (fun z hz =>
      degree_deficit15 G (d:=0) hc hFN hFH hBF (by omega) hz)
    rw [h] at hstep
    omega
  · obtain ⟨w,hw,hwm⟩ := Graph.argmin_list ((colorGraph c hs i).deg F) F (by intro he; simp [he] at hp; omega)
    have hminw := degree_deficit15 G (d:=1) hc hFN hFH hBF (by omega) hw
    have hh := (f74_potential hs hb i hFN (by omega) hBF hKF hw hwm (by omega)).1
    have hcut := cost_zero_from_no15 G (d:=1) hc hK hn hSH (by omega) hB hv hm h
    change 26+(colorGraph c hs i).pot 15 F 5≤_ at hcut
    omega
  · by_cases hNo : NoB29 G S
    · have hBf := f73_potential_without_b29 hs hb i hFN (by omega) hBF hKF
        (noB29_mono G hNo hFS) (fun z hz =>
          by have hh := degree_deficit15 G (d:=2) hc hFN hFH hBF (by omega) hz; omega)
      have hcut := cost_one_from_no15 G (d:=1) hc hK hn hSH (by omega) hB hv hm h (by decide)
      change 45+(colorGraph c hs i).pot 15 F 5≤_ at hcut
      omega
    · obtain ⟨T,htn,hTS,hTL,hTB⟩ : ∃ T : List (Fin 226),
          T.Nodup ∧ T⊆S ∧ T.length=29 ∧ (colorGraph c hs i).Bound T 2 := by
        apply Classical.byContradiction
        intro hnone
        exact hNo (fun T htn hTS hTL hTB => hnone ⟨T,htn,hTS,hTL,hTB⟩)
      obtain ⟨U,hu,hUT,hUL,heU,heU'⟩ := b29_dense15 hs hb i htn hTL hTB
        (fun Q hQT hQ hL => hK Q (fun _ hz => hSH (hTS (hQT hz))) hQ hL)
      have hUS : U⊆S := fun _ hz => hTS (hUT hz)
      let D := diff S U
      have hDN : D.Nodup := diff_nodup hn
      have hDS : D⊆S := diff_sub
      have hDH : D⊆H := fun _ hz => hSH (hDS hz)
      have hDL : D.length=74 := by
        have hh := diff_len hn hu hUS
        change D.length+U.length=S.length at hh
        omega
      have hBD : (colorGraph c hs i).Bound D 5 := dense15_remainder hs hb i hu hUS hUL heU (by decide : 6≤6) hB
      obtain ⟨w,hw,hwm⟩ := Graph.argmin_list ((colorGraph c hs i).deg D) D (by intro he; simp [he] at hDL)
      have hminw := degree_deficit15 G (d:=1) hc hDN hDH hBD (by omega) hw
      have hh := (f74_potential hs hb i hDN hDL hBD
        (fun Q hQ hC hL => hK Q (fun _ hz => hDH (hQ hz)) hC hL) hw hwm (by omega)).1
      have he := (colorGraph c hs i).removed_exact S U D (List.perm_append_comm.trans (diff_perm hn hu hUS))
      have he' := (colorGraph c hs i).cross_ge_of_deg U S 15 (fun z hz => by have ht := hm z (hUS hz); omega)
      change (colorGraph c hs i).edges2 U≤208 at heU'
      unfold Graph.pot at hh ⊢
      omega
  · have he := (colorGraph c hs i).cross_ge_of_deg S S 16 (fun z hz => Nat.le_trans h (hm z hz))
    change (S.length : Int)*16≤(colorGraph c hs i).edges2 S at he
    unfold Graph.pot
    omega

include hb in
theorem f90_potential {H S : List (Fin 226)} {a : Nat}
    (hc : (colorGraph c hs i).MinCore 15 H a) (hn : S.Nodup) (hSH : S⊆H) (hL : S.length=90)
    (hB : (colorGraph c hs i).Bound S 6)
    (hK : ∀ Q : List (Fin 226), Q⊆H → Clique G Q → Q.length=15 → False) :
    168≤(colorGraph c hs i).pot 15 S 6 := by
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg S) S (by intro h; simp [h] at hL)
  let F := (colorGraph c hs i).outside S [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
  have hFH : F⊆H := fun _ h => hSH ((colorGraph c hs i).outside_mem.mp h).1
  have hBF : (colorGraph c hs i).Bound F 5 := (colorGraph c hs i).outside_bound hB ((colorGraph c hs i).ind_single v) (by simpa using hv)
  have hKF : ∀ Q : List (Fin 226), Q⊆F → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => hK Q (fun _ hx => hFH (hQ hx)) hC hL
  have hp := ((colorGraph c hs i).closed_perm S v).length_eq
  simp only [List.length_append,(colorGraph c hs i).closed_length hn hv,hL] at hp
  change (colorGraph c hs i).deg S v+1+F.length=90 at hp
  have hmin := degree_deficit15 G (d:=0) hc hn hSH hB (by omega) hv
  rcases (show (colorGraph c hs i).deg S v=14 ∨ (colorGraph c hs i).deg S v=15 ∨ 16≤(colorGraph c hs i).deg S v by omega) with h|h|h
  · have hh := f75_potential hs hb i hFN (by omega) hBF hKF (fun z hz =>
      degree_deficit15 G (d:=0) hc hFN hFH hBF (by omega) hz)
    have hcut := cost_zero_from_no15 G (d:=0) hc hK hn hSH (by omega) hB hv hm h
    change 28+(colorGraph c hs i).pot 15 F 5≤_ at hcut
    omega
  · obtain ⟨w,hw,hwm⟩ := Graph.argmin_list ((colorGraph c hs i).deg F) F (by intro he; simp [he] at hp; omega)
    have hminw := degree_deficit15 G (d:=1) hc hFN hFH hBF (by omega) hw
    have hh := (f74_potential hs hb i hFN (by omega) hBF hKF hw hwm (by omega)).1
    have hcut := cost_one_from_no15 G (d:=0) hc hK hn hSH (by omega) hB hv hm h (by decide)
    change 49+(colorGraph c hs i).pot 15 F 5≤_ at hcut
    omega
  · have he := (colorGraph c hs i).cross_ge_of_deg S S 16 (fun z hz => Nat.le_trans h (hm z hz))
    change (S.length : Int)*16≤(colorGraph c hs i).edges2 S at he
    unfold Graph.pot
    omega

include hb in
/-- After the regular boundary and the smaller cores, only 76, 91
or 106 vertices remain. The degree-15 branch survives only at order 91. -/
theorem core15_remaining {H : List (Fin 226)} {a : Nat} (ha : 2≤a) (hA : a≤15)
    (hc : (colorGraph c hs i).MinCore 15 H a) (hP : (colorGraph c hs i).pot 15 H a≤211) :
    ∃ v∈H, (∀ x∈H, (colorGraph c hs i).deg H v≤(colorGraph c hs i).deg H x) ∧
      ((a=5 ∧ (colorGraph c hs i).deg H v=16) ∨ (a=6 ∧ ((colorGraph c hs i).deg H v=15 ∨ (colorGraph c hs i).deg H v=16)) ∨
       (a=7 ∧ (colorGraph c hs i).deg H v=16)) := by
  have hH : H.length=15*a+1 := (colorGraph c hs i).min_length hc
  have hn : H.Nodup := hc.1
  have hbH : (colorGraph c hs i).Bound H a := hc.2.1.1
  have hlt : a<15 := by
    by_cases h : a=15
    · subst a
      exact False.elim (exclude_boundary_regular15 hs hb i hc hP)
    · omega
  by_cases h2 : a=2
  · subst a
    exact False.elim (no_core_a2_r15 hs hb i hc)
  by_cases h3 : a=3
  · subst a
    exact False.elim (no_core_a3_r15 hs hb i hc)
  have hK : ∀ Q : List (Fin 226), Q⊆H → Clique G Q → Q.length=15 → False := by
    intro Q hQ hC hL
    exact no_core_clique hs hb hc (by omega) (by omega) hC hQ hL
  by_cases h4 : a=4
  · subst a
    exact False.elim (r15_no_core_a4 hs hb i hc (fun Q hQn hQH hQB hQL =>
      no45_r15 hs hb i hQn hQL hQB (fun I hi hC hL => hK I (fun _ hx => hQH (hi hx)) hC hL)))
  obtain ⟨v,hv,hm⟩ := Graph.argmin_list ((colorGraph c hs i).deg H) H (by intro e; simp [e] at hH)
  have hmin := (colorGraph c hs i).min_degree hc hv
  have hbge : 5≤a := by omega
  have hbud : (colorGraph c hs i).edges2 H≤210*(a : Int)+240 := by
    change (colorGraph c hs i).edges2 H≤_
    unfold Graph.pot at hP
    omega
  have h76 : a=5 → (colorGraph c hs i).edges2 H≤1248 := fun h => core76_budget hs hb i (h ▸ hc)
  have hmax : (colorGraph c hs i).deg H v≤16 := by
    by_cases h : (colorGraph c hs i).deg H v≤16
    · exact h
    · have hh := (colorGraph c hs i).cross_ge_of_deg H H 17 (fun x hx => Nat.le_trans (by omega) (hm x hx))
      change (H.length : Int)*17≤(colorGraph c hs i).edges2 H at hh
      by_cases h5 : a=5
      · have hk := h76 h5
        omega
      · omega
  have hone : (colorGraph c hs i).deg H v=15 → a=6 := by
    intro h
    let F := (colorGraph c hs i).outside H [v]
    have hFN : F.Nodup := (List.filter_sublist ..).nodup hn
    have hFH : F⊆H := fun _ hx => ((colorGraph c hs i).outside_mem.mp hx).1
    have hBF : (colorGraph c hs i).Bound F (a-1) := (colorGraph c hs i).outside_bound hbH ((colorGraph c hs i).ind_single v) (by simpa using hv)
    have hp := ((colorGraph c hs i).closed_perm H v).length_eq
    simp only [List.length_append,(colorGraph c hs i).closed_length hn hv,h,hH] at hp
    change 15+1+F.length=15*a+1 at hp
    have hstep := cost_one_from_no15 G (d:= -1) hc hK hn (fun _ hx => hx)
      (by omega) hbH hv hm h (by decide)
    change 53+(colorGraph c hs i).pot 15 F (a-1)≤_ at hstep
    by_cases h5 : a=5
    · have hBf : (colorGraph c hs i).Bound F 4 := by rwa [h5] at hBF
      have hh := f60_potential hs hb i hFN (by omega) hBf
        (fun Q hQ hC hL => hK Q (fun _ hz => hFH (hQ hz)) hC hL)
      have hk := h76 h5
      have hl : (colorGraph c hs i).pot 15 H a≤169 := by unfold Graph.pot; omega
      rw [h5] at hstep hl
      change 53+(colorGraph c hs i).pot 15 F 4≤_ at hstep
      omega
    · by_cases h6 : a=6
      · exact h6
      · have hi := (r15_residual_induction G hc hK
            (fun T hTn hTH hTB hTL => f90_potential hs hb i hc hTn hTH hTL hTB hK)
            (fun T hTn hTH hTB hTL => Int.le_trans (by decide : (119:Int)≤141)
              (f89_potential hs hb i hc hTn hTH hTL hTB hK)) (a-7)).1
        have hidx : a-7+6=a-1 := by omega
        rw [hidx] at hi
        have hh := hi F hFN hFH hBF (by omega)
        omega
  have hl : a≤7 := by
    by_cases hh : a≤7
    · exact hh
    · have hdeg : 16≤(colorGraph c hs i).deg H v := by
        have hmin' : 15≤(colorGraph c hs i).deg H v := hmin
        by_cases he : (colorGraph c hs i).deg H v=15
        · have hk := hone he
          omega
        · omega
      have he := (colorGraph c hs i).cross_ge_of_deg H H 16 (fun x hx => Nat.le_trans hdeg (hm x hx))
      change (H.length : Int)*16≤(colorGraph c hs i).edges2 H at he
      omega
  have hf : 15≤(colorGraph c hs i).deg H v := hmin
  refine ⟨v,hv,hm,?_⟩
  by_cases he : (colorGraph c hs i).deg H v=15
  · exact Or.inr (Or.inl ⟨hone he,Or.inl he⟩)
  · omega


end Colours
section Centres
open EG617R14End EG617R14Terminal EG617Regular6
variable {c : Fin 226 → Fin 226 → Fin 15}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 15 c) (i : Fin 15)

def CommonBound16 (G : Graph (Fin 226)) (H : List (Fin 226)) : Prop :=
  ∀ {x y : Fin 226}, x∈H → y∈H → x≠y → G.adj x y=false →
  ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
    (G.deg H x : Int)+G.deg H y-30

theorem regular_k6_16 (G : Graph (Fin 226)) {H : List (Fin 226)} (hn : H.Nodup)
    (hD : ∀ x∈H,16≤G.deg H x) (hCommonAll : CommonBound16 G H)
    (hBudget : ∀ {x}, x∈H → G.deg H x=16 → G.edges2 H-G.edges2 (G.outside H [x])≤348)
    (hvertex : let T := H.filter (fun z => !(decide (16<G.deg H z)))
      ∃ v∈T, G.deg H v=16 ∧ 7≤G.deg T v) :
    ∃ Q : List (Fin 226), Q⊆H ∧ Clique G Q ∧ Q.length=6 ∧ ∀ z∈Q,G.deg H z=16 := by
  let T := H.filter (fun z => !(decide (16<G.deg H z)))
  let L := opposite G
  obtain ⟨v,hvT,hvD,hd⟩ := hvertex
  have hv : v∈H := (List.mem_filter.mp hvT).1
  let W := H.filter (G.adj v)
  let J := W.filter (fun z => !(decide (16<G.deg H z)))
  let X := W.filter (fun z => decide (16<G.deg H z))
  let C := G.closed H v
  let F := G.outside H [v]
  have hp : J++X~W := List.perm_append_comm.trans (List.filter_append_perm _ _)
  have hW : W.length=16 := hvD
  have hm : 7≤J.length := by
    have hJ : J=T.filter (G.adj v) := by
      simp only [J,W,T,List.filter_filter,Bool.and_comm]
    rw [hJ]
    exact hd
  have hWN : W.Nodup := (List.filter_sublist ..).nodup hn
  have hJN : J.Nodup := (List.filter_sublist ..).nodup hWN
  have hXN : X.Nodup := (List.filter_sublist ..).nodup hWN
  have hWH : W⊆H := (List.filter_sublist ..).subset
  have hJW : J⊆W := (List.filter_sublist ..).subset
  have hXW : X⊆W := (List.filter_sublist ..).subset
  have hreg : ∀ z∈J,G.deg H z=16 := by
    intro z hz
    have hh : G.deg H z≤16 := by simpa using (List.mem_filter.mp hz).2
    have hh' := hD z (hWH (hJW hz))
    change 16≤G.deg H z at hh'
    omega
  have hvW : v∉W := by simp [W,G.loopless]
  have hC : v::W~C := by
    have hCN : C.Nodup := (List.filter_sublist ..).nodup hn
    have hsub : v::W⊆C := by
      intro z hz
      rcases List.mem_cons.mp hz with h|h
      · subst z; simp [C,Graph.closed,hv]
      · obtain ⟨hzH,hzV⟩ := List.mem_filter.mp h
        simp [C,Graph.closed,hzH,hzV]
    have hCsum : C.length=17 := by rw [show C=G.closed H v from rfl,G.closed_length hn hv,hvD]
    have hn' := List.nodup_cons.mpr ⟨hvW,hWN⟩
    have hs : C⊆v::W := subset_of_equal_size hn' hCN hsub (by simp [hCsum,hW])
    exact (List.perm_ext_iff_of_nodup hn' hCN).mpr (fun x => ⟨fun h => hsub h,fun h => hs h⟩)
  have hCL : C.length=17 := by
    have h := hC.length_eq
    simp [hW] at h
    omega
  have hCommon : FewCross G J W := by
    intro x hx y hy hne hxy
    have hxH := hWH (hJW hx)
    have hyH := hWH (hJW hy)
    have h := hCommonAll hxH hyH hne hxy
    change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
      (G.deg H x : Int)+G.deg H y-30 at h
    rw [hreg x hx,hreg y hy] at h
    let Q := W.filter (fun z => G.adj x z && G.adj y z)
    have hQn : Q.Nodup := (List.filter_sublist ..).nodup hWN
    have hNn := List.nodup_cons.mpr ⟨fun hz => hvW (List.mem_filter.mp hz).1,hQn⟩
    have hsub : v::Q⊆H.filter (fun z => G.adj x z && G.adj y z) := by
      intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z
        have h1 := (G.symm x v).trans (List.mem_filter.mp (hJW hx)).2
        have h2 := (G.symm y v).trans (List.mem_filter.mp (hJW hy)).2
        exact List.mem_filter.mpr ⟨hv,by rw [h1,h2]; rfl⟩
      · obtain ⟨h1,h2⟩ := List.mem_filter.mp e
        exact List.mem_filter.mpr ⟨hWH h1,h2⟩
    have hh := hNn.length_le_of_subset hsub
    change Q.length+1≤_ at hh
    change Q.length≤1
    omega
  have hDense : L.edges2 J+2*L.cross X J≤76-2*(X.length : Int) := by
    have hcN : C.Nodup := (List.filter_sublist ..).nodup hn
    have hcH : C⊆H := (List.filter_sublist ..).subset
    have hWC : W⊆C := fun _ hz => hC.mem_iff.mp (List.mem_cons.mpr (Or.inr hz))
    have hXC : X⊆C := fun _ hz => hWC (hXW hz)
    have hXdeg : ∀ x∈X,17≤G.deg H x := fun x hx => by
      have hh : 16<G.deg H x := by simpa using (List.mem_filter.mp hx).2
      omega
    have hpair := diff_perm hcN hXN hXC
    have hPL := hpair.length_eq
    simp only [List.length_append,hCL] at hPL
    have h2 := G.cross_perm_left hpair H
    rw [G.cross_append_left] at h2
    have h3 := G.cross_ge_of_deg X H 17 hXdeg
    have h4 := G.cross_ge_of_deg (diff C X) H 16
      (fun z hz => hD z (hcH (mem_diff.mp hz).1))
    have hcross : 272+(X.length : Int)≤G.cross C H := by omega
    have hcap' := hBudget hv hvD
    change G.edges2 H-G.edges2 F≤348 at hcap'
    have hcut := G.removed_exact H C F (G.closed_perm H v)
    have hcom := complement_edges G hcN
    change G.edges2 C+L.edges2 C=_ at hcom
    rw [hCL] at hcom
    have hWcost := edges2_partition L (show [v]++W~C from hC)
    have hparts := edges2_partition L hp
    rw [L.cross_sym J X] at hparts
    have h1 := L.cross_nonneg [v] [v]
    have h2 := L.cross_nonneg [v] W
    have h3 := L.cross_nonneg X X
    change 0≤L.edges2 [v] at h1
    change 0≤L.edges2 X at h3
    omega
  obtain ⟨K,hKJ,hK,hKL⟩ := clique5_mixed16 G hWN hp hW hm hCommon hDense
  have hvK : v∉K := fun h => hvW (hJW (hKJ h))
  have hKI : Clique G (v::K) := ⟨List.nodup_cons.mpr ⟨hvK,hK.1⟩,fun x hx y hy he => by
    rcases List.mem_cons.mp hx with e|hx
    · subst x
      rcases List.mem_cons.mp hy with e|hy
      · exact False.elim (he e.symm)
      · exact (List.mem_filter.mp (hJW (hKJ hy))).2
    · rcases List.mem_cons.mp hy with e|hy
      · subst y
        exact (G.symm _ _).trans (List.mem_filter.mp (hJW (hKJ hx))).2
      · exact hK.2 x hx y hy he⟩
  refine ⟨v::K,?_,hKI,by simp [hKL],?_⟩
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hv) (fun hz => hWH (hJW (hKJ hz)))
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hvD) (fun hz => hreg z (hKJ hz))


include hb in
theorem no_centres_budget35 {H : List (Fin 226)} (hn : H.Nodup)
    (hD : ∀ x∈H,16≤(colorGraph c hs i).deg H x)
    (hCommon : CommonBound16 (colorGraph c hs i) H)
    (hKno : ∀ Q : List (Fin 226), Q⊆H → Clique (colorGraph c hs i) Q → Q.length=15 → False)
    (hBudget : ∀ {x}, x∈H → (colorGraph c hs i).deg H x=16 →
      (colorGraph c hs i).edges2 H-(colorGraph c hs i).edges2 ((colorGraph c hs i).outside H [x])≤342)
    (hvertex : let G := colorGraph c hs i
      let T := H.filter (fun z => !(decide (16<G.deg H z)))
      ∃ v∈T, G.deg H v=16 ∧ 7≤G.deg T v) : False := by
  let G := colorGraph c hs i
  let L := opposite G
  let T := H.filter (fun z => G.deg H z==16)
  obtain ⟨K0,hK0H,hK0,hK0L,hK0r⟩ := regular_k6_16 G hn hD hCommon (fun {_} hx hd => Int.le_trans (hBudget hx hd) (by decide : (342:Int)≤348)) hvertex
  have hK0T : K0⊆T := fun x hx => List.mem_filter.mpr ⟨hK0H hx,by have h:=hK0r x hx; change G.deg H x=16 at h; simp [h]⟩
  obtain ⟨Q,hQ,hQT,_,hQL,hMax⟩ := maximal_clique_extension G hK0 hK0T
  let B := H.filter (fun z => Q.all (G.adj z))
  let K := Q++B
  have hQH : Q⊆H := fun _ h => (List.mem_filter.mp (hQT h)).1
  have hqr : ∀ z∈Q,G.deg H z=16 := fun z hz => by simpa using (List.mem_filter.mp (hQT hz)).2
  have hBM {z : Fin 226} : z∈B ↔ z∈H ∧ CompleteTo G Q z := by simp [B,CompleteTo]
  have hBH : B⊆H := fun _ hz => (hBM.mp hz).1
  have hBQ : ∀ z∈B,z∉Q := by
    intro z hz hq
    have hh := (hBM.mp hz).2 z hq
    rw [G.loopless] at hh
    contradiction
  have hbr : ∀ z∈B,17≤G.deg H z := by
    intro z hz
    have h := hD z (hBH hz)
    change 16≤G.deg H z at h
    by_cases hzD : G.deg H z=16
    · have hT : z∈T := List.mem_filter.mpr ⟨hBH hz,by simp [hzD]⟩
      exact False.elim (hBQ z hz (hMax z hT (hBM.mp hz).2))
    · omega
  have hBn : B.Nodup := (List.filter_sublist ..).nodup hn
  have hKn : K.Nodup := List.nodup_append.mpr ⟨hQ.1,hBn,
    fun x hx y hy he => hBQ y hy (he ▸ hx)⟩
  have hKH : K⊆H := fun _ hz => (List.mem_append.mp hz).elim (fun h => hQH h) (fun h => hBH h)
  have hQ6 : 6≤Q.length := by omega
  have hK6 : 6≤K.length := by simp [K]; omega
  have hclose : ∀ u∈Q,K⊆G.closed H u := by
    intro u hu z hz
    rcases List.mem_append.mp hz with hz|hz
    · refine List.mem_filter.mpr ⟨hQH hz,?_⟩
      by_cases he : z=u
      · simp [he]
      · simp [hQ.2 u hu z hz (Ne.symm he)]
    · exact List.mem_filter.mpr ⟨hBH hz,by simp [(G.symm u z).trans ((hBM.mp hz).2 u hu)]⟩
  have hex : ∀ y∈H,y∉K → ∃ u∈Q,G.adj y u=false := by
    intro y hy hyn
    apply Classical.byContradiction
    intro hh
    have hComp : CompleteTo G Q y := by
      intro u hu
      cases he : G.adj y u
      · exact False.elim (hh ⟨u,hu,he⟩)
      · rfl
    exact hyn (List.mem_append.mpr (Or.inr (hBM.mpr ⟨hy,hComp⟩)))
  have gap (y : Fin 226) (hy : y∈H) (hyn : y∉K) :
      (G.deg K y : Int)≤(G.deg H y : Int)-14 := by
    obtain ⟨u,hu,hu0⟩ := hex y hy hyn
    have hne : y≠u := fun h => hyn (List.mem_append.mpr (Or.inl (h.symm ▸ hu)))
    have hh := hCommon hy (hQH hu) hne hu0
    change ((H.filter (fun z => G.adj y z && G.adj u z)).length : Int) ≤
      (G.deg H y : Int)+G.deg H u-30 at hh
    rw [hqr u hu] at hh
    have hsub : K.filter (G.adj y)⊆H.filter (fun z => G.adj y z && G.adj u z) := by
      intro z hz
      obtain ⟨hz,hA⟩ := List.mem_filter.mp hz
      have hzC := List.mem_filter.mp (hclose u hu hz)
      have hne : z≠u := by intro h; subst z; rw [hu0] at hA; contradiction
      have hh : G.adj u z=true := by simpa [Graph.closed,hne] using hzC.2
      exact List.mem_filter.mpr ⟨hzC.1,by simp [hA,hh]⟩
    have h := ((List.filter_sublist ..).nodup hKn).length_le_of_subset hsub
    change G.deg K y≤_ at h
    omega
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<Q.length)
  have hK16 : K.length≤17 := by
    have h := hKn.length_le_of_subset (hclose u hu)
    rw [G.closed_length hn (hQH hu),hqr u hu] at h
    exact h
  let e : Int := G.cross K H-16*(K.length : Int)
  let m : Int := (K.length : Int)*((K.length : Int)-1)-G.edges2 K
  have he : 0≤e := by
    have h := G.cross_ge_of_deg K H 16 (fun x hx => hD x (hKH hx))
    dsimp [e]
    omega
  have hm : 0≤m := by
    have h := G.cross_self_bound K
    change G.edges2 K≤_ at h
    dsimp [m]
    omega
  have Lm : m=L.edges2 K := by
    have h := complement_edges G hKn
    change G.edges2 K+L.edges2 K=_ at h
    dsimp [m]
    omega
  have cut (b : Int) (z : Fin 226) (hz : z∈Q)
      (hx : ∀ x∈H,x∉K → (G.deg K x : Int)≤(G.deg H x : Int)-16+b) :
      272+2*((K.length : Int)-b)*(17-(K.length : Int))+2*e+m ≤
        G.edges2 H-G.edges2 (G.outside H [z]) := by
    let C := G.closed H z
    let F := G.outside H [z]
    have hnC : C.Nodup := (List.filter_sublist ..).nodup hn
    have hCL : C.length=17 := by rw [show C=G.closed H z from rfl,G.closed_length hn (hQH hz),hqr z hz]
    have hh := loss_from_completion17 G b (G.closed_perm H z) hnC hCL hKn (hclose z hz)
      (fun z hz hzk => hx z (List.mem_filter.mp hz).1 hzk)
    have hcap := G.cross_self_bound (diff C K)
    have hlen := diff_len hnC hKn (hclose z hz)
    change (diff C K).length+K.length=C.length at hlen
    change G.edges2 (diff C K)≤_ at hcap
    have hli : ((diff C K).length : Int)=17-(K.length : Int) := by omega
    rw [hli] at hcap
    change _≤G.edges2 H-G.edges2 F
    change 272+2*((K.length : Int)-b)*(17-(K.length : Int))+2*e+m+
      ((17-(K.length : Int))*(17-(K.length : Int)-1)-G.edges2 (diff C K))
      ≤G.edges2 H-G.edges2 F at hh
    omega
  have hpre := cut 2 u hu (fun x hx hK => by have h := gap x hx hK; omega)
  have hupp := hBudget (hQH hu) (hqr u hu)
  change G.edges2 H-G.edges2 (G.outside H [u])≤342 at hupp
  have k13 : 14≤K.length := by
    by_cases h : 14≤K.length
    · exact h
    · have hcases : K.length=6 ∨ K.length=7 ∨ K.length=8 ∨ K.length=9 ∨
          K.length=10 ∨ K.length=11 ∨ K.length=12 ∨ K.length=13 := by omega
      rcases hcases with h|h|h|h|h|h|h|h <;> rw [h] at hpre <;> omega
  have nonedge (h14 : 15≤K.length) :
      ∃ x∈B, ∃ y∈B, x≠y ∧ G.adj x y=false := by
    have hh : ¬ Clique G K := fun h =>
      (by omega : ¬ K.length≤14) (clique_len_le14 G h hKH hKno)
    obtain ⟨x,hx,y,hy,hne,h0⟩ := has_gap G hh hKn
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · rw [hQ.2 x hx y hy hne] at h0
      contradiction
    · rw [(G.symm x y).trans ((hBM.mp hy).2 x hx)] at h0
      contradiction
    · rw [(hBM.mp hx).2 y hy] at h0
      contradiction
    · exact ⟨x,hx,y,hy,hne,h0⟩
  have pair_e {x y : Fin 226} (hx : x∈B) (hy : y∈B) (hne : x≠y) :
      (G.deg H x : Int)+G.deg H y-32+(B.length : Int)-2≤e := by
    let U := diff B [x,y]
    have hN : ([x,y] : List (Fin 226)).Nodup := by simp [hne]
    have hsub : [x,y]⊆B := by simpa using And.intro hx hy
    have hpp := diff_perm hBn hN hsub
    have hLL := diff_len hBn hN hsub
    change U.length+2=B.length at hLL
    have h1 := G.cross_ge_of_deg U H 17 (fun x hx => hbr x (mem_diff.mp hx).1)
    have h2 := G.cross_ge_of_deg Q H 16 (fun x hx => Nat.le_of_eq (hqr x hx).symm)
    have h3 := G.cross_perm_left hpp H
    rw [G.cross_append_left] at h3
    simp only [Graph.cross_cons,Graph.cross_nil_left,Int.add_zero] at h3
    change G.cross U H+((G.deg H x : Int)+G.deg H y) = G.cross B H at h3
    dsimp [e,K]
    rw [Graph.cross_append_left,List.length_append,Int.natCast_add]
    omega

  by_cases hk : K.length=14
  · rw [hk] at hpre
    omega
  obtain ⟨x,hx,y,hy,hne,h0⟩ := nonedge (by omega)
  have hc' := hCommon (hBH hx) (hBH hy) hne h0
  change ((H.filter (fun z => G.adj x z && G.adj y z)).length : Int) ≤
    (G.deg H x : Int)+G.deg H y-30 at hc'
  have heK := pair_e hx hy hne
  have hbc : 2≤B.length := by
    have hl := (show ([x,y] : List (Fin 226)).Nodup from by simp [hne]).length_le_of_subset
      (show [x,y]⊆B from by simpa using And.intro hx hy)
    exact hl
  by_cases h15 : K.length=15
  · have hxK : x∈K := List.mem_append.mpr (Or.inr hx)
    have hyK : y∈K := List.mem_append.mpr (Or.inr hy)
    have hsub : K.filter (fun z => G.adj x z && G.adj y z) ⊆
        H.filter (fun z => G.adj x z && G.adj y z) := fun z hz => by
      obtain ⟨hz,h⟩ := List.mem_filter.mp hz
      exact List.mem_filter.mpr ⟨hKH hz,h⟩
    have hh := ((List.filter_sublist ..).nodup hKn).length_le_of_subset hsub
    have ht := missing_pair_common_sum G hKn hxK hyK hne h0
    rw [h15,← Lm] at ht
    rw [h15] at hpre
    omega
  · have hsub : Q⊆H.filter (fun z => G.adj x z && G.adj y z) :=
      fun z hz => List.mem_filter.mpr ⟨hQH hz,by simp [(hBM.mp hx).2 z hz,(hBM.mp hy).2 z hz]⟩
    have hh := hQ.1.length_le_of_subset hsub
    have hkL : K.length=Q.length+B.length := List.length_append
    have he' : (K.length : Int)-4≤e := by omega
    have hcap := color_tur_cap_general hs hb i hKn 1
    change G.edges2 K≤_ at hcap
    rcases (show K.length=16 ∨ K.length=17 by omega) with hk|hk
    · rw [hk] at hpre hcap he'
      dsimp only [m] at hpre
      rw [hk] at hpre
      omega
    · rw [hk] at hpre hcap he'
      dsimp only [m] at hpre
      rw [hk] at hpre
      omega

theorem vertex_of_many_regular (G : Graph (Fin 226)) {H : List (Fin 226)} {a : Nat}
    (hn : H.Nodup) (hB : G.Bound H a) (hD : ∀ x∈H,16≤G.deg H x)
    (ha : 1≤a) (hE : G.edges2 H+8*(a : Int)≤17*(H.length : Int)) :
    let T := H.filter (fun z => !(decide (16<G.deg H z)))
    ∃ v∈T, G.deg H v=16 ∧ 7≤G.deg T v := by
  let T := H.filter (fun z => !(decide (16<G.deg H z)))
  let X := H.filter (fun z => decide (16<G.deg H z))
  have hp : X++T~H := List.filter_append_perm _ _
  have hL := hp.length_eq
  simp only [List.length_append] at hL
  have hTS : T⊆H := (List.filter_sublist ..).subset
  have hTN : T.Nodup := (List.filter_sublist ..).nodup hn
  have hreg : ∀ x∈T,G.deg H x=16 := by
    intro x hx
    have hu : G.deg H x≤16 := by simpa using (List.mem_filter.mp hx).2
    have hl := hD x (hTS hx)
    omega
  have heX := G.cross_ge_of_deg X H 17 (fun x hx => by
    have hh : 16<G.deg H x := by simpa using (List.mem_filter.mp hx).2
    omega)
  have heT := G.cross_ge_of_deg T H 16 (fun x hx => Nat.le_of_eq (hreg x hx).symm)
  have he := G.cross_perm_left hp H
  rw [G.cross_append_left] at he
  change G.cross X H+G.cross T H=G.edges2 H at he
  have ht : 8*a≤T.length := by omega
  have hlo := score_nonneg G 7 a T hTN (G.bound_mono hB hTS)
  unfold score at hlo
  change ∃ v∈T,G.deg H v=16 ∧ 7≤G.deg T v
  apply Classical.byContradiction
  intro hno
  have hu : ∀ x∈T,G.deg T x≤6 := fun x hx => by
    have hh : ¬7≤G.deg T x := fun h => hno ⟨x,hx,hreg x hx,h⟩
    omega
  have hh := G.cross_le_of_deg T T 6 hu
  change G.edges2 T≤_ at hh
  omega

include hb in
theorem no_core76_or106 {H : List (Fin 226)} {a : Nat} (ha : a=5 ∨ a=7)
    (hc : (colorGraph c hs i).MinCore 15 H a)
    (hP : (colorGraph c hs i).pot 15 H a≤211)
    (hD : ∀ x∈H,16≤(colorGraph c hs i).deg H x) : False := by
  let G := colorGraph c hs i
  have hL : H.length=15*a+1 := G.min_length hc
  have hK : ∀ Q : List (Fin 226), Q⊆H → Clique G Q → Q.length=15 → False :=
    fun Q hQ hC hL => no_core_clique hs hb hc (by rcases ha with h|h <;> omega)
      (by rcases ha with h|h <;> omega) hC hQ hL
  have hP' : G.pot 15 H a≤211 := hP
  have hE : G.edges2 H≤210*(a : Int)+240 := by unfold Graph.pot at hP'; omega
  have h76 : a=5 → G.edges2 H≤1248 := fun h => core76_budget hs hb i (h ▸ hc)
  have hvertex := vertex_of_many_regular G hc.1 hc.2.1.1 hD
    (by rcases ha with h|h <;> omega)
    (by
      rcases ha with h|h
      · have hh := h76 h
        omega
      · omega)
  have hCommon : CommonBound16 G H := by
    intro x y hx hy hne h0
    let T := G.outside H [x,y]
    have hi := ind_pair G hne h0
    have hIH : [x,y]⊆H := by simpa using And.intro hx hy
    have hTN : T.Nodup := (List.filter_sublist ..).nodup hc.1
    have hTH : T⊆H := fun _ hz => (G.outside_mem.mp hz).1
    have hBT : G.Bound T (a-2) := G.outside_bound hc.2.1.1 hi hIH
    have hpair := outside_pair_common G hc.1 hx hy hne h0
    change T.length+2+G.deg H x+G.deg H y = _ at hpair
    have hDom : T.length+32≤H.length := by
      rcases ha with ha|ha
      · have hbT : G.Bound T 3 := by rwa [ha] at hBT
        have hcap := alpha3_lt45 hs hb i hTN hTH hbT hK
        omega
      · let U := diff H T
        have hUN : U.Nodup := diff_nodup hc.1
        have hUH : U⊆H := diff_sub
        have hlen := diff_len hc.1 hTN hTH
        change U.length+T.length=H.length at hlen
        have hMX := G.min_outside hc hc.1 (fun _ hz => hz) hc.2.1.1 hi hIH
          (show x∈[x,y] by simp)
        change T.length≤15*(a-2) at hMX
        by_cases he : T.length=75
        · have hbT : G.Bound T 5 := by rwa [ha] at hBT
          have hp := f75_potential hs hb i hTN he hbT
            (fun Q hQ hC hL => hK Q (fun _ hx => hTH (hQ hx)) hC hL)
            (fun z hz => degree_deficit15 G (d:=0) hc hTN hTH hbT (by omega) hz)
          have hcap := color_tur_cap_general hs hb i hUN 2
          change G.edges2 U≤_ at hcap
          have hU : U.length=31 := by omega
          rw [hU] at hcap
          have hcut := G.removed_exact H U T (diff_perm hc.1 hTN hTH)
          have hm := G.cross_ge_of_deg U H 16 (fun z hz => hD z (hUH hz))
          rw [hU] at hm
          change 148≤G.pot 15 T 5 at hp
          unfold Graph.pot at hp
          omega
        · omega
    omega
  apply no_centres_budget35 hs hb i hc.1 hD hCommon hK _ hvertex
  intro v hv hrv
  let F := G.outside H [v]
  have hFN : F.Nodup := (List.filter_sublist ..).nodup hc.1
  have hFH : F⊆H := fun _ hx => (G.outside_mem.mp hx).1
  have hBF : G.Bound F (a-1) := G.outside_bound hc.2.1.1 (G.ind_single v) (by simpa using hv)
  have hp := (G.closed_perm H v).length_eq
  change G.deg H v=16 at hrv
  simp only [List.length_append,G.closed_length hc.1 hv,hrv,hL] at hp
  change 16+1+F.length = 15*a+1 at hp
  change G.edges2 H-G.edges2 F≤342
  rcases ha with ha|ha
  · have hh := h76 ha
    have hBf : G.Bound F 4 := by rwa [ha] at hBF
    have hFL : F.length=59 := by omega
    obtain ⟨w,hw,hwm⟩ := Graph.argmin_list (G.deg F) F (by intro he; simp [he] at hFL)
    have hfp := (f59_potential hs hb i hFN hFL hBf
      (fun Q hQ hC hL => hK Q (fun _ hx => hFH (hQ hx)) hC hL) hw hwm).1
    change 95≤G.pot 15 F 4 at hfp
    unfold Graph.pot at hfp
    omega
  · have hBf : G.Bound F 6 := by rwa [ha] at hBF
    have hfp := f89_potential hs hb i hc hFN hFH (by omega) hBf hK
    change 141≤G.pot 15 F 6 at hfp
    unfold Graph.pot at hfp hP'
    omega

include hb in
theorem core15_only91 {H : List (Fin 226)} {a : Nat} (ha : 2≤a) (hA : a≤15)
    (hc : (colorGraph c hs i).MinCore 15 H a) (hP : (colorGraph c hs i).pot 15 H a≤211) :
    a=6 ∧ H.length=91 ∧ ∃ v∈H,
      (∀ x∈H, (colorGraph c hs i).deg H v≤(colorGraph c hs i).deg H x) ∧
      ((colorGraph c hs i).deg H v=15 ∨ (colorGraph c hs i).deg H v=16) := by
  obtain ⟨v,hv,hm,h⟩ := core15_remaining hs hb i ha hA hc hP
  rcases h with ⟨h5,hd⟩|⟨h6,hd⟩|⟨h7,hd⟩
  · exact False.elim (no_core76_or106 hs hb i (Or.inl h5) hc hP
      (fun x hx => hd ▸ hm x hx))
  · have hL := (colorGraph c hs i).min_length hc
    exact ⟨h6,by omega,v,hv,hm,hd⟩
  · exact False.elim (no_core76_or106 hs hb i (Or.inr h7) hc hP
      (fun x hx => hd ▸ hm x hx))

/-- Closing precisely the remaining 91-vertex minimal core proves the
unrestricted fifteen-colour statement. -/
theorem erdos617_r15_of_no91
    (close : ∀ (c : Fin 226 → Fin 226 → Fin 15)
      (hs : ∀ x y, c x y=c y x) (_hb : EG617.Balanced 15 c) (i : Fin 15)
      (H : List (Fin 226)), (colorGraph c hs i).MinCore 15 H 6 →
      (colorGraph c hs i).pot 15 H 6≤211 → False) : EG617.P 15 := by
  apply conjecture_of_core_exclusion 15 (by decide)
  intro c hs hb i H a ha har hc hL hD hP
  obtain ⟨h6,_,_⟩ := core15_only91 hs hb i ha har hc hP
  subst a
  exact close c hs hb i H hc hP

end Centres

#print axioms erdos617_r15_of_no91
#print axioms core15_only91
#print axioms no_centres_budget35
#print axioms core76_budget
#print axioms r15_no_core_a4
#print axioms r15_residual_induction
#print axioms f89_potential
#print axioms core15_remaining
end EG617R15Large
