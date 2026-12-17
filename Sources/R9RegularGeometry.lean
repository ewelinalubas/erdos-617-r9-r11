import R9RegularBase

namespace EG617R9Regular
open List EG617Core EG617Local EG617Regular EG617Residues
open EG617R7Light (choose_free_from_cross)
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem pack_perm {G : Graph V} {R : List V} {Qs Ps : List (List V)}
    (p : Packing G R Qs) (e : Qs.Perm Ps) : Packing G R Ps :=
  ⟨(e.symm.flatten.append_left R).trans p.1,fun Q hQ => p.2 Q (e.symm.subset hQ)⟩

theorem cross_sub_left (G : Graph V) {A B C : List V}
    (aN : A.Nodup) (bN : B.Nodup) (ab : A ⊆ B) : G.cross A C ≤ G.cross B C := by
  have hp := G.cross_perm_left (diff_perm bN aN ab) C
  rw [G.cross_append_left] at hp
  have h0 := G.cross_nonneg (diff B A) C
  omega

theorem cross_sub_right (G : Graph V) {A B C : List V}
    (aN : A.Nodup) (bN : B.Nodup) (ab : A ⊆ B) : G.cross C A ≤ G.cross C B := by
  rw [G.cross_sym C A, G.cross_sym C B]
  exact cross_sub_left G aN bN ab

theorem cross_perm_right9 (G : Graph V) {A B : List V} (h : A.Perm B) (C : List V) :
    G.cross C A = G.cross C B := by
  calc
    _ = G.cross A C := G.cross_sym _ _
    _ = G.cross B C := G.cross_perm_left h _
    _ = _ := G.cross_sym _ _

theorem deg_perm9 (G : Graph V) {R T : List V} (h : R.Perm T) (x : V) :
    G.deg R x=G.deg T x := (h.filter (G.adj x)).length_eq

theorem regular_cross (G : Graph V) (reg : ∀ x : V,G.deg F x=9) (Q : List V) :
    G.cross Q F = 9*(Q.length : Int) := by
  have h₁ := G.cross_le_of_deg Q F 9 (fun x _ => Nat.le_of_eq (reg x))
  have h₂ := G.cross_ge_of_deg Q F 9 (fun x _ => Nat.le_of_eq (reg x).symm)
  omega

theorem reserve_cross_exact {G : Graph V} (reg : ∀ x : V,G.deg F x=9)
    {R Q : List V} {Bs : List (List V)} (p : Packing G R (Q::Bs)) :
    G.cross R Q + G.cross Q Bs.flatten=9 := by
  obtain ⟨hQ,hL⟩ := p.2 Q (by simp)
  have f : G.cross Q F=81 := by rw [regular_cross G reg, hL]; decide
  have e := cross_perm_right9 G p.1 Q
  change G.cross Q (R++(Q++Bs.flatten)) = G.cross Q F at e
  rw [G.cross_append_right,G.cross_append_right,f] at e
  rw [G.cross_sym R Q]
  have hdeg (x : V) (hx : x∈Q) : G.deg Q x=8 := by rw [clique_deg_eq G hQ hx,hL]
  have h₁ := G.cross_le_of_deg Q Q 8 (fun x hx => Nat.le_of_eq (hdeg x hx))
  have h₂ := G.cross_ge_of_deg Q Q 8 (fun x hx => Nat.le_of_eq (hdeg x hx).symm)
  rw [hL] at h₁ h₂
  omega

theorem cross_flatten_ge (G : Graph V) (Q : List V) {Bs : List (List V)} {k : Int}
    (h : ∀ A∈Bs,k≤G.cross Q A) : k * (Bs.length : Int) ≤ G.cross Q Bs.flatten := by
  induction Bs with
  | nil => simp only [List.length_nil,Int.natCast_zero,Int.mul_zero]; exact G.cross_nonneg _ _
  | cons A Bs ih =>
    have h₁ := h A (by simp)
    have h₂ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    rw [List.flatten_cons,G.cross_append_right,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem deg_flatten_le_length (G : Graph V) (x : V) {Bs : List (List V)}
    (h : ∀ Q∈Bs,G.deg Q x≤1) : G.deg Bs.flatten x ≤ Bs.length := by
  induction Bs with
  | nil => exact Nat.le_refl _
  | cons A Bs ih =>
    have h₁ := h A (by simp)
    have h₂ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    rw [List.flatten_cons,G.deg_append,List.length_cons]
    omega

theorem residue_length {G : Graph V} {R : List V} {Bs : List (List V)}
    (p : Packing G R Bs) : Bs.length ≤ 9 ∧ R.length=9*(9-Bs.length)+1 := by
  have h := pack_length p
  omega

theorem residue_independent {G : Graph V} (reg : ∀ x : V,G.deg F x=9)
    {R : List V} {Bs : List (List V)} (p : Packing G R Bs) (no : NoK9 G R) :
    ∃ I : List V,I⊆R ∧ G.Ind I ∧ I.length=(9-Bs.length)+1 := by
  let s := 9-Bs.length
  have hL : R.length=9*s+1 := (residue_length p).2
  have smax : s≤9 := by unfold s; omega
  have rn := (List.nodup_append.mp (packing_nodup p)).1
  have eq := cross_perm_right9 G p.1 R
  rw [G.cross_append_right,regular_cross G reg R] at eq
  have e0 := G.cross_nonneg R Bs.flatten
  change G.edges2 R + G.cross R Bs.flatten=9*(R.length : Int) at eq
  have small : G.edges2 R < 24*(R.length : Int)-136*(s : Int) := by rw [hL] at eq ⊢; omega
  exact exists_independent_of_strict_wm4 no (fun _ x => x) rn small

theorem residue_degree_lower {c : V→V→Fin 9}
    (hs : ∀ x y, c x y=c y x) (bal : EG617.Balanced 9 c) (i : Fin 9)
    (reg : ∀ x : V,(colorGraph c hs i).deg F x=9)
    {R : List V} {Bs : List (List V)} (p : Packing (colorGraph c hs i) R Bs)
    {x : V} (hx : x∈R) : 9-Bs.length≤(colorGraph c hs i).deg R x := by
  let G := colorGraph c hs i
  have hdis := (List.nodup_append.mp (packing_nodup p)).2.2
  have f : G.deg Bs.flatten x≤Bs.length :=
    deg_flatten_le_length G x (fun Q hQ => by
      obtain ⟨hcli,hL⟩ := p.2 Q hQ
      exact clique_external_degree hs bal i hcli hL
        (fun h => hdis x hx x (List.mem_flatten.mpr ⟨Q,hQ,h⟩) rfl))
  have hh := deg_perm9 G p.1 x
  rw [G.deg_append] at hh
  change G.deg R x+G.deg Bs.flatten x=G.deg F x at hh
  rw [reg x] at hh
  change 9-Bs.length≤G.deg R x
  omega

theorem erase_edge_eq (G : Graph V) {R : List V} {x : V} (hx : x∈R) :
    G.edges2 (R.erase x) + 2 * (G.deg R x : Int) = G.edges2 R := by
  let T := R.erase x
  have hp : ([x]++T).Perm R := (List.perm_cons_erase hx).symm
  have he := edges2_partition G hp
  have hdeg := deg_perm9 G hp x
  rw [G.deg_append] at hdeg
  have hz : G.deg [x] x=0 := by simp [Graph.deg,G.loopless]
  have he₀ : G.edges2 [x]=0 := by
    change G.cross [x] [x]=0
    rw [G.cross_cons,G.cross_nil_left,hz]
    omega
  have hc : G.cross [x] T = G.deg T x := by simp only [G.cross_cons,G.cross_nil_left,Int.add_zero]
  dsimp only [T] at he hdeg hc ⊢
  rw [he₀,hc] at he
  omega

theorem crossR_positive_vertex (G : Graph V) {R Q : List V} (h : 0 < G.cross R Q) :
    ∃ x ∈ R, 1 ≤ G.deg Q x := by
  apply Classical.byContradiction
  intro no
  have hzero : ∀ x∈R,G.deg Q x≤0 := fun x hx => by
    have hh : ¬ 1≤G.deg Q x := fun hy => no ⟨x,hx,hy⟩
    omega
  have := G.cross_le_of_deg R Q 0 hzero
  omega

theorem residue_independent_avoiding {c : V→V→Fin 9}
    (hs : ∀ x y,c x y=c y x) (bal : EG617.Balanced 9 c) (i : Fin 9)
    (reg : ∀ x : V,(colorGraph c hs i).deg F x=9)
    {R Q : List V} {Bs : List (List V)} (p : Packing (colorGraph c hs i) R (Q::Bs))
    (no : NoK9 (colorGraph c hs i) R) (bfew : (Q::Bs).length ≤ 2)
    (hcross : ((9-(Q::Bs).length : Nat) : Int)+1 ≤ (colorGraph c hs i).cross R Q)
    {x : V} (hx : x∈R) :
    ∃ I : List V,I⊆R.erase x ∧ (colorGraph c hs i).Ind I ∧ I.length=(9-(Q::Bs).length)+1 := by
  let G := colorGraph c hs i
  let s := 9-(Q::Bs).length
  have hL : R.length=9*s+1 := (residue_length p).2
  have slarge : 7≤s := by unfold s; exact Nat.le_sub_of_add_le (by omega)
  have rn := (List.nodup_append.mp (packing_nodup p)).1
  have tn : (R.erase x).Nodup := List.erase_sublist.nodup rn
  have de : s≤G.deg R x := residue_degree_lower hs bal i reg p hx
  have remove := erase_edge_eq G hx
  have hlen : (R.erase x).length=9*s := by rw [List.length_erase_of_mem hx,hL]; omega
  have eq := cross_perm_right9 G p.1 R
  rw [G.cross_append_right,regular_cross G reg R] at eq
  change G.edges2 R+G.cross R (Q++Bs.flatten)=9*(R.length : Int) at eq
  rw [G.cross_append_right,hL] at eq
  have z := G.cross_nonneg R Bs.flatten
  have strict : G.edges2 (R.erase x) < 24*((R.erase x).length : Int)-136*(s : Int) := by
    change (s:Int)+1≤G.cross R Q at hcross
    rw [hlen]
    omega
  exact exists_independent_of_strict_wm4 no List.erase_sublist.subset tn strict

end EG617R9Regular

#print axioms EG617R9Regular.reserve_cross_exact
#print axioms EG617R9Regular.residue_independent
#print axioms EG617R9Regular.residue_independent_avoiding
