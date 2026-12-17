import LeanR56Min

namespace EG617R11
open EG617R15Sharp
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Every 11-set has at least two missing pairs. -/
def K1_11 (S : List V) : Prop :=
  ∀ B : List V, B.Nodup → B ⊆ S → B.length = 11 → G.edges2 B ≤ 106

theorem k1_11_mono {S T : List V} (h : K1_11 G S) (ts : T ⊆ S) : K1_11 G T :=
  fun B bn bs bl => h B bn (List.Subset.trans bs ts) bl

theorem noK11_of_k1_11 {S : List V} (h : K1_11 G S) : NoK11 G S := by
  intro T ts cl tl
  have cap := h T cl.1 ts tl
  have e := clique_edge_formula G cl
  rw [tl] at e
  omega

/-- GU §4.1 (Z1): the true R56 MIN hypothesis strengthens NoK11 to K1. -/
theorem r56_k1 {S : List V} (mn : G.MinCore 11 S 5) (sL : S.length=56)
    (tur : Tur G 11 S) : K1_11 G S := by
  intro B bn bs bl
  by_cases ok : G.edges2 B≤106
  · exact ok
  · exfalso
    have even := G.edges2_even B
    have bE : 108≤G.edges2 B := by omega
    have contact (x : V) (xs : x∈S) (xb : x∉B) : G.deg B x≤2 := by
      have nd : (x::B).Nodup := List.nodup_cons.mpr ⟨xb,bn⟩
      have sub : x::B⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ xs) (fun h => bs h)
      have cap := tur (x::B) nd sub 1
      rw [List.length_cons,bl] at cap
      change G.edges2 (x::B)≤112 at cap
      have rem := G.removed_vertex (x::B) B x (List.Perm.refl _)
      have degEq : G.deg (x::B) x=G.deg B x := by simp [Graph.deg,G.loopless]
      rw [degEq] at rem
      omega
    let O := diff S B
    have on : O.Nodup := diff_nodup mn.1
    have os : O⊆S := diff_sub
    have oL : O.length=45 := by
      have hh := diff_len mn.1 bn bs
      change O.length+B.length=S.length at hh
      omega
    have notfour : ¬ G.Bound O 4 := by
      intro cap
      obtain ⟨a,al,ha⟩ := G.alpha_exists_of_bound O 4 cap
      exact mn.2.2.2 O on os (by omega) ⟨a,ha,by omega⟩
    obtain ⟨I,io,hI,iL⟩ := ind_of_not_bound G notfour
    have iS : I⊆S := List.Subset.trans io os
    have antib (x : V) (hx : x∈I) : x∉B := (mem_diff.mp (io hx)).2
    have cross := G.cross_le_of_deg I B 2 (fun x hx=>contact x (iS hx) (antib x hx))
    rw [iL] at cross
    have zdis (x : V) (hx : x∈B) : x∉I := fun hy => antib x hy hx
    have available := EG617R14F41.outside_shore_lower G zdis
    have pos : 0<(G.outside B I).length := by rw [bl] at available; omega
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
    obtain ⟨hxB,hxN,hxI⟩ := G.outside_mem.mp hx
    have ind := G.ind_cons hI hxN (fun y hy => (G.symm x y).trans (hxI y hy))
    have ss : x::I⊆S := fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ bs hxB) (fun h => iS h)
    have impossible := mn.2.1.1 (x::I) ss ind
    simp [iL] at impossible

end EG617R11
#print axioms EG617R11.r56_k1

