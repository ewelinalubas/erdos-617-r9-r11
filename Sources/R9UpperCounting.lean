import R9UpperFrame

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def regmiss (G : Graph V) (S U : List V) (h : V) : List V :=
  U.filter (fun y=>decide (weight G S y=0) && !G.adj h y)

theorem regmiss_mem {G : Graph V} {S U : List V} {h y : V} :
    y∈regmiss G S U h ↔ y∈U ∧ weight G S y=0 ∧ G.adj h y=false := by
  simp [regmiss]

theorem regmiss_lower (G : Graph V) (S U : List V) (h : V) :
    U.length≤(regmiss G S U h).length+charge (weight G S) U+G.deg U h := by
  induction U with
  | nil => simp [regmiss,charge,Graph.deg]
  | cons a U ih =>
    by_cases zero : weight G S a=0 <;> cases ad : G.adj h a <;>
      simp only [regmiss,charge,Graph.deg,List.filter_cons,List.length_cons,List.map_cons,List.sum_cons,
        zero,ad,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false] at ih ⊢ <;> omega

theorem filter_removes_bound (p : V → Bool) (R U : List V) (sr : R⊆U) (rn : R.Nodup) :
    R.length≤(R.filter (fun v=>!p v)).length+(U.filter p).length := by
  have E := (List.filter_append_perm p R).length_eq
  rw [List.length_append] at E
  have K : (R.filter p).length≤(U.filter p).length := by
    apply ((List.filter_sublist ..).nodup rn).length_le_of_subset
    intro v hv
    exact List.mem_filter.mpr ⟨sr (List.mem_filter.mp hv).1,(List.mem_filter.mp hv).2⟩
  omega

theorem regmiss_lower_two (G : Graph V) (S U : List V) (h z : V) (un : U.Nodup) :
    U.length≤((regmiss G S U h).filter (fun v=>!G.adj z v)).length+
        charge (weight G S) U+G.deg U h+G.deg U z := by
  have K := regmiss_lower G S U h
  have L := filter_removes_bound (G.adj z) (regmiss G S U h) U
    (fun _ x=>(regmiss_mem.mp x).1) ((List.filter_sublist ..).nodup un)
  change _≤_+G.deg U z at L
  omega

theorem disjoint_degrees (G : Graph V) {S T U : List V} (tn : T.Nodup) (un : U.Nodup)
    (ts : T⊆S) (us : U⊆S) (dis : ∀ x∈U,x∉T) (v : V) :
    G.deg T v+G.deg U v≤G.deg S v := by
  have K := degree_mono G (A:=T++U)
    (List.nodup_append.mpr ⟨tn,un,fun x hx y hy d=>dis y hy (d ▸ hx)⟩)
    (fun _ h=>(List.mem_append.mp h).elim (fun h=>ts h) (fun h=>us h)) v
  rwa [G.deg_append] at K

theorem clique_misses_length (G : Graph V) (h : V) {A : List V} (a8 : A.length=8) :
    (A.filter (fun x=>!G.adj h x)).length+G.deg A h=8 := by
  have E := (List.filter_append_perm (G.adj h) A).length_eq
  rw [List.length_append,a8] at E
  change G.deg A h+_ =8 at E
  omega

theorem exterior_degree_all (G : Graph V) {S A T : List V} {v : V}
    (aS : A⊆S) (tS : T⊆S) (tn : T.Nodup) (ac : Clique G A) (a8 : A.length=8)
    (dis : ∀ x∈T,x∉A) (vA : v∈A) (hall : ∀ y∈T,G.adj y v=true) :
    T.length≤2+weight G S v := by
  have E := exterior_capacity G aS tS tn ac a8 dis vA
  unfold Graph.deg at E
  rw [List.filter_eq_self.mpr (fun x hx=>(G.symm _ _).trans (hall x hx))] at E
  exact E

theorem no_unique_heavy_arith (a eh sw ew Y : Nat)
    (aa : 6≤a) (bud : eh+sw+ew≤6)
    (lower : a+7≤Y+eh+sw) (upper : Y≤2+ew) : False := by omega

theorem no_exceptional_switch_arith (a q eh ez sw ew Y : Nat)
    (aa : 6≤a) (qq : 6≤q) (bud : eh+ez+sw+ew≤6)
    (lower : a+q≤Y+3+eh+ez+sw) (upper : Y≤2+ew) : False := by omega

theorem no_two_heavy_arith (p q d e k e' : Nat) (pq : 12≤p+q)
    (k12 : 12≤k) (c : p+q+d≤9+e) (c' : k≤9+e') (b : e+e'≤6) :
    p=6 ∨ q=6 ∨ d=0 := by omega

end EG617R9Upper
#print axioms EG617R9Upper.no_unique_heavy_arith
#print axioms EG617R9Upper.no_exceptional_switch_arith

