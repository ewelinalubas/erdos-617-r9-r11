import R7_LightEdge
namespace EG617R7Light
open List EG617Core EG617Local

section
variable {V : Type} [DecidableEq V] (G : Graph V)

def complement : Graph V where
  adj u v := decide (u≠v) && !(G.adj u v)
  symm u v := by
    by_cases h : u=v
    · subst v; rfl
    · simp [h, Ne.symm h,G.symm u v]
  loopless u := by simp

theorem filter_len_or_le {V : Type} (P Q : V→Bool) (L : List V) :
    (L.filter (fun v => P v || Q v)).length≤(L.filter P).length+(L.filter Q).length := by
  induction L with
  | nil => simp
  | cons v L ih =>
    cases hp : P v <;> cases hq : Q v <;> simp [hp,hq] <;> omega

theorem outside_pair_count (W : List V) {v w : V} (hv : v∉W) (hw : w∉W) :
    W.length ≤ (G.outside W [v,w]).length+(G.deg W v+G.deg W w) := by
  let P := fun u => G.adj v u || G.adj w u
  have he : G.outside W [v,w]=W.filter (fun u => !(P u)) := by
    unfold Graph.outside
    apply List.filter_congr
    intro u hu
    have h1 : v≠u := fun h => hv (h ▸ hu)
    have h2 : w≠u := fun h => hw (h ▸ hu)
    simp [P,Ne.symm h1,Ne.symm h2]
  have h := (List.filter_append_perm P W).length_eq
  rw [List.length_append,← he] at h
  have hle := filter_len_or_le (G.adj v) (G.adj w) W
  change (W.filter P).length≤G.deg W v+G.deg W w at hle
  omega

theorem weighted_pair_cover (F N W : List V) (z : V→Nat)
    (hN : N⊆F) (hW : W⊆F) (hd : ∀ v∈N,v∉W)
    (hn : N.Nodup) (hL : N.length=7) (hBnd : G.Bound F 4)
    (hM : (complement G).Bound N 5) {B m : Nat}
    (hB : B=8 ∨ B=9) (hm : 6≤m) (hz : (N.map z).sum + m≤B)
    (he : (complement G).edges2 N=2*(m:Int))
    (hdegree : ∀ y∈N,G.deg W y≤(complement G).deg N y+z y) :
    ∃ U : List V, U<+W ∧ G.Bound U 2 ∧ W.length≤U.length+(B-2) := by
  obtain ⟨v,hv,w,hw,ha,hle⟩ :=
    weighted_light_edge (complement G) N z hn hL hM hB hm hz he
  change (decide (v≠w) && !(G.adj v w))=true at ha
  have ⟨ha1,ha2⟩ := Bool.and_eq_true_iff.mp ha
  have hne : v≠w := of_decide_eq_true ha1
  have hno : G.adj v w=false := by cases h : G.adj v w <;> simp_all
  let U := G.outside W [v,w]
  have hsub : U⊆W := fun _ h => (G.outside_mem.mp h).1
  have hsub' : U⊆G.outside F [v,w] := by
    intro x hx
    obtain ⟨hxW,hxI,hxAdj⟩ := G.outside_mem.mp hx
    exact G.outside_mem.mpr ⟨hW hxW,hxI,hxAdj⟩
  have hpair : [v,w]⊆F := by simpa using And.intro (hN hv) (hN hw)
  have hU : G.Bound U 2 := G.bound_mono
    (show G.Bound (G.outside F [v,w]) 2 from
      G.outside_bound hBnd (ind_pair G hne hno) hpair) hsub'
  have hu := outside_pair_count G W (hd v hv) (hd w hw)
  change W.length≤U.length+(G.deg W v+G.deg W w) at hu
  have hvd := hdegree v hv
  have hwd := hdegree w hw
  exact ⟨U,List.filter_sublist ..,hU,by omega⟩

end
#print axioms weighted_pair_cover
end EG617R7Light
