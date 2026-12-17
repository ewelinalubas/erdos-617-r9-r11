import R7_LightFinite
namespace EG617R7Light
open List EG617Core EG617R12Profiles
theorem filter_len_mono {V : Type} (P Q : V→Bool) (L : List V)
    (h : ∀ v∈L, P v=true → Q v=true) :
    (L.filter P).length≤(L.filter Q).length := by
  induction L with
  | nil => simp
  | cons v L ih =>
    have ht := ih (fun w hw => h w (by simp [hw]))
    cases hp : P v <;> cases hq : Q v
    · simpa [List.filter_cons,hp,hq] using ht
    · simp [hp,hq]; omega
    · have hbad := h v (by simp) hp
      simp [hq] at hbad
    · simpa [List.filter_cons,hp,hq] using ht

section Graph
variable {V : Type} [DecidableEq V] (G : Graph V)

theorem graph_light_of_cap (S : List V) (z : V→Nat)
    (hL : S.length=7) {B m : Nat} (hB : B=8 ∨ B=9)
    (hm : 6≤m) (hz : (S.map z).sum + m≤B) (he : G.edges2 S=2*(m:Int))
    (hmax : ∀ v∈S,G.deg S v<m) :
    ∃ v∈S, ∃ w∈S, G.adj v w=true ∧ G.deg S v+z v+(G.deg S w+z w)≤B-2 := by
  let d := G.deg S
  let f : V→Entry := fun v => (d v,z v)
  let T := S.mergeSort (fun a b => decide (d b≤d a))
  let R := T.map f
  have hp : T~S := List.mergeSort_perm _ _
  have hs : T.Pairwise (fun a b => d b≤d a) := by
    have hh := List.pairwise_mergeSort (le:=fun a b => decide (d b≤d a))
      (fun a b c ha hb => by simp at ha hb ⊢; omega)
      (fun a b => by simp; omega) S
    simpa [T] using hh
  have hsR : R.Pairwise (fun a b => deg b≤deg a) := List.pairwise_map.mpr hs
  have hR : R.length=7 := by simpa [R] using hp.length_eq.trans hL
  have hc : ∀ v∈T,G.deg S v≤min 6 (m-1) := by
    intro v hv
    have hvS := hp.subset hv
    have h1 := G.deg_lt_size hvS
    have h2 := hmax v hvS
    omega
  have hcR : ∀ q∈R,deg q≤min 6 (m-1) := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact hc v hv
  have hNat (L : List V) :
      ((L.map d).sum : Int)=(L.map (fun v => (d v : Int))).sum := by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  have hsum : (R.map deg).sum=2*m := by
    have hh := G.cross_perm_left hp S
    change (T.map (fun v => (d v : Int))).sum = G.edges2 S at hh
    rw [← hNat,he] at hh
    simp only [R,List.map_map]
    change (T.map d).sum=2*m
    omega
  have hweight : (R.map mass).sum≤B-m := by
    have hh := sum_preserved (hp.map z)
    simp only [R,List.map_map]
    change (T.map z).sum≤B-m
    omega
  have hmem := mem_profiles hsum hweight hcR hsR
  rw [hR] at hmem
  have ht := finite_light_table B m hB hm (by omega)
  rw [List.any_eq_false] at ht
  classical
  apply Classical.byContradiction
  intro hno
  have hyes : consistent B R=true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    apply decide_eq_true
    let P := G.adj v
    let Q := fun w => decide (B-1≤score (f v)+score (f w))
    let U := T.erase v
    have hup : v::U~T := (List.perm_cons_erase hv).symm
    have hu : U⊆T := List.erase_sublist.subset
    have hvS := hp.subset hv
    have hfilter := filter_len_mono P Q U (fun w hw ha => by
      apply decide_eq_true
      have hwS := hp.subset (hu hw)
      have hh : ¬(d v+z v+(d w+z w)≤B-2) :=
        fun he' => hno ⟨v,hvS,w,hwS,ha,he'⟩
      change B-1≤d v+z v+(d w+z w)
      omega)
    have hP : (T.filter P).length=(U.filter P).length := by
      have h := (hup.filter P).length_eq
      simpa [P,G.loopless] using h.symm
    have hQ : (T.filter Q).length=(U.filter Q).length+
        (if B-1≤2*score (f v) then 1 else 0) := by
      have h := (hup.filter Q).length_eq
      have heq : score (f v)+score (f v)=2*score (f v) := by omega
      by_cases hcase : B-1≤2*score (f v)
      · have hvQ : Q v=true := by unfold Q; rw [heq]; exact decide_eq_true hcase
        rw [List.filter_cons] at h
        simp only [hvQ,ite_true,List.length_cons] at h
        rw [ite_eq_left hcase]
        omega
      · have hvQ : Q v=false := by unfold Q; rw [heq]; exact decide_eq_false hcase
        rw [List.filter_cons] at h
        simp only [hvQ,Bool.false_eq_true,ite_false] at h
        rw [ite_eq_right hcase]
        omega
    have hd : d v=(T.filter P).length := ((hp.filter P).length_eq).symm
    change d v≤((R.filter _).length)-_
    rw [List.filter_map,List.length_map]
    change d v≤(T.filter Q).length-_
    rw [hd,hP,hQ]
    omega
  exact ht R hmem hyes


omit [DecidableEq V] in
theorem degree_sum_bound_with_split (S U : List V) (x : V)
    (hp : x::U~S) :
    G.edges2 S=2*(G.deg S x : Int)+G.edges2 U := by
  have hd : G.deg (x::U) x=G.deg S x := (hp.filter (G.adj x)).length_eq
  have hU : G.deg (x::U) x=G.deg U x := by simp [Graph.deg,G.loopless]
  rw [← G.edges2_perm hp]
  change G.cross (x::U) (x::U)=_
  rw [G.cross_cons,hd]
  rw [show x::U=[x]++U from rfl, G.cross_append_right, G.deg_singleton]
  change (G.deg S x : Int)+(G.deg U x+G.edges2 U)=_
  rw [← hU,hd]
  omega

theorem degree_lt_edges_of_independence (S : List V) (hn : S.Nodup)
    (hL : S.length=7) (hBnd : G.Bound S 5)
    {m : Nat} (he : G.edges2 S=2*(m:Int)) :
    ∀ x∈S,G.deg S x<m := by
  intro x hx
  let U := S.erase x
  have hp : x::U~S := (List.perm_cons_erase hx).symm
  have hE := degree_sum_bound_with_split G S U x hp
  have hnn := G.cross_nonneg U U
  change 0≤G.edges2 U at hnn
  by_cases hh : G.deg S x<m
  · exact hh
  have hz : G.edges2 U=0 := by omega
  have hi : G.Ind U := by
    refine ⟨List.erase_sublist.nodup hn, ?_⟩
    intro v hv w hw
    cases h : G.adj v w
    · rfl
    · have hpos : 0 < G.deg U v := List.length_pos_iff_exists_mem.mpr
        ⟨w,List.mem_filter.mpr ⟨hw,h⟩⟩
      have hsum := G.cross_perm_left (List.perm_cons_erase hv).symm U
      rw [G.cross_cons] at hsum
      change (G.deg U v : Int)+G.cross (U.erase v) U=G.edges2 U at hsum
      have h0 := G.cross_nonneg (U.erase v) U
      omega
  have hsize := hBnd U List.erase_sublist.subset hi
  have hl := hp.length_eq
  rw [List.length_cons,hL] at hl
  omega

theorem weighted_light_edge (S : List V) (z : V→Nat) (hn : S.Nodup)
    (hL : S.length=7) (hBnd : G.Bound S 5) {B m : Nat}
    (hB : B=8 ∨ B=9) (hm : 6≤m) (hz : (S.map z).sum + m≤B)
    (he : G.edges2 S=2*(m:Int)) :
    ∃ v∈S, ∃ w∈S, G.adj v w=true ∧ G.deg S v+z v+(G.deg S w+z w)≤B-2 :=
  graph_light_of_cap G S z hL hB hm hz he (degree_lt_edges_of_independence G S hn hL hBnd he)

end Graph
#print axioms graph_light_of_cap
#print axioms weighted_light_edge
end EG617R7Light
