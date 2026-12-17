import R8_Floor23Complete
/-
  r=8: sharpen the R24 reduction in the full-color setting. The initial
  43..50 range and public certificate inventory are in Robert Sneiderman,
  r7-r8/main.tex, equation r8-p324. The full-color lower bound 49 uses
  all seven other colors, not only the target color's nine-set cap.
-/

namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light

section
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem cross_compare_on_rows (T N W : List V) (M : Graph V)
    (h : ∀ a∈T,M.deg N a≤L.deg W a) : M.cross T N≤L.cross T W := by
  induction T with
  | nil => exact Int.le_refl 0
  | cons a T ih =>
    rw [M.cross_cons,L.cross_cons]
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    omega

theorem subset_cross_budget (N W J : List V) (M : Graph V)
    (hn : N.Nodup) (hJn : J.Nodup) (hJ : J⊆N)
    (h : ∀ a∈N,M.deg N a≤L.deg W a) :
    M.edges2 N + 2*L.cross J W ≤ 2*L.cross N W + M.edges2 J := by
  let R := N.filter (fun v => !J.contains v)
  have hp : R++J~N := Graph.subset_perm N J hn hJn hJ
  have hc := M.edges2_perm hp
  rw [cross_split] at hc
  change M.edges2 R+M.edges2 J+2*M.cross R J=M.edges2 N at hc
  have hd := M.cross_perm_left hp R
  rw [M.cross_append_left,M.cross_sym J R,M.cross_sym N R] at hd
  change M.edges2 R+M.cross R J=M.cross R N at hd
  have hh := cross_compare_on_rows L R N W M
    (fun a ha => h a (List.mem_filter.mp ha).1)
  have hg := L.cross_perm_left hp W
  rw [L.cross_append_left] at hg
  have hR : 0≤M.edges2 R := M.cross_nonneg R R
  omega

theorem shell_outside_budget (S W J : List V)
    (hWS : W⊆S) (hJS : J⊆S) (hDis : ∀ w∈W,w∉J) (hi : L.Ind J)
    (hb : L.Bound S 3) :
    L.Bound (L.outside W J) (3-J.length) ∧
    (W.length : Int)≤((L.outside W J).length : Int)+L.cross J W := by
  let P := fun u => J.any (fun v => L.adj v u)
  have he : L.outside W J=W.filter (fun u => !(P u)) := by
    unfold Graph.outside
    apply List.filter_congr
    intro w hw
    simp [P,hDis w hw]
  have h' := (List.filter_append_perm P W).length_eq
  rw [List.length_append,← he] at h'
  have hc := count_dominated_le_cross L W J
  change ((W.filter P).length : Int)≤L.cross J W at hc
  have hsub : L.outside W J⊆L.outside S J := by
    intro v hv
    obtain ⟨hvW,hvJ,hvA⟩ := L.outside_mem.mp hv
    exact L.outside_mem.mpr ⟨hWS hvW,hvJ,hvA⟩
  exact ⟨L.bound_mono (L.outside_bound hb hi hJS) hsub,by omega⟩

omit [DecidableEq V] in
theorem cross_on_triangle_cover (W J : List V) (U : List V)
    (hW : W.length=15) (hb : L.Bound U 0)
    (h : (W.length : Int)≤(U.length : Int)+L.cross J W) :
    15≤L.cross J W := by
  have hl : U.length=0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hp
    have hh := hb [x] (by simpa using hx) (L.ind_single x)
    simp at hh
  omega

omit [DecidableEq V] in
theorem edge4_le_of_two_edges {N : List V} (ht : EG617R7Light.TriangleFreeOn L N)
    {a b c d : V} (ha : a∈N) (hb : b∈N) (hc : c∈N) (hd : d∈N)
    (hab : L.adj a b=true) (hcd : L.adj c d=true) :
    L.edges2 [a,b,c,d]≤8 := by
  have hba := (L.symm b a).trans hab
  have hdc := (L.symm d c).trans hcd
  have h1 : L.edges2 [a,b]=2 := by
    change L.cross [a,b] [a,b]=2
    simp [L.cross_cons,L.cross_nil_left,Graph.deg,L.loopless,hab,hba]
  have h2 : L.edges2 [c,d]=2 := by
    change L.cross [c,d] [c,d]=2
    simp [L.cross_cons,L.cross_nil_left,Graph.deg,L.loopless,hcd,hdc]
  have hshort (x : V) (hx : x∈N) : L.deg [a,b] x≤1 := by
    cases haa : L.adj x a <;> cases hbb : L.adj x b <;> simp [Graph.deg,haa,hbb]
    have h := ht x hx a ha b hb haa hbb
    rw [hab] at h
    contradiction
  have hh := L.cross_le_of_deg [c,d] [a,b] 1 (fun x hx => hshort x (by
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hc
    · have h : x=d := by simpa using hx
      exact h ▸ hd))
  rw [L.cross_sym [c,d] [a,b]] at hh
  change L.cross [a,b] [c,d]≤2 at hh
  have he := cross_split L [a,b] [c,d]
  change L.edges2 [a,b,c,d]=L.edges2 [a,b]+L.edges2 [c,d]+2*L.cross [a,b] [c,d] at he
  omega

omit [DecidableEq V] in
theorem trianglefree_of_no_clique_three {N : List V}
    (hNo : ∀ J : List V,J⊆N → Clique L J → J.length=3 → False) :
    EG617R7Light.TriangleFreeOn L N := by
  intro a ha b hb c hc hab hac
  cases hbc : L.adj b c with
  | false => rfl
  | true =>
    have hneab : a≠b := by intro h; rw [h,L.loopless] at hab; contradiction
    have hneac : a≠c := by intro h; rw [h,L.loopless] at hac; contradiction
    have hnebc : b≠c := by intro h; rw [h,L.loopless] at hbc; contradiction
    have hba := (L.symm b a).trans hab
    have hca := (L.symm c a).trans hac
    have hcb := (L.symm c b).trans hbc
    have hj : [a,b,c]⊆N := by simpa using And.intro ha (And.intro hb hc)
    have hcl : Clique L [a,b,c] := by
      refine ⟨by simp [hneab,hneac,hnebc],?_⟩
      intro u hu v hv huv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
      all_goals first | exact False.elim (huv rfl) | assumption
    exact False.elim (hNo [a,b,c] hj hcl rfl)

theorem disjoint_edges_of_trianglefree_shell {N : List V} (hn : N.Nodup)
    (hNL : N.length=8) (hb : L.Bound N 6) (ht : EG617R7Light.TriangleFreeOn L N) :
    ∃ a∈N,∃ b∈N,∃ c∈N,∃ d∈N,
      [a,b,c,d].Nodup ∧ L.adj a b=true ∧ L.adj c d=true := by
  have hEdge : ∃ a∈N,∃ b∈N,L.adj a b=true := by
    apply Classical.byContradiction
    intro hnE
    have hi : L.Ind N := ⟨hn,fun a ha b hb' => by
      cases h : L.adj a b
      · rfl
      · exact False.elim (hnE ⟨a,ha,b,hb',h⟩)⟩
    have h := hb N (fun _ hv => hv) hi
    omega
  obtain ⟨a,ha,b,hb',hab⟩ := hEdge
  have habNE : a≠b := by intro h; rw [h,L.loopless] at hab; contradiction
  apply Classical.byContradiction
  intro hNo
  have meet {u v : V} (hu : u∈N) (hv : v∈N) (he : L.adj u v=true) :
      u=a ∨ u=b ∨ v=a ∨ v=b := by
    have huv : u≠v := by intro h; rw [h,L.loopless] at he; contradiction
    by_cases h : u=a ∨ u=b ∨ v=a ∨ v=b
    · exact h
    · have h' : u≠a ∧ u≠b ∧ v≠a ∧ v≠b := by simpa using h
      have hnd : [a,b,u,v].Nodup := by simp [habNE,Ne.symm h'.1,Ne.symm h'.2.1,Ne.symm h'.2.2.1,Ne.symm h'.2.2.2,huv]
      exact False.elim (hNo ⟨a,ha,b,hb',u,hu,v,hv,hnd,hab,he⟩)
  have impossible_erase (x : V) (hx : x∈N)
      (hxA : ∀ u∈N,∀ v∈N,L.adj u v=true → u=x ∨ v=x) : False := by
    let T := N.erase x
    have hsub : T<+N := List.erase_sublist
    have hi : L.Ind T := ⟨hsub.nodup hn,fun u hu v hv => by
      cases hab' : L.adj u v
      · rfl
      · have hm := hxA u (hsub.subset hu) v (hsub.subset hv) hab'
        exact False.elim (hm.elim
          (fun h => hn.not_mem_erase (h ▸ hu)) (fun h => hn.not_mem_erase (h ▸ hv)))⟩
    have hl := hb T hsub.subset hi
    have hh := List.length_erase_of_mem hx
    change T.length=N.length-1 at hh
    omega
  by_cases hac : ∃ c∈N,c≠b ∧ L.adj a c=true
  · obtain ⟨c,hc,hcb,hac⟩ := hac
    have hca : c≠a := by intro h; rw [h,L.loopless] at hac; contradiction
    have block (d : V) (hd : d∈N) (hda : d≠a) : L.adj b d=false := by
      cases hbd : L.adj b d
      · rfl
      · have hdc : d≠c := by
          intro h
          have hh := ht a ha b hb' c hc hab hac
          rw [h] at hbd
          rw [hh] at hbd
          contradiction
        have hdb : d≠b := by intro hh; rw [hh,L.loopless] at hbd; contradiction
        have hnd : [a,c,b,d].Nodup := by
          simp [Ne.symm hca,habNE,Ne.symm hda,hcb,Ne.symm hdc,Ne.symm hdb]
        exact False.elim (hNo ⟨a,ha,c,hc,b,hb',d,hd,hnd,hac,hbd⟩)
    apply impossible_erase a ha
    intro u hu v hv he
    rcases meet hu hv he with h|h|h|h
    · exact Or.inl h
    · subst u
      by_cases hv' : v=a
      · exact Or.inr hv'
      · rw [block v hv hv'] at he
        contradiction
    · exact Or.inr h
    · subst v
      by_cases hu' : u=a
      · exact Or.inl hu'
      · rw [L.symm u b,block u hu hu'] at he
        contradiction
  · apply impossible_erase b hb'
    intro u hu v hv he
    rcases meet hu hv he with h|h|h|h
    · subst u
      by_cases hv' : v=b
      · exact Or.inr hv'
      · exact False.elim (hac ⟨v,hv,hv',he⟩)
    · exact Or.inl h
    · subst v
      by_cases hu' : u=b
      · exact Or.inl hu'
      · exact False.elim (hac ⟨u,hu,hu',(L.symm a u).trans he⟩)
    · exact Or.inr h

theorem ind_of_complement_clique {J : List V} (h : Clique (complement L) J) :
    L.Ind J := by
  refine ⟨h.1,?_⟩
  intro u hu v hv
  by_cases h' : u=v
  · rw [h',L.loopless]
  · exact ((complement_true_iff L u v).mp (h.2 u hu v hv h')).2

omit [DecidableEq V] in
theorem bound_one_implies_at_most_seven {U : List V} (hn : U.Nodup) (hb : L.Bound U 1)
    (hNo : ∀ Q : List V,Q⊆U → Clique L Q → Q.length=8 → False) : U.length≤7 := by
  apply Classical.byContradiction
  intro h
  let T := U.take 8
  have ht : T<+U := List.take_sublist ..
  have hl : T.length=8 := by simp [T,List.length_take,Nat.min_eq_left (show 8≤U.length by omega)]
  have hc : Clique L T := by
    refine ⟨ht.nodup hn,?_⟩
    intro u hu v hv huv
    cases hh : L.adj u v
    · have h' := hb [u,v] (by simpa using And.intro (ht.subset hu) (ht.subset hv))
        (ind_pair L huv hh)
      simp at h'
    · rfl
  exact hNo T ht.subset hc hl

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem floor24_core_at_least48 (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=24)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False)
    (he : (colorGraph c hs i).edges2 S≤210) :
    ∃ x∈S, (colorGraph c hs i).deg S x=8 ∧
      let L := G
      let N := S.filter (L.adj x)
      let W := L.outside S [x]
      let M := complement L
      W.length=15 ∧ L.Bound W 2 ∧
      96≤M.edges2 W ∧ M.edges2 W≤100 ∧
      14≤M.edges2 N ∧ M.edges2 N≤M.edges2 W-72 ∧
      (∀ y∈N,M.deg N y≤L.deg W y) ∧
      M.edges2 N≤L.cross N W ∧ 2*L.cross N W≤M.edges2 W+M.edges2 N-72 := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,h8,hWL,hWb,_,hWu,hNlo,hNhi,hdeg,hcross,hbud⟩ :=
    floor24_boundary hs hb i S hn hS h3 hNo he
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  change M.edges2 W≤100 at hWu
  change 2*L.cross N W≤M.edges2 W+M.edges2 N-72 at hbud
  have hNdW (a : Fin 65) (ha : a∈N) : a∉W := by
    intro haw
    have h := (L.outside_mem.mp haw).2.2 x (by simp)
    rw [(List.mem_filter.mp ha).2] at h
    contradiction
  have hM6 := no_eight_clique_bounds_neigh_complement L hx hNo
  change M.Bound N 6 at hM6
  have h8N : N.length=8 := h8
  have h15W : W.length=15 := hWL
  have pair {a b : Fin 65} (ha : a∈N) (hb' : b∈N) (hab : M.adj a b=true) :
      8≤L.cross [a,b] W := by
    obtain ⟨hB,h⟩ := nonedge_rows_cover L S N W hNS hWS hNdW h3 ha hb' hab
    let U := L.outside W [a,b]
    have hUn : U.Nodup := (List.filter_sublist ..).nodup hWn
    have hUS : U⊆S := fun _ hu => hWS (L.outside_mem.mp hu).1
    have hl := bound_one_implies_at_most_seven L hUn hB
      (fun Q hQ => hNo Q (fun _ hv => hUS (hQ hv)))
    have hh : L.cross [a,b] W=(L.deg W a : Int)+L.deg W b := by
      simp [L.cross_cons,L.cross_nil_left]
    change W.length≤U.length+L.deg W a+L.deg W b at h
    rw [h15W] at h
    omega
  have hFinal : 96≤M.edges2 W := by
    by_cases hTri : ∃ J : List (Fin 65),J⊆N ∧ Clique M J ∧ J.length=3
    · obtain ⟨J,hJN,hJ,hJl⟩ := hTri
      have hJS : J⊆S := fun _ v => hNS (hJN v)
      obtain ⟨hU,hUc⟩ := shell_outside_budget L S W J hWS hJS
        (fun w hw hJw => hNdW w (hJN hJw) hw)
        (ind_of_complement_clique L hJ) h3
      rw [hJl] at hU
      have hbound : L.Bound (L.outside W J) 0 := hU
      have h15 := cross_on_triangle_cover L W J (L.outside W J) h15W hbound hUc
      have hJcap := M.cross_le_of_deg J J 2 (fun z hz => by
        have h := M.deg_lt_size hz
        omega)
      change M.edges2 J≤(J.length:Int)*2 at hJcap
      rw [hJl] at hJcap
      have hB := subset_cross_budget L N W J M hNn hJ.1 hJN hdeg
      omega
    · have hT := trianglefree_of_no_clique_three M (fun J hj hc hL => hTri ⟨J,hj,hc,hL⟩)
      obtain ⟨a,ha,b,hb1,d,hd,e,he',hJn,hab,hde⟩ :=
        disjoint_edges_of_trianglefree_shell M hNn h8N hM6 hT
      let J := [a,b,d,e]
      have hJN : J⊆N := by simpa [J] using And.intro ha (And.intro hb1 (And.intro hd he'))
      have hJcap := edge4_le_of_two_edges M hT ha hb1 hd he' hab hde
      change M.edges2 J≤8 at hJcap
      have hPair1 := pair ha hb1 hab
      have hPair2 := pair hd he' hde
      have hDJ := L.cross_append_left [a,b] [d,e] W
      change L.cross J W=L.cross [a,b] W+L.cross [d,e] W at hDJ
      have heB := subset_cross_budget L N W J M hNn hJn hJN hdeg
      omega
  exact ⟨x,hx,h8,hWL,hWb,hFinal,hWu,hNlo,hNhi,hdeg,hcross,hbud⟩

include hb in
theorem full_colour_complement15_edges_at_least49 (W : List (Fin 65))
    (hn : W.Nodup) (hW : W.length=15) :
    98≤(complement (colorGraph c hs i)).edges2 W := by
  let L := G
  have hc := colour_cap8 hs hb i W hn 1
  rw [hW] at hc
  change L.edges2 W≤210-7*(2*15-16) at hc
  have he := compl_edge_sum L hn hW
  change L.edges2 W+(complement L).edges2 W=210 at he
  change 98≤(complement L).edges2 W
  omega

include hb in
theorem floor24_incidence_conditions (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=24)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False)
    (he : (colorGraph c hs i).edges2 S≤210) :
    ∃ x∈S, (colorGraph c hs i).deg S x=8 ∧
      let L := G
      let N := S.filter (L.adj x)
      let W := L.outside S [x]
      let M := complement L
      W.length=15 ∧ 98≤M.edges2 W ∧ M.edges2 W≤100 ∧
      (∀ a∈N,∀ b∈N,M.adj a b=true → 8≤L.cross [a,b] W) ∧
      (∀ J : List (Fin 65),J⊆N → Clique M J → J.length=3 → 15≤L.cross J W) ∧
      (∀ b∈W,M.deg W b≤6+L.deg N b) ∧
      (∀ Q : List (Fin 65),Q⊆W → Q.Nodup → Q.length=9 → 14≤M.edges2 Q) ∧
      (∀ J : List (Fin 65),J⊆N → Clique M J → J.length≤3) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,h8,hWL,_,_,hWhi,_,_,_,_,_⟩ :=
    floor24_boundary hs hb i S hn hS h3 hNo he
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hNdW (a : Fin 65) (ha : a∈N) : a∉W := by
    intro haw
    have h := (L.outside_mem.mp haw).2.2 x (by simp)
    rw [(List.mem_filter.mp ha).2] at h
    contradiction
  change W.length=15 at hWL
  have hWlo := full_colour_complement15_edges_at_least49 hs hb i W hWn hWL
  refine ⟨x,hx,h8,hWL,hWlo,hWhi,?_,?_,?_,?_,?_⟩
  · intro a ha b hb' hab
    obtain ⟨hB,h⟩ := nonedge_rows_cover L S N W hNS hWS hNdW h3 ha hb' hab
    let U := L.outside W [a,b]
    have hUn : U.Nodup := (List.filter_sublist ..).nodup hWn
    have hUS : U⊆S := fun _ hu => hWS (L.outside_mem.mp hu).1
    have hl := bound_one_implies_at_most_seven L hUn hB
      (fun Q hQ => hNo Q (fun _ hv => hUS (hQ hv)))
    have hh : L.cross [a,b] W=(L.deg W a : Int)+L.deg W b := by
      simp [L.cross_cons,L.cross_nil_left]
    change W.length≤U.length+L.deg W a+L.deg W b at h
    rw [hWL] at h
    change 8≤L.cross [a,b] W
    omega
  · intro J hJN hj hJl
    have hJS : J⊆S := fun _ v => hNS (hJN v)
    obtain ⟨hU,hUc⟩ := shell_outside_budget L S W J hWS hJS
      (fun w hw hJw => hNdW w (hJN hJw) hw)
      (ind_of_complement_clique L hj) h3
    rw [hJl] at hU
    exact cross_on_triangle_cover L W J (L.outside W J) hWL hU hUc
  · intro b hbw
    change b∈W at hbw
    have hh := colour_bound_three_degree hs hb i S hn h3 hNo b (hWS hbw)
    change S.length≤L.deg S b+16 at hh
    rw [hS] at hh
    have he := ((closed_neigh_perm L hn hx).filter (L.adj b)).length_eq
    change L.deg (x::(N++W)) b=L.deg S b at he
    rw [show x::(N++W)=[x]++(N++W) from rfl,L.deg_append,L.deg_append] at he
    have hxB := (L.outside_mem.mp hbw).2.2 x (by simp)
    have hbx : L.adj b x=false := (L.symm _ _).trans hxB
    have h0 : L.deg [x] b=0 := by simp [Graph.deg,hbx]
    rw [h0] at he
    have hCompl := compl_degree_add L hWn hbw
    change L.deg W b+M.deg W b=W.length-1 at hCompl
    rw [hWL] at hCompl
    change M.deg W b≤6+L.deg N b
    omega
  · intro Q _ hQn hQl
    have hh := colour_cap9 hs hb i Q hQn hQl
    change L.edges2 Q≤58 at hh
    have hE := compl_edge_sum L hQn hQl
    change L.edges2 Q+M.edges2 Q=72 at hE
    change 14≤M.edges2 Q
    omega
  · intro J hJ hj
    exact h3 J (fun _ v => hNS (hJ v)) (ind_of_complement_clique L hj)

end Colour
#print axioms full_colour_complement15_edges_at_least49
#print axioms floor24_incidence_conditions
#print axioms floor24_core_at_least48
end EG617R8Terminal

