import R9_NoOrder27

namespace EG617R9Terminal
open List EG617Core EG617Local EG617R7Light EG617R8Terminal

section Geometry
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem core16_edges57_geometry {S : List V} (hn : S.Nodup) (hS : S.length=16)
    (ht : EG617R7Light.TriangleFreeOn L S) (h8 : L.Bound S 8) (he : 114≤L.edges2 S) :
    (∃ A B : List V,(A++B)~S ∧ A.length=8 ∧ B.length=8 ∧ L.Ind A ∧ L.Ind B) ∨
    (L.edges2 S=114 ∧ ∃ x∈S,∃ y∈S,L.adj x y=true ∧ L.deg S x+L.deg S y≤10) := by
  have hMax : ∀ a∈S,L.deg S a≤8 := fun a ha =>
    h8 _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn ht ha)
  have hDeg8 : ∃ a∈S,L.deg S a=8 := by
    apply Classical.byContradiction
    intro h
    have h7 : ∀ a∈S,L.deg S a≤7 := fun a ha => by
      have hh := hMax a ha
      by_cases hh' : L.deg S a=8
      · exact False.elim (h ⟨a,ha,hh'⟩)
      · omega
    have hh := L.cross_le_of_deg S S 7 h7
    rw [hS] at hh
    change L.edges2 S≤112 at hh
    omega
  obtain ⟨x,hx,hx8⟩ := hDeg8
  let A := S.filter (L.adj x)
  let R := S.filter (fun v => !L.adj x v)
  have hA8 : A.length=8 := hx8
  have hxY : ∃ y∈A,7≤L.deg S y := by
    apply Classical.byContradiction
    intro h
    have h6 : ∀ y∈A,L.deg S y≤6 := fun y hy => by
      by_cases hh : 7≤L.deg S y
      · exact False.elim (h ⟨y,hy,hh⟩)
      · omega
    have hPerm : A++R~S := List.filter_append_perm _ _
    have hl := hPerm.length_eq
    rw [List.length_append,hA8,hS] at hl
    have hcA := L.cross_le_of_deg A S 6 h6
    have hcR := L.cross_le_of_deg R S 8 (fun u hu => hMax u (List.mem_filter.mp hu).1)
    rw [hA8] at hcA
    have hR : R.length=8 := by omega
    rw [hR] at hcR
    have hc := L.cross_perm_left hPerm S
    rw [L.cross_append_left] at hc
    change L.cross A S+L.cross R S=L.edges2 S at hc
    omega
  obtain ⟨y,hy,hy7⟩ := hxY
  obtain ⟨hyS,hxy⟩ := List.mem_filter.mp hy
  let B := S.filter (L.adj y)
  have hB7 : 7≤B.length := hy7
  have hB8 : B.length≤8 := hMax y hyS
  have hAi := triangle_neigh_ind L hn ht hx
  have hBi := triangle_neigh_ind L hn ht hyS
  have hAS : A⊆S := (List.filter_sublist ..).subset
  have hBS : B⊆S := (List.filter_sublist ..).subset
  have hab : ∀ a∈A,∀ b∈B,a≠b := by
    intro a ha b hb' he
    subst b
    have q := ht x hx y hyS a (hAS ha) hxy (List.mem_filter.mp ha).2
    rw [(List.mem_filter.mp hb').2] at q
    contradiction
  have hAB : A++B⊆S := fun _ h => (List.mem_append.mp h).elim
    (fun h => hAS h) (fun h => hBS h)
  let D := S.filter (fun v => !(A++B).contains v)
  have hperm : D++(A++B)~S :=
    Graph.subset_perm S (A++B) hn (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  have hlen := hperm.length_eq
  rw [List.length_append,List.length_append,hS,hA8] at hlen
  by_cases hb8 : B.length=8
  · have hh : D=[] := List.length_eq_zero_iff.mp (by omega)
    rw [hh,List.nil_append] at hperm
    exact Or.inl ⟨A,B,hperm,hA8,hb8,hAi,hBi⟩
  have hb7 : B.length=7 := by omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (show D.length=1 by omega)
  have hp : z::(A++B)~S := by simpa [hz] using hperm
  have hzS : z∈S := hp.subset (List.mem_cons_self ..)
  have hzN : z∉A++B := (List.nodup_cons.mp (hp.symm.nodup hn)).1
  have hzA : z∉A := fun h => hzN (List.mem_append_left _ h)
  have hzB : z∉B := fun h => hzN (List.mem_append_right _ h)
  have hp1 : 1≤L.deg A z := by
    obtain ⟨u,hu,hu'⟩ := no_independent_extension_hits L h8 hzS hzA hAS hAi hA8
    exact List.length_pos_iff_exists_mem.mpr ⟨u,List.mem_filter.mpr ⟨hu,hu'⟩⟩
  by_cases h : L.deg B z=0
  · left
    have hZ : ∀ b∈B,L.adj z b=false := by
      intro b hb'
      cases hh : L.adj z b
      · rfl
      · have hpos : 0<L.deg B z := List.length_pos_iff_exists_mem.mpr
          ⟨b,List.mem_filter.mpr ⟨hb',hh⟩⟩
        omega
    have hp' : A++(z::B)~S := by
      have e : [z]++(A++B)~A++([z]++B) := List.perm_append_comm_assoc _ _ _
      exact e.symm.trans hp
    exact ⟨A,z::B,hp',hA8,by simp [hb7],hAi,L.ind_cons hBi hzB hZ⟩
  · right
    let X := A.filter (L.adj z)
    let Y := B.filter (L.adj z)
    have hXn : X.Nodup := (List.filter_sublist ..).nodup hAi.1
    have hYn : Y.Nodup := (List.filter_sublist ..).nodup hBi.1
    have hXA : X⊆A := (List.filter_sublist ..).subset
    have hYB : Y⊆B := (List.filter_sublist ..).subset
    have hh := two_missing_rectangles L A B X Y [] [] hAi.1 hXn hYn
      List.nodup_nil List.nodup_nil hXA hYB (by simp) (by simp) (by simp)
      (fun a ha b hb => ht z hzS a (hAS (hXA ha)) b (hBS (hYB hb))
        (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2) (by simp)
    simp only [List.length_nil,Int.natCast_zero,Int.zero_mul,Int.add_zero,hA8,hb7] at hh
    change (L.deg A z:Int)*L.deg B z≤56-L.cross A B at hh
    have hc := degree_sum_bound_with_split L (z::(A++B)) (A++B) z (List.Perm.refl _)
    have hzz : L.deg (z::(A++B)) z=L.deg (A++B) z := by simp [Graph.deg,L.loopless]
    rw [hzz,L.deg_append,cross_split,ind_edges_zero L hAi,ind_edges_zero L hBi] at hc
    have hE := L.edges2_perm hp
    have hprod := Int.mul_nonneg (show 0≤(L.deg A z:Int)-1 by omega)
      (show 0≤(L.deg B z:Int)-1 by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at hprod
    have h114 : L.edges2 S=114 := by omega
    refine ⟨h114,?_⟩
    have hOne : L.deg A z=1 ∨ L.deg B z=1 := by
      by_cases ha : L.deg A z=1
      · exact Or.inl ha
      · by_cases hb : L.deg B z=1
        · exact Or.inr hb
        · have hh1 := Int.mul_pos (show 0<(L.deg A z:Int)-1 by omega)
              (show 0<(L.deg B z:Int)-1 by omega)
          simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at hh1
          omega
    have hzDeg : L.deg S z=L.deg A z+L.deg B z := by
      have hh := (hp.filter (L.adj z)).length_eq
      change L.deg (z::(A++B)) z=L.deg S z at hh
      rw [hzz,L.deg_append] at hh
      exact hh.symm
    have dA (u : V) (hu : u∈A) : L.deg A u=0 := by
      change (A.filter (L.adj u)).length=0
      exact List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun v hv hh => by
        rw [hAi.2 u hu v hv] at hh
        contradiction))
    have dB (u : V) (hu : u∈B) : L.deg B u=0 := by
      change (B.filter (L.adj u)).length=0
      exact List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun v hv hh => by
        rw [hBi.2 u hu v hv] at hh
        contradiction))
    have hpartition (u : V) (hu : L.adj z u=true) :
        L.deg S u=1+L.deg A u+L.deg B u := by
      have hh := (hp.filter (L.adj u)).length_eq
      change (List.filter (L.adj u) (z::(A++B))).length=L.deg S u at hh
      have huz := (L.symm u z).trans hu
      simp only [List.filter_cons,huz,ite_true,List.length_cons] at hh
      change L.deg (A++B) u+1=L.deg S u at hh
      rw [L.deg_append] at hh
      omega
    rcases hOne with hA1|hB1
    · obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (show 0<X.length by change 0<L.deg A z; omega)
      obtain ⟨huA,hzu⟩ := List.mem_filter.mp hu
      have hbound : L.deg B z+L.deg B u≤B.length := by
        have hsub : B.filter (L.adj u) ⊆ B.filter (fun v => !L.adj z v) := by
          intro v hv
          obtain ⟨hvB,huv⟩ := List.mem_filter.mp hv
          have hh := ht u (hAS huA) z hzS v (hBS hvB) ((L.symm u z).trans hzu) huv
          exact List.mem_filter.mpr ⟨hvB,by simp [hh]⟩
        have hh := ((List.filter_sublist ..).nodup hBi.1).length_le_of_subset hsub
        have hl := (List.filter_append_perm (L.adj z) B).length_eq
        rw [List.length_append] at hl
        change L.deg B u≤_ at hh
        change L.deg B z+_=B.length at hl
        omega
      have huDeg := hpartition u hzu
      rw [dA u huA] at huDeg
      exact ⟨z,hzS,u,hAS huA,hzu,by omega⟩
    · obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (show 0<Y.length by change 0<L.deg B z; omega)
      obtain ⟨huB,hzu⟩ := List.mem_filter.mp hu
      have hbound : L.deg A z+L.deg A u≤A.length := by
        have hsub : A.filter (L.adj u) ⊆ A.filter (fun v => !L.adj z v) := by
          intro v hv
          obtain ⟨hvA,huv⟩ := List.mem_filter.mp hv
          have hh := ht u (hBS huB) z hzS v (hAS hvA) ((L.symm u z).trans hzu) huv
          exact List.mem_filter.mpr ⟨hvA,by simp [hh]⟩
        have hh := ((List.filter_sublist ..).nodup hAi.1).length_le_of_subset hsub
        have hl := (List.filter_append_perm (L.adj z) A).length_eq
        rw [List.length_append] at hl
        change L.deg A u≤_ at hh
        change L.deg A z+_=A.length at hl
        omega
      have huDeg := hpartition u hzu
      rw [dB u huB] at huDeg
      exact ⟨z,hzS,u,hBS huB,hzu,by omega⟩

end Geometry

section Colour
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

theorem order26_degree_inventory (S : List (Fin 82)) (hS : S.length=26)
    (h9 : ∀ y∈S,(colorGraph c hs i).deg S y≥9)
    (he : (colorGraph c hs i).edges2 S≤240) :
    (S.filter (fun y => decide (10≤(colorGraph c hs i).deg S y))).length≤6 ∧
    20≤(S.filter (fun y => decide ((colorGraph c hs i).deg S y=9))).length := by
  let L := G
  let P := fun y => decide (10≤L.deg S y)
  let A := S.filter P
  let B := S.filter (fun y => !P y)
  have hp : A++B~S := List.filter_append_perm P S
  have hl := hp.length_eq
  rw [List.length_append,hS] at hl
  have eA := L.cross_ge_of_deg A S 10 (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
  have eB := L.cross_ge_of_deg B S 9 (fun y hy => h9 y (List.mem_filter.mp hy).1)
  have h := L.cross_perm_left hp S
  rw [L.cross_append_left] at h
  change L.cross A S+L.cross B S=L.edges2 S at h
  change L.edges2 S≤240 at he
  have hAB : A.length≤6 := by omega
  have hB : B=S.filter (fun y => decide (L.deg S y=9)) := by
    apply List.filter_congr
    intro y hy
    have hh : 9≤L.deg S y := h9 y hy
    change (!decide (10≤L.deg S y))=decide (L.deg S y=9)
    by_cases h : L.deg S y=9
    · simp [h]
    · have h' : 10≤L.deg S y := by omega
      simp [h,h']
  exact ⟨hAB,by rw [← hB]; omega⟩

include hb in
theorem order26_defect_pivot (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (he : (colorGraph c hs i).edges2 S≤240) :
    (∀ y∈S,9≤(colorGraph c hs i).deg S y) ∧
    ∀ x∈S, (colorGraph c hs i).deg S x=9 →
      let L := G
      let N := S.filter (L.adj x)
      let W := L.outside S [x]
      let M := complement L
      let E := fun y => L.deg S y-9
      N.length=9 ∧ W.length=16 ∧
      112≤M.edges2 W ∧ M.edges2 W≤128 ∧
      (∀ y∈N,L.deg W y=M.deg N y+E y) ∧
      (∀ y∈W,L.deg N y+6=M.deg W y+E y) ∧
      (N.map E).sum+(W.map E).sum≤6 ∧
      M.edges2 N+96+((N.map E).sum:Int)=M.edges2 W+((W.map E).sum:Int) ∧
      (∀ u∈W,∀ v∈W,M.adj u v=true → 14≤M.deg W u+M.deg W v+E u+E v) := by
  let L := G
  let M := complement L
  let E := fun y => L.deg S y-9
  obtain ⟨z,hz,hmin,_,_,hz9,_,_⟩ :=
    order26_27_only_core16 hs hb i S hn hS (Or.inl rfl) h3 hNo (by simp; exact he)
  have h9 (y : Fin 82) (hy : y∈S) : 9≤L.deg S y := by
    have hh : L.deg S z≤L.deg S y := hmin y hy
    change L.deg S z=26-17 at hz9
    omega
  refine ⟨h9,?_⟩
  intro x hx hx9
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  change N.length=9 ∧ W.length=16 ∧ 112≤M.edges2 W ∧ M.edges2 W≤128 ∧
    (∀ y∈N,L.deg W y=M.deg N y+E y) ∧ (∀ y∈W,L.deg N y+6=M.deg W y+E y) ∧
    (N.map E).sum+(W.map E).sum≤6 ∧
    M.edges2 N+96+((N.map E).sum:Int)=M.edges2 W+((W.map E).sum:Int) ∧ _
  have hN9 : N.length=9 := hx9
  have hp := closed_neigh_perm L hn hx
  have hl := hp.length_eq
  change (x::(N++W)).length=S.length at hl
  simp only [List.length_cons,List.length_append,hN9,hS] at hl
  have h16 : W.length=16 := by omega
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hW2 : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have hc := colour_cap9 hs hb i W hWn 1
  rw [h16] at hc
  change L.edges2 W≤128 at hc
  have hc' := compl_edge_sum L hWn h16
  change L.edges2 W+M.edges2 W=240 at hc'
  have he112 : 112≤M.edges2 W := by omega
  have hM8 := complement_bound8_of_no9 L (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  have ht := trianglefree_complement_of_bound_two L hW2
  have hMax : ∀ v∈W,M.deg W v≤8 := fun v hv =>
    hM8 _ (List.filter_sublist ..).subset (triangle_neigh_ind M hWn ht hv)
  have heW := M.cross_le_of_deg W W 8 hMax
  change M.edges2 W≤(W.length:Int)*8 at heW
  rw [h16] at heW
  have h128 : M.edges2 W≤128 := by omega
  have hsplit (u : Fin 82) (hu : u∈S) :
      L.deg [x] u+L.deg N u+L.deg W u=9+E u := by
    have hD := (hp.filter (L.adj u)).length_eq
    change L.deg (x::(N++W)) u=L.deg S u at hD
    rw [show x::(N++W)=[x]++(N++W) from rfl,L.deg_append,L.deg_append] at hD
    have h := h9 u hu
    change L.deg [x] u+L.deg N u+L.deg W u=9+(L.deg S u-9)
    omega
  have hrow (u : Fin 82) (hu : u∈N) : L.deg W u=M.deg N u+E u := by
    have hh := compl_degree_add L hNn hu
    change L.deg N u+M.deg N u=N.length-1 at hh
    have ha : L.adj u x=true := (L.symm _ _).trans (List.mem_filter.mp hu).2
    have hx1 : L.deg [x] u=1 := by simp [Graph.deg,ha]
    have h := hsplit u (hNS hu)
    rw [hx1] at h
    omega
  have hcol (u : Fin 82) (hu : u∈W) : L.deg N u+6=M.deg W u+E u := by
    have hh := compl_degree_add L hWn hu
    change L.deg W u+M.deg W u=W.length-1 at hh
    have ha : L.adj u x=false := (L.symm _ _).trans ((L.outside_mem.mp hu).2.2 x (by simp))
    have hx0 : L.deg [x] u=0 := by simp [Graph.deg,ha]
    have h := hsplit u (hWS hu)
    rw [hx0] at h
    omega
  have hsum (A B C : List (Fin 82)) (k : Nat) (h : ∀ u∈A,L.deg B u+k=M.deg C u+E u) :
      L.cross A B+(k:Int)*(A.length:Int)=M.cross A C+((A.map E).sum:Int) := by
    induction A with
    | nil => simp [L.cross_nil_left,M.cross_nil_left]
    | cons a A ih =>
      rw [L.cross_cons,M.cross_cons]
      have h1 := h a (by simp)
      have h2 := ih (fun u hu => h u (by simp [hu]))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  have h1 := hsum N W N 0 (fun u hu => by simpa using hrow u hu)
  have h2 := hsum W N W 6 hcol
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at h1
  change L.cross N W=M.edges2 N+((N.map E).sum:Int) at h1
  change L.cross W N+6*(W.length:Int)=M.edges2 W+((W.map E).sum:Int) at h2
  rw [L.cross_sym W N,h16] at h2
  have hTot (A : List (Fin 82)) (hA : A⊆S) :
      L.cross A S=9*(A.length:Int)+((A.map E).sum:Int) := by
    induction A with
    | nil => simp [L.cross_nil_left]
    | cons a A ih =>
      rw [L.cross_cons]
      have h := h9 a (hA (by simp))
      have h' : L.deg S a=9+E a := by
        change L.deg S a=9+(L.deg S a-9)
        omega
      have hh := ih (fun u hu => hA (by simp [hu]))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  have hb' := hTot (x::(N++W)) hp.subset
  rw [L.cross_perm_left hp S] at hb'
  change L.edges2 S=9*((x::(N++W)).length:Int)+((((x::(N++W)).map E).sum):Int) at hb'
  have hx0 : E x=0 := by
    change L.deg S x-9=0
    change L.deg S x=9 at hx9
    omega
  simp only [List.length_cons,List.length_append,hN9,h16,List.map_cons,List.map_append,List.sum_cons,
    List.sum_append,hx0,Nat.zero_add] at hb'
  change L.edges2 S≤240 at he
  have hbb : L.edges2 S=234+((N.map E).sum:Int)+((W.map E).sum:Int) := by
    omega
  refine ⟨hN9,h16,he112,h128,hrow,hcol,by omega,by omega,?_⟩
  intro u hu v hv huv
  have hD (u : Fin 82) (hu : u∈W) : u∉N := by
    intro h
    have hh := (L.outside_mem.mp hu).2.2 x (by simp)
    rw [(List.mem_filter.mp h).2] at hh
    contradiction
  obtain ⟨hU,h⟩ := nonedge_rows_cover L S W N hWS hNS hD h3 hu hv huv
  let U := L.outside N [u,v]
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hNn
  have hUN : U⊆N := fun _ t => (L.outside_mem.mp t).1
  have hN7 := no_nine_clique_bounds_neigh_complement L hx hNo
  have hMInd : M.Ind U := by
    refine ⟨hUn,?_⟩
    intro a ha b hb'
    cases h : M.adj a b
    · rfl
    · obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp h
      have hh := hU [a,b] (by simpa using And.intro ha hb') (ind_pair L hne hno)
      simp at hh
  have hl := hN7 U hUN hMInd
  change N.length≤U.length+L.deg N u+L.deg N v at h
  have hcu := hcol u hu
  have hcv := hcol v hv
  change 14≤M.deg W u+M.deg W v+E u+E v
  omega

include hb in
theorem order26_core_defect_trichotomy (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (he : (colorGraph c hs i).edges2 S≤240) (x : Fin 82) (hx : x∈S)
    (hx9 : (colorGraph c hs i).deg S x=9) :
    let L := G
    let W := L.outside S [x]
    let M := complement L
    M.edges2 W=112 ∨
    (∃ A B : List (Fin 82), (A++B)~W ∧ A.length=8 ∧ B.length=8 ∧ M.Ind A ∧ M.Ind B) ∨
    (M.edges2 W=114 ∧ ∃ u∈W,∃ v∈W, M.adj u v=true ∧
       4≤(L.deg S u-9)+(L.deg S v-9)) := by
  let L := G
  let M := complement L
  let W := L.outside S [x]
  change M.edges2 W=112 ∨
    (∃ A B : List (Fin 82), (A++B)~W ∧ A.length=8 ∧ B.length=8 ∧ M.Ind A ∧ M.Ind B) ∨
    (M.edges2 W=114 ∧ ∃ u∈W,∃ v∈W,M.adj u v=true ∧ 4≤(L.deg S u-9)+(L.deg S v-9))
  have hD := (order26_defect_pivot hs hb i S hn hS h3 hNo he).2 x hx hx9
  obtain ⟨_,h16,h112,_,_,_,_,_,h14⟩ := hD
  change 112≤M.edges2 W at h112
  have hEven := M.edges2_even W
  by_cases hh : M.edges2 W=112
  · exact Or.inl hh
  · have h114 : 114≤M.edges2 W := by omega
    have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
    have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
    have hW2 : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
    have h8 := complement_bound8_of_no9 L (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
    rcases core16_edges57_geometry M hWn h16 (trianglefree_complement_of_bound_two L hW2) h8 h114 with h|h
    · exact Or.inr (Or.inl h)
    · obtain ⟨he,u,hu,v,hv,huv,h10⟩ := h
      have hh := h14 u hu v hv huv
      change 14≤M.deg W u+M.deg W v+(L.deg S u-9)+(L.deg S v-9) at hh
      exact Or.inr (Or.inr ⟨he,u,hu,v,hv,huv,by omega⟩)

end Colour
#print axioms order26_core_defect_trichotomy
#print axioms core16_edges57_geometry
#print axioms order26_degree_inventory
#print axioms order26_defect_pivot
end EG617R9Terminal
