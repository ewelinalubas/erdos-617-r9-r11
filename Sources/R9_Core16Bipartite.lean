import R9_Core17
/- Analytic bipartite classification for the 16-vertex r=9 complement cores. -/

namespace EG617R9Terminal
open List EG617Core EG617Local EG617R7Light EG617R8Terminal

section
variable {V : Type} [DecidableEq V] (L : Graph V)

theorem core16_has_large_edge {S : List V} (hS : S.length=16)
    (hMax : ∀ a∈S,L.deg S a≤8) (he : 112≤L.edges2 S) :
    ∃ a∈S,∃ b∈S,L.adj a b=true ∧ 14≤L.deg S a+L.deg S b := by
  by_cases h8 : ∃ a∈S,L.deg S a=8
  · obtain ⟨a,ha,ha8⟩ := h8
    let A := S.filter (L.adj a)
    let B := S.filter (fun v => !L.adj a v)
    have hlen := (List.filter_append_perm (L.adj a) S).length_eq
    rw [List.length_append,hS] at hlen
    change L.deg S a+B.length=16 at hlen
    have hA : A.length=8 := ha8
    have hB : B.length=8 := by omega
    by_cases h : ∃ b∈A,6≤L.deg S b
    · obtain ⟨b,hb,hb6⟩ := h
      obtain ⟨hbS,hab⟩ := List.mem_filter.mp hb
      exact ⟨a,ha,b,hbS,hab,by omega⟩
    · have hA5 : ∀ b∈A,L.deg S b≤5 := fun b hb => by
        by_cases hh : 6≤L.deg S b
        · exact False.elim (h ⟨b,hb,hh⟩)
        · omega
      have hh := L.cross_le_of_deg A S 5 hA5
      have hh' := L.cross_le_of_deg B S 8 (fun b hb => hMax b (List.mem_filter.mp hb).1)
      rw [hA] at hh
      rw [hB] at hh'
      have hs := L.cross_perm_left (List.filter_append_perm (L.adj a) S) S
      rw [L.cross_append_left] at hs
      change L.cross A S+L.cross B S=L.edges2 S at hs
      omega
  · have h7 : ∀ a∈S,L.deg S a≤7 := fun a ha => by
      have h := hMax a ha
      by_cases hh : L.deg S a=8
      · exact False.elim (h8 ⟨a,ha,hh⟩)
      · omega
    have hreg (a : V) (ha : a∈S) : L.deg S a=7 := by
      let R := S.erase a
      have hR : R.length=15 := by rw [show R=S.erase a from rfl,List.length_erase_of_mem ha,hS]
      have hcap := L.cross_le_of_deg R S 7 (fun u hu => h7 u (List.erase_sublist.subset hu))
      rw [hR] at hcap
      have h := L.cross_perm_left (List.perm_cons_erase ha).symm S
      rw [L.cross_cons] at h
      change (L.deg S a : Int)+L.cross R S=L.edges2 S at h
      have hhi := h7 a ha
      omega
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<S.length)
    have ha7 := hreg a ha
    obtain ⟨b,hb⟩ := List.length_pos_iff_exists_mem.mp (by
      change 0<L.deg S a
      omega : 0<(S.filter (L.adj a)).length)
    obtain ⟨hbS,hab⟩ := List.mem_filter.mp hb
    exact ⟨a,ha,b,hbS,hab,by rw [ha7,hreg b hbS]; decide⟩

omit [DecidableEq V] in
theorem mixed_row_side_lower {S A B D : List V} {z : V}
    (hS : S.length=16) (hp : A++(B++D)~S) (hn : S.Nodup)
    (hi : L.Ind A) (hz : z∈S) (ht : EG617R7Light.TriangleFreeOn L S)
    (h13 : ∀ a∈S,∀ b∈S,L.adj a b=true → 13≤L.deg S a+L.deg S b)
    (hpos : 0<L.deg A z) : A.length≤L.deg A z+3 := by
  have hn' := hp.symm.nodup hn
  obtain ⟨_,hBDn,hD⟩ := List.nodup_append.mp hn'
  let T := (B++D).filter (L.adj z)
  have hTS : T⊆B++D := (List.filter_sublist ..).subset
  have hAT : A++T⊆S := fun _ h => hp.subset
    ((List.mem_append.mp h).elim (fun h => List.mem_append_left _ h)
      (fun h => List.mem_append_right _ (hTS h)))
  have haS : A⊆S := fun _ h => hp.subset (List.mem_append_left _ h)
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0<(A.filter (L.adj z)).length from hpos)
  obtain ⟨haA,hza⟩ := List.mem_filter.mp ha
  have htN : (A++T).Nodup := List.nodup_append.mpr
    ⟨hi.1,(List.filter_sublist ..).nodup hBDn,fun a ha u hu => hD a ha u (hTS hu)⟩
  have hc := nonneigh_count L htN hAT (x:=a) (fun u hu => by
    rcases List.mem_append.mp hu with hu|hu
    · exact hi.2 a haA u hu
    · exact ht z hz a (haS haA) u (hAT (List.mem_append_right _ hu)) hza (List.mem_filter.mp hu).2)
  rw [List.length_append,hS] at hc
  change A.length+L.deg (B++D) z+L.deg S a≤16 at hc
  have hdeg := (hp.filter (L.adj z)).length_eq
  change L.deg (A++(B++D)) z=L.deg S z at hdeg
  rw [L.deg_append] at hdeg
  have hh := h13 z hz a (haS haA) hza
  omega

theorem split_core16_no_mixed {S A B D : List V}
    (hS : S.length=16) (hn : S.Nodup) (hp : A++(B++D)~S)
    (hiA : L.Ind A) (hiB : L.Ind B) (hA : A.length≤8) (hB : B.length≤8) (hD2 : D.length≤2)
    (ht : EG617R7Light.TriangleFreeOn L S)
    (hMax : ∀ a∈S,L.deg S a≤8) (he : 112≤L.edges2 S)
    (h13 : ∀ a∈S,∀ b∈S,L.adj a b=true → 13≤L.deg S a+L.deg S b)
    {z : V} (hz : z∈D) :
    L.deg A z=0 ∨ L.deg B z=0 := by
  by_cases hpa : L.deg A z=0
  · exact Or.inl hpa
  by_cases hqb : L.deg B z=0
  · exact Or.inr hqb
  exfalso
  have hzS : z∈S := hp.subset (List.mem_append_right _ (List.mem_append_right _ hz))
  have hAs : A⊆S := fun _ h => hp.subset (List.mem_append_left _ h)
  have hBs : B⊆S := fun _ h => hp.subset (List.mem_append_right _ (List.mem_append_left _ h))
  have hDs : D⊆S := fun _ h => hp.subset (List.mem_append_right _ (List.mem_append_right _ h))
  have hpa' : 0<L.deg A z := by omega
  have hqb' : 0<L.deg B z := by omega
  have hp' : B++(A++D)~S := by
    have hswap : B++A~A++B := List.perm_append_comm
    simpa only [List.append_assoc] using (hswap.append_right D).trans
      (show (A++B)++D~S from by simpa only [List.append_assoc] using hp)
  have hLa := mixed_row_side_lower L hS hp hn hiA hzS ht h13 hpa'
  have hLb := mixed_row_side_lower L hS hp' hn hiB hzS ht h13 hqb'
  let P := A.filter (L.adj z)
  let Q := B.filter (L.adj z)
  have hPn : P.Nodup := (List.filter_sublist ..).nodup hiA.1
  have hQn : Q.Nodup := (List.filter_sublist ..).nodup hiB.1
  have hPA : P⊆A := (List.filter_sublist ..).subset
  have hQB : Q⊆B := (List.filter_sublist ..).subset
  have hcross := two_missing_rectangles L A B P Q [] [] hiA.1 hPn hQn
      List.nodup_nil List.nodup_nil hPA hQB (by simp) (by simp) (by simp)
      (fun a ha b hb => ht z hzS a (hAs (hPA ha)) b (hBs (hQB hb))
        (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2) (by simp)
  have hlen := hp.length_eq
  rw [List.length_append,List.length_append,hS] at hlen
  have hab3 : 3≤A.length ∧ 3≤B.length := by omega
  have hrectangle : (((A.length-3 : Nat):Int)*((B.length-3 : Nat):Int))≤
      (A.length:Int)*B.length-L.cross A B := by
    have hh := Nat.mul_le_mul (show A.length-3≤L.deg A z by omega)
      (show B.length-3≤L.deg B z by omega)
    simp only [List.length_nil,Int.natCast_zero,Int.zero_mul,Int.add_zero] at hcross
    have hh' : (((A.length-3 : Nat):Int)*((B.length-3 : Nat):Int))≤(P.length:Int)*Q.length := by
      change _≤(L.deg A z : Int)*L.deg B z
      exact_mod_cast hh
    omega
  rw [Int.ofNat_sub hab3.1,Int.ofNat_sub hab3.2,Int.sub_mul,Int.mul_sub,Int.mul_sub] at hrectangle
  have hrect : L.cross A B≤3*((A.length:Int)+B.length)-9 := by
    simp only [Int.cast_ofNat_Int] at hrectangle
    rw [Int.mul_comm (A.length:Int) 3] at hrectangle
    rw [Int.mul_add]
    omega
  have hDcap := L.cross_le_of_deg D S 8 (fun u hu => hMax u (hDs hu))
  have hr : (A++B)++D~S := by simpa [List.append_assoc] using hp
  have hE := L.edges2_perm hr
  rw [cross_split,cross_split,ind_edges_zero L hiA,ind_edges_zero L hiB] at hE
  have hC := L.cross_perm_left hr D
  rw [L.cross_append_left,L.cross_sym S D] at hC
  change L.cross (A++B) D+L.edges2 D=L.cross D S at hC
  have hD0 : 0≤L.edges2 D := L.cross_nonneg D D
  omega

omit [DecidableEq V] in
theorem triangle_disjoint_degrees {S T : List V} (hn : T.Nodup) (hTS : T⊆S)
    (ht : EG617R7Light.TriangleFreeOn L S)
    {u v : V} (hu : u∈S) (hv : v∈S) (huv : L.adj u v=true) :
    L.deg T u+L.deg T v≤T.length := by
  let A := T.filter (L.adj u)
  let B := T.filter (L.adj v)
  have hnA : A.Nodup := (List.filter_sublist ..).nodup hn
  have hnB : B.Nodup := (List.filter_sublist ..).nodup hn
  have hD (a : V) (ha : a∈A) (b : V) (hb : b∈B) : a≠b := by
    intro h
    subst b
    obtain ⟨haT,ha'⟩ := List.mem_filter.mp ha
    obtain ⟨_,hb'⟩ := List.mem_filter.mp hb
    have hh := ht u hu v hv a (hTS haT) huv ha'
    rw [hb'] at hh
    contradiction
  have hsub : A++B⊆T := fun _ h => (List.mem_append.mp h).elim
    (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
  have hh := (List.nodup_append.mpr ⟨hnA,hnB,hD⟩).length_le_of_subset hsub
  rwa [List.length_append] at hh

theorem regular_core16_bipartite {S : List V} (hn : S.Nodup) (hS : S.length=16)
    (ht : EG617R7Light.TriangleFreeOn L S) (h8 : L.Bound S 8)
    (he : 112≤L.edges2 S)
    (h13 : ∀ a∈S,∀ b∈S,L.adj a b=true → 13≤L.deg S a+L.deg S b) :
    ∃ A B : List V,(A++B)~S ∧ A.length=8 ∧ B.length=8 ∧ L.Ind A ∧ L.Ind B := by
  have hMax : ∀ a∈S,L.deg S a≤8 := fun a ha =>
    h8 _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn ht ha)
  obtain ⟨x,hx,y,hy,hxy,h14⟩ := core16_has_large_edge L hS hMax he
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have hAi := triangle_neigh_ind L hn ht hx
  have hBi := triangle_neigh_ind L hn ht hy
  have hAS : A⊆S := (List.filter_sublist ..).subset
  have hBS : B⊆S := (List.filter_sublist ..).subset
  have hab : ∀ a∈A,∀ b∈B,a≠b := by
    intro a ha b hb' he
    subst b
    have q := ht x hx y hy a (hAS ha) hxy (List.mem_filter.mp ha).2
    rw [(List.mem_filter.mp hb').2] at q
    contradiction
  have hAB : A++B⊆S := by
    intro u hu
    exact (List.mem_append.mp hu).elim (fun h => hAS h) (fun h => hBS h)
  let D := S.filter (fun v => !(A++B).contains v)
  have hperm : D++(A++B)~S :=
    Graph.subset_perm S (A++B) hn (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  have hlen := hperm.length_eq
  rw [List.length_append,List.length_append,hS] at hlen
  have h14' : 14≤A.length+B.length := h14
  have hD2 : D.length≤2 := by omega
  have hperm' : A++(B++D)~S := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.trans hperm
  have hDA : ∀ d∈D,∀ a∈A,d≠a := by
    intro d hd a ha he
    subst a
    have hh := (List.mem_filter.mp hd).2
    have hh' : d∈A++B := List.mem_append_left _ ha
    simp [hh'] at hh
  have hDB : ∀ d∈D,∀ b∈B,d≠b := by
    intro d hd b hb' he
    subst b
    have hh := (List.mem_filter.mp hd).2
    have hh' : d∈A++B := List.mem_append_right _ hb'
    simp [hh'] at hh
  have hDsub : D⊆S := (List.filter_sublist ..).subset
  let X := D.filter (fun v => decide (L.deg A v=0))
  let Y := D.filter (fun v => !decide (L.deg A v=0))
  have hXsub : X⊆D := (List.filter_sublist ..).subset
  have hYsub : Y⊆D := (List.filter_sublist ..).subset
  have hXn : X.Nodup := (List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup hn)
  have hYn : Y.Nodup := (List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup hn)
  have hAz (u : V) (hu : u∈X) : L.deg A u=0 := of_decide_eq_true (List.mem_filter.mp hu).2
  have hBz (u : V) (hu : u∈Y) : L.deg B u=0 := by
    have hh := split_core16_no_mixed L hS hn hperm' hAi hBi (hMax x hx) (hMax y hy)
      hD2 ht hMax he h13 (hYsub hu)
    exact hh.elim (fun h => False.elim ((by simpa using (List.mem_filter.mp hu).2 : L.deg A u≠0) h)) id
  have hPure (T O K : List V) (hT : T⊆D) (hTn : T.Nodup) (hKn : K.Nodup)
      (hKS : K⊆S) (hKl : K.length≤8) (hp : D++(O++K)~S)
      (hZ : ∀ u∈T,L.deg O u=0) : L.Ind T := by
    refine ⟨hTn,?_⟩
    intro u hu v hv
    cases h : L.adj u v
    · rfl
    · have hDu := L.deg_lt_size (hT hu)
      have hDv := L.deg_lt_size (hT hv)
      have h13' := h13 u (hDsub (hT hu)) v (hDsub (hT hv)) h
      have hh := triangle_disjoint_degrees L hKn hKS ht (hDsub (hT hu)) (hDsub (hT hv)) h
      have hU := (hp.filter (L.adj u)).length_eq
      have hV := (hp.filter (L.adj v)).length_eq
      change L.deg (D++(O++K)) u=L.deg S u at hU
      change L.deg (D++(O++K)) v=L.deg S v at hV
      rw [L.deg_append,L.deg_append,hZ u hu] at hU
      rw [L.deg_append,L.deg_append,hZ v hv] at hV
      omega
  have hXi := hPure X A B hXsub hXn hBi.1 hBS (hMax y hy) hperm hAz
  have hpermSwap : D++(B++A)~S := (List.perm_append_comm.append_left D).trans hperm
  have hYi := hPure Y B A hYsub hYn hAi.1 hAS (hMax x hx) hpermSwap hBz
  have hJoin (K T : List V) (hKi : L.Ind K) (hTi : L.Ind T)
      (hd : ∀ u∈K,∀ v∈T,v≠u) (hZ : ∀ u∈T,L.deg K u=0) : L.Ind (K++T) := by
    apply L.ind_append hKi hTi (fun u hu h => hd u hu u h rfl)
    intro u hu v hv
    cases hh : L.adj u v
    · rfl
    · have hh' := (L.symm v u).trans hh
      have hpos : 0<L.deg K v := List.length_pos_iff_exists_mem.mpr ⟨u,List.mem_filter.mpr ⟨hu,hh'⟩⟩
      rw [hZ v hv] at hpos
      omega
  have hAX := hJoin A X hAi hXi (fun u hu v hv => hDA v (hXsub hv) u hu) hAz
  have hBY := hJoin B Y hBi hYi (fun u hu v hv => hDB v (hYsub hv) u hu) hBz
  have hXY : X++Y~D := List.filter_append_perm _ _
  have hAXBY : (A++X)++(B++Y)~S := by
    have h1 : (A++X)++(B++Y)~(X++Y)++(A++B) := by
      simp only [List.append_assoc]
      exact
        (show A++(X++(B++Y))~X++(Y++(A++B)) from by
          calc
            A++(X++(B++Y)) ~ X++(A++(B++Y)) := List.perm_append_comm_assoc _ _ _
            _ ~ X++(Y++(A++B)) := by
              rw [← List.append_assoc A B Y]
              exact List.perm_append_comm.append_left _)
    exact h1.trans ((hXY.append_right _).trans hperm)
  have hL := hAXBY.length_eq
  rw [List.length_append,hS] at hL
  have h1 := h8 (A++X) (fun _ h => hAXBY.subset (List.mem_append_left _ h)) hAX
  have h2 := h8 (B++Y) (fun _ h => hAXBY.subset (List.mem_append_right _ h)) hBY
  exact ⟨A++X,B++Y,hAXBY,by omega,by omega,hAX,hBY⟩

theorem dense_core16_bipartite {S : List V} (hn : S.Nodup) (hS : S.length=16)
    (ht : EG617R7Light.TriangleFreeOn L S) (h8 : L.Bound S 8) (he : 116≤L.edges2 S) :
    ∃ A B : List V,(A++B)~S ∧ A.length=8 ∧ B.length=8 ∧ L.Ind A ∧ L.Ind B := by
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
    exact ⟨A,B,hperm,hA8,hb8,hAi,hBi⟩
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
  have hq0 : L.deg B z=0 := by
    by_cases h : L.deg B z=0
    · exact h
    · exfalso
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
      omega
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


end

section Colour
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

include hb in
theorem order27_bipartite_core (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) :
    ∃ (x : Fin 82) (A B : List (Fin 82)), x∈S ∧
      let L := G
      let W := L.outside S [x]
      let N := S.filter (L.adj x)
      let M := complement L
      (∀ y∈S,L.deg S y=10) ∧ N.length=10 ∧
      (A++B)~W ∧ A.length=8 ∧ B.length=8 ∧ M.Ind A ∧ M.Ind B ∧
      56≤M.cross A B ∧ M.cross A B≤64 ∧
      (∀ a∈A,L.deg N a+5=M.deg B a) ∧
      (∀ b∈B,L.deg N b+5=M.deg A b) ∧
      (∀ a∈A,∀ b∈B,M.adj a b=true → 13≤M.deg B a+M.deg A b) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,hreg,h16,hN,hW2,he112,he128,hCol,h13⟩ :=
    order27_regular_core_sieves hs hb i S hn hS h3 hNo
  let W := L.outside S [x]
  let N := S.filter (L.adj x)
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  obtain ⟨A,B,hp,hA,hB,hAi,hBi⟩ :=
    regular_core16_bipartite M hWn h16 (trianglefree_complement_of_bound_two L hW2)
      (complement_bound8_of_no9 L (fun Q hQ => hNo Q (fun _ v => hWS (hQ v)))) he112 h13
  have hAx : A⊆W := fun _ h => hp.subset (List.mem_append_left _ h)
  have hBx : B⊆W := fun _ h => hp.subset (List.mem_append_right _ h)
  have he := M.edges2_perm hp
  rw [cross_split,ind_edges_zero M hAi,ind_edges_zero M hBi] at he
  change 112≤M.edges2 W at he112
  change M.edges2 W≤128 at he128
  have ha (a : Fin 82) (ha : a∈A) : M.deg W a=M.deg B a := by
    have hh := (hp.filter (M.adj a)).length_eq
    change M.deg (A++B) a=M.deg W a at hh
    have hzero : (A.filter (M.adj a)).length=0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro b hb hh
      rw [hAi.2 a ha b hb] at hh
      contradiction
    change M.deg A a=0 at hzero
    rw [M.deg_append,hzero,Nat.zero_add] at hh
    exact hh.symm
  have hb' (b : Fin 82) (hb : b∈B) : M.deg W b=M.deg A b := by
    have hh := (hp.filter (M.adj b)).length_eq
    change M.deg (A++B) b=M.deg W b at hh
    have hzero : (B.filter (M.adj b)).length=0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro a ha hh
      rw [hBi.2 b hb a ha] at hh
      contradiction
    change M.deg B b=0 at hzero
    rw [M.deg_append,hzero,Nat.add_zero] at hh
    exact hh.symm
  refine ⟨x,A,B,hx,hreg,hN,hp,hA,hB,hAi,hBi,?_,?_,?_,?_,?_⟩
  · change 56≤M.cross A B
    omega
  · change M.cross A B≤64
    omega
  · intro a ha'
    have hh := hCol a (hAx ha')
    change L.deg N a+5=M.deg W a at hh
    exact hh.trans (ha a ha')
  · intro b hb''
    have hh := hCol b (hBx hb'')
    change L.deg N b+5=M.deg W b at hh
    exact hh.trans (hb' b hb'')
  · intro a ha' b hb'' hab
    have h := h13 a (hAx ha') b (hBx hb'') hab
    change 13≤M.deg W a+M.deg W b at h
    rwa [ha a ha',hb' b hb''] at h

include hb in
theorem order26_core_bipartite_or_low (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=26)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (he : (colorGraph c hs i).edges2 S≤240) :
    ∃ x∈S, let L := G
           let W := L.outside S [x]
           let M := complement L
           L.deg S x=9 ∧ W.length=16 ∧ L.Bound W 2 ∧
           112≤M.edges2 W ∧ M.edges2 W≤128 ∧
           ((M.edges2 W=112 ∨ M.edges2 W=114) ∨
            ∃ A B : List (Fin 82),(A++B)~W ∧ A.length=8 ∧ B.length=8 ∧ M.Ind A ∧ M.Ind B) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,_,hW2,h16,h9,h112,_⟩ :=
    order26_27_only_core16 hs hb i S hn hS (Or.inl rfl) h3 hNo (by simpa using he)
  let W := L.outside S [x]
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have ht := trianglefree_complement_of_bound_two L hW2
  have hM8 := complement_bound8_of_no9 L (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  have hMax : ∀ v∈W,M.deg W v≤8 := fun v hv =>
    hM8 _ (List.filter_sublist ..).subset (triangle_neigh_ind M hWn ht hv)
  have he' := M.cross_le_of_deg W W 8 hMax
  change M.edges2 W≤(W.length:Int)*8 at he'
  rw [h16] at he'
  refine ⟨x,hx,h9,h16,hW2,h112,by exact he',?_⟩
  change 112≤M.edges2 W at h112
  change (M.edges2 W=112 ∨ M.edges2 W=114) ∨ _
  by_cases h : 116≤M.edges2 W
  · exact Or.inr (dense_core16_bipartite M hWn h16 ht hM8 h)
  · have hh := M.edges2_even W
    exact Or.inl (by omega)


end Colour
#print axioms order26_core_bipartite_or_low
#print axioms dense_core16_bipartite
#print axioms order27_bipartite_core
#print axioms regular_core16_bipartite
end EG617R9Terminal

