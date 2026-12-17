import R9_Terminal
/- Analytic replacement for the order-17 core catalogue in Sneiderman, r9/main.tex. -/
namespace EG617R9Terminal
open List EG617Core EG617Local EG617R7Light
open EG617R8Terminal

section
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem dense17_has_deg8_pair {S : List V}
    (hn : S.Nodup) (hS : S.length=17) (htri : EG617R7Light.TriangleFreeOn L S)
    (hBnd : L.Bound S 8) (h98 : 128≤L.edges2 S) :
    ∃ x∈S,∃ y∈S,L.adj x y=true ∧ L.deg S x=8 ∧ L.deg S y=8 := by
  have hmax : ∀ v∈S,L.deg S v≤8 := fun v hv =>
    hBnd _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn htri hv)
  let H := S.filter (fun v => decide (L.deg S v=8))
  let R := S.filter (fun v => !decide (L.deg S v=8))
  have hHS : H⊆S := (List.filter_sublist ..).subset
  have hRS : R⊆S := (List.filter_sublist ..).subset
  have hf : H++R~S := List.filter_append_perm _ S
  have hRl := hf.length_eq
  rw [List.length_append,hS] at hRl
  have hdH : ∀ v∈H,L.deg S v=8 := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hdR : ∀ v∈R,L.deg S v≤7 := by
    intro v hv
    have hh := (List.mem_filter.mp hv).2
    have hh' : L.deg S v≠8 := by simpa using hh
    have hd := hmax v (hRS hv)
    omega
  have hH := L.cross_le_of_deg H S 8 (fun v hv => Nat.le_of_eq (hdH v hv))
  have hR := L.cross_le_of_deg R S 7 hdR
  have hsum := L.cross_perm_left hf S
  rw [L.cross_append_left] at hsum
  change L.cross H S+L.cross R S=L.edges2 S at hsum
  have hs : ∃ x∈H,∃ y∈H,L.adj x y=true := by
    apply Classical.byContradiction
    intro hno
    have hi : L.Ind H := by
      refine ⟨(List.filter_sublist ..).nodup hn, ?_⟩
      intro x hx y hy
      cases h : L.adj x y
      · rfl
      · exact False.elim (hno ⟨x,hx,y,hy,h⟩)
    have hlen := hBnd H hHS hi
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := hs
  exact ⟨x,hHS hx,y,hHS hy,hxy,hdH x hx,hdH y hy⟩

theorem dense17_partition {S : List V} (hn : S.Nodup) (hS : S.length=17)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 8) (h98 : 128≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=8 ∧ B.length=8 ∧
      L.Ind A ∧ L.Ind B ∧ 1≤L.deg A z ∧ 1≤L.deg B z ∧ L.deg A z+L.deg B z≤8 := by
  obtain ⟨x,hx,y,hy,ha,hx6,hy6⟩ := dense17_has_deg8_pair L hn hS ht hBnd h98
  have htri := ht
  have hb := hBnd
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have hAl : A.length=8 := hx6
  have hBl : B.length=8 := hy6
  have hAi := triangle_neigh_ind L hn htri hx
  have hBi := triangle_neigh_ind L hn htri hy
  have hAS : A⊆S := (List.filter_sublist ..).subset
  have hBS : B⊆S := (List.filter_sublist ..).subset
  have hab : ∀ a∈A,∀ b∈B,a≠b := by
    intro a haA b hbB he
    subst b
    have q := htri x hx y hy a (hAS haA) ha (List.mem_filter.mp haA).2
    rw [(List.mem_filter.mp hbB).2] at q
    contradiction
  have hAB : A++B⊆S := by
    intro u hu
    exact (List.mem_append.mp hu).elim (fun h => hAS h) (fun h => hBS h)
  let D := S.filter (fun x => !(A++B).contains x)
  obtain ⟨_,hDS,hDl,hDdis⟩ :=
    split_subset hn (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  change D⊆S at hDS
  change D.length+(A++B).length=S.length at hDl
  rw [List.length_append,hAl,hBl,hS] at hDl
  have hD1 : D.length=1 := by omega
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<D.length)
  have hzdis : z∉A++B := hDdis z hz
  have hzA : z∉A := fun h => hzdis (List.mem_append_left _ h)
  have hzB : z∉B := fun h => hzdis (List.mem_append_right _ h)
  have hzS := hDS hz
  have hza := no_independent_extension_hits L hb hzS hzA hAS hAi hAl
  have hzb := no_independent_extension_hits L hb hzS hzB hBS hBi hBl
  have hDrep : D=[z] := by
    obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp hD1
    have hh : z=t := by simpa [ht] using hz
    exact ht.trans (congrArg (fun u => [u]) hh.symm)
  have hpS : D++(A++B)~S := Graph.subset_perm S (A++B) hn
    (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  have hSA : (z::(A++B))~S := by simpa [hDrep] using hpS
  have hp0 : 1≤L.deg A z := by
    obtain ⟨a,haA,hza⟩ := hza
    exact List.length_pos_iff_exists_mem.mpr ⟨a,List.mem_filter.mpr ⟨haA,hza⟩⟩
  have hq0 : 1≤L.deg B z := by
    obtain ⟨b,hbB,hzb⟩ := hzb
    exact List.length_pos_iff_exists_mem.mpr ⟨b,List.mem_filter.mpr ⟨hbB,hzb⟩⟩
  have hdeg := (hSA.filter (L.adj z)).length_eq
  change L.deg (z::(A++B)) z=L.deg S z at hdeg
  have hzz : L.deg (z::(A++B)) z=L.deg (A++B) z := by simp [Graph.deg,L.loopless]
  rw [hzz,L.deg_append] at hdeg
  have hmax := hBnd _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn ht hzS)
  change L.deg S z≤8 at hmax
  exact ⟨A,B,z,hSA,hAl,hBl,hAi,hBi,hp0,hq0,by omega⟩

theorem dense17_template_ledger {S : List V} (hn : S.Nodup) (hS : S.length=17)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 8) (h98 : 128≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=8 ∧ B.length=8 ∧
      L.Ind A ∧ L.Ind B ∧
      let p := L.deg A z
      let q := L.deg B z
      let k := (A.map (lostRow L B z)).sum
      1≤p ∧ 1≤q ∧ p+q≤8 ∧ L.edges2 S + 2*((p-1 : Nat)*(q-1 : Nat) + k : Nat) = 130 := by
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hsum⟩ := dense17_partition L hn hS ht hBnd h98
  let p := L.deg A z
  let q := L.deg B z
  let k := (A.map (lostRow L B z)).sum
  have tA : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have tB : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hz : z∈S := hp.subset (List.mem_cons_self ..)
  have hRect := rectangular_partition_ledger L A B z (fun a ha b hb => ht z hz a (tA ha) b (tB hb))
  rw [hA,hB] at hRect
  change L.cross A B+(k : Int)+(p : Int)*q=64 at hRect
  have hcut := degree_sum_bound_with_split L (z::(A++B)) (A++B) z (List.Perm.refl _)
  have hzz : L.deg (z::(A++B)) z=L.deg (A++B) z := by simp [Graph.deg,L.loopless]
  rw [hzz,L.deg_append,cross_split,ind_edges_zero L hiA,ind_edges_zero L hiB] at hcut
  have he := L.edges2_perm hp
  change L.edges2 (z::(A++B))=L.edges2 S at he
  refine ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hsum,?_⟩
  change L.edges2 S+2*((p-1 : Nat)*(q-1 : Nat)+k : Nat)=130
  change 1≤p at hp0
  change 1≤q at hq0
  rw [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub hp0,Int.ofNat_sub hq0]
  simp only [Int.natCast_add] at hcut
  simp only [Int.sub_mul,Int.mul_sub]
  change L.edges2 (z::(A++B))=2*((p:Int)+q)+(0+0+2*L.cross A B) at hcut
  omega

theorem dense17_two_templates {S : List V} (hn : S.Nodup) (hS : S.length=17)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 8) (h98 : 128≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=8 ∧ B.length=8 ∧
      L.Ind A ∧ L.Ind B ∧
      let p := L.deg A z
      let q := L.deg B z
      let E := lostEdges L A B z
      1≤p ∧ 1≤q ∧ p+q≤8 ∧
      (∀ a∈A,∀ b∈B,L.adj a b=(!(L.adj z a && L.adj z b) && !E.contains (a,b))) ∧
      (((p=1 ∨ q=1) ∧ E.length≤1) ∨ (p=2 ∧ q=2 ∧ E=[])) := by
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hpq,hledger⟩ :=
    dense17_template_ledger L hn hS ht hBnd h98
  let p := L.deg A z
  let q := L.deg B z
  let E := lostEdges L A B z
  have haS : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbS : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzS : z∈S := hp.subset (List.mem_cons_self ..)
  change 1≤p at hp0
  change 1≤q at hq0
  have hk : (p-1)*(q-1)+E.length≤1 := by
    change L.edges2 S+2*((p-1 : Nat)*(q-1 : Nat)+(A.map (lostRow L B z)).sum : Nat)=130 at hledger
    change (p-1)*(q-1)+(lostEdges L A B z).length≤1
    rw [lostEdges_length]
    omega
  refine ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hpq,?_,?_⟩
  · intro a ha b hb
    change L.adj a b=(!(L.adj z a && L.adj z b) && !E.contains (a,b))
    have hem : (a,b)∈E ↔
        a∈A ∧ b∈B ∧ !(L.adj z a && L.adj z b)=true ∧ L.adj a b=false := mem_lostEdges L
    cases hza : L.adj z a <;> cases hzb : L.adj z b <;>
      cases hab : L.adj a b <;> simp [List.contains_eq_mem, *]
    have h := ht z hzS a (haS ha) b (hbS hb) hza hzb
    rw [hab] at h
    contradiction
  · change (((p=1 ∨ q=1) ∧ E.length≤1) ∨ (p=2 ∧ q=2 ∧ E=[]))
    by_cases h : p=1 ∨ q=1
    · exact Or.inl ⟨h,by omega⟩
    · have hp2 : 2≤p := by
        by_cases h' : p=1
        · exact False.elim (h (Or.inl h'))
        · omega
      have hq2 : 2≤q := by
        by_cases h' : q=1
        · exact False.elim (h (Or.inr h'))
        · omega
      have hpE : p=2 := by
        by_cases hP : p=2
        · exact hP
        · have hh : 2*1≤(p-1)*(q-1) := Nat.mul_le_mul (by omega) (by omega)
          omega
      have hqE : q=2 := by
        by_cases hQ : q=2
        · exact hQ
        · have hh : 1*2≤(p-1)*(q-1) := Nat.mul_le_mul (by omega) (by omega)
          omega
      rw [hpE,hqE] at hk
      exact Or.inr ⟨hpE,hqE,List.length_eq_zero_iff.mp (by omega)⟩


theorem rotate_singleton_side17 {S A B : List V} {z : V}
    (hn : S.Nodup) (ht : EG617R7Light.TriangleFreeOn L S)
    (hBnd : L.Bound S 8) (hp : z::(A++B)~S)
    (hAl : A.length=8) (hBl : B.length=8) (hAi : L.Ind A) (hBi : L.Ind B)
    (h1 : L.deg A z=1) (hq5 : 5≤L.deg B z) :
    ∃ (X Y : List V) (w : V), (w::(X++Y))~S ∧ X.length=8 ∧ Y.length=8 ∧
      L.Ind X ∧ L.Ind Y ∧ 1≤L.deg X w ∧ 1≤L.deg Y w ∧ L.deg X w+L.deg Y w≤5 := by
  have hn' := hp.symm.nodup hn
  obtain ⟨hz,hnAB⟩ := List.nodup_cons.mp hn'
  obtain ⟨_,hBn,hab⟩ := List.nodup_append.mp hnAB
  have hAS : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hBS : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzS : z∈S := hp.subset (List.mem_cons_self ..)
  have hF : (A.filter (L.adj z)).length=1 := h1
  obtain ⟨p,hpF⟩ := List.length_eq_one_iff.mp hF
  have hpA' : p∈A.filter (L.adj z) := by simp [hpF]
  obtain ⟨hpA,hzp⟩ := List.mem_filter.mp hpA'
  let X := z::A.erase p
  have hXl : X.length=8 := by simp [X,List.length_erase_of_mem hpA,hAl]
  have hE (u : V) (hu : u∈A.erase p) : L.adj z u=false := by
    cases h : L.adj z u
    · rfl
    · have huf : u∈A.filter (L.adj z) := List.mem_filter.mpr ⟨List.erase_sublist.subset hu,h⟩
      have hh : u=p := by simpa [hpF] using huf
      exact False.elim (hAi.1.not_mem_erase (hh ▸ hu))
  have hXi : L.Ind X := by
    refine L.ind_cons ?_ (fun h => hz (List.mem_append_left _ (List.erase_sublist.subset h))) hE
    exact ⟨List.erase_sublist.nodup hAi.1,fun u hu v hv => hAi.2 u (List.erase_sublist.subset hu) v (List.erase_sublist.subset hv)⟩
  have hperm : (p::(X++B))~S := by
    change p::z::(A.erase p++B)~S
    exact (List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ ((List.perm_cons_erase hpA).symm.append_right B)).trans hp)
  have hXdeg : L.deg X p=1 := by
    have hh : (A.erase p).filter (L.adj p)=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun u hu => by
        obtain ⟨huA,hpu⟩ := List.mem_filter.mp hu
        rw [hAi.2 p hpA u (List.erase_sublist.subset huA)] at hpu
        contradiction)
    have hPz := (L.symm p z).trans hzp
    simp [X,Graph.deg,hPz,hh]
  have hpB : p∉B := fun h => hab p hpA p h rfl
  have hBpos : 1≤L.deg B p := by
    obtain ⟨u,hu,hu'⟩ := no_independent_extension_hits L hBnd (hAS hpA) hpB hBS hBi hBl
    exact List.length_pos_iff_exists_mem.mpr ⟨u,List.mem_filter.mpr ⟨hu,hu'⟩⟩
  let Q := B.filter (L.adj z)
  have hQn : Q.Nodup := (List.filter_sublist ..).nodup hBn
  have hh := nonneigh_count L hQn (List.filter_sublist ..).subset
      (fun b hb => ht z hzS p (hAS hpA) b (hBS (List.mem_filter.mp hb).1) hzp (List.mem_filter.mp hb).2)
  change L.deg B z+L.deg B p≤B.length at hh
  exact ⟨X,B,p,hperm,hXl,hBl,hXi,hBi,by omega,hBpos,by omega⟩

theorem dense17_small_exception {S : List V} (hn : S.Nodup) (hS : S.length=17)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 8) (h128 : 128≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=8 ∧ B.length=8 ∧
      L.Ind A ∧ L.Ind B ∧ 1≤L.deg A z ∧ 1≤L.deg B z ∧
      L.deg A z+L.deg B z≤5 ∧ 64-L.cross A B≤(L.deg A z : Int)+L.deg B z := by
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,_,_,hCases⟩ :=
    dense17_two_templates L hn hS ht hBnd h128
  have hs : ∃ (X Y : List V) (w : V), (w::(X++Y))~S ∧ X.length=8 ∧ Y.length=8 ∧
      L.Ind X ∧ L.Ind Y ∧ 1≤L.deg X w ∧ 1≤L.deg Y w ∧ L.deg X w+L.deg Y w≤5 := by
    rcases hCases with ⟨hOne|hOne,_⟩|⟨h2,h2',_⟩
    · by_cases h : L.deg A z+L.deg B z≤5
      · exact ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,h⟩
      · exact rotate_singleton_side17 L hn ht hBnd hp hA hB hiA hiB hOne (by omega)
    · by_cases h : L.deg A z+L.deg B z≤5
      · exact ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,h⟩
      · have hp' : z::(B++A)~S := (List.Perm.cons _ List.perm_append_comm).trans hp
        exact rotate_singleton_side17 L hn ht hBnd hp' hB hA hiB hiA hOne (by omega)
    · exact ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,by omega⟩
  obtain ⟨X,Y,w,hperm,hX,hY,hXi,hYi,hx,hy,hsmall⟩ := hs
  have hcut := degree_sum_bound_with_split L (w::(X++Y)) (X++Y) w (List.Perm.refl _)
  have hww : L.deg (w::(X++Y)) w=L.deg (X++Y) w := by simp [Graph.deg,L.loopless]
  rw [hww,L.deg_append,cross_split,ind_edges_zero L hXi,ind_edges_zero L hYi] at hcut
  have he := L.edges2_perm hperm
  refine ⟨X,Y,w,hperm,hX,hY,hXi,hYi,hx,hy,hsmall,?_⟩
  omega


omit [DecidableEq V] in
theorem rectangle_rows_upper (A B Z : List V) (hZn : Z.Nodup) (hZB : Z⊆B)
    (hNo : ∀ a∈A,∀ b∈Z,L.adj a b=false) :
    L.cross A B≤(A.length : Int)*B.length-(A.length : Int)*Z.length := by
  have hh := L.cross_le_of_deg A B (B.length-Z.length) (fun u hu => by
    have hc := nonneigh_count L hZn hZB (hNo u hu)
    omega)
  rw [Int.ofNat_sub (hZn.length_le_of_subset hZB),Int.mul_sub] at hh
  exact hh

theorem two_missing_rectangles (A B X Y U W : List V)
    (hAn : A.Nodup) (hXn : X.Nodup) (hYn : Y.Nodup) (hUn : U.Nodup) (hWn : W.Nodup)
    (hXA : X⊆A) (hYB : Y⊆B) (hUA : U⊆A) (hWB : W⊆B)
    (hDis : ∀ a∈U,a∉X)
    (hXY : ∀ a∈X,∀ b∈Y,L.adj a b=false)
    (hUW : ∀ a∈U,∀ b∈W,L.adj a b=false) :
    (X.length : Int)*Y.length+(U.length : Int)*W.length ≤
      (A.length : Int)*B.length-L.cross A B := by
  let R := A.filter (fun v => !X.contains v)
  have hRX : R++X~A := Graph.subset_perm A X hAn hXn hXA
  have hRn : R.Nodup := (List.filter_sublist ..).nodup hAn
  have hUR : U⊆R := fun u hu => List.mem_filter.mpr ⟨hUA hu,by simp [hDis u hu]⟩
  let T := R.filter (fun v => !U.contains v)
  have hTU : T++U~R := Graph.subset_perm R U hRn hUn hUR
  have hx := rectangle_rows_upper L X B Y hYn hYB hXY
  have hu := rectangle_rows_upper L U B W hWn hWB hUW
  have ht := L.cross_le_of_deg T B B.length (fun u _ => List.length_filter_le _ _)
  have h1 := L.cross_perm_left hRX B
  have h2 := L.cross_perm_left hTU B
  rw [L.cross_append_left] at h1 h2
  have h3 := hRX.length_eq
  have h4 := hTU.length_eq
  rw [List.length_append] at h3 h4
  have hsum : A.length=(T.length+U.length)+X.length := by omega
  rw [hsum,Int.natCast_add,Int.natCast_add,Int.add_mul,Int.add_mul]
  omega

theorem no_core17_small_cover {S A B : List V} {z : V}
    (hn : S.Nodup) (ht : EG617R7Light.TriangleFreeOn L S)
    (hp : z::(A++B)~S) (hA : A.length=8) (hB : B.length=8)
    (h1 : 1≤L.deg A z) (h2 : 1≤L.deg B z) (h5 : L.deg A z+L.deg B z≤5)
    (hmiss : 64-L.cross A B≤(L.deg A z:Int)+L.deg B z)
    (P : V→Bool)
    (hC1 : ((z::A).filter P).length≤L.deg A z+3)
    (hC2 : ((z::B).filter P).length≤L.deg B z+3)
    (hU : ∀ a∈S,∀ b∈S,P a=false → P b=false → L.adj a b=false) : False := by
  classical
  let p := L.deg A z
  let q := L.deg B z
  let X := A.filter (fun v => !P v)
  let Y := B.filter (fun v => !P v)
  let Az := A.filter (L.adj z)
  let Bz := B.filter (L.adj z)
  have hn' := hp.symm.nodup hn
  obtain ⟨_,hAn,hBn,_⟩ := (show z∉A++B ∧ A.Nodup ∧ B.Nodup ∧ (∀ a∈A,∀ b∈B,a≠b) from
    ⟨(List.nodup_cons.mp hn').1,List.nodup_append.mp (List.nodup_cons.mp hn').2⟩)
  have haS : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbS : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzS : z∈S := hp.subset (List.mem_cons_self ..)
  have hXn : X.Nodup := (List.filter_sublist ..).nodup hAn
  have hYn : Y.Nodup := (List.filter_sublist ..).nodup hBn
  have hXsub : X⊆A := (List.filter_sublist ..).subset
  have hYsub : Y⊆B := (List.filter_sublist ..).subset
  have hXL := (List.filter_append_perm P A).length_eq
  have hYL := (List.filter_append_perm P B).length_eq
  rw [List.length_append,hA] at hXL
  rw [List.length_append,hB] at hYL
  change (A.filter P).length+X.length=8 at hXL
  change (B.filter P).length+Y.length=8 at hYL
  change 1≤p at h1
  change 1≤q at h2
  change p+q≤5 at h5
  change 64-L.cross A B≤(p:Int)+q at hmiss
  have hXY (a : V) (ha : a∈X) (b : V) (hb : b∈Y) : L.adj a b=false := by
    exact hU a (haS (hXsub ha)) b (hbS (hYsub hb))
      (by simpa using (List.mem_filter.mp ha).2) (by simpa using (List.mem_filter.mp hb).2)
  have hNum : ∀ a b : Fin 6, 1≤a.val → 1≤b.val → a.val+b.val≤5 →
      a.val+b.val<(6-a.val)*(6-b.val) ∧
      a.val+b.val<a.val*b.val+(5-a.val)*(5-b.val) := by decide +kernel
  have hh := hNum ⟨p,by omega⟩ ⟨q,by omega⟩ h1 h2 h5
  change p+q<(6-p)*(6-q) ∧ p+q<p*q+(5-p)*(5-q) at hh
  cases hZ : P z with
  | true =>
    simp only [List.filter_cons,hZ,ite_true,List.length_cons] at hC1 hC2
    have hRect := two_missing_rectangles L A B [] [] X Y hAn List.nodup_nil List.nodup_nil hXn hYn
      (by simp) (by simp) hXsub hYsub (by simp)
      (by simp) hXY
    simp only [List.length_nil,Int.natCast_zero,Int.zero_mul,Int.zero_add,hA,hB] at hRect
    have hLB : (6-p)*(6-q)≤X.length*Y.length :=
      Nat.mul_le_mul (by change (A.filter P).length+1≤p+3 at hC1; omega)
        (by change (B.filter P).length+1≤q+3 at hC2; omega)
    have hContr : X.length*Y.length≤p+q := by
      have hh' : (X.length:Int)*Y.length≤(p:Int)+q := by omega
      exact_mod_cast hh'
    omega
  | false =>
    simp only [List.filter_cons,hZ,Bool.false_eq_true,ite_false] at hC1 hC2
    have hAzA : Az⊆A := (List.filter_sublist ..).subset
    have hBzB : Bz⊆B := (List.filter_sublist ..).subset
    have hDis (u : V) (hu : u∈X) : u∉Az := by
      intro h
      have hb := hU z hzS u (haS (hXsub hu)) hZ (by simpa using (List.mem_filter.mp hu).2)
      rw [(List.mem_filter.mp h).2] at hb
      contradiction
    have hAzBz (a : V) (ha : a∈Az) (b : V) (hb : b∈Bz) : L.adj a b=false :=
      ht z hzS a (haS (hAzA ha)) b (hbS (hBzB hb))
        (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
    have hRect := two_missing_rectangles L A B Az Bz X Y hAn
      ((List.filter_sublist ..).nodup hAn) ((List.filter_sublist ..).nodup hBn) hXn hYn
      hAzA hBzB hXsub hYsub hDis hAzBz hXY
    change (p:Int)*q+(X.length:Int)*Y.length≤(A.length:Int)*B.length-L.cross A B at hRect
    rw [hA,hB] at hRect
    have hLB : (5-p)*(5-q)≤X.length*Y.length :=
      Nat.mul_le_mul (by change (A.filter P).length≤p+3 at hC1; omega)
        (by change (B.filter P).length≤q+3 at hC2; omega)
    have hContr : p*q+X.length*Y.length≤p+q := by
      have hh' : (p:Int)*q+(X.length:Int)*Y.length≤(p:Int)+q := by omega
      exact_mod_cast hh'
    omega

theorem no_nine_clique_bounds_neigh_complement (G : Graph V)
    {F : List V} {x : V} (hx : x∈F)
    (hno : ∀ Q : List V, Q⊆F → Clique G Q → Q.length=9 → False) :
    (complement G).Bound (F.filter (G.adj x)) 7 := by
  intro I hI hi
  by_cases hh : I.length≤7
  · exact hh
  let T := I.take 8
  have hs : T<+I := List.take_sublist ..
  have ht : T.length=8 := by simp [T,List.length_take,Nat.min_eq_left (show 8≤I.length by omega)]
  have hM : (complement G).Ind T :=
    ⟨hs.nodup hi.1,fun v hv w hw => hi.2 v (hs.subset hv) w (hs.subset hw)⟩
  have hc := complement_ind_clique G hM
  have hh' (v : V) (hv : v∈T) := List.mem_filter.mp (hI (hs.subset hv))
  have hQ : x::T⊆F := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun h => h ▸ hx) (fun h => (hh' v h).1)
  have hn : x∉T := by
    intro h
    have q := (hh' x h).2
    rw [G.loopless] at q
    contradiction
  have hcQ : Clique G (x::T) := by
    refine ⟨List.nodup_cons.mpr ⟨hn,hc.1⟩, ?_⟩
    intro u hu v hv huv
    rcases List.mem_cons.mp hu with huhead|hut
    · rcases List.mem_cons.mp hv with hvhead|hvt
      · exact False.elim (huv (huhead.trans hvhead.symm))
      · rw [huhead]; exact (hh' _ hvt).2
    · rcases List.mem_cons.mp hv with hvhead|hvt
      · rw [hvhead]; exact (G.symm _ _).trans (hh' _ hut).2
      · exact hc.2 u hut v hvt huv
  exact False.elim (hno (x::T) hQ hcQ (by simp [ht]))
end
#print axioms no_core17_small_cover
#print axioms two_missing_rectangles
#print axioms dense17_small_exception
#print axioms dense17_two_templates
#print axioms dense17_template_ledger
section Colour
variable {c : Fin 82 → Fin 82 → Fin 9}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_pair_cover9_cap (T : List (Fin 82)) (hn : T.Nodup) (hT : T.length=9)
    {a b : Fin 82} (ha : a∉T) (hb' : b∉T) (hab : (complement G).adj a b=true) :
    ((T.filter (fun v => (colorGraph c hs i).adj a v || (colorGraph c hs i).adj b v)).length : Int)
      ≤3+(complement G).edges2 T/2 := by
  let L := G
  let M := complement L
  obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp hab
  have hn' : (a::b::T).Nodup := List.nodup_cons.mpr
    ⟨by simp [hne,ha],List.nodup_cons.mpr ⟨hb',hn⟩⟩
  have hcap := colour_cap11 hs hb i (a::b::T) hn' (by simp [hT])
  change L.edges2 (a::b::T)≤78 at hcap
  have hsplit := cross_split L [a,b] T
  have hI := ind_edges_zero L (ind_pair L hne hno)
  change L.edges2 (a::b::T)=L.edges2 [a,b]+L.edges2 T+2*L.cross [a,b] T at hsplit
  have hC := compl_edge_sum L hn hT
  change L.edges2 T+M.edges2 T=72 at hC
  have hcover := count_dominated_le_cross L T [a,b]
  change ((T.filter (fun v => L.adj a v || (L.adj b v || false))).length : Int)≤L.cross [a,b] T at hcover
  simp only [Bool.or_false] at hcover
  change ((T.filter (fun v => L.adj a v || L.adj b v)).length : Int)≤3+M.edges2 T/2
  omega

include hb in
theorem no_core17_with_nonneighbour_pair
    {S W : List (Fin 82)} (hWn : W.Nodup) (hWL : W.length=17) (hWS : W⊆S)
    (h3 : (colorGraph c hs i).Bound S 3) (h2 : (colorGraph c hs i).Bound W 2)
    (hNo : ∀ Q : List (Fin 82),Q⊆W → Clique G Q → Q.length=9 → False)
    (h128 : 128≤(complement G).edges2 W)
    {a b : Fin 82} (haS : a∈S) (hbS : b∈S) (haW : a∉W) (hbW : b∉W)
    (hab : (complement G).adj a b=true) : False := by
  let L := G
  let M := complement L
  let P := fun u => L.adj a u || L.adj b u
  obtain ⟨A,B,z,hp,hA,hB,hAi,hBi,hp0,hq0,h5,hmiss⟩ :=
    dense17_small_exception M hWn hWL (trianglefree_complement_of_bound_two L h2)
      (complement_bound8_of_no9 L hNo) h128
  have hn' := hp.symm.nodup hWn
  obtain ⟨hz,hnAB⟩ := List.nodup_cons.mp hn'
  obtain ⟨hAn,hBn,_⟩ := List.nodup_append.mp hnAB
  have hcA : z::A⊆W := fun _ h => hp.subset
    ((List.mem_cons.mp h).elim (fun h => List.mem_cons.mpr (Or.inl h))
      (fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  have hcB : z::B⊆W := fun _ h => hp.subset
    ((List.mem_cons.mp h).elim (fun h => List.mem_cons.mpr (Or.inl h))
      (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)))
  have hRow (T : List (Fin 82)) (hi : M.Ind T) (hT : T.length=8)
      (hZ : z∉T) (hTW : z::T⊆W) :
      ((z::T).filter P).length≤M.deg T z+3 := by
    have hh := colour_pair_cover9_cap hs hb i (z::T) (List.nodup_cons.mpr ⟨hZ,hi.1⟩)
      (by simp [hT]) (fun h => haW (hTW h)) (fun h => hbW (hTW h)) hab
    change (((z::T).filter P).length : Int)≤3+M.edges2 (z::T)/2 at hh
    rw [attached_to_ind M hi] at hh
    omega
  have hc1 := hRow A hAi hA (fun h => hz (List.mem_append_left _ h)) hcA
  have hc2 := hRow B hBi hB (fun h => hz (List.mem_append_right _ h)) hcB
  have hJ : [a,b]⊆S := by simpa using And.intro haS hbS
  have hDis : ∀ w∈W,w∉[a,b] := by
    intro w hw
    simp [show w≠a from fun h => haW (h ▸ hw),show w≠b from fun h => hbW (h ▸ hw)]
  obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp hab
  obtain ⟨hU,_⟩ := shell_outside_budget L S W [a,b] hWS hJ hDis (ind_pair L hne hno) h3
  have hUmem (w : Fin 82) (hw : w∈W) (hP : P w=false) : w∈L.outside W [a,b] := by
    have hh : L.adj a w=false ∧ L.adj b w=false := by simpa [P,Bool.or_eq_false_iff] using hP
    exact L.outside_mem.mpr ⟨hw,hDis w hw,by simpa using hh⟩
  have hUn (u : Fin 82) (hu : u∈W) (v : Fin 82) (hv : v∈W)
      (hPu : P u=false) (hPv : P v=false) : M.adj u v=false := by
    cases h : M.adj u v
    · rfl
    · obtain ⟨hne,hf⟩ := (complement_true_iff L u v).mp h
      have hh := hU [u,v] (by simpa using And.intro (hUmem u hu hPu) (hUmem v hv hPv))
        (ind_pair L hne hf)
      simp at hh
  exact no_core17_small_cover M hWn (trianglefree_complement_of_bound_two L h2)
    hp hA hB hp0 hq0 h5 hmiss P hc1 hc2 hUn

include hb in
theorem order26_27_only_core16 (S : List (Fin 82)) (hn : S.Nodup)
    {n : Nat} (hS : S.length=n) (hRange : n=26 ∨ n=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False)
    (he : (colorGraph c hs i).edges2 S≤if n=26 then 240 else 270) :
    ∃ x∈S, let L := G
           let W := L.outside S [x]
           let M := complement L
           (∀ y∈S,L.deg S x≤L.deg S y) ∧ L.Bound W 2 ∧
           W.length=16 ∧ L.deg S x=n-17 ∧ 112≤M.edges2 W ∧
           (n=27 → ∀ y∈S,L.deg S y=10) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,hmin,hW2,hh⟩ := order26_27_minimum_pivot hs hb i S hn hS hRange h3 hNo he
  refine ⟨x,hx,hmin,hW2,?_⟩
  rcases hh with ⟨h17,hd,h128⟩|hh
  · let N := S.filter (L.adj x)
    let W := L.outside S [x]
    have hNS : N⊆S := (List.filter_sublist ..).subset
    have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
    have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
    have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
    have hN7 := no_nine_clique_bounds_neigh_complement L hx hNo
    have hNL : N.length=n-18 := hd
    have hpair : ∃ a∈N,∃ b∈N,M.adj a b=true := by
      apply Classical.byContradiction
      intro hno
      have hi : M.Ind N := ⟨hNn,fun a ha b hb' => by
        cases h : M.adj a b
        · rfl
        · exact False.elim (hno ⟨a,ha,b,hb',h⟩)⟩
      have h := hN7 N (fun _ x => x) hi
      change N.length≤7 at h
      rcases hRange with rfl|rfl <;> omega
    obtain ⟨a,ha,b,hb',hab⟩ := hpair
    have hD (u : Fin 82) (hu : u∈N) : u∉W := by
      intro hh
      have hh' := (L.outside_mem.mp hh).2.2 x (by simp)
      rw [(List.mem_filter.mp hu).2] at hh'
      contradiction
    exact False.elim (no_core17_with_nonneighbour_pair hs hb i hWn h17 hWS h3 hW2
      (fun Q hQ => hNo Q (fun _ w => hWS (hQ w))) h128 (hNS ha) (hNS hb') (hD a ha) (hD b hb') hab)
  · exact hh

include hb in
theorem order27_regular_core_sieves (S : List (Fin 82)) (hn : S.Nodup) (hS : S.length=27)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 82),Q⊆S → Clique G Q → Q.length=9 → False) :
    ∃ x∈S, let L := G
           let W := L.outside S [x]
           let N := S.filter (L.adj x)
           let M := complement L
           (∀ y∈S,L.deg S y=10) ∧ W.length=16 ∧ N.length=10 ∧ L.Bound W 2 ∧
           112≤M.edges2 W ∧ M.edges2 W≤128 ∧
           (∀ u∈W, L.deg N u+5=M.deg W u) ∧
           (∀ u∈W,∀ v∈W,M.adj u v=true → 13≤M.deg W u+M.deg W v) := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,_,hW2,h16,h10,h112,hreg⟩ :=
    order26_27_only_core16 hs hb i S hn hS (Or.inr rfl) h3 hNo
      (by simpa using colour_cap27 hs hb i S hn hS)
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hM8 := complement_bound8_of_no9 L (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv)))
  have ht := trianglefree_complement_of_bound_two L hW2
  have hMax : ∀ v∈W,M.deg W v≤8 := fun v hv =>
    hM8 _ (List.filter_sublist ..).subset (triangle_neigh_ind M hWn ht hv)
  have he := M.cross_le_of_deg W W 8 hMax
  change M.edges2 W≤(W.length:Int)*8 at he
  rw [h16] at he
  have h128 : M.edges2 W≤128 := by omega
  have hN10 : N.length=10 := h10
  have hreg' (u : Fin 82) (hu : u∈S) : L.deg S u=10 := hreg rfl u hu
  have hcol (u : Fin 82) (hu : u∈W) : L.deg N u+5=M.deg W u := by
    have hh := compl_degree_add L hWn hu
    change L.deg W u+M.deg W u=W.length-1 at hh
    rw [h16] at hh
    have hperm := closed_neigh_perm L hn hx
    have hD := (hperm.filter (L.adj u)).length_eq
    change L.deg (x::(N++W)) u=L.deg S u at hD
    rw [show x::(N++W)=[x]++(N++W) from rfl,L.deg_append,L.deg_append,hreg' u (hWS hu)] at hD
    have hNo := (L.outside_mem.mp hu).2.2 x (by simp)
    have hNo' : L.adj u x=false := (L.symm _ _).trans hNo
    have h0 : L.deg [x] u=0 := by simp [Graph.deg,hNo']
    rw [h0] at hD
    omega
  refine ⟨x,hx,hreg',h16,hN10,hW2,h112,h128,hcol,?_⟩
  intro u hu v hv huv
  change u∈W at hu
  change v∈W at hv
  change M.adj u v=true at huv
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
  rw [hN10] at h
  have hcu := hcol u hu
  have hcv := hcol v hv
  change 13≤M.deg W u+M.deg W v
  omega


end Colour
#print axioms order26_27_only_core16
#print axioms order27_regular_core_sieves
#print axioms no_core17_with_nonneighbour_pair

end EG617R9Terminal

