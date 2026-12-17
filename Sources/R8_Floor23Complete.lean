import R8_SharpBoundaries
/- Sharp local 23-vertex floor for the r=8 case of Erdős #617.
   Compare Robert Sneiderman, r7-r8/main.tex, Lemma r8-p323. -/

namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light

section
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem cross_eq_implies_degree (T S : List V) (d : Nat)
    (hu : ∀ x∈T,L.deg S x≤d) (he : L.cross T S=(T.length : Int)*d) :
    ∀ x∈T,L.deg S x=d := by
  induction T with
  | nil => simp
  | cons y U ih =>
    have hy := hu y (by simp)
    have hU (x : V) (hx : x∈U) := hu x (by simp [hx])
    have hcross := L.cross_le_of_deg U S d hU
    simp only [L.cross_cons,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,Int.add_mul,Int.one_mul] at he
    have ed : L.deg S y=d := by omega
    have ec : L.cross U S=(U.length : Int)*d := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ed
    · exact ih hU ec x hx

omit [DecidableEq V] in
theorem equality15_has_deg7_pair {S : List V}
    (hn : S.Nodup) (hS : S.length=15) (htri : EG617R7Light.TriangleFreeOn L S)
    (hBnd : L.Bound S 7) (h100 : L.edges2 S=100) :
    ∃ x∈S,∃ y∈S,L.adj x y=true ∧ L.deg S x=7 ∧ L.deg S y=7 := by
  have hmax : ∀ v∈S,L.deg S v≤7 := fun v hv =>
    hBnd _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn htri hv)
  let H := S.filter (fun v => decide (L.deg S v=7))
  let R := S.filter (fun v => !decide (L.deg S v=7))
  have hHS : H⊆S := (List.filter_sublist ..).subset
  have hRS : R⊆S := (List.filter_sublist ..).subset
  have hf : H++R~S := List.filter_append_perm _ S
  have hRl := hf.length_eq
  rw [List.length_append,hS] at hRl
  have hdH : ∀ v∈H,L.deg S v=7 := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hdR : ∀ v∈R,L.deg S v≤6 := by
    intro v hv
    have hh := (List.mem_filter.mp hv).2
    have hh' : L.deg S v≠7 := by simpa using hh
    have hd := hmax v (hRS hv)
    omega
  have hH := L.cross_le_of_deg H S 7 (fun v hv => Nat.le_of_eq (hdH v hv))
  have hR := L.cross_le_of_deg R S 6 hdR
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

theorem equality15_partition_degrees {S : List V}
    (hn : S.Nodup) (hS : S.length=15) (htri : EG617R7Light.TriangleFreeOn L S)
    (hb : L.Bound S 7) (hmax : ∀ x∈S,L.deg S x≤7)
    {x y : V} (hx : x∈S) (hy : y∈S) (ha : L.adj x y=true)
    (hx6 : L.deg S x=7) (hy6 : L.deg S y=7) (h100 : L.edges2 S=100) :
    ∃ (A B : List V) (z : V),
      (z::(A++B))~S ∧ A.length=7 ∧ B.length=7 ∧ L.Ind A ∧ L.Ind B ∧
      let p := L.deg A z
      let q := L.deg B z
      1≤p ∧ 1≤q ∧ p+q≤7 ∧ (p=1 ∨ q=1) ∧
      (∀ a∈A,L.deg S a = if L.adj z a then 8-q else 7) ∧
      (∀ b∈B,L.deg S b = if L.adj z b then 8-p else 7) := by
  let A := S.filter (L.adj x)
  let B := S.filter (L.adj y)
  have hAl : A.length=7 := hx6
  have hBl : B.length=7 := hy6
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
  let P := A.filter (L.adj z)
  let Q := B.filter (L.adj z)
  let p := P.length
  let q := Q.length
  have hp0 : 1≤p := by
    obtain ⟨a,haA,hza⟩ := hza
    exact List.length_pos_iff_exists_mem.mpr ⟨a,List.mem_filter.mpr ⟨haA,hza⟩⟩
  have hq0 : 1≤q := by
    obtain ⟨b,hbB,hzb⟩ := hzb
    exact List.length_pos_iff_exists_mem.mpr ⟨b,List.mem_filter.mpr ⟨hbB,hzb⟩⟩
  have hp6 : p≤7 := by have h := List.length_filter_le (L.adj z) A; change p≤A.length at h; omega
  have hq6 : q≤7 := by have h := List.length_filter_le (L.adj z) B; change q≤B.length at h; omega
  have hpD := L.deg_lt_size hz
  have hDz : L.deg D z=0 := by omega
  have hpS : D++(A++B)~S := Graph.subset_perm S (A++B) hn
    (List.nodup_append.mpr ⟨hAi.1,hBi.1,hab⟩) hAB
  have hdeg := (hpS.filter (L.adj z)).length_eq
  change L.deg (D++(A++B)) z=L.deg S z at hdeg
  rw [L.deg_append,L.deg_append,hDz] at hdeg
  change 0+(p+q)=L.deg S z at hdeg
  have hpQ : ∀ v∈P,∀ w∈Q,v≠w := fun v hv w hw =>
    hab v (List.mem_filter.mp hv).1 w (List.mem_filter.mp hw).1
  have hPQn : (P++Q).Nodup := List.nodup_append.mpr
    ⟨(List.filter_sublist ..).nodup hAi.1,(List.filter_sublist ..).nodup hBi.1,hpQ⟩
  have hzPQ : z∉P++Q := by
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hzA (List.mem_filter.mp h).1
    · exact hzB (List.mem_filter.mp h).1
  let C := z::(P++Q)
  have hCn : C.Nodup := List.nodup_cons.mpr ⟨hzPQ,hPQn⟩
  have hCS : C⊆S := by
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · exact h ▸ hzS
    · rcases List.mem_append.mp h with h|h
      · exact hAS (List.mem_filter.mp h).1
      · exact hBS (List.mem_filter.mp h).1
  let R := S.filter (fun v => !C.contains v)
  have hRS : R⊆S := (List.filter_sublist ..).subset
  have hRR : R++C~S := Graph.subset_perm S C hn hCn hCS
  have hRl := hRR.length_eq
  simp only [List.length_append,C,List.length_cons,hS] at hRl
  change R.length+(p+q+1)=15 at hRl
  have hCP := L.cross_le_of_deg P S (8-q) (degree_bound_at_cover15 L hS hzS
      hAi hBi.1 hAS hBS hab htri hAl)
  have hCQ := L.cross_le_of_deg Q S (8-p) (degree_bound_at_cover15 L hS hzS
      hBi hAi.1 hBS hAS (fun b hb' a ha' => Ne.symm (hab a ha' b hb')) htri hBl)
  have hCR := L.cross_le_of_deg R S 7 (fun v hv => hmax v (hRS hv))
  have he := L.cross_perm_left hRR S
  rw [L.cross_append_left] at he
  change L.cross R S+ L.cross (z::(P++Q)) S=L.edges2 S at he
  rw [L.cross_cons,L.cross_append_left,← hdeg] at he
  change L.cross P S≤(p:Int)*((8-q : Nat):Int) at hCP
  change L.cross Q S≤(q:Int)*((8-p : Nat):Int) at hCQ
  rw [Int.ofNat_sub (by omega : q≤8),Int.mul_sub] at hCP
  rw [Int.ofNat_sub (by omega : p≤8),Int.mul_sub] at hCQ
  have hprod := Int.mul_nonneg (show 0≤(p:Int)-1 by omega) (show 0≤(q:Int)-1 by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at hprod
  rw [Int.mul_comm (q:Int) (p:Int)] at hCQ
  rw [h100] at he
  have hpq0 : ((p:Int)-1)*((q:Int)-1)=0 := by
    simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]
    omega
  have hpq1 : p=1 ∨ q=1 := by
    rcases Int.mul_eq_zero.mp hpq0 with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hcP : L.cross P S=(P.length : Int)*(8-q : Nat) := by
    change L.cross P S=(p : Int)*((8-q : Nat):Int)
    rw [Int.ofNat_sub (by omega : q≤8),Int.mul_sub]
    omega
  have hcQ : L.cross Q S=(Q.length : Int)*(8-p : Nat) := by
    change L.cross Q S=(q : Int)*((8-p : Nat):Int)
    rw [Int.ofNat_sub (by omega : p≤8),Int.mul_sub,Int.mul_comm (q:Int) (p:Int)]
    omega
  have hcR : L.cross R S=(R.length : Int)*7 := by omega
  have hDrep : D=[z] := by
    obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp hD1
    have hh : z=t := by simpa [ht] using hz
    exact ht.trans (congrArg (fun u => [u]) hh.symm)
  have hSA : (z::(A++B))~S := by simpa [hDrep] using hpS
  have hzdeg := hmax z hzS
  refine ⟨A,B,z,hSA,hAl,hBl,hAi,hBi,hp0,hq0,by change p+q≤7; omega,hpq1,?_,?_⟩
  · intro a ha'
    change L.deg S a=(if L.adj z a then 8-q else 7)
    cases h : L.adj z a with
    | true =>
      simp only [ite_true]
      exact cross_eq_implies_degree L P S (8-q)
        (degree_bound_at_cover15 L hS hzS hAi hBi.1 hAS hBS hab htri hAl)
        hcP a (List.mem_filter.mpr ⟨ha',h⟩)
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have hR : a∈R := by
        apply List.mem_filter.mpr
        refine ⟨hAS ha',?_⟩
        simp [C,P,h,show a≠z from fun hh => hzA (hh ▸ ha'),
          show a∉Q from fun h' => hab a ha' a (List.mem_filter.mp h').1 rfl]
      exact cross_eq_implies_degree L R S 7 (fun v hv => hmax v (hRS hv)) hcR a hR
  · intro b hb'
    change L.deg S b=(if L.adj z b then 8-p else 7)
    cases h : L.adj z b with
    | true =>
      simp only [ite_true]
      exact cross_eq_implies_degree L Q S (8-p)
        (degree_bound_at_cover15 L hS hzS hBi hAi.1 hBS hAS
          (fun b hb' a ha' => Ne.symm (hab a ha' b hb')) htri hBl)
        hcQ b (List.mem_filter.mpr ⟨hb',h⟩)
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have hR : b∈R := by
        apply List.mem_filter.mpr
        refine ⟨hBS hb',?_⟩
        simp [C,Q,h,show b≠z from fun hh => hzB (hh ▸ hb'),
          show b∉P from fun h' => hab b (List.mem_filter.mp h').1 b hb' rfl]
      exact cross_eq_implies_degree L R S 7 (fun v hv => hmax v (hRS hv)) hcR b hR

omit [DecidableEq V] in
theorem equality15_cross_structure {S A B : List V} {z : V}
    (hn : S.Nodup) (hS : S.length=15)
    (ht : EG617R7Light.TriangleFreeOn L S)
    (hp : z::(A++B)~S) (hAl : A.length=7) (hBl : B.length=7) (hAi : L.Ind A)
    (hdeg : ∀ a∈A,L.deg S a=if L.adj z a then 8-L.deg B z else 7)
    {a b : V} (ha : a∈A) (hb : b∈B) :
    L.adj a b= !(L.adj z a && L.adj z b) := by
  have hn' := hp.symm.nodup hn
  obtain ⟨hz,hnAB⟩ := List.nodup_cons.mp hn'
  obtain ⟨_,hBn,hab⟩ := List.nodup_append.mp hnAB
  have haS : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbS : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzS : z∈S := hp.subset (List.mem_cons_self ..)
  have no_missing (T : List V) (hTn : T.Nodup) (hTS : T⊆S) (hbT : b∉T)
      (hTno : ∀ u∈T,L.adj a u=false) (hfull : T.length+L.deg S a=15) :
      L.adj a b=true := by
    cases h : L.adj a b with
    | true => rfl
    | false =>
      have hN := nonneigh_count L (List.nodup_cons.mpr ⟨hbT,hTn⟩)
        (show b::T⊆S from fun u hu => (List.mem_cons.mp hu).elim
          (fun h => h ▸ hbS hb) (fun h => hTS h))
        (fun u hu => (List.mem_cons.mp hu).elim (fun hh => hh ▸ h) (fun hh => hTno u hh))
      rw [List.length_cons,hS] at hN
      omega
  cases hza : L.adj z a with
  | false =>
    simp only [Bool.false_and,Bool.not_false]
    have haz : L.adj a z=false := (L.symm _ _).trans hza
    have ha7 : L.deg S a=7 := by simpa [hza] using hdeg a ha
    have hnZA : (z::A).Nodup := List.nodup_cons.mpr
      ⟨fun h => hz (List.mem_append_left _ h),hAi.1⟩
    have hzs : z::A⊆S := fun v h => (List.mem_cons.mp h).elim
      (fun hh => hh ▸ hzS) (fun hh => haS hh)
    have hbza : b∉z::A := by
      intro h
      rcases List.mem_cons.mp h with hh|hh
      · exact hz (List.mem_append_right _ (hh ▸ hb))
      · exact hab b hh b hb rfl
    exact no_missing (z::A) hnZA hzs hbza
      (fun v h => (List.mem_cons.mp h).elim (fun hh => hh ▸ haz) (fun hh => hAi.2 a ha v hh))
      (by simp [hAl,ha7])
  | true =>
    cases hzb : L.adj z b with
    | true =>
      simp only [Bool.and_self,Bool.not_true]
      exact ht z hzS a (haS ha) b (hbS hb) hza hzb
    | false =>
      simp only [Bool.and_false,Bool.not_false]
      let Q := B.filter (L.adj z)
      have hQn : Q.Nodup := (List.filter_sublist ..).nodup hBn
      have hQB : Q⊆B := (List.filter_sublist ..).subset
      have hbQ : b∉Q := by simp [Q,hzb]
      have hAQ : (A++Q).Nodup := List.nodup_append.mpr
        ⟨hAi.1,hQn,fun u hu v hv => hab u hu v (hQB hv)⟩
      have hAQS : A++Q⊆S := fun _ h => (List.mem_append.mp h).elim
        (fun hh => haS hh) (fun hh => hbS (hQB hh))
      have hbAQ : b∉A++Q := by simp [show b∉A from fun h => hab b h b hb rfl,hbQ]
      have hNo (u : V) (hu : u∈A++Q) : L.adj a u=false := by
        rcases List.mem_append.mp hu with hu|hu
        · exact hAi.2 a ha u hu
        · exact ht z hzS a (haS ha) u (hbS (hQB hu)) hza (List.mem_filter.mp hu).2
      have hdegree := hdeg a ha
      rw [hza,ite_eq_left rfl] at hdegree
      have hq : Q.length≤7 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq hBl)
      change L.deg S a=8-Q.length at hdegree
      exact no_missing (A++Q) hAQ hAQS hbAQ hNo
        (by rw [List.length_append,hAl]; omega)

theorem equality15_split_structure {S : List V}
    (hn : S.Nodup) (hS : S.length=15)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 7) (he : L.edges2 S=100) :
    ∃ (A B : List V) (z : V),
      (z::(A++B))~S ∧ A.length=7 ∧ B.length=7 ∧ L.Ind A ∧ L.Ind B ∧
      L.deg A z=1 ∧ 1≤L.deg B z ∧ L.deg B z≤6 ∧
      (∀ a∈A,∀ b∈B,L.adj a b= !(L.adj z a && L.adj z b)) := by
  obtain ⟨x,hx,y,hy,hxy,hdx,hdy⟩ := equality15_has_deg7_pair L hn hS ht hBnd he
  have hmax : ∀ v∈S,L.deg S v≤7 := fun v hv =>
    hBnd _ (List.filter_sublist ..).subset (triangle_neigh_ind L hn ht hv)
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hpq,h1,hda,hdb⟩ :=
    equality15_partition_degrees L hn hS ht hBnd hmax hx hy hxy hdx hdy he
  rcases h1 with h1|h1
  · exact ⟨A,B,z,hp,hA,hB,hiA,hiB,h1,hq0,by omega,
      fun a ha b hb => equality15_cross_structure L hn hS ht hp hA hB hiA hda ha hb⟩
  · have hs : z::(B++A)~S := (List.Perm.cons _ List.perm_append_comm).trans hp
    exact ⟨B,A,z,hs,hB,hA,hiB,hiA,h1,hp0,by omega,
      fun b hb a ha => equality15_cross_structure L hn hS ht hs hB hA hiB hdb hb ha⟩

omit [DecidableEq V] in
theorem ind_edges_zero {A : List V} (hi : L.Ind A) : L.edges2 A=0 := by
  have hg := L.cross_nonneg A A
  change 0≤L.edges2 A at hg
  have hu : L.edges2 A≤0 := L.cross_le_of_deg A A 0 (fun x hx => by
    have hh : A.filter (L.adj x)=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun y hy => by
        obtain ⟨hy,hxy⟩ := List.mem_filter.mp hy
        rw [hi.2 x hx y hy] at hxy
        contradiction)
    simp [Graph.deg,hh]) |> fun h => by simpa [Graph.edges2] using h
  omega

omit [DecidableEq V] in
theorem attached_to_ind {B : List V} {z : V} (hB : L.Ind B) :
    L.edges2 (z::B)=2*(L.deg B z : Int) := by
  have h := degree_sum_bound_with_split L (z::B) B z (List.Perm.refl _)
  have he : L.deg (z::B) z=L.deg B z := by simp [Graph.deg,L.loopless]
  rw [he,ind_edges_zero L hB,Int.add_zero] at h
  exact h

theorem equality15_cover_exchange {W A B : List V} {z : V} (P : V→Bool)
    (hn : W.Nodup) (hp : z::(A++B)~W)
    (hA : A.length=7) (hB : B.length=7) (hiA : L.Ind A) (hiB : L.Ind B)
    (hd : L.deg A z=1)
    (hcross : ∀ a∈A,∀ b∈B,L.adj a b= !(L.adj z a && L.adj z b))
    (hCn : (W.filter P).length=8) (hCe : 10≤L.edges2 (W.filter P))
    (hUn : ∀ x∈W,∀ y∈W,P x=false → P y=false → L.adj x y=false) :
    ∃ T : List V, T⊆W ∧ T.Nodup ∧ T.length=8 ∧ L.edges2 T≤4 ∧
      7≤(T.filter P).length := by
  have hn' := hp.symm.nodup hn
  obtain ⟨hz,hnAB⟩ := List.nodup_cons.mp hn'
  obtain ⟨_,hBn,hab⟩ := List.nodup_append.mp hnAB
  have hzA : z∉A := fun h => hz (List.mem_append_left _ h)
  have hzB : z∉B := fun h => hz (List.mem_append_right _ h)
  have haW : A⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbW : B⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzW : z∈W := hp.subset (List.mem_cons_self ..)
  have hF : (A.filter (L.adj z)).length=1 := hd
  obtain ⟨p,hpF⟩ := List.length_eq_one_iff.mp hF
  have hpA' : p∈A.filter (L.adj z) := by simp [hpF]
  obtain ⟨hpA,hzp⟩ := List.mem_filter.mp hpA'
  have hpW := haW hpA
  have hpB : p∉B := fun h => hab p hpA p h rfl
  have lone (a : V) (ha : a∈A) (hne : a≠p) : L.adj z a=false := by
    cases h : L.adj z a with
    | false => rfl
    | true =>
      have hh : a∈A.filter (L.adj z) := List.mem_filter.mpr ⟨ha,h⟩
      exact False.elim (hne (by simpa [hpF] using hh))
  let T0 := z::A
  have hT0 : T0⊆W := fun _ hv => (List.mem_cons.mp hv).elim
    (fun h => h ▸ hzW) (fun h => haW h)
  have hT0n : T0.Nodup := List.nodup_cons.mpr ⟨hzA,hiA.1⟩
  have hT0l : T0.length=8 := by simp [T0,hA]
  have hT0e : L.edges2 T0=2 := by rw [show T0=z::A from rfl,attached_to_ind L hiA,hd]; decide
  by_cases h0 : 7≤(T0.filter P).length
  · exact ⟨T0,hT0,hT0n,hT0l,by omega,h0⟩
  let U := T0.filter (fun v => !P v)
  have huLen := (List.filter_append_perm P T0).length_eq
  rw [List.length_append,hT0l] at huLen
  change (T0.filter P).length+U.length=8 at huLen
  have hUn' : U.Nodup := (List.filter_sublist ..).nodup hT0n
  have h2u : 2≤U.length := by omega
  have hRegular : ∃ a∈A,a≠p ∧ P a=false := by
    apply Classical.byContradiction
    intro hno
    have hUP : U⊆[z,p] := by
      intro u hu
      obtain ⟨huT,hPu⟩ := List.mem_filter.mp hu
      rcases List.mem_cons.mp huT with h|h
      · simp [h]
      · by_cases h' : u=p
        · simp [h']
        · have hf : P u=false := by simpa using hPu
          exact False.elim (hno ⟨u,h,h',hf⟩)
    by_cases hzU : z∈U
    · have hnotp : p∉U := by
        intro hh
        have h1 : P z=false := by simpa using (List.mem_filter.mp hzU).2
        have h2 : P p=false := by simpa using (List.mem_filter.mp hh).2
        have h := hUn z hzW p hpW h1 h2
        rw [hzp] at h
        contradiction
      have hs : U⊆[z] := by
        intro u hu
        have h := hUP hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        exact h.elim id (fun e => False.elim (hnotp (e ▸ hu)))
      have hh := hUn'.length_le_of_subset hs
      simp at hh
      omega
    · have hs : U⊆[p] := by
        intro u hu
        have h := hUP hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
        exact h.elim (fun e => False.elim (hzU (e ▸ hu))) id
      have hh := hUn'.length_le_of_subset hs
      simp at hh
      omega
  obtain ⟨a,ha,hne,hPa⟩ := hRegular
  have hBP : ∀ b∈B,P b=true := by
    intro b hb
    cases h : P b with
    | true => rfl
    | false =>
      have hbad := hUn a (haW ha) b (hbW hb) hPa h
      rw [hcross a ha b hb,lone a ha hne] at hbad
      simp at hbad
  have cover7 (x : V) : 7≤((x::B).filter P).length := by
    have hh : (B.filter P).length=B.length := List.length_filter_eq_length_iff.mpr hBP
    cases h : P x <;> simp [h,hh,hB]
  have hT1 : z::B⊆W := fun _ hv => (List.mem_cons.mp hv).elim
    (fun h => h ▸ hzW) (fun h => hbW h)
  have hT2 : p::B⊆W := fun _ hv => (List.mem_cons.mp hv).elim
    (fun h => h ▸ hpW) (fun h => hbW h)
  let q := L.deg B z
  have hq : q≤7 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq hB)
  have hqP : L.deg B p=7-q := by
    have hF' : B.filter (L.adj p)=B.filter (fun v => !L.adj z v) := by
      apply List.filter_congr
      intro v hv
      simp [hcross p hpA v hv,hzp]
    have hlen := (List.filter_append_perm (L.adj z) B).length_eq
    rw [List.length_append,hB] at hlen
    change q+(B.filter (fun v => !L.adj z v)).length=7 at hlen
    change (B.filter (L.adj p)).length=7-q
    rw [hF']
    omega
  have hT1e : L.edges2 (z::B)=2*(q:Int) := attached_to_ind L hiB
  have hT2e : L.edges2 (p::B)=2*((7-q : Nat):Int) := by rw [attached_to_ind L hiB,hqP]
  by_cases hl : q≤2
  · exact ⟨z::B,hT1,List.nodup_cons.mpr ⟨hzB,hBn⟩,by simp [hB],by omega,cover7 z⟩
  by_cases hh : 5≤q
  · exact ⟨p::B,hT2,List.nodup_cons.mpr ⟨hpB,hBn⟩,by simp [hB],by omega,cover7 p⟩
  let C := W.filter P
  have hcN : C.Nodup := (List.filter_sublist ..).nodup hn
  have hbC : B⊆C := fun _ hv => List.mem_filter.mpr ⟨hbW hv,hBP _ hv⟩
  let X := C.filter (fun v => !B.contains v)
  have hxp : X++B~C := Graph.subset_perm C B hcN hBn hbC
  have hxL := hxp.length_eq
  change C.length=8 at hCn
  rw [List.length_append,hB,hCn] at hxL
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp (show X.length=1 by omega)
  have htp : t::B~C := by simpa [ht] using hxp
  have htCases : t=z ∨ t=p := by
    by_cases htz : t=z
    · exact Or.inl htz
    by_cases htp' : t=p
    · exact Or.inr htp'
    have hnpZ : P z=false := by
      cases h : P z with
      | false => rfl
      | true =>
        have hzC : z∈C := List.mem_filter.mpr ⟨hzW,h⟩
        rcases List.mem_cons.mp (htp.symm.subset hzC) with h'|h'
        · exact False.elim (htz h'.symm)
        · exact False.elim (hzB h')
    have hnpP : P p=false := by
      cases h : P p with
      | false => rfl
      | true =>
        have hpC' : p∈C := List.mem_filter.mpr ⟨hpW,h⟩
        rcases List.mem_cons.mp (htp.symm.subset hpC') with h'|h'
        · exact False.elim (htp' h'.symm)
        · exact False.elim (hpB h')
    have hm := hUn z hzW p hpW hnpZ hnpP
    rw [hzp] at hm
    contradiction
  have he := L.edges2_perm htp
  change 10≤L.edges2 C at hCe
  rcases htCases with rfl|rfl
  · omega
  · omega

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem colour_floor3_23_sharp (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=23)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False) :
    182≤(colorGraph c hs i).edges2 S := by
  let L := G
  let M := complement L
  apply Classical.byContradiction
  intro hsmall
  have heven := L.edges2_even S
  change ¬182≤L.edges2 S at hsmall
  have he : L.edges2 S≤180 := by omega
  obtain ⟨x,hx,_,hWL,hWe,_,a,ha,b,hb',hab,hdeg,hU,hUb⟩ :=
    floor23_boundary hs hb i S hn hS h3 hNo he
  let W := L.outside S [x]
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hW2 : L.Bound W 2 := L.outside_bound h3 (L.ind_single x) (by simpa using hx)
  have noW : ∀ Q : List (Fin 65), Q⊆W → Clique L Q → Q.length=8 → False :=
    fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv))
  have hMb := complement_bound7_of_no8 L noW
  have hMt := trianglefree_complement_of_bound_two L hW2
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hdA,_,_,hcross⟩ :=
    equality15_split_structure M hWn hWL hMt hMb hWe
  have hOut {u : Fin 65} (hu : u∈S.filter (L.adj x)) : u∉W := by
    intro huw
    have h := (L.outside_mem.mp huw).2.2 x (by simp)
    rw [(List.mem_filter.mp hu).2] at h
    contradiction
  obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp hab
  let P := fun y => L.adj a y || L.adj b y
  have ⟨hlen,hden⟩ := floor23_cover_dense hs hb i W hWn hWL
    (hOut ha) (hOut hb') hne hno hdeg hU
  have hUn (u : Fin 65) (hu : u∈W) (v : Fin 65) (hv : v∈W)
      (hPu : P u=false) (hPv : P v=false) : M.adj u v=false := by
    by_cases h : M.adj u v=false
    · exact h
    have ht : M.adj u v=true := by cases he : M.adj u v <;> simp_all
    obtain ⟨hnuv,hL⟩ := (complement_true_iff L u v).mp ht
    have hUmem (w : Fin 65) (hw : w∈W) (hP : P w=false) :
        w∈L.outside W [a,b] := by
      have hh : L.adj a w=false ∧ L.adj b w=false := by
        simpa [P,Bool.or_eq_false_iff] using hP
      apply L.outside_mem.mpr
      exact ⟨hw,by
        simp [show w≠a from fun h => hOut ha (h ▸ hw),
          show w≠b from fun h => hOut hb' (h ▸ hw)],
        by simpa using hh⟩
    have hp : [u,v]⊆L.outside W [a,b] := by simpa using And.intro (hUmem u hu hPu) (hUmem v hv hPv)
    have hlen := hUb [u,v] hp (ind_pair L hnuv hL)
    simp at hlen
  obtain ⟨T,hTW,hTn,hT,hTE,hTP⟩ :=
    equality15_cover_exchange M P hWn hp hA hB hiA hiB hdA hcross hlen hden hUn
  have hh := small_cover_overlap hs hb i T hTn hT
    (fun h => hOut ha (hTW h)) (fun h => hOut hb' (hTW h)) hTE
  change (T.filter P).length≤6 at hh
  omega

end Colour
#print axioms colour_floor3_23_sharp
#print axioms equality15_has_deg7_pair
#print axioms equality15_partition_degrees
#print axioms equality15_split_structure
#print axioms equality15_cover_exchange
end EG617R8Terminal
