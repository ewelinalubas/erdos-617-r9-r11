import R8_Floor24Core
/-
  r = 8: analytic completeness of the dense 15-vertex complement templates.
  Instead of trusting the unlabelled graph catalogue for 49 and 50 edges,
  select adjacent degree-seven vertices and count deleted edges in a
  7-by-7 rectangle. A separate local color bound strengthens the row test.
-/

namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light

section
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem dense15_has_deg7_pair {S : List V}
    (hn : S.Nodup) (hS : S.length=15) (htri : EG617R7Light.TriangleFreeOn L S)
    (hBnd : L.Bound S 7) (h98 : 98≤L.edges2 S) :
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

theorem dense15_partition {S : List V} (hn : S.Nodup) (hS : S.length=15)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 7) (h98 : 98≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=7 ∧ B.length=7 ∧
      L.Ind A ∧ L.Ind B ∧ 1≤L.deg A z ∧ 1≤L.deg B z ∧ L.deg A z+L.deg B z≤7 := by
  obtain ⟨x,hx,y,hy,ha,hx6,hy6⟩ := dense15_has_deg7_pair L hn hS ht hBnd h98
  have htri := ht
  have hb := hBnd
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
  change L.deg S z≤7 at hmax
  exact ⟨A,B,z,hSA,hAl,hBl,hAi,hBi,hp0,hq0,by omega⟩

omit [DecidableEq V] in
def lostRow (B : List V) (z a : V) : Nat :=
  (B.filter (fun b => !(L.adj z a && L.adj z b) && !(L.adj a b))).length

omit [DecidableEq V] in
theorem row_partition_ledger (B : List V) (z a : V)
    (htri : ∀ b∈B,L.adj z a=true → L.adj z b=true → L.adj a b=false) :
    L.deg B a + lostRow L B z a + (if L.adj z a then L.deg B z else 0) = B.length := by
  induction B with
  | nil => simp [Graph.deg,lostRow]
  | cons b B ih =>
    have h := ih (fun v hv => htri v (List.mem_cons_of_mem _ hv))
    have h' := htri b (List.mem_cons_self ..)
    simp only [Graph.deg,lostRow] at h ⊢
    cases hza : L.adj z a <;> cases hzb : L.adj z b <;> cases hab : L.adj a b <;>
      simp [hza,hzb,hab] at h h' ⊢ <;> omega

omit [DecidableEq V] in
theorem rectangular_partition_ledger (A B : List V) (z : V)
    (htri : ∀ a∈A,∀ b∈B,L.adj z a=true → L.adj z b=true → L.adj a b=false) :
    L.cross A B + ((A.map (lostRow L B z)).sum : Int) +
      (L.deg A z : Int)*L.deg B z = (A.length : Int)*B.length := by
  induction A with
  | nil => simp [L.cross_nil_left,Graph.deg]
  | cons a A ih =>
    have ht := ih (fun u hu => htri u (List.mem_cons_of_mem _ hu))
    have hr := row_partition_ledger L B z a (htri a (List.mem_cons_self ..))
    rw [L.cross_cons]
    have hdeg : L.deg (a::A) z=(if L.adj z a then 1 else 0)+L.deg A z := by
      cases h : L.adj z a <;> simp [Graph.deg,h] <;> omega
    have hn : (A.length+1 : Nat)= (a::A).length := rfl
    rw [hdeg,← hn,List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_add,Int.natCast_add,
      Int.add_mul,Int.add_mul]
    cases h : L.adj z a <;> simp [h] at hr ⊢ <;> omega

theorem dense15_template_ledger {S : List V} (hn : S.Nodup) (hS : S.length=15)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 7) (h98 : 98≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=7 ∧ B.length=7 ∧
      L.Ind A ∧ L.Ind B ∧
      let p := L.deg A z
      let q := L.deg B z
      let k := (A.map (lostRow L B z)).sum
      1≤p ∧ 1≤q ∧ p+q≤7 ∧ L.edges2 S + 2*((p-1 : Nat)*(q-1 : Nat) + k : Nat) = 100 := by
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hsum⟩ := dense15_partition L hn hS ht hBnd h98
  let p := L.deg A z
  let q := L.deg B z
  let k := (A.map (lostRow L B z)).sum
  have tA : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have tB : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hz : z∈S := hp.subset (List.mem_cons_self ..)
  have hRect := rectangular_partition_ledger L A B z (fun a ha b hb => ht z hz a (tA ha) b (tB hb))
  rw [hA,hB] at hRect
  change L.cross A B+(k : Int)+(p : Int)*q=49 at hRect
  have hcut := degree_sum_bound_with_split L (z::(A++B)) (A++B) z (List.Perm.refl _)
  have hzz : L.deg (z::(A++B)) z=L.deg (A++B) z := by simp [Graph.deg,L.loopless]
  rw [hzz,L.deg_append,cross_split,ind_edges_zero L hiA,ind_edges_zero L hiB] at hcut
  have he := L.edges2_perm hp
  change L.edges2 (z::(A++B))=L.edges2 S at he
  refine ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hsum,?_⟩
  change L.edges2 S+2*((p-1 : Nat)*(q-1 : Nat)+k : Nat)=100
  change 1≤p at hp0
  change 1≤q at hq0
  rw [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub hp0,Int.ofNat_sub hq0]
  simp only [Int.natCast_add] at hcut
  simp only [Int.sub_mul,Int.mul_sub]
  change L.edges2 (z::(A++B))=2*((p:Int)+q)+(0+0+2*L.cross A B) at hcut
  omega

omit [DecidableEq V] in
def lostEdges (A B : List V) (z : V) : List (V × V) :=
  A.flatMap (fun a => (B.filter (fun b => !(L.adj z a && L.adj z b) && !(L.adj a b))).map
    (fun b => (a,b)))

omit [DecidableEq V] in
theorem lostEdges_length (A B : List V) (z : V) :
    (lostEdges L A B z).length=(A.map (lostRow L B z)).sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp [lostEdges, List.flatMap_cons, lostRow] at ih ⊢
    rw [ih]

omit [DecidableEq V] in
theorem mem_lostEdges {A B : List V} {z a b : V} :
    (a,b)∈lostEdges L A B z ↔
      a∈A ∧ b∈B ∧ !(L.adj z a && L.adj z b)=true ∧ L.adj a b=false := by
  constructor
  · intro hm
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨hvB,hv'⟩ := List.mem_filter.mp hv
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv'
    exact ⟨hu,hvB,h1,by simpa using h2⟩
  · rintro ⟨ha,hb,h1,h2⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨hb,Bool.and_eq_true_iff.mpr ⟨h1,by simpa using h2⟩⟩,rfl⟩⟩

theorem dense15_two_templates {S : List V} (hn : S.Nodup) (hS : S.length=15)
    (ht : EG617R7Light.TriangleFreeOn L S) (hBnd : L.Bound S 7) (h98 : 98≤L.edges2 S) :
    ∃ (A B : List V) (z : V), (z::(A++B))~S ∧ A.length=7 ∧ B.length=7 ∧
      L.Ind A ∧ L.Ind B ∧
      let p := L.deg A z
      let q := L.deg B z
      let E := lostEdges L A B z
      1≤p ∧ 1≤q ∧ p+q≤7 ∧
      (∀ a∈A,∀ b∈B,L.adj a b=(!(L.adj z a && L.adj z b) && !E.contains (a,b))) ∧
      (((p=1 ∨ q=1) ∧ E.length≤1) ∨ (p=2 ∧ q=2 ∧ E=[])) := by
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hp0,hq0,hpq,hledger⟩ :=
    dense15_template_ledger L hn hS ht hBnd h98
  let p := L.deg A z
  let q := L.deg B z
  let E := lostEdges L A B z
  have haS : A⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbS : B⊆S := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzS : z∈S := hp.subset (List.mem_cons_self ..)
  change 1≤p at hp0
  change 1≤q at hq0
  have hk : (p-1)*(q-1)+E.length≤1 := by
    change L.edges2 S+2*((p-1 : Nat)*(q-1 : Nat)+(A.map (lostRow L B z)).sum : Nat)=100 at hledger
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

omit [DecidableEq V] in
theorem two_two_ind_seven {W A B I : List V} {z : V}
    (hPerm : z::(A++B)~W) (hA : A.length=7) (hB : B.length=7)
    (hp : L.deg A z=2) (hq : L.deg B z=2)
    (hcross : ∀ a∈A,∀ b∈B,L.adj a b= !(L.adj z a && L.adj z b))
    (hIW : I⊆W) (hi : L.Ind I) (hI : I.length=7) : I⊆A ∨ I⊆B := by
  let P := A.filter (L.adj z)
  let Q := B.filter (L.adj z)
  let P' := A.filter (fun u => !(L.adj z u))
  let Q' := B.filter (fun u => !(L.adj z u))
  have hP : P.length=2 := hp
  have hQ : Q.length=2 := hq
  have hPsum := (List.filter_append_perm (L.adj z) A).length_eq
  have hQsum := (List.filter_append_perm (L.adj z) B).length_eq
  rw [List.length_append,hA] at hPsum
  rw [List.length_append,hB] at hQsum
  change P.length+P'.length=7 at hPsum
  change Q.length+Q'.length=7 at hQsum
  have hParts (u : V) (hu : u∈I) : u=z ∨ u∈A ∨ u∈B := by
    have hh := hPerm.symm.subset (hIW hu)
    simpa using hh
  have crossForce (a : V) (ha : a∈A) (haI : a∈I) (b : V) (hb : b∈B) (hbI : b∈I) :
      L.adj z a=true ∧ L.adj z b=true := by
    have h := hi.2 a haI b hbI
    rw [hcross a ha b hb] at h
    cases haa : L.adj z a <;> cases hbb : L.adj z b <;> simp [haa,hbb] at h ⊢
  by_cases haI : ∃ a∈I,a∈A
  · obtain ⟨a,ha,haA⟩ := haI
    by_cases hbI : ∃ b∈I,b∈B
    · obtain ⟨b,hb,hbB⟩ := hbI
      have hzI : z∉I := by
        intro hz
        have h := hi.2 z hz a ha
        rw [(crossForce a haA ha b hbB hb).1] at h
        contradiction
      have hSub : I⊆P++Q := by
        intro u hu
        rcases hParts u hu with h|h|h
        · exact False.elim (hzI (h ▸ hu))
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h,(crossForce u h hu b hbB hb).1⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h,(crossForce a haA ha u h hu).2⟩)
      have hh := hi.1.length_le_of_subset hSub
      rw [List.length_append,hP,hQ,hI] at hh
      omega
    · have hzI : z∉I := by
        intro hz
        have hs : I⊆z::P' := by
          intro u hu
          rcases hParts u hu with h|h|h
          · exact List.mem_cons.mpr (Or.inl h)
          · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simp [hi.2 z hz u hu]⟩)
          · exact False.elim (hbI ⟨u,hu,h⟩)
        have hh := hi.1.length_le_of_subset hs
        rw [List.length_cons,hI] at hh
        omega
      exact Or.inl (fun u hu => (hParts u hu).elim
        (fun h => False.elim (hzI (h ▸ hu)))
        (fun h => h.elim id (fun h => False.elim (hbI ⟨u,hu,h⟩))))
  · have hzI : z∉I := by
      intro hz
      have hs : I⊆z::Q' := by
        intro u hu
        rcases hParts u hu with h|h|h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact False.elim (haI ⟨u,hu,h⟩)
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simp [hi.2 z hz u hu]⟩)
      have hh := hi.1.length_le_of_subset hs
      rw [List.length_cons,hI] at hh
      omega
    exact Or.inr (fun u hu => (hParts u hu).elim
      (fun h => False.elim (hzI (h ▸ hu)))
      (fun h => h.elim (fun h => False.elim (haI ⟨u,hu,h⟩)) id))

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem clean_core_nonedge_rows_at_least_nine (S W : List (Fin 65))
    (hWS : W⊆S) (hWn : W.Nodup) (hWL : W.length=15)
    (h3 : (colorGraph c hs i).Bound S 3)
    (h2 : (colorGraph c hs i).Bound W 2)
    (hNo : ∀ Q : List (Fin 65),Q⊆W → Clique G Q → Q.length=8 → False)
    (hd : (complement (colorGraph c hs i)).edges2 W=100 ∨
      ∃ (A B : List (Fin 65)) (z : Fin 65), let M := complement G
        (z::(A++B))~W ∧ A.length=7 ∧ B.length=7 ∧ M.Ind A ∧ M.Ind B ∧
        M.deg A z=2 ∧ M.deg B z=2 ∧
        (∀ a∈A,∀ b∈B,M.adj a b= !(M.adj z a && M.adj z b)))
    {a b : Fin 65} (ha : a∈S) (hb' : b∈S)
    (haW : a∉W) (hbW : b∉W) (hab : (complement (colorGraph c hs i)).adj a b=true) :
    9≤(colorGraph c hs i).cross [a,b] W := by
  let L := G
  let M := complement L
  let U := L.outside W [a,b]
  let P := fun u => L.adj a u || L.adj b u
  change M.adj a b=true at hab
  obtain ⟨hne,hno⟩ := (complement_true_iff L a b).mp hab
  have hJ : [a,b]⊆S := by simpa using And.intro ha hb'
  have hSub : ∀ w∈W,w∉[a,b] := by
    intro w hw
    simp [show w≠a from fun h => haW (h ▸ hw),show w≠b from fun h => hbW (h ▸ hw)]
  obtain ⟨hU,hUc⟩ := shell_outside_budget L S W [a,b] hWS hJ hSub (ind_pair L hne hno) h3
  have hUW : U⊆W := fun _ h => (L.outside_mem.mp h).1
  have hUn : U.Nodup := (List.filter_sublist ..).nodup hWn
  have huLen := bound_one_implies_at_most_seven L hUn hU
    (fun Q hQ => hNo Q (fun _ hv => hUW (hQ hv)))
  change (W.length : Int)≤(U.length : Int)+L.cross [a,b] W at hUc
  have hCross : L.cross [a,b] W=(L.deg W a : Int)+L.deg W b := by
    simp [L.cross_cons,L.cross_nil_left]
  change 9≤L.cross [a,b] W
  apply Classical.byContradiction
  intro hlow
  have hUlen : U.length=7 := by omega
  have hE : L.deg W a+L.deg W b=8 := by omega
  have ⟨hCL,hCE⟩ := floor23_cover_dense hs hb i W hWn hWL haW hbW hne hno hE hUlen
  have hUncovered (u : Fin 65) (hu : u∈W) (v : Fin 65) (hv : v∈W)
      (hPu : P u=false) (hPv : P v=false) : M.adj u v=false := by
    by_cases h : M.adj u v=false
    · exact h
    have ht : M.adj u v=true := by cases he : M.adj u v <;> simp_all
    obtain ⟨hnuv,hL⟩ := (complement_true_iff L u v).mp ht
    have hUmem (w : Fin 65) (hw : w∈W) (hP : P w=false) : w∈U := by
      have hh : L.adj a w=false ∧ L.adj b w=false := by
        simpa [P,Bool.or_eq_false_iff] using hP
      apply L.outside_mem.mpr
      exact ⟨hw,hSub w hw,by simpa using hh⟩
    have hp : [u,v]⊆U := by simpa using And.intro (hUmem u hu hPu) (hUmem v hv hPv)
    have hlen := hU [u,v] hp (ind_pair L hnuv hL)
    simp at hlen
  rcases hd with hd|hSplit
  · obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hdA,_,_,hcross⟩ :=
      equality15_split_structure M hWn hWL (trianglefree_complement_of_bound_two L h2)
        (complement_bound7_of_no8 L hNo) hd
    obtain ⟨T,hTW,hTn,hT,hTE,hTP⟩ :=
      equality15_cover_exchange M P hWn hp hA hB hiA hiB hdA hcross hCL hCE hUncovered
    have hh := small_cover_overlap hs hb i T hTn hT
      (fun h => haW (hTW h)) (fun h => hbW (hTW h)) hTE
    change (T.filter P).length≤6 at hh
    omega
  · obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hdA,hdB,hcross⟩ := hSplit
    have hUI : M.Ind U := by
      refine ⟨hUn,?_⟩
      intro u hu v hv
      have hPu : P u=false := by
        obtain ⟨_,_,hh⟩ := L.outside_mem.mp hu
        have huA := hh a (by simp)
        have huB := hh b (by simp)
        simp [P,huA,huB]
      have hPv : P v=false := by
        obtain ⟨_,_,hh⟩ := L.outside_mem.mp hv
        have hvA := hh a (by simp)
        have hvB := hh b (by simp)
        simp [P,hvA,hvB]
      exact hUncovered u (hUW hu) v (hUW hv) hPu hPv
    have haW' : A⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have hbW' : B⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have hzW : z∈W := hp.subset (List.mem_cons_self ..)
    have hN := hp.symm.nodup hWn
    obtain ⟨hzAB,hnAB⟩ := List.nodup_cons.mp hN
    obtain ⟨_,_,habAB⟩ := List.nodup_append.mp hnAB
    have hCov (t : Fin 65) (ht : t∈W) (h : t∉U) : P t=true := by
      cases hP : P t with
      | true => rfl
      | false =>
        have hh : L.adj a t=false ∧ L.adj b t=false := by
          simpa [P,Bool.or_eq_false_iff] using hP
        exact False.elim (h (L.outside_mem.mpr ⟨ht,hSub t ht,by simpa using hh⟩))
    have hContr (R : List (Fin 65)) (hR : R.length=7) (hrI : M.Ind R) (hzR : z∉R)
        (hRz : M.deg R z=2) (hRW : R⊆W) (hCovR : ∀ t∈R,P t=true) : False := by
      let T := z::R
      have hTW : T⊆W := fun _ h => (List.mem_cons.mp h).elim
        (fun h => h ▸ hzW) (fun h => hRW h)
      have hTn : T.Nodup := List.nodup_cons.mpr ⟨hzR,hrI.1⟩
      have hT : T.length=8 := by simp [T,hR]
      have hTE : M.edges2 T≤4 := by
        change M.edges2 (z::R)≤4
        rw [attached_to_ind M hrI,hRz]
        decide
      have hLow := small_cover_overlap hs hb i T hTn hT
        (fun h => haW (hTW h)) (fun h => hbW (hTW h)) hTE
      change (T.filter P).length≤6 at hLow
      have hRU : R⊆T.filter P := fun t ht => List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ ht,hCovR t ht⟩
      have hh := hrI.1.length_le_of_subset hRU
      omega
    rcases two_two_ind_seven M hp hA hB hdA hdB hcross hUW hUI hUlen with h|h
    · exact hContr B hB hiB (fun hb => hzAB (List.mem_append_right _ hb))
        hdB hbW' (fun t ht => hCov t (hbW' ht) (fun htU => habAB t (h htU) t ht rfl))
    · exact hContr A hA hiA (fun ha => hzAB (List.mem_append_left _ ha))
        hdA haW' (fun t ht => hCov t (haW' ht) (fun htU => habAB t ht t (h htU) rfl))

end Colour
#print axioms clean_core_nonedge_rows_at_least_nine
#print axioms dense15_two_templates
#print axioms dense15_template_ledger
end EG617R8Terminal

