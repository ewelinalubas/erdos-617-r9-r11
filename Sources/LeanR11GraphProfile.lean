import LeanR11GraphFilters

/-! Graph soundness of II's F4 and the complete graph-to-profile transfer.
Coordinatewise replacement by the numerical prefix has the correct opposite
monotonicities for forced edges and permitted missing edges. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot EG617R15Sharp
open EG617Small.R11Contact
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
theorem countP_mono_on {A : List V} (an : A.Nodup) {p q : V→Bool}
    (pq : ∀ x∈A,p x=true → q x=true) : A.countP p≤A.countP q := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact ((List.filter_sublist ..).nodup an).length_le_of_subset
    (fun x hx => let info := List.mem_filter.mp hx
                 List.mem_filter.mpr ⟨info.1,pq x info.1 info.2⟩)

omit [DecidableEq V] in
theorem pair_count_le_edges2 {A : List V} (an : A.Nodup)
    (f : V→Nat) (p : Nat→Nat→Bool)
    (ok : ∀ x∈A,∀ y∈A,x≠y → p (f x) (f y)=true → G.adj x y=true) :
    2*(pairs p (A.map f):Int)≤G.edges2 A := by
  induction A with
  | nil => simp [pairs,Graph.edges2,Graph.cross]
  | cons x A ih =>
    have hn := List.nodup_cons.mp an
    have haveTail := ih hn.2 (fun y hy z hz => ok y (by simp [hy]) z (by simp [hz]))
    have heads := countP_mono_on hn.2 (p := fun y => p (f x) (f y)) (q := G.adj x)
      (fun y hy py => ok x (by simp) y (by simp [hy]) (fun e => hn.1 (e ▸ hy)) py)
    rw [List.countP_eq_length_filter (p:=G.adj x)] at heads
    change A.countP (fun y => p (f x) (f y))≤G.deg A x at heads
    have h := G.removed_vertex (x::A) A x (List.Perm.refl _)
    have degEq : G.deg (x::A) x=G.deg A x := by simp [Graph.deg,G.loopless]
    rw [degEq] at h
    simp only [List.map_cons,pairs,List.countP_map,Function.comp_def,Int.natCast_add]
    omega

omit [DecidableEq V] in
theorem edges2_le_pair_count {A : List V} (an : A.Nodup)
    (f : V→Nat) (p : Nat→Nat→Bool)
    (ok : ∀ x∈A,∀ y∈A,x≠y → G.adj x y=true → p (f x) (f y)=true) :
    G.edges2 A≤2*(pairs p (A.map f):Int) := by
  induction A with
  | nil => simp [pairs,Graph.edges2,Graph.cross]
  | cons x A ih =>
    have hn := List.nodup_cons.mp an
    have haveTail := ih hn.2 (fun y hy z hz => ok y (by simp [hy]) z (by simp [hz]))
    have heads := countP_mono_on hn.2 (p := G.adj x) (q := fun y => p (f x) (f y))
      (fun y hy py => ok x (by simp) y (by simp [hy]) (fun e => hn.1 (e ▸ hy)) py)
    rw [List.countP_eq_length_filter (p:=G.adj x)] at heads
    change G.deg A x≤A.countP (fun y => p (f x) (f y)) at heads
    have h := G.removed_vertex (x::A) A x (List.Perm.refl _)
    have degEq : G.deg (x::A) x=G.deg A x := by simp [Graph.deg,G.loopless]
    rw [degEq] at h
    simp only [List.map_cons,pairs,List.countP_map,Function.comp_def,Int.natCast_add]
    omega

/-- F4: part (34) transports a decreasing pair count; part (35) an
increasing one, on a genuine eleven-vertex suffix of the restriction. -/
theorem contact_neighbourhood_vertex {S B O : List V} {L h : Nat}
    (b : G32ContactBase G S B O L h) (hB : G.Bound S 3) (k : K2_11 G S)
    (tur : Tur G 11 S) (minDegree : ∀ x∈S,11≤G.deg S x)
    (sort : (O.map (G.deg B)).Pairwise (fun i j => j≤i)) {x : V} (hx : x∈O) :
    Neighbourhood (O.map (G.deg B)) (excess11 G S x) (G.deg B x) := by
  let f := G.deg B
  let d := f x
  let U := G.outside O [x]
  let m := 10+d-excess11 G S x
  let t := ((O.map f).erase d).take m
  let lo := fun a b => decide (a+b<10-d)
  let hi := fun a b => decide (10-d≤a+b)
  change m≤21 ∧ pairs lo t≤D11 m ∧ (11≤m → 3≤pairs hi (t.drop (m-11)))
  have ux : U<+O.erase x := outside_one_sublist G b.oN x
  have er : O.erase x<+O := List.erase_sublist
  have un := (ux.trans er).nodup b.oN
  have us : U⊆S := (ux.trans er).subset.trans b.oS
  have ul : U.length=m := outside_one_length G b minDegree hx
  have tm : m≤21 := by
    have z := ux.length_le
    rw [ul,List.length_erase_of_mem hx,b.oL] at z
    omega
  have sd := ux.map f
  rw [sorted_map_erase f hx sort] at sd
  have ep : (O.map f).erase d<+O.map f := List.erase_sublist
  have dp := sublist_le_top sd (sort.sublist ep)
  rw [List.length_map,ul] at dp
  change PosLE (U.map f) t at dp
  have miss (y : V) (hy : y∈U) (z : V) (hz : z∈U) (yz : y≠z) (e : G.adj y z=false) :
      10-d≤f y+f z := by
    have h := outside_pair_contacts G b hB hx hy hz yz e
    change 10≤d+f y+f z at h
    omega
  have force (y : V) (hy : y∈U) (z : V) (hz : z∈U) (yz : y≠z)
      (low : lo (f y) (f z)=true) : G.adj y z=true := by
    cases e : G.adj y z
    · have h := miss y hy z hz yz e
      have hb : f y+f z<10-d := of_decide_eq_true low
      omega
    · rfl
  have realLo := pair_count_le_edges2 G un f lo force
  have edgeCap := tur_on_32 G tur un us (by omega)
  rw [ul] at edgeCap
  have down := pairs_posLE_rev (p:=lo) (q:=lo) dp (fun a b y z ab yz hlow => by
    have h : b+z<10-d := of_decide_eq_true hlow
    exact decide_eq_true (by omega))
  refine ⟨tm,by omega,?_⟩
  intro long
  let J := U.drop (m-11)
  have ju : J<+U := List.drop_sublist ..
  have jn := ju.nodup un
  have jS : J⊆S := ju.subset.trans us
  have jl : J.length=11 := by simp only [J,List.length_drop,ul]; omega
  have high := k J jn jS jl
  have cp := complement_edges G jn
  rw [jl] at cp
  have realHi := edges2_le_pair_count (opposite G) jn f hi (fun y hy z hz yz h => by
    exact decide_eq_true (miss y (ju.subset hy) z (ju.subset hz) yz (opp_split G h).2))
  have up := pairs_posLE (p:=hi) (q:=hi) (dp.drop (m-11)) (fun a b y z ab yz hhi => by
    have h : 10-d≤a+y := of_decide_eq_true hhi
    exact decide_eq_true (by omega))
  rw [← List.map_drop] at up
  change pairs hi (J.map f)≤pairs hi (t.drop (m-11)) at up
  omega

/-- Every graph child of the stated size feeds the same finite profile
interface checked by the II certificate. -/
theorem profile_of_g32 {S : List V} (hn : S.Nodup) (sL : S.length=32)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S)
    (hE : G.edges2 S≤362) :
    ∃ L h rows, L≤10 ∧ L%2=0 ∧ h≤L ∧ Profile L h rows := by
  obtain ⟨B,O,L,h,b⟩ := g32_contact_base G hn sL hB k tur hE
  obtain ⟨A,b',sort⟩ := sorted_contact_base G b
  let rows := A.map (fun x =>(excess11 G S x,G.deg B x))
  have deg : degreeList rows=A.map (G.deg B) := by simp [rows,degreeList,List.map_map,Function.comp_def]
  have aa : (rows.map Prod.fst).sum=L-h := by
    simpa [rows,List.map_map,Function.comp_def,excessSum] using b'.oSum
  have min := g32_min_degree G hn sL hB k tur
  refine ⟨L,h,rows,b'.Lmax,b'.Leven,b'.hMax,?_⟩
  refine ⟨by simp [rows,b'.oL],deg.symm ▸ sort,?_,aa,?_,?_,?_,?_,?_,?_⟩
  · rw [deg]
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact b'.dBound x hx
  · rw [deg]
    exact b'.dSum
  · rw [deg]
    exact contact_prefix G b' tur
  · rw [deg]
    exact contact_avoid G b' hB k tur sort
  · intro a d hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have aeq := congrArg Prod.fst he
    have deq := congrArg Prod.snd he
    change excess11 G S x=a at aeq
    change G.deg B x=d at deq
    simpa [← aeq,← deq] using b'.slack x hx
  · intro a d hm
    rw [deg]
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have aeq := congrArg Prod.fst he
    have deq := congrArg Prod.snd he
    change excess11 G S x=a at aeq
    change G.deg B x=d at deq
    simpa [← aeq,← deq] using contact_through_vertex G b' hB k min sort hx
  · intro a d hm
    rw [deg]
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have aeq := congrArg Prod.fst he
    have deq := congrArg Prod.snd he
    change excess11 G S x=a at aeq
    change G.deg B x=d at deq
    simpa [← aeq,← deq] using contact_neighbourhood_vertex G b' hB k tur min sort hx

end EG617R11

#print axioms EG617R11.contact_neighbourhood_vertex
#print axioms EG617R11.profile_of_g32

