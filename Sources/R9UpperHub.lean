import R9UpperAlignment

namespace EG617R9Upper
open List EG617Core EG617Local EG617R7Light EG617R9Terminal EG617R9Work
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

theorem other_two_all : ∀ i : Fin 3, ∃ j k : Fin 3,j≠i ∧ k≠i ∧ j≠k := by decide +kernel
theorem third_index_all : ∀ i j : Fin 3,i≠j → ∃ k : Fin 3,k≠i ∧ k≠j := by decide +kernel

theorem pair_nodup (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) {i j : Fin 3} (ij : i≠j) : (K i++K j).Nodup :=
  List.nodup_append.mpr ⟨(T.cl i).1,(T.cl j).1,fun v vi _u uj d=>
    T.groupDis i j ij v vi (d.symm ▸ uj)⟩

theorem pair_sub (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (i j : Fin 3) : K i++K j⊆S :=
  fun _ h=>(List.mem_append.mp h).elim (fun p=>T.ks i p) (fun p=>T.ks j p)

theorem pair16 (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (i j : Fin 3) : (K i++K j).length=16 := by simp [T.sizeK]

theorem clique_outside (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) {h : V} (hh : h∈H) (i : Fin 3) : h∉K i := T.hubDis h hh i

theorem missing_hub_heavy (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (piv : Pivots G S) {h : V} (hH : h∈H) :
    ∃ i : Fin 3,6≤G.deg (K i) h := by
  let U := (K 0++K 1)++K 2
  have U24 : U.length=24 := by simp [U,T.sizeK]
  have un : U.Nodup := List.nodup_append.mpr
    ⟨pair_nodup G T (by decide : (0:Fin 3)≠1),(T.cl 2).1,fun v p u q d=>by
      subst u
      rcases List.mem_append.mp p with z|z
      · exact T.groupDis 0 2 (by decide) v z q
      · exact T.groupDis 1 2 (by decide) v z q⟩
  have us : U⊆S := fun _ h=>(List.mem_append.mp h).elim (fun p=>pair_sub G T 0 1 p) (fun p=>T.ks 2 p)
  have bu := charge_le (w:=weight G S) un T.sn us
  have hE := point_charge (w:=weight G S) T.sn (T.hs hH)
  have b := T.budget
  have deg := degree_mono G un us h
  have ew : weight G S h≤6 := Nat.le_trans hE b
  have Hcap : G.deg U h≤15 := by unfold weight at ew; omega
  have R := regmiss_lower G S U h
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<(regmiss G S U h).length)
  obtain ⟨yu,yr,hy'⟩ := regmiss_mem.mp hy
  have yi : ∃ i : Fin 3,y∈K i := by
    rcases List.mem_append.mp yu with a|a
    · exact (List.mem_append.mp a).elim (fun p=>⟨0,p⟩) (fun p=>⟨1,p⟩)
    · exact ⟨2,a⟩
  obtain ⟨i,yi⟩ := yi
  obtain ⟨j,k,L,R,ji,ki,J,hL⟩ := pivot_pack_facing G T piv yi yr (T.hs hH)
    (fun e=>T.hubDis h hH i (e.symm ▸ yi)) ((G.symm _ _).trans hy')
  exact ⟨j,Nat.le_trans J.ld (receiver_neighbours G J.lc hL (T.hubDis h hH j))⟩

theorem unique_heavy_faces (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (piv : Pivots G S) {h : V} (hH : h∈H)
    {i l : Fin 3} (uniq : ∀ j,6≤G.deg (K j) h → j=i)
    {y : V} (yl : y∈K l) (yr : weight G S y=0) (hy : G.adj h y=false) :
    ∃ k : Fin 3,∃ L R : List V,i≠l ∧ k≠l ∧ Aligned G S K y L R i k ∧ h∈L := by
  obtain ⟨j,k,L,R,jl,kl,A,hL⟩ := pivot_pack_facing G T piv yl yr (T.hs hH)
    (fun e=>T.hubDis h hH l (e.symm ▸ yl)) ((G.symm _ _).trans hy)
  have ji := uniq j (Nat.le_trans A.ld (receiver_neighbours G A.lc hL (T.hubDis h hH j)))
  subst j
  exact ⟨k,L,R,jl,kl,A,hL⟩

theorem no_unique_heavy (G : Graph V) {S H : List V} {K : Fin 3 → List V}
    (T : ThreeFrame G S K H) (piv : Pivots G S)
    (no9 : ∀ Q : List V,Q⊆S → Clique G Q → Q.length=9 → False)
    {h : V} (hH : h∈H) {i : Fin 3} (hi : 6≤G.deg (K i) h)
    (uniq : ∀ j,6≤G.deg (K j) h → j=i) : False := by
  obtain ⟨z,zi,hz⟩ := choose_miss G no9 (T.ks i) (T.sizeK i) (T.cl i) (T.hs hH) (T.hubDis h hH i)
  have zh : z≠h := fun d=>T.hubDis h hH i (d ▸ zi)
  have zs := T.ks i zi
  obtain ⟨B,C,Bi,Ci,BC⟩ := other_two_all i
  let U := K B++K C
  have us : U⊆S := pair_sub G T B C
  have un : U.Nodup := pair_nodup G T BC
  have u16 : U.length=16 := pair16 G T B C
  have uDis (v : V) (vu : v∈U) : v∉K i :=
    (List.mem_append.mp vu).elim (T.groupDis B i Bi v) (T.groupDis C i Ci v)
  have yGroup (v : V) (vu : v∈U) : ∃ j : Fin 3,v∈K j :=
    (List.mem_append.mp vu).elim (fun h=>⟨B,h⟩) (fun h=>⟨C,h⟩)
  let Y := regmiss G S U h
  have ys : Y⊆S := fun _ e=>us (regmiss_mem.mp e).1
  have yn : Y.Nodup := (List.filter_sublist ..).nodup un
  have yDis (v : V) (vy : v∈Y) : v∉K i := uDis v (regmiss_mem.mp vy).1
  have raw : U.length≤Y.length+charge (weight G S) U+G.deg U h := regmiss_lower G S U h
  have D := disjoint_degrees G (T.cl i).1 un (T.ks i) us uDis h
  have dcap : G.deg S h≤9+weight G S h := by unfold weight; omega
  have ylower : G.deg (K i) h+7≤Y.length+weight G S h+charge (weight G S) U := by omega
  by_cases problem : ∃ y∈Y,G.adj y z=false
  · obtain ⟨y,yY,yz⟩ := problem
    obtain ⟨yu,yr,hy⟩ := regmiss_mem.mp yY
    obtain ⟨l,yl⟩ := yGroup y yu
    obtain ⟨j,L,R,il,jl,A,hL⟩ := unique_heavy_faces G T piv hH uniq yl yr hy
    rcases move_or_hit G T A yl il hL zi hz zh with bad|⟨_,ze,zj⟩
    · rw [bad] at yz
      contradiction
    obtain ⟨k,ki,kj⟩ := third_index_all i j A.jk
    obtain ⟨w,wj,zw⟩ := choose_miss G no9 (T.ks j) (T.sizeK j) (T.cl j) zs
      (T.groupDis i j A.jk z zi)
    have ws := T.ks j wj
    have wz : w≠z := fun d=>T.groupDis j i (Ne.symm A.jk) w wj (d.symm ▸ zi)
    have wh : w≠h := fun d=>T.hubDis h hH j (d ▸ wj)
    let X := (regmiss G S (K k) h).filter (fun v=>!G.adj z v)
    have xK (v : V) (vx : v∈X) : v∈K k := (regmiss_mem.mp (List.mem_filter.mp vx).1).1
    have xn : X.Nodup := (List.filter_sublist ..).nodup ((List.filter_sublist ..).nodup (T.cl k).1)
    have all (v : V) (vx : v∈X) : G.adj v w=true := by
      obtain ⟨vrm,vz⟩ := List.mem_filter.mp vx
      have vz' : G.adj z v=false := by simpa using vz
      obtain ⟨vk,vr,hv⟩ := regmiss_mem.mp vrm
      obtain ⟨m,L',R',ik,mk,E,hL'⟩ := unique_heavy_faces G T piv hH uniq vk vr hv
      rcases move_or_hit G T E vk ik hL' zi hz zh with a|⟨zr,_,zm⟩
      · have d : G.adj z v=true := (G.symm _ _).trans a
        rw [vz'] at d
        contradiction
      have eq := alternate_receiver_unique G T zi (Ne.symm E.jk) (Ne.symm A.jk) zm zj
      subst m
      rcases move_or_hit G T E.flip vk mk zr wj zw wz with good|⟨_,we,_⟩
      · exact good
      · exact False.elim (distinct_switches_impossible G T zs ws (Ne.symm wz) ze we)
    have xupper := exterior_degree_all G (T.ks j) (fun _ x=>T.ks k (xK _ x)) xn (T.cl j)
      (T.sizeK j) (fun v x=>T.groupDis k j kj v (xK v x)) wj all
    have xraw := regmiss_lower_two G S (K k) h z (T.cl k).1
    change (K k).length≤X.length+charge (weight G S) (K k)+G.deg (K k) h+G.deg (K k) z at xraw
    rw [T.sizeK k] at xraw
    have hd := disjoint_degrees G (T.cl i).1 (T.cl k).1 (T.ks i) (T.ks k)
      (T.groupDis k i ki) h
    have jkN := pair_nodup G T (Ne.symm kj)
    have zd := exterior_capacity G (T.ks i) (pair_sub G T j k) jkN (T.cl i) (T.sizeK i)
      (fun v p=>(List.mem_append.mp p).elim (T.groupDis j i (Ne.symm A.jk) v) (T.groupDis k i ki v)) zi
    rw [G.deg_append] at zd
    have xlower : G.deg (K i) h+G.deg (K j) z≤X.length+3+
        weight G S h+weight G S z+charge (weight G S) (K k) := by omega
    let P := [h,z,w]
    have pn : P.Nodup := by simp [P,Ne.symm zh,Ne.symm wh,Ne.symm wz]
    have ps : P⊆S := by simpa [P] using And.intro (T.hs hH) (And.intro zs ws)
    have pd (v : V) (vp : v∈P) : v∉K k := by
      simp only [P,List.mem_cons,List.mem_nil_iff,or_false] at vp
      rcases vp with e|e|e
      · rw [e]; exact T.hubDis h hH k
      · rw [e]; exact T.groupDis i k (Ne.symm ki) z zi
      · rw [e]; exact T.groupDis j k (Ne.symm kj) w wj
    have allND := List.nodup_append.mpr ⟨(T.cl k).1,pn,fun x px v pv d=>pd v pv (d ▸ px)⟩
    have allS : K k++P⊆S := fun _ r=>(List.mem_append.mp r).elim (fun p=>T.ks k p) (fun p=>ps p)
    have budget := charge_le (w:=weight G S) allND T.sn allS
    rw [charge_append] at budget
    have fb := T.budget
    have pE : charge (weight G S) P = weight G S h+weight G S z+weight G S w := by simp [P,charge]; omega
    rw [pE] at budget
    exact no_exceptional_switch_arith _ _ _ _ _ _ _ hi zj (by omega) xlower xupper
  · have all (y : V) (hy : y∈Y) : G.adj y z=true := by
      cases e : G.adj y z
      · exact False.elim (problem ⟨y,hy,e⟩)
      · rfl
    have upper := exterior_degree_all G (T.ks i) ys yn (T.cl i) (T.sizeK i) yDis zi all
    let P := [h,z]
    have pn : P.Nodup := by simp [P,Ne.symm zh]
    have ps : P⊆S := by simpa [P] using And.intro (T.hs hH) zs
    have pd (v : V) (vp : v∈P) : v∉U := by
      simp only [P,List.mem_cons,List.mem_nil_iff,or_false] at vp
      rcases vp with e|e
      · rw [e]
        intro t
        obtain ⟨j,hj⟩ := yGroup h t
        exact T.hubDis h hH j hj
      · rw [e]; exact fun hz=>uDis z hz zi
    have allND := List.nodup_append.mpr ⟨un,pn,fun x px v pv d=>pd v pv (d ▸ px)⟩
    have allS : U++P⊆S := fun _ r=>(List.mem_append.mp r).elim (fun p=>us p) (fun p=>ps p)
    have budget := charge_le (w:=weight G S) allND T.sn allS
    rw [charge_append] at budget
    have fb := T.budget
    have pE : charge (weight G S) P = weight G S h+weight G S z := by simp [P,charge]
    rw [pE] at budget
    exact no_unique_heavy_arith _ _ _ _ _ hi (by omega) ylower upper

end EG617R9Upper
#print axioms EG617R9Upper.no_unique_heavy

