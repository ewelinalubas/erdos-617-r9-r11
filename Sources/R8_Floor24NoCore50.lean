import R8_Floor24Templates
/-
  r = 8: no 50-edge complement core in the 24-vertex endpoint.
  The kernel checks a list-of-row-sizes certificate, not a graph/SAT catalogue.
-/

namespace EG617R8Terminal
open List EG617Core EG617Local EG617R7Light
set_option maxHeartbeats 3000000

def shellRows : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | n+1, cap, budget =>
      (List.range (min cap budget+1)).flatMap fun d =>
        (shellRows n d (budget-d)).map (d::·)

theorem mem_shellRows {R : List Nat} {cap budget : Nat}
    (ho : R.Pairwise (fun a b => b≤a)) (hcap : ∀ a∈R,a≤cap) (hs : R.sum≤budget) :
    R∈shellRows R.length cap budget := by
  induction R generalizing cap budget with
  | nil => simp [shellRows]
  | cons a R ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    have hc := hcap a (by simp)
    have hsum : a+R.sum≤budget := by simpa using hs
    have hr := ih ht hl (show R.sum≤budget-a by omega)
    simp only [List.length_cons,shellRows]
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨R,hr,rfl⟩⟩

def rowCap (R : List Nat) (a : Nat) :=
  min a (R.filter (fun b => decide (9≤a+b))).length

def shellNumerical (f : Nat) (R : List Nat) : Bool :=
  let k := (R.filter (fun a => decide (3≤a))).length
  decide (2*f≤(R.map (rowCap R)).sum ∧ 4*f≤k*k)

def shellFeasible (R : List Nat) : Bool :=
  shellNumerical (max 7 (R.sum-14)) R

set_option maxHeartbeats 0 in
theorem no_shell_profile :
    (shellRows 8 6 28).any shellFeasible=false := by decide +kernel

section
variable {V : Type} [DecidableEq V] (M : Graph V)

omit [DecidableEq V] in
theorem natural_argmax (F : V→Nat) (S : List V) (hne : S≠[]) :
    ∃ x∈S,∀ y∈S,F y≤F x := by
  induction S with
  | nil => exact False.elim (hne rfl)
  | cons x T ih =>
    by_cases h : T=[]
    · subst T
      refine ⟨x,by simp,?_⟩
      intro y hy
      have hh : y=x := by simpa using hy
      exact hh ▸ Nat.le_refl (F x)
    · obtain ⟨u,hu,huMax⟩ := ih h
      by_cases hxu : F x≤F u
      · exact ⟨u,List.mem_cons_of_mem _ hu,fun y hy => (List.mem_cons.mp hy).elim
          (fun h => h ▸ hxu) (fun h => huMax y h)⟩
      · exact ⟨x,by simp, fun y hy => (List.mem_cons.mp hy).elim
          (fun h => h ▸ Nat.le_refl _) (fun h => Nat.le_trans (huMax y h) (by omega))⟩

omit [DecidableEq V] in
theorem edges_trianglefree_size (S : List V) (hn : S.Nodup)
    (ht : EG617R7Light.TriangleFreeOn M S) (f : Nat) (he : M.edges2 S=2*(f:Int)) :
    4*f≤S.length*S.length := by
  by_cases h0 : S=[]
  · subst S
    have hh : M.edges2 []=0 := rfl
    simp at he ⊢
    rw [hh] at he
    omega
  obtain ⟨x,hx,hxmax⟩ := natural_argmax (M.deg S) S h0
  let d := M.deg S x
  let A := S.filter (M.adj x)
  let B := S.filter (fun v => !M.adj x v)
  have hp : A++B~S := List.filter_append_perm _ _
  have hnA := triangle_neigh_ind M hn ht hx
  have hZero := ind_edges_zero M hnA
  change M.edges2 A=0 at hZero
  have hpart := hp.length_eq
  rw [List.length_append] at hpart
  change d+B.length=S.length at hpart
  have hbound := M.cross_le_of_deg B S d (fun v hv => hxmax v (List.mem_filter.mp hv).1)
  have hcut := M.edges2_perm hp
  rw [cross_split,hZero,he] at hcut
  have hB := M.cross_perm_left hp B
  rw [M.cross_append_left,M.cross_sym S B] at hB
  change M.cross A B+M.edges2 B=M.cross B S at hB
  have hBE : 0≤M.edges2 B := M.cross_nonneg B B
  have hf : (f:Int)≤(B.length:Int)*(d:Int) := by omega
  have hf' : f≤B.length*d := by exact_mod_cast hf
  have hff : 4*f≤4*(B.length*d) := Nat.mul_le_mul_left 4 hf'
  have hn' : 4*(B.length*d)≤(B.length+d)*(B.length+d) := by
    have hh2 : (4:Int)*((B.length:Int)*d)≤((B.length:Int)+d)*((B.length:Int)+d) := by
      rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm (d:Int) (B.length:Int)]
      by_cases h : d≤B.length
      · have hh1 := Int.mul_nonneg (show 0≤(B.length:Int)-d by omega)
          (show 0≤(B.length:Int)-d by omega)
        simp only [Int.sub_mul,Int.mul_sub] at hh1
        rw [Int.mul_comm (d:Int) (B.length:Int)] at hh1
        omega
      · have hh1 := Int.mul_nonneg (show 0≤(d:Int)-B.length by omega)
          (show 0≤(d:Int)-B.length by omega)
        simp only [Int.sub_mul,Int.mul_sub] at hh1
        rw [Int.mul_comm (d:Int) (B.length:Int)] at hh1
        omega
    exact_mod_cast hh2
  rw [Nat.add_comm B.length d,hpart] at hn'
  exact Nat.le_trans hff hn'

omit [DecidableEq V] in
theorem no_clean50_shell_arithmetic (N : List V) (hn : N.Nodup) (hN : N.length=8)
    (ht : EG617R7Light.TriangleFreeOn M N) (d : V→Nat)
    (hd : ∀ a∈N,M.deg N a≤d a) (h6 : ∀ a∈N,d a≤6)
    (h9 : ∀ a∈N,∀ b∈N,M.adj a b=true → 9≤d a+d b)
    {f : Nat} (hf1 : 7≤f) (hf2 : f≤14) (he : M.edges2 N=2*(f:Int))
    (hBudget : (N.map d).sum≤f+14) : False := by
  let T := N.mergeSort (fun a b => decide (d b≤d a))
  let R := T.map d
  let K := N.filter (fun a => decide (3≤d a))
  have hp : T~N := List.mergeSort_perm _ _
  have hs : T.Pairwise (fun a b => d b≤d a) := by
    have hh := List.pairwise_mergeSort (le:=fun a b => decide (d b≤d a))
      (fun a b c ha hb => by simp at ha hb ⊢; omega)
      (fun a b => by simp; omega) N
    simpa [T] using hh
  have hsR : R.Pairwise (fun a b => b≤a) := List.pairwise_map.mpr hs
  have hR : R.length=8 := by simpa [R] using hp.length_eq.trans hN
  have hcap : ∀ a∈R,a≤6 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact h6 v (hp.subset hv)
  have hBudget' : R.sum≤f+14 := by
    have hh := EG617R12Profiles.sum_preserved (hp.map d)
    change R.sum=(N.map d).sum at hh
    omega
  have hmem := mem_shellRows hsR hcap (show R.sum≤28 by omega)
  rw [hR] at hmem
  have hKsub : K⊆N := (List.filter_sublist ..).subset
  have hKt : EG617R7Light.TriangleFreeOn M K := fun a ha b hb c hc =>
    ht a (hKsub ha) b (hKsub hb) c (hKsub hc)
  have hKedge : M.edges2 K=M.edges2 N := by
    let U := N.filter (fun a => !decide (3≤d a))
    have hperm : K++U~N := List.filter_append_perm _ _
    have huz (u : V) (hu : u∈U) (v : V) (hv : v∈N) : M.adj u v=false := by
      cases h : M.adj u v
      · rfl
      · have huN := (List.mem_filter.mp hu).1
        have hSmall : ¬3≤d u := by simpa using (List.mem_filter.mp hu).2
        have hh := h9 u huN v hv h
        have hv6 := h6 v hv
        omega
    have hUzero : M.cross U N=0 := by
      have hh := M.cross_le_of_deg U N 0 (fun u hu => by
        have he' : N.filter (M.adj u)=[] := List.eq_nil_iff_forall_not_mem.mpr
          (fun v hv => by
            obtain ⟨hvN,hv'⟩ := List.mem_filter.mp hv
            rw [huz u hu v hvN] at hv'
            contradiction)
        simp [Graph.deg,he'])
      have hg := M.cross_nonneg U N
      omega
    have hKUzero : M.cross K U=0 := by
      rw [M.cross_sym K U]
      have hh := M.cross_le_of_deg U K 0 (fun u hu => by
        have he' : K.filter (M.adj u)=[] := List.eq_nil_iff_forall_not_mem.mpr
          (fun v hv => by
            obtain ⟨hvK,hv'⟩ := List.mem_filter.mp hv
            rw [huz u hu v (hKsub hvK)] at hv'
            contradiction)
        simp [Graph.deg,he'])
      have hg := M.cross_nonneg U K
      omega
    have hh := M.cross_perm_left hperm N
    rw [M.cross_append_left,hUzero,Int.add_zero] at hh
    change M.cross K N=M.edges2 N at hh
    have he' := M.cross_perm_left hperm K
    rw [M.cross_append_left,M.cross_sym U K,hKUzero,Int.add_zero,M.cross_sym N K] at he'
    exact he'.trans hh
  have hMantel := edges_trianglefree_size M K ((List.filter_sublist ..).nodup hn) hKt f (hKedge.trans he)
  have hKR : (R.filter (fun a => decide (3≤a))).length=K.length := by
    have hh := ((hp.map d).filter (fun a => decide (3≤a))).length_eq
    simpa only [R,K,List.filter_map,List.length_map,Function.comp_def] using hh
  have hEach : ∀ v∈T,M.deg N v≤rowCap R (d v) := by
    intro v hv
    have hvN := hp.subset hv
    have hr := filter_len_mono (M.adj v) (fun u => decide (9≤d v+d u)) T
      (fun u hu h => decide_eq_true (h9 v hvN u (hp.subset hu) h))
    have hpF := (hp.filter (M.adj v)).length_eq
    change (T.filter (M.adj v)).length=M.deg N v at hpF
    unfold rowCap
    rw [show (R.filter (fun b => decide (9≤d v+b))).length =
        (T.filter (fun u => decide (9≤d v+d u))).length by simp only [R,List.filter_map,List.length_map,Function.comp_def]]
    exact Nat.le_min.mpr ⟨hd v hvN,by rwa [← hpF]⟩
  have hsum : 2*f≤(R.map (rowCap R)).sum := by
    have aux (S : List V) (hST : S⊆T) : M.cross S N≤((S.map (fun v => rowCap R (d v))).sum : Int) := by
      induction S with
      | nil => simp [M.cross_nil_left]
      | cons a S ih =>
        rw [M.cross_cons,List.map_cons,List.sum_cons,Int.natCast_add]
        have h := hEach a (hST (by simp))
        have hh := ih (fun u hu => hST (by simp [hu]))
        omega
    have hh := aux T (fun _ x => x)
    have hp' := M.cross_perm_left hp N
    change M.cross T N=M.edges2 N at hp'
    rw [hp',he] at hh
    have hh' : (T.map (fun v => rowCap R (d v))).sum=(R.map (rowCap R)).sum := by
      simp only [R,List.map_map,Function.comp_def]
    rw [hh'] at hh
    omega
  have hmin : max 7 (R.sum-14)≤f := by omega
  have htrue : shellFeasible R=true := by
    unfold shellFeasible shellNumerical
    rw [hKR]
    exact decide_eq_true ⟨Nat.le_trans (Nat.mul_le_mul_left 2 hmin) hsum,
      Nat.le_trans (Nat.mul_le_mul_left 4 hmin) hMantel⟩
  have hfalse := List.any_eq_false.mp no_shell_profile R hmem
  exact hfalse htrue

end

section Colour
variable {c : Fin 65 → Fin 65 → Fin 8}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 8 c) (i : Fin 8)
local notation "G" => (colorGraph c hs i)

include hb in
theorem eight_set_row_cap (T : List (Fin 65)) (hn : T.Nodup)
    (hT : T.length=8) {a : Fin 65} (ha : a∉T) :
    2*((colorGraph c hs i).deg T a : Int)≤2+(complement (colorGraph c hs i)).edges2 T := by
  let L := G
  let M := complement L
  have hn' := List.nodup_cons.mpr ⟨ha,hn⟩
  have hcap := colour_cap9 hs hb i (a::T) hn' (by simp [hT])
  change L.edges2 (a::T)≤58 at hcap
  have hd : L.deg (a::T) a=L.deg T a := by simp [Graph.deg,L.loopless]
  have he := degree_sum_bound_with_split L (a::T) T a (List.Perm.refl _)
  rw [hd] at he
  have hM := compl_edge_sum L hn hT
  change L.edges2 T+M.edges2 T=56 at hM
  change 2*(L.deg T a : Int)≤2+M.edges2 T
  omega

include hb in
theorem dense50_shell_caps {S W N : List (Fin 65)}
    (hWS : W⊆S) (hNS : N⊆S) (hWn : W.Nodup) (hWL : W.length=15)
    (hDis : ∀ a∈N,a∉W)
    (h3 : (colorGraph c hs i).Bound S 3)
    (h2 : (colorGraph c hs i).Bound W 2)
    (hNo : ∀ Q : List (Fin 65),Q⊆W → Clique G Q → Q.length=8 → False)
    (hd : (complement (colorGraph c hs i)).edges2 W=100) :
    (∀ a∈N,(colorGraph c hs i).deg W a≤6) ∧
    EG617R7Light.TriangleFreeOn (complement G) N := by
  let L := G
  let M := complement L
  have ht := trianglefree_complement_of_bound_two L h2
  obtain ⟨A,B,z,hp,hA,hB,hiA,hiB,hpA,_,_,_⟩ :=
    equality15_split_structure M hWn hWL ht (complement_bound7_of_no8 L hNo) hd
  let T := z::A
  have hAn : T.Nodup := (List.nodup_cons.mp (hp.symm.nodup hWn)).elim
    (fun h hn => List.nodup_cons.mpr ⟨fun h' => h (List.mem_append_left _ h'),(List.nodup_append.mp hn).1⟩)
  have hT : T.length=8 := by simp [T,hA]
  have hTW : T⊆W := by
    intro u hu
    apply hp.subset
    rcases List.mem_cons.mp hu with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hTA : T++B~W := hp
  have hBW : B⊆W := fun _ h => hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hzW : z∈W := hTW (List.mem_cons_self ..)
  have hBz : (z::B).Nodup := by
    obtain ⟨h,n⟩ := List.nodup_cons.mp (hp.symm.nodup hWn)
    exact List.nodup_cons.mpr ⟨fun hz => h (List.mem_append_right _ hz),(List.nodup_append.mp n).2.1⟩
  have hF : (A.filter (M.adj z)).length=1 := hpA
  obtain ⟨p,hpF⟩ := List.length_eq_one_iff.mp hF
  have hpA' : p∈A.filter (M.adj z) := by simp [hpF]
  obtain ⟨hpIn,hzp⟩ := List.mem_filter.mp hpA'
  have hpW : p∈W := hTW (List.mem_cons_of_mem _ hpIn)
  have hBp : (p::B).Nodup := by
    have hh := (List.nodup_append.mp (List.nodup_cons.mp (hp.symm.nodup hWn)).2).2.2
    exact List.nodup_cons.mpr ⟨fun hb => hh p hpIn p hb rfl,hiB.1⟩
  let q := M.deg B z
  have hqP : M.deg B p+q≤7 := by
    let Q := B.filter (M.adj z)
    have hQn : Q.Nodup := (List.filter_sublist ..).nodup hiB.1
    have hh := nonneigh_count M hQn (List.filter_sublist ..).subset
      (fun b hb => ht z hzW p hpW b (hBW (List.mem_filter.mp hb).1) hzp (List.mem_filter.mp hb).2)
    change q+M.deg B p≤B.length at hh
    omega
  have hRowsA (u : Fin 65) (hu : u∈N) : L.deg T u≤2 := by
    have h := eight_set_row_cap hs hb i T hAn hT (fun h' => hDis u hu (hTW h'))
    have hE := attached_to_ind M hiA (z:=z)
    change M.edges2 T=2*(M.deg A z : Int) at hE
    rw [hpA] at hE
    change 2*(L.deg T u : Int)≤2+M.edges2 T at h
    omega
  have hRowsB (u : Fin 65) (hu : u∈N) : L.deg B u≤4 := by
    have hzBn : u∉z::B := fun h => hDis u hu ((List.mem_cons.mp h).elim
      (fun h' => h' ▸ hzW) (fun h' => hBW h'))
    have hpBn : u∉p::B := fun h => hDis u hu ((List.mem_cons.mp h).elim
      (fun h' => h' ▸ hpW) (fun h' => hBW h'))
    have h1 := eight_set_row_cap hs hb i (z::B) hBz (by simp [hB]) hzBn
    have h2 := eight_set_row_cap hs hb i (p::B) hBp (by simp [hB]) hpBn
    change 2*(L.deg (z::B) u : Int)≤2+M.edges2 (z::B) at h1
    change 2*(L.deg (p::B) u : Int)≤2+M.edges2 (p::B) at h2
    rw [attached_to_ind M hiB] at h1 h2
    have hd1 : L.deg B u≤L.deg (z::B) u := ((List.sublist_cons_self ..).filter _).length_le
    have hd2 : L.deg B u≤L.deg (p::B) u := ((List.sublist_cons_self ..).filter _).length_le
    change 2*(L.deg (z::B) u : Int)≤2+2*(q:Int) at h1
    omega
  constructor
  · intro u hu
    have hh := (hTA.filter (L.adj u)).length_eq
    change L.deg (T++B) u=L.deg W u at hh
    rw [L.deg_append] at hh
    have huA := hRowsA u hu
    have huB := hRowsB u hu
    change L.deg W u≤6
    omega
  · apply trianglefree_of_no_clique_three M
    intro J hJN hj hJl
    have hJS : J⊆S := fun _ h => hNS (hJN h)
    obtain ⟨hU,hUc⟩ := shell_outside_budget L S T J
      (fun _ h => hWS (hTW h)) hJS (fun u hu huJ => hDis u (hJN huJ) (hTW hu))
      (ind_of_complement_clique L hj) h3
    rw [hJl] at hU
    let U := L.outside T J
    have hUl : U.length=0 := by
      apply Nat.eq_zero_of_not_pos
      intro hh
      obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp hh
      have h := hU [u] (by simpa using hu) (L.ind_single u)
      simp at h
    have hCap := L.cross_le_of_deg J T 2 (fun u hu => hRowsA u (hJN hu))
    rw [hJl] at hCap
    change (T.length : Int)≤(U.length : Int)+L.cross J T at hUc
    omega

include hb in
theorem floor24_no_core50 {S N W : List (Fin 65)}
    (hWS : W⊆S) (hNS : N⊆S) (hWn : W.Nodup) (hWL : W.length=15)
    (hNn : N.Nodup) (hNL : N.length=8) (hDis : ∀ a∈N,a∉W)
    (h3 : (colorGraph c hs i).Bound S 3)
    (h2 : (colorGraph c hs i).Bound W 2)
    (hNo : ∀ Q : List (Fin 65),Q⊆W → Clique G Q → Q.length=8 → False)
    (hdeg : ∀ a∈N,(complement G).deg N a≤(colorGraph c hs i).deg W a)
    (hlo : 14≤(complement G).edges2 N) (hhi : (complement G).edges2 N≤28)
    (hBudget : 2*(colorGraph c hs i).cross N W≤(complement G).edges2 N+28)
    (hd : (complement G).edges2 W=100) : False := by
  let L := G
  let M := complement L
  let f := (M.edges2 N/2).toNat
  have hfE := M.edges2_even N
  change 14≤M.edges2 N at hlo
  change M.edges2 N≤28 at hhi
  have hE : M.edges2 N=2*(f:Int) := by dsimp [f]; omega
  have hBudget' : (N.map (L.deg W)).sum≤f+14 := by
    change 2*L.cross N W≤M.edges2 N+28 at hBudget
    have hh : L.cross N W=((N.map (L.deg W)).sum : Int) := sumOn_natCast_local _ _
    omega
  obtain ⟨h6,ht⟩ := dense50_shell_caps hs hb i hWS hNS hWn hWL hDis h3 h2 hNo hd
  have h9 (a : Fin 65) (ha : a∈N) (b : Fin 65) (hb' : b∈N) (hab : M.adj a b=true) :
      9≤L.deg W a+L.deg W b := by
    have hh := clean_core_nonedge_rows_at_least_nine hs hb i S W hWS hWn hWL h3 h2 hNo
      (Or.inl hd) (hNS ha) (hNS hb') (hDis a ha) (hDis b hb') hab
    change 9≤L.cross [a,b] W at hh
    simp [L.cross_cons,L.cross_nil_left] at hh
    omega
  exact no_clean50_shell_arithmetic M N hNn hNL ht (L.deg W) hdeg h6 h9
    (by omega) (by omega) hE hBudget'

include hb in
theorem floor24_only_core49 (S : List (Fin 65)) (hn : S.Nodup) (hS : S.length=24)
    (h3 : (colorGraph c hs i).Bound S 3)
    (hNo : ∀ Q : List (Fin 65),Q⊆S → Clique G Q → Q.length=8 → False)
    (he : (colorGraph c hs i).edges2 S≤210) :
    ∃ x∈S, (colorGraph c hs i).deg S x=8 ∧
      let L := G
      let N := S.filter (L.adj x)
      let W := L.outside S [x]
      let M := complement L
      W.length=15 ∧ L.Bound W 2 ∧ M.edges2 W=98 ∧
      14≤M.edges2 N ∧ M.edges2 N≤26 ∧
      (∀ a∈N,M.deg N a≤L.deg W a) ∧ 2*L.cross N W≤M.edges2 N+26 := by
  let L := G
  let M := complement L
  obtain ⟨x,hx,h8,hWL,hW2,_,hWu,hNlo,hNhi,hDeg,_,hBud⟩ :=
    floor24_boundary hs hb i S hn hS h3 hNo he
  let N := S.filter (L.adj x)
  let W := L.outside S [x]
  have hNS : N⊆S := (List.filter_sublist ..).subset
  have hWS : W⊆S := fun _ h => (L.outside_mem.mp h).1
  have hNn : N.Nodup := (List.filter_sublist ..).nodup hn
  have hWn : W.Nodup := (List.filter_sublist ..).nodup hn
  have hWl := full_colour_complement15_edges_at_least49 hs hb i W hWn hWL
  have hDis (u : Fin 65) (hu : u∈N) : u∉W := by
    intro huw
    have h := (L.outside_mem.mp huw).2.2 x (by simp)
    rw [(List.mem_filter.mp hu).2] at h
    contradiction
  change M.edges2 W≤100 at hWu
  change 98≤M.edges2 W at hWl
  change M.edges2 N≤M.edges2 W-72 at hNhi
  change 2*L.cross N W≤M.edges2 W+M.edges2 N-72 at hBud
  have hWeven := M.edges2_even W
  have h49 : M.edges2 W=98 := by
    by_cases h : M.edges2 W=98
    · exact h
    · have h50 : M.edges2 W=100 := by omega
      exact False.elim (floor24_no_core50 hs hb i hWS hNS hWn hWL hNn h8 hDis h3 hW2
        (fun Q hQ => hNo Q (fun _ hv => hWS (hQ hv))) hDeg hNlo
        (show M.edges2 N≤28 by omega) (show 2*L.cross N W≤M.edges2 N+28 by omega) h50)
  refine ⟨x,hx,h8,hWL,hW2,h49,hNlo,?_,hDeg,?_⟩
  · change M.edges2 N≤26
    omega
  · change 2*L.cross N W≤M.edges2 N+26
    omega

end Colour
#print axioms floor24_only_core49
#print axioms floor24_no_core50
#print axioms no_clean50_shell_arithmetic
end EG617R8Terminal

