import LeanR11Outer

namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Lift the proved 45-point K2 obstruction by choosing a 45-point
induced set containing the very near-clique under test. -/
theorem r56_k2_on_large_four {S : List V} (hn : S.Nodup) (sL : 45≤S.length)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) :
    K2_11 G S := by
  intro B bn bs bl
  let W := diff S B
  let A := W.take 34
  let T := B++A
  have ws : W⊆S := diff_sub
  have wn : W.Nodup := diff_nodup hn
  have wl := diff_len hn bn bs
  change W.length+B.length=S.length at wl
  have asub : A<+W := List.take_sublist ..
  have al : A.length=34 := by simp [A,List.length_take,Nat.min_eq_left (show 34≤W.length by omega)]
  have ts : T⊆S := List.append_subset.mpr ⟨bs,fun _ h=>ws (asub.subset h)⟩
  have tn : T.Nodup := List.nodup_append.mpr ⟨bn,asub.nodup wn,by
    intro x hx y hy e
    subst y
    exact (mem_diff.mp (asub.subset hy)).2 hx⟩
  have tl : T.length=45 := by simp [T,bl,al]
  exact r45_k2 G tn tl (G.bound_mono hB ts) (noK11_mono G no ts) (tur11_mono G tur ts)
    B bn (List.subset_append_left _ _) bl

theorem r56_alpha4_degree {S : List V} (hn : S.Nodup) (hB : G.Bound S 4)
    (no : NoK11 G S) (tur : Tur G 11 S) {v : V} (hv : v∈S) :
    S.length≤G.deg S v+34 := by
  let F := G.outside S [v]
  have Fsub : F⊆S := (List.filter_sublist ..).subset
  have B : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have A := capThree33_of_noK11 G ((List.filter_sublist ..).nodup hn) B
    (noK11_mono G no Fsub) (tur11_mono G tur Fsub)
  change F.length≤33 at A
  have D := (G.closed_perm S v).length_eq
  rw [List.length_append,G.closed_length hn hv] at D
  change G.deg S v+1+F.length=S.length at D
  omega

theorem r56_alpha3_k2_degree {S : List V} (hn : S.Nodup)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S) {v : V} (hv : v∈S) :
    S.length≤G.deg S v+21 := by
  let F := G.outside S [v]
  have Fsub : F⊆S := (List.filter_sublist ..).subset
  have B : G.Bound F 2 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have A := capTwo20_of_k2 G Fsub ((List.filter_sublist ..).nodup hn) B k tur
  have D := (G.closed_perm S v).length_eq
  rw [List.length_append,G.closed_length hn hv] at D
  change G.deg S v+1+F.length=S.length at D
  omega

/- General deletion accounting below is the same charge as card II §7,
without substituting the R45 parent size or its particular total budget. -/
theorem r56_alpha4_center12_charge {S : List V} (hn : S.Nodup)
    (hB : G.Bound S 4) (k : K2_11 G S) (tur : Tur G 11 S)
    {v : V} (hv : v∈S) (degree : G.deg S v=12)
    (hmin : ∀ x∈S,G.deg S v≤G.deg S x) :
    let F := G.outside S [v]
    F.Nodup ∧ F.length+13=S.length ∧ G.Bound F 3 ∧ K2_11 G F ∧ Tur G 11 F ∧
      G.edges2 S-G.edges2 F≥138+6*((F.length:Int)-20) := by
  let C := G.closed S v
  let F := G.outside S [v]
  have no := noK11_of_k2_11 G k
  have cf := G.closed_perm S v
  change C++F~S at cf
  obtain ⟨cn,fn,_⟩ := List.nodup_append.mp (cf.nodup_iff.mpr hn)
  have cS : C⊆S := (List.filter_sublist ..).subset
  have fS : F⊆S := (List.filter_sublist ..).subset
  have cl : C.length=13 := by
    change (G.closed S v).length=13
    rw [G.closed_length hn hv,degree]
  have fl : F.length+13=S.length := by
    have hh := cf.length_eq
    rw [List.length_append,cl] at hh
    omega
  have vc : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  have iso (x : V) (hx : x∈C) : (opposite G).adj v x=false := by
    by_cases h : v=x
    · simp [h,(opposite G).loopless]
    · have h' : x≠v := Ne.symm h
      have hh := (List.mem_filter.mp hx).2
      have ha : G.adj v x=true := by simpa [h'] using hh
      simp [opposite,h,ha]
  have cb : (opposite G).Bound C 10 := fun A aC hi =>
    clique_len_le10 G no (List.Subset.trans aC cS) (red_clique_of_opposite G hi)
  have ce := tur C cn cS 1
  have opp := complement_edges G cn
  rw [cl] at ce opp
  change G.edges2 C≤116 at ce
  change G.edges2 C+(opposite G).edges2 C=(13:Int)*12 at opp
  have oppLo : 4*((11:Int)-1)≤(opposite G).edges2 C := by omega
  obtain ⟨a,b,c,d,e,f,un,uc,ab,cd,ef⟩ :=
    EG617SmallShared.matching3_of_r_plus_two (opposite G) (r0:=11) (by decide)
      cn cl cb vc iso oppLo
  have mh (x : V) (hx : x∈C) : C.length-1≤G.deg S x := by
    rw [cl]
    change 12≤G.deg S x
    simpa only [degree] using hmin x (cS hx)
  have outsideCap (x : V) (hx : x∈C) (y : V) (hy : y∈C)
      (xy : x≠y) (notAdj : G.adj x y=false) : (G.outside S [x,y]).length≤20 := by
    let T := G.outside S [x,y]
    have ts : T⊆S := (List.filter_sublist ..).subset
    have tn : T.Nodup := (List.filter_sublist ..).nodup hn
    have tb : G.Bound T 2 := G.outside_bound hB (ind_pair G xy notAdj) (by simp [cS hx,cS hy])
    exact capTwo20_of_k2 G ts tn tb k tur
  have charge := EG617SmallShared.fd_three_pairs_charge_general G hn cf (by omega) mh un uc
    (opp_split G ab).2 (opp_split G cd).2 (opp_split G ef).2 outsideCap
  rw [cl] at charge
  have fB : G.Bound F 3 := G.outside_bound hB (G.ind_single v) (by simpa using hv)
  have fe : G.edges2 S-G.edges2 F≥138+6*((F.length:Int)-20) := by omega
  exact ⟨fn,fl,fB,k2_11_mono G k fS,tur11_mono G tur fS,fe⟩

theorem r56_no46_alpha4 {S : List V} (hn : S.Nodup) (sL : S.length=46)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) : False := by
  have k := r56_k2_on_large_four G hn (by omega) hB no tur
  obtain ⟨v,hv,mn⟩ := Graph.argmin_list (G.deg S) S (by intro h; simp [h] at sL)
  have h12 := r56_alpha4_degree G hn hB no tur hv
  have sum := G.cross_ge_of_deg S S (G.deg S v) mn
  change (S.length:Int)*G.deg S v≤G.edges2 S at sum
  have cap := tur S hn (fun _ x=>x) 4
  rw [sL] at cap sum h12
  have hvD : G.deg S v=12 := by omega
  obtain ⟨fn,fl,fb,fk,ft,e⟩ := r56_alpha4_center12_charge G hn hB k tur hv hvD mn
  let F := G.outside S [v]
  have F33 : F.length=33 := by change F.length+13=S.length at fl; omega
  have H := G.cross_ge_of_deg F F 12 (fun x hx=>by
    have D := r56_alpha3_k2_degree G fn fb fk ft hx
    change F.length≤G.deg F x+21 at D
    rw [F33] at D
    omega)
  change (F.length:Int)*12≤G.edges2 F at H
  rw [F33] at H
  change G.edges2 S-G.edges2 F≥138+6*((F.length:Int)-20) at e
  rw [F33] at e
  omega

/-- Only the weak floor used to transfer R56 to MIN (not the R45 terminal). -/
theorem r56_r45_weak_edge_floor {S : List V} (hn : S.Nodup) (sL : S.length=45)
    (hB : G.Bound S 4) (no : NoK11 G S) (tur : Tur G 11 S) : 556≤G.edges2 S := by
  by_cases H : 556≤G.edges2 S
  · exact H
  exfalso
  have k := r45_k2 G hn sL hB no tur
  obtain ⟨v,hv,mn,deg|deg⟩ := r45_minimum_degree G hn sL hB no tur (by omega)
  · exact r45_center11_impossible G hn sL hB k tur hv deg
  · obtain ⟨fn,fl,fb,fk,ft,e⟩ := r56_alpha4_center12_charge G hn hB k tur hv deg mn
    let F := G.outside S [v]
    have F32 : F.length=32 := by change F.length+13=S.length at fl; omega
    have D := G.cross_ge_of_deg F F 11 (fun x hx=>by
      have P := r56_alpha3_k2_degree G fn fb fk ft hx
      change F.length≤G.deg F x+21 at P
      rw [F32] at P
      omega)
    change (F.length:Int)*11≤G.edges2 F at D
    rw [F32] at D
    change G.edges2 S-G.edges2 F≥138+6*((F.length:Int)-20) at e
    rw [F32] at e
    omega

end EG617R11
#print axioms EG617R11.r56_no46_alpha4
#print axioms EG617R11.r56_r45_weak_edge_floor
