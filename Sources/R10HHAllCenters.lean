import R10GB19
import R10HHShape
import R10HHTriples

namespace EG617R10
open List EG617Core EG617Local EG617Small EG617Regular EG617R12Local EG617R12G35 EG617Higher
open EG617R14F41 EG617R14F27 EG617Residues EG617H66 EG617R12Parent
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (L : Graph V)

theorem hh_all_min11 {R : List V} (hn : R.Nodup) (hR : R.length=41) (hBnd : L.Bound R 4)
    (tur : Tur10 L R) (nc : NoClique10 L R) (budget : L.edges2 R≤470) :
    ∀ x∈R,11≤L.deg R x := by
  obtain ⟨v,hv,minD,casesD⟩ := hh_minimum_degree hn hR hBnd tur nc budget
  have two := hh_inherited18 gb19 hn hR hBnd tur nc
  have hD11 : L.deg R v=11 := by
    rcases casesD with hD|hD
    · exfalso
      let C := L.closed R v
      let F := L.outside R [v]
      let Q := opposite L
      have ⟨hc,hf,edgeF,_⟩ := (hh_center_cost hn hR hBnd budget two hv).1 hD
      have hCF : C++F~R := L.closed_perm R v
      have hnC := (List.nodup_append.mp (hCF.nodup_iff.mpr hn)).1
      have hCS : C⊆R := fun _ h=>hCF.subset (List.mem_append_left _ h)
      have cap := tur C hCS hnC 1
      have ec := complement_edges L hnC
      change C.length=11 at hc
      rw [hc] at cap ec
      have eQ : 6<Q.edges2 C := by
        change 6<(opposite L).edges2 C
        omega
      have noI := opposite_no_clique_bound (noClique10_mono nc hCS)
      have qI (I : List V) (is : I⊆C) (ii : Q.Ind I) (il : I.length=C.length-1) : False := by
        have K := noI I is ii
        omega
      obtain ⟨a,b,c,d,nd,hs,ab,cd⟩ :=
        disjoint_edges_if_no_large_independent Q hnC (by omega) qI eQ
      have low := hh_two_pairs_charge L hn hCF hc hf (fun x hx=>by have := minD x (hCS hx); omega)
        nd hs (opp_split L ab).2 (opp_split L cd).2
        (fun x xs y ys xy f=>hh_pair_outside hn hBnd two (hCS xs) (hCS ys) xy f)
      change 330≤L.edges2 F at edgeF
      omega
    · exact hD
  intro x hx
  have E := minD x hx
  omega

theorem hh_shape_at_min11 {R : List V} (hn : R.Nodup) (hR : R.length=41)
    (hBnd : L.Bound R 4) (tur : Tur10 L R) (nc : NoClique10 L R) (budget : L.edges2 R≤470)
    (hMin : ∀ x∈R,11≤L.deg R x) {v : V} (hv : v∈R) (hvD : L.deg R v=11) :
    (∃ B X : List V, hh_CentreShape L R v B X) ∧
    ∀ z∈L.outside R [v],L.deg (L.outside R [v]) z=10 := by
  let C := L.closed R v
  let F := L.outside R [v]
  let Q := opposite L
  have two := hh_inherited18 gb19 hn hR hBnd tur nc
  obtain ⟨hc,hf,edgeF,_⟩ := (hh_center_cost hn hR hBnd budget two hv).2 hvD
  change C.length=12 at hc
  change F.length=29 at hf
  change 290≤L.edges2 F at edgeF
  have hCF : C++F~R := L.closed_perm R v
  obtain ⟨hnC,hnF,_⟩ := List.nodup_append.mp (hCF.nodup_iff.mpr hn)
  have hCS : C⊆R := fun _ h=>hCF.subset (List.mem_append_left _ h)
  have hFS : F⊆R := fun _ h=>hCF.subset (List.mem_append_right _ h)
  have cap := tur C hCS hnC 1
  have ec := complement_edges L hnC
  rw [hc] at cap ec
  have he : 36≤Q.edges2 C := by change 36≤(opposite L).edges2 C; omega
  have ecCap : L.edges2 C≤96 := by omega
  have hvC : v∈C := List.mem_filter.mpr ⟨hv,by simp⟩
  have hIso (x : V) (hx : x∈C) : Q.adj v x=false := by
    by_cases H : v=x
    · simp [H,Q.loopless]
    · have h' : x≠v := Ne.symm H
      have hh := (List.mem_filter.mp hx).2
      have A : L.adj v x=true := by simpa [h'] using hh
      simp [Q,opposite,H,A]
  obtain ⟨a,b,c,d,e,f,nd,hs,ab,cd,ef⟩ :=
    hh_matching3_of_12 Q hnC hc (opposite_no_clique_bound (noClique10_mono nc hCS)) hvC hIso he
  let U := [a,b,c,d,e,f]
  let W := diff C U
  have WU : W++U~C := diff_perm hnC nd hs
  have minC (x : V) (hx : x∈C) := hMin x (hCS hx)
  have outC (x : V) (xs : x∈C) (y : V) (ys : y∈C) (xy : x≠y) (f : L.adj x y=false) :=
    hh_pair_outside hn hBnd two (hCS xs) (hCS ys) xy f
  have low := hh_three_pairs_charge L hn hCF hc hf minC nd hs
    (opp_split L ab).2 (opp_split L cd).2 (opp_split L ef).2 outC
  have eq : L.edges2 R-L.edges2 F=180 := by omega
  have Fedge : L.edges2 F=290 := by omega
  have boundF : L.Bound F 3 := L.outside_bound hBnd (L.ind_single v) (by simpa using hv)
  have degF (z : V) (hz : z∈F) : 10≤L.deg F z := by
    have H := min_degree_if_two_outside hnF boundF (fun T sub tn tb=>two T
      (fun _ x=>hFS (sub x)) tn tb) z hz
    omega
  have reg : ∀ z∈F,L.deg F z=10 := by
    apply degree_sum_exact L hnF 10 degF
    change L.edges2 F=(F.length:Int)*10
    rw [Fedge,hf]
    decide
  obtain ⟨Ud,Wcl,Wreg,allwt,P,Q',PQ,pL,qL,pCl,qCl,pqGap⟩ :=
    hh_saturated_six_bipartite L hn hCF hc hf minC nd hs
      (opp_split L ab).2 (opp_split L cd).2 (opp_split L ef).2 outC eq
  have pUC : P⊆U := fun _ h=>PQ.subset (List.mem_append_left _ h)
  have qUC : Q'⊆U := fun _ h=>PQ.subset (List.mem_append_right _ h)
  have cross (p : V) (hp : p∈P) (q : V) (hq : q∈Q') :
      L.cross [p,q] F=11 ∧ (L.outside C [p,q]).length=0 := by
    have dn := List.nodup_append.mp (PQ.nodup_iff.mpr nd)
    exact allwt p (pUC hp) q (qUC hq) (dn.2.2 p hp q hq) (pqGap p hp q hq)
  have hsh := hh_six_high_low L hn hCF hf hc WU PQ pL qL Wcl minC Wreg Ud cross outC ecCap
  refine ⟨?_,reg⟩
  rcases hsh with ⟨pdeg,qdeg,_⟩|⟨qdeg,pdeg,_⟩
  · exact ⟨W++Q',P,hh_build_centre_shape L hn hv hc hf WU PQ pL qL Wcl pCl qCl pqGap
      minC Wreg Ud pdeg qdeg outC ecCap⟩
  · have flip : Q'++P~U := List.perm_append_comm.trans PQ
    exact ⟨W++P,Q',hh_build_centre_shape L hn hv hc hf WU flip qL pL Wcl qCl pCl
      (fun q hq p hp=>(L.symm _ _).trans (pqGap p hp q hq))
      minC Wreg Ud qdeg pdeg outC ecCap⟩

end EG617R10
#print axioms EG617R10.hh_all_min11
#print axioms EG617R10.hh_shape_at_min11
