import LeanR11R45Reduction

/-! Common geometry of the 32- and 33-point children in II §§5–8. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot
open EG617R12Local (leafBlock_properties3)
open EG617R12G35 (private_length)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
private theorem sum_const11 (n : Int) (I : List V) :
    sumOn (fun _ => n) I = (I.length : Int)*n := by
  induction I with
  | nil => simp [sumOn]
  | cons x I ih =>
    change n+sumOn (fun _ => n) I=((I.length+1 : Nat):Int)*n
    rw [ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

/-- II (10) in its useful form. At a fixed independent triple, the private
closed-neighbourhood cliques have total size at least 2n−3(d+1). -/
theorem large_clique_from_three {S I : List V} (hn : S.Nodup)
    (hB : G.Bound S 3) (hI : G.Ind I) (iS : I⊆S) (iL : I.length=3)
    {d k : Nat} (dc : ∀ x∈I,G.deg S x≤d)
    (enough : 3*k+3*(d+1)≤2*S.length+2) :
    ∃ B : List V,B⊆S ∧ Clique G B ∧ k≤B.length := by
  let U := diff S I
  let D := shared G S I
  let W := diff U D
  have lu := diff_len hn hI.1 iS
  change U.length+I.length=S.length at lu
  have un : U.Nodup := diff_nodup hn
  have ds : D⊆U := (List.filter_sublist ..).subset
  have dn : D.Nodup := (List.filter_sublist ..).nodup un
  have part := diff_perm un dn ds
  have ld := part.length_eq
  change (W++D).length=U.length at ld
  rw [List.length_append] at ld
  have hits (z : V) (hz : z∈U) : 1≤G.deg I z := by
    by_cases zero : G.deg I z=0
    · have info := mem_diff.mp hz
      have ind := G.ind_cons hI info.2 (fun _ h => deg_zero G zero h)
      have sub : z::I⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ info.1) (fun h => iS h)
      have impossible := hB (z::I) sub ind
      simp only [List.length_cons,iL] at impossible
      omega
    · omega
  have high := G.cross_ge_of_deg D I 2 (fun z hz => (mem_shared G |>.mp hz).2.2)
  have low := G.cross_ge_of_deg W I 1 (fun z hz => hits z (mem_diff.mp hz).1)
  have sumU := G.cross_perm_left part I
  rw [G.cross_append_left] at sumU
  have eU : G.cross U I=G.cross I S := by
    have split : U++I~S := diff_perm hn hI.1 iS
    rw [G.cross_sym I S,←G.cross_perm_left split I,G.cross_append_left]
    change G.cross U I=G.cross U I+G.edges2 I
    rw [edges2_ind G hI,Int.add_zero]
  change G.cross W I+G.cross D I=G.cross U I at sumU
  rw [eU] at sumU
  rw [iL] at lu
  have sharedCap : G.cross D I≤2*(G.cross I S-(U.length:Int)) := by omega
  have sumI := G.cross_le_of_deg I S d dc
  rw [iL] at sumI
  have lower : (2*(S.length : Int))-3*((d : Int)+1)
      ≤ sumOn (fun x => ((leafBlock G S I x).length : Int)) I := by
    have identity (x : V) (_ : x∈I) :
        (G.deg D x:Int)+(leafBlock G S I x).length=(G.deg S x:Int)+1 := by
      have h := private_length G hn (I:=I) (x:=x)
      change (leafBlock G S I x).length+G.deg D x=G.deg S x+1 at h
      omega
    have sum := sumOn_eq_of_mem (fun x => (G.deg D x:Int)+(leafBlock G S I x).length)
      (fun x => (G.deg S x:Int)+1) I identity
    rw [sumOn_add,sumOn_add,sum_const11,iL] at sum
    change G.cross I D+_ = G.cross I S+(3:Int)*1 at sum
    rw [G.cross_sym I D] at sum
    omega
  have found : ∃ x∈I,k≤(leafBlock G S I x).length := by
    apply Classical.byContradiction
    intro absent
    have neg := sumOn_ge (fun z => -((leafBlock G S I z).length : Int)) I (1-(k : Int))
      (fun z hz => by
        have h : ¬k≤(leafBlock G S I z).length := fun h => absent ⟨z,hz,h⟩
        omega)
    rw [iL] at neg
    have add := sumOn_add (fun z => (leafBlock G S I z).length)
      (fun z => -((leafBlock G S I z).length : Int)) I
    have zero := sumOn_eq_of_mem
      (fun z => ((leafBlock G S I z).length : Int)+ -((leafBlock G S I z).length : Int))
      (fun _ => (0 : Int)) I (fun _ _ => by omega)
    rw [zero,sum_const11,Int.mul_zero] at add
    omega
  obtain ⟨x,hx,len⟩ := found
  obtain ⟨cl,sub,_⟩ := leafBlock_properties3 G hn hI iS hB iL hx
  exact ⟨_,sub,cl,len⟩

/-- Cap-two at order 21 gives a uniform degree lower bound
in any K2_11 graph with independence at most three. -/
theorem k2_degree_add21 {S : List V} (hn : S.Nodup) (hB : G.Bound S 3)
    (k : K2_11 G S) (tur : Tur G 11 S) {x : V} (hx : x∈S) :
    S.length ≤ G.deg S x+21 := by
  let A := G.outside S [x]
  have aS : A⊆S := (List.filter_sublist ..).subset
  have an : A.Nodup := (List.filter_sublist ..).nodup hn
  have ab : G.Bound A 2 := G.outside_bound hB (G.ind_single x) (by simpa using hx)
  have small := capTwo20_of_k2 G aS an ab k tur
  have size := (G.closed_perm S x).length_eq
  rw [List.length_append,G.closed_length hn hx] at size
  change G.deg S x+1+A.length=S.length at size
  omega

theorem g33_regular {S : List V} (hn : S.Nodup) (sL : S.length=33)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S) :
    ∀ x∈S, G.deg S x=12 := by
  have least (x : V) (hx : x∈S) : 12≤G.deg S x := by
    have h := k2_degree_add21 G hn hB k tur hx; omega
  have cap := tur S hn (fun _ hx => hx) 3
  rw [sL] at cap
  change G.edges2 S≤396 at cap
  intro x hx
  let R := S.erase x
  have rs : R⊆S := List.erase_sublist.subset
  have rl : R.length=32 := by simp [R,List.length_erase_of_mem hx,sL]
  have cut := G.cross_ge_of_deg R S 12 (fun y hy => least y (rs hy))
  rw [rl] at cut
  have eq := G.cross_perm_left (List.perm_cons_erase hx).symm S
  rw [G.cross_cons] at eq
  change (G.deg S x : Int)+G.cross R S=G.edges2 S at eq
  have up := least x hx
  omega

theorem g33_has_large_clique {S : List V} (hn : S.Nodup) (sL : S.length=33)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S) :
    ∃ B : List V,B⊆S ∧ Clique G B ∧ 9≤B.length := by
  have not2 : ¬ G.Bound S 2 := fun hb => by
    have impossible := capTwo20_of_k2 G (fun _ hx => hx) hn hb k tur
    omega
  obtain ⟨I,sub,ind,iL⟩ := ind_of_not_bound G not2
  exact large_clique_from_three G hn hB ind sub iL
    (d:=12) (k:=9) (fun x hx => Nat.le_of_eq (g33_regular G hn sL hB k tur x (sub hx)))
    (by omega)

theorem g32_min_degree {S : List V} (hn : S.Nodup) (sL : S.length=32)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S) :
    ∀ x∈S,11≤G.deg S x := by
  intro x hx
  have h := k2_degree_add21 G hn hB k tur hx
  omega

theorem g32_has_clique10 {S : List V} (hn : S.Nodup) (sL : S.length=32)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S) (hE : G.edges2 S≤362) :
    ∃ B : List V,B⊆S ∧ Clique G B ∧ B.length=10 := by
  let A := S.filter (fun x => decide (G.deg S x≤11))
  let D := S.filter (fun x => !decide (G.deg S x≤11))
  have an : A.Nodup := (List.filter_sublist ..).nodup hn
  have aS : A⊆S := (List.filter_sublist ..).subset
  have dS : D⊆S := (List.filter_sublist ..).subset
  have part : A++D~S := List.filter_append_perm _ _
  have al := part.length_eq
  rw [List.length_append,sL] at al
  have eq := G.cross_perm_left part S
  rw [G.cross_append_left] at eq
  change G.cross A S+G.cross D S=G.edges2 S at eq
  have least := g32_min_degree G hn sL hB k tur
  have eA := G.cross_ge_of_deg A S 11 (fun x hx => least x (aS hx))
  have eD := G.cross_ge_of_deg D S 12 (fun x hx => by
    have h : ¬G.deg S x≤11 := by simpa using (List.mem_filter.mp hx).2
    omega)
  have many : 22≤A.length := by omega
  have not2 : ¬G.Bound A 2 := fun hb => by
    have h := capTwo20_of_k2 G aS an hb k tur
    omega
  obtain ⟨I,ia,ind,iL⟩ := ind_of_not_bound G not2
  obtain ⟨B,hBS,cl,bl⟩ :=
    large_clique_from_three G hn hB ind (List.Subset.trans ia aS) iL
      (d:=11) (k:=10) (fun x hx => by simpa using (List.mem_filter.mp (ia hx)).2) (by omega)
  have bound : B.length≤10 := by
    by_cases small : B.length≤10
    · exact small
    · let C := B.take 11
      have sub : C<+B := List.take_sublist ..
      exact False.elim (noK11_of_k2_11 G k C (List.Subset.trans sub.subset hBS)
        ⟨sub.nodup cl.1,fun x hx y hy => cl.2 x (sub.subset hx) y (sub.subset hy)⟩
        (by simp [C,List.length_take,Nat.min_eq_left (show 11≤B.length by omega)]))
  exact ⟨B,hBS,cl,by omega⟩

end EG617R11

#print axioms EG617R11.large_clique_from_three
#print axioms EG617R11.g33_regular
#print axioms EG617R11.g33_has_large_clique
#print axioms EG617R11.g32_has_clique10
