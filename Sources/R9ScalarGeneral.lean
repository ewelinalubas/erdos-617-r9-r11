import R9M56ProfileTransport
namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {N W : List V}

/-- Graph-to-profile translation uniform in the core level. -/
theorem mappedScalar (C : TerminalIncidence G N W) (dis : ∀ a∈N,a∉W)
    {m : Nat} (h56 : 56≤m) (core : (complement G).edges2 W=2*(m:Int)) :
    ∃ (T : List V) (f : Nat), T~N ∧ 8≤f ∧ f≤m-45 ∧
      (complement G).edges2 N=2*(f:Int) ∧
      T.map (G.deg W)∈(boundedProfiles 9 (f+(m-45)) 16).filter (scalarM56 f) := by
  let F := complement G
  let q := G.deg W
  let P (a b : V) := decide (q b≤q a)
  let T := N.mergeSort P
  let Q := T.map q
  have perm : T~N := List.mergeSort_perm ..
  have nd := perm.nodup_iff.mpr C.shellNodup
  have TL : T.length=9 := perm.length_eq.trans C.shellSize
  have QL : Q.length=9 := by unfold Q; rw [List.length_map,TL]
  have D (a : V) (aT : a∈T) : F.deg T a≤q a := by
    have x := C.row a (perm.subset aT)
    have e : F.deg T a=F.deg N a := (perm.filter (F.adj a)).length_eq
    rw [e]
    exact x
  have comp (a : V) (aT : a∈T) (b : V) (bT : b∈T) (e : F.adj a b=true) :
      partnerCompatible (q a) (q b)=true :=
    colDegreeCompatibility C dis (perm.subset aT) (perm.subset bT) e
  have ep := F.edges2_even N
  let f := (F.edges2 N/2).toNat
  have fE : F.edges2 N=2*(f:Int) := by
    have pos := F.cross_nonneg N N
    change 0≤F.edges2 N at pos
    dsimp [f]
    omega
  have f8 : 8≤f := by
    have x : 16≤F.edges2 N := C.shellAtLeast
    omega
  have X : G.cross N W=((Q.sum):Int) := by
    rw [←G.cross_perm_left perm W]
    exact sumOn_natCast_local _ _
  have low := crossSum_le F T T q D
  change F.edges2 T≤((Q.sum):Int) at low
  rw [F.edges2_perm perm] at low
  have budget : 2*G.cross N W≤F.edges2 N+F.edges2 W-90 := C.ledger
  change F.edges2 W=2*(m:Int) at core
  rw [core,fE,X] at budget
  have fBound : f≤m-45 := by omega
  have qSum : Q.sum≤f+(m-45) := by omega
  have ordP : T.Pairwise (fun a b=>P a b=true) := by
    change (N.mergeSort P).Pairwise (fun a b=>P a b=true)
    apply List.pairwise_mergeSort
    · intro a b c aB bC
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true bC : q c≤q b) (of_decide_eq_true aB))
    · intro a b
      simp only [P,Bool.or_eq_true,decide_eq_true_eq]
      exact Nat.le_total _ _
  have ord : Q.Pairwise (fun a b=>b≤a) := by
    apply List.pairwise_map.mpr
    exact ordP.imp (fun e=>of_decide_eq_true e)
  have q16 (a : Nat) (aQ : a∈Q) : a≤16 := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp aQ
    have := List.length_filter_le (G.adj b) W
    change G.deg W b≤W.length at this
    exact Nat.le_trans this (Nat.le_of_eq C.coreSize)
  have inenum := boundedProfile_complete Q (f+(m-45)) 16 ord q16 qSum
  rw [QL] at inenum
  refine ⟨T,f,perm,f8,fBound,fE,List.mem_filter.mpr ⟨inenum,?_⟩⟩
  have first : hasCompatiblePair Q.tail=true := by
    let U := T.tail
    have U8 : U.length=8 := by dsimp [U]; simp [TL]
    have sub : U⊆T := (List.tail_sublist _).subset
    have Un : U.Nodup := (List.tail_sublist _).nodup nd
    have E : ∃ a∈U,∃ b∈U,F.adj a b=true := by
      apply Classical.byContradiction
      intro neq
      have no : F.Ind U := ⟨Un,fun a ha b hb=>by
        cases e : F.adj a b
        · rfl
        · exact False.elim (neq ⟨a,ha,b,hb,e⟩)⟩
      have h := C.shellAlpha U (fun _ z=>perm.subset (sub z)) no
      omega
    obtain ⟨a,aa,b,bb,ab⟩ := E
    have ne : a≠b := by intro e; subst b; exact Bool.false_ne_true ((F.loopless a).symm.trans ab)
    rw [show Q.tail=U.map q from (List.map_tail (f:=q) (l:=T)).symm]
    exact compatiblePairInMap q aa bb ne (comp a (sub aa) b (sub bb) ab)
  have sums : 2*f≤(Q.map (shellDegCap Q)).sum := by
    have B := crossSum_le F T T (fun a=>shellDegCap Q (q a)) (degCap_of_compat F T nd q D comp)
    change F.edges2 T≤_ at B
    rw [F.edges2_perm perm,fE] at B
    change 2*f≤((T.map q).map (shellDegCap Q)).sum
    rw [List.map_map]
    exact_mod_cast B
  let small (a : V) := decide (q a<4)
  let A := T.filter small
  let H := T.filter (fun a=>!(small a))
  have PA : A++H~T := List.filter_append_perm small T
  have Cs (a : V) : (!(small a))=decide (4≤q a) := by
    by_cases h : q a<4
    · have h' : ¬4≤q a := by omega
      simp [small,h,h']
    · have h' : 4≤q a := by omega
      simp [small,h,h']
  have highLen : H.length=(Q.filter (fun a=>decide (4≤a))).length := by
    have F := List.filter_congr (l:=T) (fun a _=>Cs a)
    change H = T.filter (fun a=>decide (4≤q a)) at F
    rw [F]
    change _=((T.map q).filter _).length
    rw [List.filter_map,List.length_map]
    rfl
  have smallSum : (A.map q).sum=(Q.filter (fun a=>decide (a<4))).sum := by
    change ((T.filter small).map q).sum=((T.map q).filter _).sum
    rw [List.filter_map]
    rfl
  have capH := F.cross_self_bound H
  have AI := smallIndependent F T nd q comp
  have eA : F.edges2 A=0 := edges2_ind F AI
  have mix := crossSum_le F A T q (fun a h=>D a ((List.filter_sublist ..).subset h))
  have p := F.cross_perm_left PA A
  rw [F.cross_append_left,F.cross_sym T A,F.cross_sym H A] at p
  change F.edges2 A+F.cross A H=F.cross A T at p
  rw [eA,Int.zero_add] at p
  have global := F.edges2_perm PA
  rw [cross_split,eA,F.edges2_perm perm,fE] at global
  have cut : (f:Int)≤(H.length:Int)*((H.length:Int)-1)/2+((A.map q).sum:Int) := by
    omega
  have cut' : f≤H.length*(H.length-1)/2+(A.map q).sum := by
    by_cases zero : H.length=0
    · simp [zero] at cut ⊢
      omega
    · have HH : (((H.length-1:Nat):Int))=(H.length:Int)-1 := by omega
      have B : (((H.length*(H.length-1)/2:Nat):Int))=
          (H.length:Int)*((H.length:Int)-1)/2 := by
        rw [Int.natCast_ediv,Int.natCast_mul,HH]
        rfl
      omega
  unfold scalarM56
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨first,sums⟩,by simpa only [highLen,smallSum] using cut'⟩

end EG617R9Work
#print axioms EG617R9Work.mappedScalar
