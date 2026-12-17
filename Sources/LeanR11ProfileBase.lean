import LeanR11ChildContact

/-! Graph-derived contact profile equations (II §§8.1–8.2).
This file does not run or assume the finite profile checker. -/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot EG617R15Sharp
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {V : Type} [DecidableEq V] (G : Graph V)

def excess11 (S : List V) (x : V) : Nat := G.deg S x-11

def excessSum (S A : List V) : Nat := (A.map (excess11 G S)).sum

def contactSum (B A : List V) : Nat := (A.map (G.deg B)).sum

omit [DecidableEq V] in
theorem cast_sum_map (f : V → Nat) (A : List V) :
    (((A.map f).sum : Nat):Int)=sumOn (fun x => (f x:Int)) A := by
  induction A with
  | nil => rfl
  | cons x A ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih,sumOn]

omit [DecidableEq V] in
theorem sum_map_perm {A B : List V} (mp : A~B) (f : V → Nat) :
    (A.map f).sum=(B.map f).sum := by
  induction mp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y X => simp only [List.map_cons,List.sum_cons]; omega
  | trans p q hp hq => exact hp.trans hq

omit [DecidableEq V] in
theorem sum_filter_le (f : V → Nat) (B : List V) (P : V→Bool) :
    ((B.filter P).map f).sum ≤ (B.map f).sum := by
  have perm := sum_map_perm (List.filter_append_perm P B) f
  simp only [List.map_append,List.sum_append] at perm
  omega

omit [DecidableEq V] in
theorem sum_map_addConst (B : List V) (f : V → Nat) (x : Nat) :
    (B.map (fun v => x+f v)).sum = B.length*x+(B.map f).sum := by
  induction B with
  | nil => simp
  | cons v B ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,ih]
    omega

omit [DecidableEq V] in
theorem contactSum_cast (B A : List V) : (contactSum G B A : Int)=G.cross A B := by
  exact cast_sum_map _ _

omit [DecidableEq V] in
theorem excessSum_cast {S A : List V} (ge : ∀ x∈A,11≤G.deg S x) :
    (excessSum G S A : Int)=G.cross A S-11*(A.length:Int) := by
  induction A with
  | nil => simp [excessSum,Graph.cross_nil_left]
  | cons x A ih =>
    have gx := ge x (by simp)
    have h := ih (fun y hy => ge y (by simp [hy]))
    change ((excess11 G S x + excessSum G S A : Nat):Int) = _
    rw [Int.natCast_add,h,G.cross_cons,List.length_cons,Int.natCast_succ]
    unfold excess11
    rw [Int.natCast_sub gx]
    omega

/-- K2 cuts a contact degree to K10 off at seven. -/
theorem contact_le7 {S B : List V} (k : K2_11 G S)
    (bS : B⊆S) (cl : Clique G B) (bl : B.length=10)
    {x : V} (hx : x∈S) (xn : x∉B) : G.deg B x≤7 := by
  have sub : x::B⊆S := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hx) (fun h => bS h)
  have he := k (x::B) (List.nodup_cons.mpr ⟨xn,cl.1⟩) sub (by simp [bl])
  have ce := clique_edge_formula G cl
  rw [bl] at ce
  have remove := G.removed_vertex (x::B) B x (List.Perm.refl _)
  have eq : G.deg (x::B) x=G.deg B x := by simp [Graph.deg,G.loopless]
  rw [eq] at remove
  omega

/-- Exact unsorted contact data, before the graph-derived F1–F4 tests. -/
structure G32ContactBase (S B O : List V) (L h : Nat) : Prop where
  part : O++B~S
  oN : O.Nodup
  oS : O⊆S
  oL : O.length=22
  bS : B⊆S
  cl : Clique G B
  bL : B.length=10
  dis : ∀ x∈O,x∉B
  Lmax : L≤10
  Leven : L%2=0
  hMax : h≤L
  oSum : excessSum G S O=L-h
  dSum : contactSum G B O=20+h
  dBound : ∀ x∈O,G.deg B x≤7
  slack : ∀ x∈O,(10-G.deg B x)*(G.deg B x-2-excess11 G S x)≤h

theorem g32_contact_base {S : List V} (hn : S.Nodup) (sL : S.length=32)
    (hB : G.Bound S 3) (k : K2_11 G S) (tur : Tur G 11 S)
    (hE : G.edges2 S≤362) :
    ∃ B O L h,G32ContactBase G S B O L h := by
  obtain ⟨B,bS,cl,bl⟩ := g32_has_clique10 G hn sL hB k tur hE
  let O := diff S B
  let L := excessSum G S S
  let h := excessSum G S B
  have part : O++B~S := diff_perm hn cl.1 bS
  have on : O.Nodup := diff_nodup hn
  have os : O⊆S := diff_sub
  have ol : O.length=22 := by
    have hh := part.length_eq
    rw [List.length_append,bl,sL] at hh
    omega
  have dis (x : V) (hx : x∈O) : x∉B := (mem_diff.mp hx).2
  have min := g32_min_degree G hn sL hB k tur
  have account := excessSum_cast G min
  change (L:Int)=G.edges2 S-11*(S.length:Int) at account
  rw [sL] at account
  have lm : L≤10 := by omega
  have le : L%2=0 := by
    have ev := G.edges2_even S
    omega
  have sums := sum_map_perm part (excess11 G S)
  simp only [List.map_append,List.sum_append] at sums
  change excessSum G S O+h=L at sums
  have eqContacts (x : V) (hx : x∈B) : G.deg O x=2+excess11 G S x := by
    have eq := deg_split G part x
    have d := clique_deg_eq G cl hx
    rw [bl] at d
    unfold excess11
    have hh := min x (bS hx)
    omega
  have crossing : contactSum G O B=20+h := by
    unfold contactSum
    rw [List.map_congr_left eqContacts,sum_map_addConst,bl]
    rfl
  have dsum : contactSum G B O=20+h := by
    have a := contactSum_cast G B O
    have b := contactSum_cast G O B
    rw [crossing,G.cross_sym B O] at b
    omega
  refine ⟨B,O,L,h,⟨part,on,os,ol,bS,cl,bl,dis,lm,le,by omega,by omega,dsum,
    fun x hx => contact_le7 G k bS cl bl (os hx) (dis x hx),?_⟩⟩
  intro x hx
  let d := G.deg B x
  let a := excess11 G S x
  let N := B.filter (fun y => !(G.adj x y))
  have eqlen := (List.filter_append_perm (G.adj x) B).length_eq
  simp only [List.length_append] at eqlen
  change d+N.length=B.length at eqlen
  have eN : N.length=10-d := by omega
  have each (y : V) (hy : y∈N) : d-2-a≤excess11 G S y := by
    obtain ⟨hyB,hxy⟩ := List.mem_filter.mp hy
    have miss : G.adj x y=false := by simpa using hxy
    have r := contact_bound_from_missing G hn hB (noK11_of_k2_11 G k) cl bS
      (os hx) hyB (dis x hx) miss
    rw [sL] at r
    have hmx := min x (os hx)
    have hmy := min y (bS hyB)
    change 32+d≤12+G.deg S x+G.deg S y at r
    dsimp [a,excess11]
    omega
  have lower := sumOn_ge (fun y => (excess11 G S y:Int)) N ((d-2-a : Nat):Int)
    (fun y hy => Int.ofNat_le.mpr (each y hy))
  rw [← cast_sum_map,eN,← Int.natCast_mul] at lower
  have up : excessSum G S N≤h := sum_filter_le (excess11 G S) B _
  have low : (10-d)*(d-2-a)≤excessSum G S N := Int.ofNat_le.mp lower
  exact Nat.le_trans low up

end EG617R11

#print axioms EG617R11.g32_contact_base
