import Small617R11Contact

/-! Order-sensitive list facts for the graph-to-F1–F4 transfer.
Multiplicity is preserved, including when one occurrence of a repeated
contact value is removed. No numeric certificate is evaluated here. -/
namespace EG617R11
open List
open EG617Small.R11Contact (pairs)
set_option autoImplicit false

inductive PosLE : List Nat → List Nat → Prop
  | nil : PosLE [] []
  | cons {x y : Nat} {xs ys : List Nat} :
      x≤y → PosLE xs ys → PosLE (x::xs) (y::ys)

theorem PosLE.trans {xs ys zs : List Nat} (a : PosLE xs ys) (b : PosLE ys zs) : PosLE xs zs := by
  induction a generalizing zs with
  | nil => cases b; exact .nil
  | cons h ht ih =>
    cases b with
    | cons h' ht' => exact .cons (Nat.le_trans h h') (ih ht')

theorem PosLE.sum_le {xs ys : List Nat} (p : PosLE xs ys) : xs.sum≤ys.sum := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons h ht ih => exact Nat.add_le_add h ih

theorem PosLE.drop {xs ys : List Nat} (p : PosLE xs ys) (k : Nat) :
    PosLE (xs.drop k) (ys.drop k) := by
  induction p generalizing k with
  | nil => simp; exact .nil
  | cons h ht ih =>
    cases k with
    | zero => exact .cons h ht
    | succ k => exact ih k

/-- Prepending a new largest contact weakly improves every prefix position. -/
private theorem prepend_improves {x : Nat} {ys : List Nat} (m : Nat) (size : m≤ys.length)
    (sorted : (x::ys).Pairwise (fun i j => j≤i)) :
    PosLE (ys.take m) ((x::ys).take m) := by
  induction m generalizing x ys with
  | zero => exact .nil
  | succ m ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have h := List.pairwise_cons.mp sorted
      exact .cons (h.1 _ (by simp))
        (ih (by simp only [List.length_cons] at size; omega) h.2)

/-- The first m entries of the decreasing superset dominate, coordinatewise,
any ordered sublist of size m. -/
theorem sublist_le_top {xs ys : List Nat} (h : xs<+ys)
    (sorted : ys.Pairwise (fun i j => j≤i)) : PosLE xs (ys.take xs.length) := by
  induction h with
  | slnil => exact .nil
  | @cons xs ys y h ih =>
    have tail := (List.pairwise_cons.mp sorted).2
    exact (ih tail).trans (prepend_improves _ h.length_le sorted)
  | @cons_cons xs ys y h ih =>
    exact .cons (Nat.le_refl _) (ih (List.pairwise_cons.mp sorted).2)

theorem sum_sublist_le_top {xs ys : List Nat} (h : xs<+ys)
    (sorted : ys.Pairwise (fun i j => j≤i)) : xs.sum≤(ys.take xs.length).sum :=
  (sublist_le_top h sorted).sum_le

private theorem countP_posLE {xs ys : List Nat} {p q : Nat→Bool}
    (order : PosLE xs ys) (keep : ∀ a b, a≤b → p a=true → q b=true) :
    xs.countP p≤ys.countP q := by
  induction order with
  | nil => simp
  | @cons a b xs ys h ht ih =>
    by_cases pa : p a=true
    · have qb := keep a b h pa
      simp only [List.countP_cons,pa,qb,ite_true]
      omega
    · have pf : p a=false := Bool.eq_false_iff.mpr pa
      by_cases qb : q b=true
      · simp only [List.countP_cons,pf,qb,ite_true,Bool.false_eq_true,ite_false]
        omega
      · have qf : q b=false := Bool.eq_false_iff.mpr qb
        simpa only [List.countP_cons,pf,qf,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.zero_add] using ih

/-- Coordinatewise domination transports arbitrary monotone pair counters.
For the decreasing counter in F4, use the implication in the reverse direction. -/
theorem pairs_posLE {xs ys : List Nat} {p q : Nat→Nat→Bool} (order : PosLE xs ys)
    (keep : ∀ a b u v, a≤b → u≤v → p a u=true → q b v=true) :
    pairs p xs≤pairs q ys := by
  induction order with
  | nil => exact Nat.le_refl _
  | @cons a b xs ys h ht ih =>
    have ct := countP_posLE ht (fun u v huv => keep a b u v h huv)
    change xs.countP (p a)+pairs p xs≤ys.countP (q b)+pairs q ys
    omega

private theorem countP_posLE_rev {xs ys : List Nat} {p q : Nat→Bool}
    (order : PosLE xs ys) (keep : ∀ a b, a≤b → q b=true → p a=true) :
    ys.countP q≤xs.countP p := by
  induction order with
  | nil => simp
  | @cons a b xs ys h ht ih =>
    by_cases qb : q b=true
    · have pa := keep a b h qb
      simp only [List.countP_cons,pa,qb,ite_true]
      omega
    · have qf : q b=false := Bool.eq_false_iff.mpr qb
      by_cases pa : p a=true
      · simp only [List.countP_cons,pa,qf,ite_true,Bool.false_eq_true,ite_false]
        omega
      · have pf : p a=false := Bool.eq_false_iff.mpr pa
        simpa only [List.countP_cons,pf,qf,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.zero_add] using ih

theorem pairs_posLE_rev {xs ys : List Nat} {p q : Nat→Nat→Bool} (order : PosLE xs ys)
    (keep : ∀ a b u v, a≤b → u≤v → q b v=true → p a u=true) :
    pairs q ys≤pairs p xs := by
  induction order with
  | nil => exact Nat.le_refl _
  | @cons a b xs ys h ht ih =>
    have ct := countP_posLE_rev ht (fun u v huv => keep a b u v h huv)
    change ys.countP (q b)+pairs q ys≤xs.countP (p a)+pairs p xs
    omega

/-- Deleting the actual vertex and deleting one occurrence of its contact
degree give equal sorted value lists, even though contacts are not injective. -/
theorem sorted_map_erase {V : Type} [DecidableEq V] (f : V→Nat) {xs : List V} {x : V}
    (hx : x∈xs) (sorted : (xs.map f).Pairwise (fun i j => j≤i)) :
    (xs.erase x).map f=(xs.map f).erase (f x) := by
  have p := ((List.perm_cons_erase hx).map f)
  have fm : f x ∈ xs.map f := List.mem_map.mpr ⟨x,hx,rfl⟩
  have q := List.perm_cons_erase fm
  simp only [List.map_cons] at p
  have pp := List.Perm.cons_inv (p.symm.trans q)
  have ea : xs.erase x <+ xs := List.erase_sublist
  have eb : (xs.map f).erase (f x) <+ xs.map f := List.erase_sublist
  have sa := sorted.sublist (ea.map f)
  have sb := sorted.sublist eb
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm b a) sa sb pp

end EG617R11

#print axioms EG617R11.sublist_le_top
#print axioms EG617R11.pairs_posLE
#print axioms EG617R11.pairs_posLE_rev
#print axioms EG617R11.sorted_map_erase

