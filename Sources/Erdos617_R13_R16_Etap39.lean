import Erdos617_R13_R16_Etap38
namespace EG617R12Masks
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R14F41 EG617R14F55 EG617R14F27 EG617R15 EG617SmallCases EG617R12Local EG617R13Finish EG617R12G35

section Generic
variable {V : Type} [DecidableEq V] (L : Graph V)

/-- If every designated vertex of Z sees every point of F, their repeated
contacts cannot be counted separately toward the number of vertices covered. -/
theorem covered_overlap {B P F Z : List V} (hB : B.Nodup)
    (hF : F.Nodup) (hFP : F⊆P) (hZ : Z.Nodup) (hZB : Z⊆B)
    (hall : ∀ z∈Z,∀ x∈F,L.adj z x=true) :
    ((touch L P B).length : Int)+((F.length-1 : Nat) : Int)*Z.length≤L.cross P B := by
  let C := touch L P B
  by_cases h0 : F.length=0
  · have hh := count_dominated_le_cross L B P
    change (C.length : Int)≤L.cross P B at hh
    change (C.length : Int)+((F.length-1 : Nat) : Int)*Z.length≤L.cross P B
    rw [h0]
    simpa using hh
  have hfpos : 0<F.length := by omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hfpos
  have hZC : Z⊆C := fun z hz => List.mem_filter.mpr
    ⟨hZB hz,List.any_eq_true.mpr ⟨x,hFP hx,(L.symm _ _).trans (hall z hz x hx)⟩⟩
  let D := diff C Z
  let R := diff B C
  have hCn : C.Nodup := (List.filter_sublist ..).nodup hB
  have hCB : C⊆B := (List.filter_sublist ..).subset
  have hp := diff_perm hCn hZ hZC
  change D++Z~C at hp
  have hp' := diff_perm hB hCn hCB
  change R++C~B at hp'
  have hl := hp.length_eq
  simp only [List.length_append] at hl
  have hzlo := L.cross_ge_of_deg Z P F.length (fun z hz => by
    have hh : F⊆P.filter (L.adj z) := fun x hx => List.mem_filter.mpr ⟨hFP hx,hall z hz x hx⟩
    exact hF.length_le_of_subset hh)
  have hdlo := L.cross_ge_of_deg D P 1 (fun z hz => by
    have ht := (List.mem_filter.mp (mem_diff.mp hz).1).2
    obtain ⟨w,hw,he⟩ := List.any_eq_true.mp ht
    exact deg_pos L hw ((L.symm _ _).trans he))
  have hr := L.cross_nonneg R P
  have e1 := L.cross_perm_left hp P
  have e2 := L.cross_perm_left hp' P
  rw [L.cross_append_left] at e1 e2
  rw [L.cross_sym B P] at e2
  have he : ((F.length-1 : Nat) : Int)=(F.length : Int)-1 := by omega
  change (C.length : Int)+((F.length-1 : Nat) : Int)*Z.length≤L.cross P B
  rw [he,Int.sub_mul,Int.one_mul,Int.mul_comm (F.length : Int)]
  omega

end Generic
section Colour
variable {c : Fin 145 → Fin 145 → Fin 12} (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem g35_regular_vertices_seen {S B : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hBnd : (colorGraph c hs i).Bound S 3) (hB : Clique G B) (hBS : B⊆S)
    (hmax : isMaximum G S B) (hBL : B.length=11)
    {x z : Fin 145} (hx : x∈S) (hxB : x∉B) (hz : z∈B)
    (hd : (colorGraph c hs i).deg S z=12) (hf : (colorGraph c hs i).deg S x<(colorGraph c hs i).deg B x+10) : (colorGraph c hs i).adj z x=true := by
  let L := G
  change L.adj z x=true
  cases h : L.adj z x
  · exfalso
    have hh := g35_partner hs i hn hS hBnd hB hBS hmax hx hz hxB ((L.symm _ _).trans h)
    change (L.deg B x : Int)≤(B.length : Int)+(L.deg S x : Int)+L.deg S z-33 at hh
    change L.deg S z=12 at hd
    change L.deg S x<L.deg B x+10 at hf
    omega
  · rfl

include hb in
theorem g35_overlap_bound {S B P : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hBnd : (colorGraph c hs i).Bound S 3) (hK : K2 G S)
    (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B) (hBL : B.length=11)
    (hPn : P.Nodup) (hPS : P⊆diff S B) :
    let L := G
    let h := L.cross B S-132
    let F := P.filter (fun x => decide (L.deg S x<L.deg B x+10))
    ((touch L P B).length : Int)+((F.length-1 : Nat) : Int)*max 0 (11-h)≤L.cross P B := by
  let L := G
  let Z := B.filter (fun z => decide (L.deg S z=12))
  let T := B.filter (fun z => !decide (L.deg S z=12))
  let F := P.filter (fun x => decide (L.deg S x<L.deg B x+10))
  let h := L.cross B S-132
  have hZB : Z⊆B := (List.filter_sublist ..).subset
  have hFP : F⊆P := (List.filter_sublist ..).subset
  have hT : T⊆B := (List.filter_sublist ..).subset
  have he := L.cross_ge_of_deg Z S 12 (fun z hz => by
    have hh : L.deg S z=12 := by simpa using (List.mem_filter.mp hz).2
    omega)
  have ht := L.cross_ge_of_deg T S 13 (fun z hz => by
    have hne : L.deg S z≠12 := by simpa using (List.mem_filter.mp hz).2
    have hh := k2_bound_three_min_degree hs hb i hn hK hBnd (hBS (hT hz))
    change S.length≤L.deg S z+23 at hh
    omega)
  have hp : Z++T~B := List.filter_append_perm _ _
  have hl := hp.length_eq
  simp only [List.length_append,hBL] at hl
  have hc := L.cross_perm_left hp S
  rw [L.cross_append_left] at hc
  have hZ : max 0 (11-h)≤(Z.length : Int) := by dsimp [h]; omega
  have hh := covered_overlap L hB.1
    (show F.Nodup from (List.filter_sublist ..).nodup hPn) hFP
    (show Z.Nodup from (List.filter_sublist ..).nodup hB.1) hZB (fun z hz x hx => by
      have hzD : L.deg S z=12 := by simpa using (List.mem_filter.mp hz).2
      have hxD : L.deg S x<L.deg B x+10 := by simpa using (List.mem_filter.mp hx).2
      obtain ⟨hxS,hxB⟩ := mem_diff.mp (hPS (hFP hx))
      exact g35_regular_vertices_seen hs i hn hS hBnd hB hBS hmax hBL hxS hxB (hZB hz) hzD hxD)
  have hmul := Int.mul_le_mul_of_nonneg_left hZ (show 0≤((F.length-1 : Nat) : Int) by omega)
  change ((touch L P B).length : Int)+((F.length-1 : Nat) : Int)*max 0 (11-h)≤L.cross P B
  omega

end Colour
#print axioms g35_overlap_bound
end EG617R12Masks
namespace EG617R12Profiles
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def histories (n w : Nat) : Nat → List (List Nat)
  | 0 => if w=0 then [[n]] else []
  | k+1 =>
      (List.range (min n (w/(k+1))+1)).flatMap fun j =>
        if w-j*(k+1)≤(n-j)*k then
          (histories (n-j) (w-j*(k+1)) k).map (fun h => j::h)
        else []

def values : Nat → List Nat → List Nat
  | _, [] => []
  | k, j::js => List.replicate j k ++ values (k-1) js

def tur (j : Nat) : Nat :=
  let m := j/12
  let z := j%12
  j*(j-1)/2 - 11*(12*(m*(m-1)/2)+m*z)

def cap (k : Nat) (ds : List Nat) : Bool :=
  (List.range (ds.length+1)).all fun j =>
    (ds.take j).sum + k*(k-1)/2 ≤ tur (k+j)

def lower (k h d : Nat) : Nat :=
  d-(k-9)-h/(k-d)

def allowedPairs (t : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (xs.filter fun y => t ≤ x+y).length + allowedPairs t xs

def localOK (k d n a : Nat) (other : List Nat) : Bool :=
  let b := n+d
  if b<13+a then false
  else
    let m := b-(13+a)
    if n≤m then false
    else
      let t := other.take m
      (List.range (m-k)).all fun offset =>
        let j := k+1+offset
        let needed := max (j*(j-1)/2-tur j) (if j=12 then 3 else 1)
        needed ≤ allowedPairs (k-d) (t.drop (m-j))

def stronger (k h L d : Nat) (ds : List Nat) : Nat :=
  let a := lower k h d
  let other := ds.erase d
  let r := (List.range (L-h+1-a)).find? fun j => localOK k d ds.length (a+j) other
  match r with
  | some j => a+j
  | none => L+1

def survives (k dmax L h : Nat) (hist : List Nat) : Bool :=
  let ds := values dmax hist
  if k > ((ds.drop 1).take 3).sum then false
  else if (ds.map (lower k h)).sum > L-h then false
  else if !cap k ds then false
  else
    let costs := (List.range (dmax+1)).map fun d => if ds.contains d then stronger k h L d ds else 0
    (ds.map (fun d => costs[d]!)).sum ≤ L-h

def count (k dmax L h : Nat) : Nat :=
  ((histories (35-k) (k*(13-k)+h) dmax).filter (survives k dmax L h)).length

def total (k dmax L : Nat) : Nat :=
  ((List.range (L+1)).map (count k dmax L)).sum
end EG617R12Profiles
namespace EG617R12Profiles
def weight : Nat → List Nat → Nat
  | _, [] => 0
  | k, j::js => j*k+weight (k-1) js

theorem weight_le (j : Nat) (H : List Nat) : weight j H≤H.sum*j := by
  induction H generalizing j with
  | nil => simp [weight]
  | cons a t ih =>
    have h := ih (j-1)
    have h' := Nat.mul_le_mul_left t.sum (Nat.sub_le j 1)
    simp only [weight,List.sum_cons,Nat.add_mul]
    omega

theorem histories_complete {H : List Nat} {n w j : Nat}
    (hL : H.length=j+1) (hN : H.sum=n) (hW : weight j H=w) : H∈histories n w j := by
  induction j generalizing H n w with
  | zero =>
    cases H with
    | nil => simp at hL
    | cons a t =>
      have ht : t=[] := List.length_eq_zero_iff.mp (by simpa using hL)
      subst t
      simp [weight] at hW
      simp at hN
      simp [histories,← hW,hN]
  | succ k ih =>
    cases H with
    | nil => simp at hL
    | cons a t =>
      have ht : t.length=k+1 := by simp at hL; omega
      have htN : t.sum=n-a := by simp at hN; omega
      have htW : weight k t=w-a*(k+1) := by
        change a*(k+1)+weight k t=w at hW
        omega
      have haN : a≤n := by simp at hN; omega
      have haW : a*(k+1)≤w := by
        change a*(k+1)+weight k t=w at hW
        omega
      have haD : a≤w/(k+1) := (Nat.le_div_iff_mul_le (by omega : 0<k+1)).mpr haW
      have ha : a∈List.range (min n (w/(k+1))+1) := by
        apply List.mem_range.mpr
        exact Nat.lt_succ_iff.mpr (Nat.le_min.mpr ⟨haN,haD⟩)
      have hcap : w-a*(k+1)≤(n-a)*k := by
        rw [← htN,← htW]
        exact weight_le k t
      change a::t∈(List.range (min n (w/(k+1))+1)).flatMap _
      exact List.mem_flatMap.mpr ⟨a,ha,by simp [hcap,ih ht htN htW]⟩

theorem count_excludes {k dmax L h : Nat} {H : List Nat}
    (hzero : count k dmax L h=0)
    (hL : H.length=dmax+1) (hs : H.sum=35-k)
    (hw : weight dmax H=k*(13-k)+h) :
    survives k dmax L h H=false := by
  have hh := histories_complete hL hs hw
  cases he : survives k dmax L h H
  · rfl
  · exfalso
    have hm : H∈(histories (35-k) (k*(13-k)+h) dmax).filter (survives k dmax L h) :=
      List.mem_filter.mpr ⟨hh,he⟩
    have hp := List.length_pos_of_mem hm
    change 0<count k dmax L h at hp
    omega

end EG617R12Profiles

namespace EG617R12Profiles
/-- Endpoint bins of the 11-clique, total-excess-at-most-12 calculation.
These equalities are checked by the kernel, not turned into axioms. -/
theorem zero_at_0 : count 11 8 12 0=0 := by decide +kernel
theorem zero_at_12 : count 11 8 12 12=0 := by decide +kernel

/-- The arithmetic model alone excludes every admissible histogram in these two bins. -/
theorem endpoints_excluded {H : List Nat} {h : Nat}
    (hh : h=0 ∨ h=12) (hl : H.length=9) (hn : H.sum=24) (hw : weight 8 H=22+h) :
    survives 11 8 12 h H=false := by
  rcases hh with rfl|rfl
  · exact count_excludes zero_at_0 hl hn hw
  · exact count_excludes zero_at_12 hl hn hw

#print axioms histories_complete
#print axioms endpoints_excluded
end EG617R12Profiles
namespace EG617R12Profiles
open List

/-- Descending histogram of contacts, by splitting off the largest type. -/
def encode : Nat → List Nat → List Nat
  | 0, ds => [ds.length]
  | k+1, ds => (ds.filter (· == k+1)).length :: encode k (ds.filter (· != k+1))

theorem encode_length (k : Nat) (ds : List Nat) : (encode k ds).length=k+1 := by
  induction k generalizing ds with
  | zero => rfl
  | succ k ih => simp [encode,ih]

theorem encode_values_perm {k : Nat} {ds : List Nat} (h : ∀ d∈ds,d≤k) :
    (values k (encode k ds)).Perm ds := by
  induction k generalizing ds with
  | zero =>
    have hh : ds=List.replicate ds.length 0 := by
      induction ds with
      | nil => rfl
      | cons a t ih =>
        have ha : a=0 := by have hh := h a (by simp); omega
        have ht : t=List.replicate t.length 0 := ih (fun d hd => h d (by simp [hd]))
        rw [ha]
        exact congrArg (List.cons 0) ht
    simp [values,encode,← hh]
  | succ k ih =>
    let A := ds.filter (· == k+1)
    let B := ds.filter (· != k+1)
    have hB (d : Nat) (hd : d∈B) : d≤k := by
      have hh := List.mem_filter.mp hd
      have ha : d≠k+1 := by simpa using hh.2
      have h' := h d hh.1
      omega
    have same : A=List.replicate A.length (k+1) := by
      have ha : ∀ z∈A,z=k+1 := fun z hz => by simpa using (List.mem_filter.mp hz).2
      clear_value A
      clear hB
      induction A with
      | nil => rfl
      | cons z zs ih =>
        have hz := ha z (by simp)
        have hh := ih (fun z hz => ha z (by simp [hz]))
        rw [hz]
        exact congrArg (List.cons (k+1)) hh
    have hp : A++B~ds := List.filter_append_perm _ _
    have hv := ih hB
    change List.replicate A.length (k+1)++values k (encode k B) ~ ds
    rw [← same]
    exact (hv.append_left A).trans hp

theorem values_length (k : Nat) (H : List Nat) : (values k H).length=H.sum := by
  induction H generalizing k with
  | nil => rfl
  | cons a t ih => simp [values,ih]

theorem values_sum (k : Nat) (H : List Nat) : (values k H).sum=weight k H := by
  induction H generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp [values,weight,List.sum_append,ih]

theorem sum_preserved {A B : List Nat} (h : A~B) : A.sum=B.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b t => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem encode_counts {k : Nat} {ds : List Nat} (h : ∀ d∈ds,d≤k) :
    (encode k ds).sum=ds.length ∧ weight k (encode k ds)=ds.sum := by
  have hp := encode_values_perm h
  exact ⟨(values_length k _).symm.trans hp.length_eq,
    (values_sum k _).symm.trans (sum_preserved hp)⟩

#print axioms encode_counts
end EG617R12Profiles
namespace EG617R12Masks
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12Local EG617SmallCases EG617R12G35 EG617R12Profiles

theorem cross_contact_sum (L : Graph (Fin 145)) (O B : List (Fin 145)) :
    ((O.map (L.deg B)).sum : Int)=L.cross O B := by
  induction O with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Graph.cross_cons,ih]

section
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

include hb in
theorem g35_histogram_of {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3) (he : (colorGraph c hs i).edges2 S≤436) :
    ∃ (B : List (Fin 145)) (h : Nat),
      B⊆S ∧ Clique G B ∧ isMaximum G S B ∧ h≤16 ∧
      ((colorGraph c hs i).edges2 S≤432 → B.length=11 ∧ h≤12) ∧
      let k := B.length
      let m := if k=10 then 9 else 8
      let O := diff S B
      let ds := O.map ((colorGraph c hs i).deg B)
      let H := encode m ds
      (k=10 ∨ k=11) ∧ (values m H).Perm ds ∧
        H.length=m+1 ∧ H.sum=35-k ∧ weight m H=k*(13-k)+h ∧
        (colorGraph c hs i).cross B S=12*(k : Int)+h := by
  let L := G
  obtain ⟨B,hBS,hB,hBl,hBh,hSmall,hMax⟩ := g35_max_clique hs hb i hn hS hK hBnd he
  let O := diff S B
  let k := B.length
  let m := if k=10 then 9 else 8
  let ds := O.map (L.deg B)
  have hk : k=10 ∨ k=11 := by dsimp [k]; omega
  have hh := g35_profile_accounting hs hb i hn hS hK hBnd hB hBS
  change 0≤L.cross B S-12*(k : Int) ∧ L.cross B S-12*(k : Int)≤L.edges2 S-420 ∧
    L.cross O B=(k : Int)*(13-(k : Int))+(L.cross B S-12*(k : Int)) ∧ _ at hh
  let h := (L.cross B S-12*(k : Int)).toNat
  have hhEq : (h : Int)=L.cross B S-12*(k : Int) := by dsimp [h]; omega
  change L.edges2 S≤436 at he
  have h16 : h≤16 := by omega
  refine ⟨B,h,hBS,hB,hMax,h16,?_,?_⟩
  · intro hl
    change L.edges2 S≤432 at hl
    exact ⟨hSmall hl,by omega⟩
  have hbnd : ∀ d∈ds,d≤m := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hzS,hzB⟩ := mem_diff.mp hz
    rcases hk with h10|h11
    · have h' := g35_max_external hs i hB hBS hMax hzS hzB
      change L.deg B z<k at h'
      have hm : m=9 := by simp [m,h10]
      rw [hm]
      omega
    · have h' := g35_k11_external hs i hK hB hBS h11 hzS hzB
      change L.deg B z≤8 at h'
      simpa [m,h11] using h'
  have hhLen := diff_len hn hB.1 hBS
  change O.length+k=S.length at hhLen
  have hhD : ds.length=35-k := by
    change (O.map (L.deg B)).length=35-k
    rw [List.length_map]
    omega
  have hsum : ds.sum=k*(13-k)+h := by
    have hc := cross_contact_sum L O B
    change (ds.sum : Int)=L.cross O B at hc
    rcases hk with h10|h11
    · rw [h10] at hhEq hh ⊢
      omega
    · rw [h11] at hhEq hh ⊢
      omega
  obtain ⟨hf,hw⟩ := encode_counts hbnd
  change (k=10 ∨ k=11) ∧ (values m (encode m ds)).Perm ds ∧
    (encode m ds).length=m+1 ∧ (encode m ds).sum=35-k ∧ weight m (encode m ds)=k*(13-k)+h ∧
    L.cross B S=12*(k : Int)+h
  exact ⟨hk,encode_values_perm hbnd,encode_length _ _,hf.trans hhD,hw.trans hsum,by omega⟩
end

#print axioms g35_histogram_of
end EG617R12Masks


