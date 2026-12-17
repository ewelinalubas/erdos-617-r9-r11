import Erdos617_R13_R16_Etap39

namespace EG617R12Rank
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
open EG617R12G35 EG617R12Masks EG617R12Profiles EG617R12Local
set_option maxHeartbeats 2000000

/-- Coordinatewise upper bound on two equally long lists. -/
inductive Dom : List Nat → List Nat → Prop
  | nil : Dom [] []
  | cons {x y : Nat} {xs ys : List Nat} : x≤y → Dom xs ys → Dom (x::xs) (y::ys)

protected theorem Dom.trans {a b c : List Nat} (h : Dom a b) (h' : Dom b c) : Dom a c := by
  induction h generalizing c with
  | nil => cases h'; exact Dom.nil
  | cons h ht ih =>
    cases h' with
    | cons h' ht' => exact Dom.cons (Nat.le_trans h h') (ih ht')

theorem Dom.drop {a b : List Nat} (h : Dom a b) (n : Nat) : Dom (a.drop n) (b.drop n) := by
  induction h generalizing n with
  | nil => simpa using Dom.nil
  | cons h h' ih =>
    cases n with
    | zero => exact Dom.cons h h'
    | succ n => exact ih n

theorem Dom.sum {a b : List Nat} (h : Dom a b) : a.sum≤b.sum := by
  induction h with
  | nil => decide
  | cons h _ ih => simp only [List.sum_cons]; omega

theorem Dom.filter_length {a b : List Nat} (h : Dom a b) (p q : Nat → Bool)
    (hmon : ∀ x y,x≤y → p x=true → q y=true) :
    (a.filter p).length≤(b.filter q).length := by
  induction h with
  | nil => simp
  | @cons x y a b h _ ih =>
    cases hp : p x
    · cases hq : q y <;> simp [hp,hq] <;> omega
    · have hq := hmon _ _ h hp
      simp [hp,hq,ih]

theorem Dom.allowed_mono {a b : List Nat} (h : Dom a b) (t : Nat) :
    allowedPairs t a≤allowedPairs t b := by
  induction h with
  | nil => simp [allowedPairs]
  | @cons x y a b h h' ih =>
    have hh := h'.filter_length (fun z => decide (t≤x+z)) (fun z => decide (t≤y+z))
      (fun z w hzw hz => by simp at hz ⊢; omega)
    simp only [allowedPairs]
    omega

theorem take_shift_dom (x : Nat) (l : List Nat) (m : Nat)
    (hs : (x::l).Pairwise (fun a b => b≤a)) (hm : m≤l.length) :
    Dom (l.take m) ((x::l).take m) := by
  induction m generalizing x l with
  | zero => exact Dom.nil
  | succ n ih =>
    cases l with
    | nil => simp at hm
    | cons y ys =>
      have hy : y≤x := (List.pairwise_cons.mp hs).1 _ (by simp)
      exact Dom.cons hy (ih y ys (List.pairwise_cons.mp hs).2 (by simpa using hm))

theorem sublist_dom_prefix {a b : List Nat} (h : a<+b)
    (hs : b.Pairwise (fun x y => y≤x)) :
    Dom a (b.take a.length) := by
  induction h with
  | slnil => exact Dom.nil
  | cons x h ih =>
    exact (ih (List.pairwise_cons.mp hs).2).trans (take_shift_dom x _ _ hs h.length_le)
  | cons_cons x h ih =>
    exact Dom.cons (Nat.le_refl x) (ih (List.pairwise_cons.mp hs).2)

/-- The j lowest contacts in an actual m-member sublist cannot support more
eligible pairs than the corresponding tail of the m largest contacts. -/
theorem sublist_tail_allowed {a b : List Nat} (h : a<+b)
    (hs : b.Pairwise (fun x y => y≤x)) (j t : Nat) :
    allowedPairs t (a.drop (a.length-j))≤
      allowedPairs t ((b.take a.length).drop (a.length-j)) :=
  ((sublist_dom_prefix h hs).drop _).allowed_mono t

theorem sublist_sum_le_prefix {a b : List Nat} (h : a<+b)
    (hs : b.Pairwise (fun x y => y≤x)) :
    a.sum≤(b.take a.length).sum := (sublist_dom_prefix h hs).sum

theorem values_le (m : Nat) (H : List Nat) : ∀ x∈values m H,x≤m := by
  induction H generalizing m with
  | nil => simp [values]
  | cons n H ih =>
    intro x hx
    simp only [values,List.mem_append] at hx
    rcases hx with hx|hx
    · have hx' := List.eq_of_mem_replicate hx
      omega
    · have hh := ih (m-1) x hx
      omega

theorem values_sorted (m : Nat) (H : List Nat) :
    (values m H).Pairwise (fun x y => y≤x) := by
  induction H generalizing m with
  | nil => exact List.Pairwise.nil
  | cons n H ih =>
    simp only [values,List.pairwise_append]
    refine ⟨?_,ih _,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro a b ha hb _
      have h1 := List.eq_of_mem_replicate (List.getElem_mem (l:=List.replicate n m) ha)
      have h2 := List.eq_of_mem_replicate (List.getElem_mem (l:=List.replicate n m) hb)
      omega
    · intro a ha b hb
      have ha' := List.eq_of_mem_replicate ha
      have hb' := values_le (m-1) H b hb
      omega

#print axioms sublist_tail_allowed
section Edge
variable {V : Type} [DecidableEq V] (L : Graph V)

omit [DecidableEq V] in
theorem graph_pairs_upper (w : V → Nat) (t : Nat) (J : List V)
    (h : ∀ x∈J,∀ y∈J,L.adj x y=true → t≤w x+w y) :
    L.edges2 J≤2*(allowedPairs t (J.map w) : Int) := by
  induction J with
  | nil => simp [Graph.edges2,Graph.cross,allowedPairs]
  | cons x J ih =>
    have hh := ih (fun a ha b hb e => h a (by simp [ha]) b (by simp [hb]) e)
    have hcut := L.removed_vertex (x::J) J x (List.Perm.refl _)
    have hx : L.deg (x::J) x=L.deg J x := by simp [Graph.deg,L.loopless]
    rw [hx] at hcut
    have hsub : (J.filter (L.adj x)).length≤
        ((J.map w).filter (fun a => decide (t≤w x+a))).length := by
      let q := fun y => decide (t≤w x+w y)
      have heq : J.filter (L.adj x) = (J.filter q).filter (L.adj x) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro y hy
        cases ey : L.adj x y
        · simp
        · have hy' : q y=true := decide_eq_true (h x (by simp) y (by simp [hy]) ey)
          simp [hy']
      have hh : J.filter (L.adj x) <+ J.filter q := by rw [heq]; exact List.filter_sublist
      have hlen := hh.length_le
      rw [List.filter_map,List.length_map]
      exact hlen
    change L.deg J x≤_ at hsub
    simp only [List.map_cons,allowedPairs,Int.natCast_add]
    omega

end Edge

section Colour
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

def tailNeed (j : Nat) : Nat := max (j*(j-1)/2-tur j) (if j=12 then 3 else 1)

include hb in
theorem missing_tail_bound {S B J : List (Fin 145)} (hK : K2 G S)
    (hJS : J⊆S) (hJn : J.Nodup) (hmax : isMaximum G S B)
    (hk : B.length<J.length) (hj : J.length≤23) :
    2*(tailNeed J.length : Int)≤(opposite G).edges2 J := by
  let L := G
  let t := J.length
  have hc := complement_edges L hJn
  change L.edges2 J+(opposite L).edges2 J=(t : Int)*((t : Int)-1) at hc
  have hnon := (opposite L).cross_nonneg J J
  change 0≤(opposite L).edges2 J at hnon
  have hcmp : 2*((t*(t-1)/2-tur t : Nat) : Int)≤(opposite L).edges2 J := by
    by_cases hlt : t<12
    · have hdiv : t/12=0 := by omega
      simpa [tur,hdiv] using hnon
    · have hdiv : t/12=1 := by omega
      have hmod : t%12=t-12 := by omega
      have hcap := color_tur_cap_general hs hb i hJn 1
      change L.edges2 J≤(t : Int)*((t : Int)-1)-11*(2*(1 : Int)*t-1*(1+1)*12) at hcap
      have hcut : t*(t-1)/2-tur t≤11*(t-12) := by
        unfold tur
        rw [hdiv,hmod]
        simp only [Nat.reduceSub,Nat.mul_zero,Nat.zero_div,Nat.zero_add,Nat.one_mul]
        omega
      have hcut' : ((t*(t-1)/2-tur t : Nat) : Int)≤11*((t : Int)-12) := by
        have hcast : ((t-12 : Nat) : Int)=(t : Int)-12 := by omega
        have hcast' : ((11*(t-12) : Nat) : Int)=11*((t : Int)-12) := by rw [Int.natCast_mul,hcast]; rfl
        omega
      omega
  have hrest : 2*((if t=12 then 3 else 1 : Nat) : Int)≤(opposite L).edges2 J := by
    by_cases h12 : t=12
    · have hK' := hK J hJn hJS h12
      rw [h12] at hc ⊢
      change 6≤(opposite L).edges2 J
      change L.edges2 J≤126 at hK'
      omega
    · have ht : 2≤(opposite L).edges2 J := by
        apply Classical.byContradiction
        intro hh
        have hE := (opposite L).edges2_even J
        have zero : (opposite L).edges2 J=0 := by omega
        apply Nat.not_lt_of_ge (hmax J hJS ?_) hk
        refine ⟨hJn,?_⟩
        intro x hx y hy hne
        cases e : L.adj x y
        · exfalso
          have hxy : (opposite L).adj x y=true := by simp [opposite,hne,e]
          have hp := deg_pos (opposite L) hy hxy
          have hrem := (opposite L).cross_perm_left (List.perm_cons_erase hx) J
          rw [Graph.cross_cons] at hrem
          change (opposite L).edges2 J=_ at hrem
          have h0 := (opposite L).cross_nonneg (J.erase x) J
          omega
        · rfl
      simpa [h12] using ht
  change 2*(tailNeed t : Int)≤(opposite L).edges2 J
  unfold tailNeed
  rcases Nat.le_total (t*(t-1)/2-tur t) (if t=12 then 3 else 1 : Nat) with h|h
  · rw [Nat.max_eq_right h]; exact hrest
  · rw [Nat.max_eq_left h]; exact hcmp

include hb in
theorem actual_tail_admissible {S B O : List (Fin 145)}
    (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3) (hmax : isMaximum G S B) (hBS : B⊆S)
    (hO : O⊆diff S B) (hOn : O.Nodup)
    (hSort : (O.map ((colorGraph c hs i).deg B)).Pairwise (fun a b => b≤a))
    {x : Fin 145} (hx : x∈O) :
    let L := G
    let T := L.outside O [x]
    let m := T.length
    let other := (O.erase x).map (L.deg B)
    ∀ j : Nat, B.length<j → j≤m → j≤23 →
      tailNeed j≤allowedPairs (B.length-L.deg B x) ((other.take m).drop (m-j)) := by
  let L := G
  let T := L.outside O [x]
  let m := T.length
  let other := (O.erase x).map (L.deg B)
  change ∀ j : Nat, B.length<j → j≤m → j≤23 → _
  intro j hj hjm hj23
  let J := T.drop (m-j)
  have hJL : J.length=j := by
    change (T.drop (m-j)).length=j
    rw [List.length_drop]
    change m-(m-j)=j
    omega
  have hJT : J⊆T := (List.drop_sublist ..).subset
  have hTO : T⊆O := (List.filter_sublist ..).subset
  have hJS : J⊆S := fun _ hz => (mem_diff.mp (hO (hTO (hJT hz)))).1
  have hJn : J.Nodup := (List.drop_sublist ..).nodup ((List.filter_sublist ..).nodup hOn)
  have hk : B.length<J.length := hJL.symm ▸ hj
  have hlow := missing_tail_bound hs hb i hK hJS hJn hmax hk (hJL.symm ▸ hj23)
  have hhi := graph_pairs_upper (opposite L) (L.deg B) (B.length-L.deg B x) J (fun y hy z hz hedge => by
    obtain ⟨hne,h0⟩ := opp_split L hedge
    have hTy : y∈L.outside (diff S B) [x] :=
      L.outside_mem.mpr ⟨hO (hTO (hJT hy)),(L.outside_mem.mp (hJT hy)).2⟩
    have hTz : z∈L.outside (diff S B) [x] :=
      L.outside_mem.mpr ⟨hO (hTO (hJT hz)),(L.outside_mem.mp (hJT hz)).2⟩
    have hh : ¬L.deg B x+L.deg B y+L.deg B z<B.length := fun h => by
      have hh := g35_filterIV_pair hs i hBnd hBS (hO hx) hTy hTz hne h
      rw [h0] at hh
      contradiction
    omega)
  have hsub : T<+O.erase x := by
    have h := (List.filter_sublist .. : T<+O).erase x
    have hxT : x∉T := fun hxT => (L.outside_mem.mp hxT).2.1 (by simp)
    change T.erase x<+O.erase x at h
    rw [List.erase_of_not_mem hxT] at h
    exact h
  have hR : (T.map (L.deg B))<+other := hsub.map _
  have hsort : other.Pairwise (fun a b => b≤a) := hSort.sublist ((List.erase_sublist (a:=x) (l:=O)).map _)
  have hr := sublist_tail_allowed hR hsort j (B.length-L.deg B x)
  simp only [List.length_map,← List.map_drop] at hr
  change allowedPairs (B.length-L.deg B x) (J.map (L.deg B))≤allowedPairs (B.length-L.deg B x) ((other.take m).drop (m-j)) at hr
  rw [hJL] at hlow
  change 2*(tailNeed j : Int)≤(opposite L).edges2 J at hlow
  change tailNeed j≤allowedPairs (B.length-L.deg B x) ((other.take m).drop (m-j))
  omega

end Colour
#print axioms actual_tail_admissible
section Valid
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem graph_exterior_size {S O B : List (Fin 145)}
    (hO : O.Nodup) (hp : O++B~S) {x : Fin 145} (hx : x∈O) :
    (((colorGraph c hs i).outside O [x]).length : Int)+1+(colorGraph c hs i).deg S x=(O.length : Int)+(colorGraph c hs i).deg B x := by
  let L := G
  have hh := (L.closed_perm O x).length_eq
  simp only [List.length_append,L.closed_length hO hx] at hh
  have hd := deg_split L hp x
  change ((L.outside O [x]).length : Int)+1+L.deg S x=(O.length : Int)+L.deg B x
  omega

include hb in
theorem actual_localOK {S B O : List (Fin 145)} (hn : S.Nodup) (hS : S.length=35)
    (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3) (hmax : isMaximum G S B)
    (hBS : B⊆S) (hO : O.Nodup) (hp : O++B~S)
    (hO' : O⊆diff S B)
    (hSort : (O.map ((colorGraph c hs i).deg B)).Pairwise (fun a b => b≤a))
    {x : Fin 145} (hx : x∈O) (hd : (colorGraph c hs i).deg B x<B.length) :
    localOK B.length ((colorGraph c hs i).deg B x) O.length ((colorGraph c hs i).deg S x-12) ((O.erase x).map ((colorGraph c hs i).deg B))=true := by
  let L := G
  let T := L.outside O [x]
  let m := T.length
  let d := L.deg B x
  let a := L.deg S x-12
  let n := O.length
  let other := (O.erase x).map (L.deg B)
  have hlen := hp.length_eq
  simp only [List.length_append,hS] at hlen
  have hNS : 12≤L.deg S x := by
    have hh := k2_bound_three_min_degree hs hb i hn hK hBnd (mem_diff.mp (hO' hx)).1
    change S.length≤L.deg S x+23 at hh
    omega
  have hm := graph_exterior_size hs i hO hp hx
  change (m : Int)+1+L.deg S x=(n : Int)+d at hm
  have hA : 13+a≤n+d := by dsimp [a]; omega
  have hM : n+d-(13+a)=m := by dsimp [a]; omega
  have hmlt : m<n := by
    have h := (L.closed_perm O x).length_eq
    simp only [List.length_append,L.closed_length hO hx] at h
    change L.deg O x+1+m=n at h
    omega
  have h23 : m≤23 := by
    change d<B.length at hd
    change n+B.length=35 at hlen
    omega
  change localOK B.length d n a other=true
  unfold localOK
  simp only [ite_eq_right (Nat.not_lt.mpr hA),hM,ite_eq_right (Nat.not_le.mpr hmlt)]
  apply List.all_eq_true.mpr
  intro o ho
  have ho' := List.mem_range.mp ho
  have hj : B.length+1+o≤m := by omega
  have hj' : B.length+1+o≤23 := by omega
  have hh := actual_tail_admissible hs hb i hK hBnd hmax hBS hO' hO hSort hx
    (B.length+1+o) (by omega) hj hj'
  exact decide_eq_true hh

theorem lower_filter_correct {k h d a : Nat} (hd : d<k)
    (hb : (k-d)*(d-(k-9)-a)≤h) : lower k h d≤a := by
  have hd' : 0<k-d := by omega
  have hdiv : d-(k-9)-a≤h/(k-d) :=
    (Nat.le_div_iff_mul_le hd').mpr (by simpa only [Nat.mul_comm] using hb)
  unfold lower
  omega

include hb in
theorem g35_point_lower {S B : List (Fin 145)}
    (hn : S.Nodup) (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    (hB : Clique G B) (hBS : B⊆S) (hmax : isMaximum G S B) (hkB : 9≤B.length)
    {x : Fin 145} (hx : x∈S) (hxB : x∉B) :
    let L := G
    lower B.length (L.cross B S-12*(B.length : Int)).toNat (L.deg B x)≤L.deg S x-12 := by
  let L := G
  let d := L.deg B x
  let k := B.length
  let a := L.deg S x-12
  let h := L.cross B S-12*(k : Int)
  have hd := g35_max_external hs i hB hBS hmax hx hxB
  have hlow := g35_budget_of_nonneighbours hs hb i hn hS hK hBnd hB hBS hmax hx hxB
  have hns := k2_bound_three_min_degree hs hb i hn hK hBnd hx
  change S.length≤L.deg S x+23 at hns
  have ha : (a : Int)=(L.deg S x : Int)-12 := by dsimp [a]; omega
  have hk : 9≤k := hkB
  change lower k h.toNat d≤a
  change d<k at hd
  change ((k : Int)-d)*max 0 ((d : Int)-((k : Int)-9)-((L.deg S x : Int)-12))≤h at hlow
  rw [← ha] at hlow
  apply lower_filter_correct hd
  have hc : ((k-d : Nat) : Int)=(k : Int)-d := by omega
  have he : ((d-(k-9)-a : Nat) : Int)=max 0 ((d : Int)-((k : Int)-9)-a) := by omega
  have hm : (((k-d)*(d-(k-9)-a) : Nat) : Int)≤h := by
    rw [Int.natCast_mul,hc,he]; exact hlow
  omega

end Valid
#print axioms actual_localOK
#print axioms g35_point_lower
section Numeric
theorem find_first_le (p : Nat → Bool) {l : List Nat}
    (hs : l.Pairwise (·≤·)) {v : Nat} (hv : v∈l) (hq : p v=true) :
    ∃ a≤v, l.find? p=some a := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    by_cases h : p x=true
    · have h' : x≤v := by
        rcases List.mem_cons.mp hv with h|h
        · exact Nat.le_of_eq h.symm
        · exact (List.pairwise_cons.mp hs).1 _ h
      exact ⟨x,h',by simp [h]⟩
    · have h' : v∈xs := by
        rcases List.mem_cons.mp hv with he|he
        · exact False.elim (h (he ▸ hq))
        · exact he
      obtain ⟨a,ha,ha'⟩ := ih hs.tail h'
      exact ⟨a,ha,by simp [h,ha']⟩

theorem stronger_le_of_witness {k h budget d a : Nat} {ds : List Nat}
    (hl : lower k h d≤a) (ha : a≤budget-h)
    (hok : localOK k d ds.length a (ds.erase d)=true) :
    stronger k h budget d ds≤a := by
  let l := lower k h d
  let p := fun j => localOK k d ds.length (l+j) (ds.erase d)
  let R := List.range (budget-h+1-l)
  have he : l+(a-l)=a := by dsimp [l]; omega
  have hp : p (a-l)=true := by dsimp [p]; rwa [he]
  have hx : a-l∈R := List.mem_range.mpr (by dsimp [l]; omega)
  have hsort : R.Pairwise (·≤·) := by
    exact List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)
  obtain ⟨b,hb,hb'⟩ := find_first_le p hsort hx hp
  unfold stronger
  change (match R.find? p with | some j => l+j | none => budget+1)≤a
  rw [hb']
  change l+b≤a
  omega

theorem elem_le_sum {L : List Nat} {b : Nat} (h : b∈L) : b≤L.sum := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with h|h
    · simp [h]
    · have h' := ih h
      simp only [List.sum_cons]
      omega

theorem sum_map_le_of_mem {V : Type} {L : List V} {f g : V → Nat}
    (h : ∀ x∈L,f x≤g x) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons,List.sum_cons]
    omega

end Numeric

section GraphSums
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem sorted_erase_contacts {O B : List (Fin 145)} (_hn : O.Nodup)
    (hSort : (O.map ((colorGraph c hs i).deg B)).Pairwise (fun a b => b≤a))
    {x : Fin 145} (hx : x∈O) :
    ((O.erase x).map ((colorGraph c hs i).deg B))=(O.map ((colorGraph c hs i).deg B)).erase ((colorGraph c hs i).deg B x) := by
  let L := G
  let ds := O.map (L.deg B)
  have hp := (List.perm_cons_erase hx).map (L.deg B)
  have hp' := List.perm_cons_erase (List.mem_map_of_mem hx : L.deg B x∈ds)
  have he : (O.erase x).map (L.deg B)~ds.erase (L.deg B x) := by
    have hh := hp.symm.trans hp'
    change L.deg B x::(O.erase x).map (L.deg B)~L.deg B x::ds.erase (L.deg B x) at hh
    exact hh.cons_inv
  exact List.Perm.eq_of_pairwise (fun a b _ _ h h' => Nat.le_antisymm h' h)
    (hSort.sublist (List.erase_sublist.map _)) (hSort.sublist List.erase_sublist) he

include hb in
theorem g35_numeric_budgets {S O B : List (Fin 145)} (hn : S.Nodup) (hS : S.length=35)
    (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3) (hB : Clique G B) (hBS : B⊆S)
    (hmax : isMaximum G S B) (hkB : 9≤B.length)
    (hO : O.Nodup) (hp : O++B~S) (hO' : O⊆diff S B)
    (hSort : (O.map ((colorGraph c hs i).deg B)).Pairwise (fun a b => b≤a))
    {budget : Nat} (hE : (colorGraph c hs i).edges2 S≤420+budget) :
    let L := G
    let ds := O.map (L.deg B)
    let k := B.length
    let h := (L.cross B S-12*(k : Int)).toNat
    (ds.map (lower k h)).sum≤budget-h ∧
    (ds.map (fun d => stronger k h budget d ds)).sum≤budget-h := by
  let L := G
  let ds := O.map (L.deg B)
  let k := B.length
  let h := (L.cross B S-12*(k : Int)).toNat
  have hd : ∀ z∈S,12≤L.deg S z := fun z hz => by
    have h := k2_bound_three_min_degree hs hb i hn hK hBnd hz
    change S.length≤L.deg S z+23 at h
    omega
  have hlo := L.cross_ge_of_deg B S 12 (fun z hz => hd z (hBS hz))
  have heq : (h : Int)=L.cross B S-12*(k : Int) := by dsimp [h,k]; omega
  have hcross := L.cross_perm_left hp S
  rw [Graph.cross_append_left] at hcross
  change L.cross O S+L.cross B S=L.edges2 S at hcross
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  change O.length+k=S.length at hlen
  have hsum : ∀ T : List (Fin 145), T⊆S →
      (((T.map (fun z => L.deg S z-12)).sum : Nat) : Int)=L.cross T S-12*(T.length : Int) := by
    intro T
    induction T with
    | nil => intro _; rfl
    | cons x T ih =>
      intro hT
      have hh := ih (fun _ hz => hT (by simp [hz]))
      have hx := hd x (hT (by simp))
      simp only [List.map_cons,List.sum_cons,Int.natCast_add,Graph.cross_cons,List.length_cons]
      omega
  have hOS : O⊆S := fun _ hz => (mem_diff.mp (hO' hz)).1
  have hOSum := hsum O hOS
  change L.edges2 S≤420+budget at hE
  have cap : (O.map (fun z => L.deg S z-12)).sum≤budget-h := by omega
  have hxLo (x : Fin 145) (hx : x∈O) : lower k h (L.deg B x)≤L.deg S x-12 :=
    g35_point_lower hs hb i hn hS hK hBnd hB hBS hmax hkB (hOS hx) (mem_diff.mp (hO' hx)).2
  have hxHi (x : Fin 145) (hx : x∈O) : stronger k h budget (L.deg B x) ds≤L.deg S x-12 := by
    have hIndividual : L.deg S x-12≤(O.map (fun z => L.deg S z-12)).sum :=
      elem_le_sum (List.mem_map_of_mem hx)
    have hext := g35_max_external hs i hB hBS hmax (hOS hx) (mem_diff.mp (hO' hx)).2
    have hOK := actual_localOK hs hb i hn hS hK hBnd hmax hBS hO hp hO' hSort hx hext
    have hEr := sorted_erase_contacts hs i hO hSort hx
    rw [hEr] at hOK
    have hlenDs : ds.length=O.length := by simp [ds]
    rw [← hlenDs] at hOK
    change localOK k (L.deg B x) ds.length (L.deg S x-12) (ds.erase (L.deg B x))=true at hOK
    exact stronger_le_of_witness (hxLo x hx) (Nat.le_trans hIndividual cap) hOK
  have h1 := sum_map_le_of_mem (L:=O) hxLo
  have h2 := sum_map_le_of_mem (L:=O) hxHi
  change (ds.map (lower k h)).sum≤budget-h ∧
    (ds.map (fun d => stronger k h budget d ds)).sum≤budget-h
  simp only [ds,List.map_map]
  exact ⟨Nat.le_trans h1 cap,Nat.le_trans h2 cap⟩

end GraphSums
#print axioms g35_numeric_budgets
section OtherFilters
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem twice_tur_debit (n : Nat) (hn : n≤35) :
    (2*(11*(12*((n/12)*(n/12-1)/2)+(n/12)*(n%12)) : Nat) : Int)=
      11*(2*((n/12 : Nat) : Int)*n-((n/12 : Nat) : Int)*((n/12 : Nat)+1)*12) := by
  have hcase : n/12=0 ∨ n/12=1 ∨ n/12=2 := by omega
  rcases hcase with h|h|h <;> rw [h] <;> simp <;> omega

include hb in
theorem cap_sound {S O B : List (Fin 145)} (hS : S.length=35)
    (hB : Clique G B) (hO : O.Nodup) (hp : O++B~S)
    (hO' : O⊆diff S B) :
    cap B.length (O.map ((colorGraph c hs i).deg B))=true := by
  let L := G
  let ds := O.map (L.deg B)
  unfold cap
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hd : ds.length=O.length := by simp [ds]
  change j<ds.length+1 at hj'
  rw [hd] at hj'
  let J := O.take j
  have hJL : J.length=j := by
    change (O.take j).length=j
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have hJ : J⊆O := (List.take_sublist ..).subset
  have hJn : J.Nodup := (List.take_sublist ..).nodup hO
  have hJB : ∀ z∈J,z∉B := fun _ hz => (mem_diff.mp (hO' (hJ hz))).2
  let n := B.length+j
  have hL := hp.length_eq
  simp only [List.length_append,hS] at hL
  have hn : n≤35 := by dsimp [n]; omega
  have hh := g35_filterI hs hb i hB hJn hJB (n/12)
  rw [hJL] at hh
  have hp' : (n : Int)=(B.length : Int)+j := by simp [n]
  rw [← hp'] at hh
  have hdebit := twice_tur_debit n hn
  rw [← hdebit] at hh
  have hc := cross_contact_sum L J B
  have hct : (J.map (L.deg B)).sum=(ds.take j).sum := by simp [J,ds,List.map_take]
  rw [hct] at hc
  change decide ((ds.take j).sum+B.length*(B.length-1)/2≤tur n)=true
  apply decide_eq_true
  dsimp only [tur]
  have hbpos : ((B.length-1 : Nat) : Int)=(B.length : Int)-1 ∨ B.length=0 := by omega
  have hnpos : ((n-1 : Nat) : Int)=(n : Int)-1 ∨ n=0 := by omega
  have h1 : (B.length : Int)*((B.length : Int)-1)=((B.length*(B.length-1) : Nat) : Int) := by
    rw [Int.natCast_mul]
    rcases hbpos with h|h
    · rw [h]
    · simp [h]
  have h2 : (n : Int)*((n : Int)-1)=((n*(n-1) : Nat) : Int) := by
    rw [Int.natCast_mul]
    rcases hnpos with h|h
    · rw [h]
    · simp [h]
  rw [h1,h2,← hc] at hh
  omega

include hb in
theorem second_third_fourth {S O B : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    (hB : Clique G B) (hBS : B⊆S) (hBL : B.length≤11)
    (hO : O.Nodup) (hOP : O~diff S B)
    (hSort : (O.map ((colorGraph c hs i).deg B)).Pairwise (fun a b => b≤a)) :
    B.length≤(((O.map ((colorGraph c hs i).deg B)).drop 1).take 3).sum := by
  let L := G
  have hp := diff_len hn hB.1 hBS
  rw [← hOP.length_eq] at hp
  have hpos : 0<O.length := by omega
  cases hOL : O with
  | nil => simp [hOL] at hpos
  | cons x R =>
    obtain ⟨J,hJ,hI,hJL,hC⟩ := g35_triple_avoiding hs hb i hn hS hK hBnd hB hBS hBL x
    have hOP' : (x::R)~diff S B := by rw [← hOL]; exact hOP
    have hOR : (x::R).Nodup := by rw [← hOL]; exact hO
    have hxR := (List.nodup_cons.mp hOR).1
    have hER : R~(diff S B).erase x := by
      have hh := hOP'.erase x
      simpa using hh
    have hJR : J⊆R := fun _ hz => hER.mem_iff.mpr (hJ hz)
    let T := R.filter J.contains
    have hTR : T<+R := List.filter_sublist
    have hTN : T.Nodup := hTR.nodup (List.nodup_cons.mp hOR).2
    have hTJ : T~J := by
      apply (List.perm_ext_iff_of_nodup hTN hI.1).mpr
      intro z
      simp only [T,List.mem_filter,List.contains_iff_mem]
      exact ⟨And.right,fun hz => ⟨hJR hz,hz⟩⟩
    have hTL : T.length=3 := hTJ.length_eq.trans hJL
    have hSorted : (R.map (L.deg B)).Pairwise (fun a b => b≤a) := by
      rw [hOL,List.map_cons] at hSort
      exact hSort.tail
    have hsub := sublist_sum_le_prefix (hTR.map (L.deg B)) hSorted
    simp only [List.length_map,hTL] at hsub
    have hh := cross_contact_sum L T B
    have hp := L.cross_perm_left hTJ B
    change (B.length : Int)≤L.cross J B at hC
    change B.length≤((R.map (L.deg B)).take 3).sum
    omega

end OtherFilters
#print axioms second_third_fourth
#print axioms cap_sound
section End
variable {c : Fin 145 → Fin 145 → Fin 12}
    (hs : ∀ x y, c x y=c y x) (hb : EG617.Balanced 12 c) (i : Fin 12)
local notation "G" => (colorGraph c hs i)

theorem survives_of_filters {k dmax L h : Nat} {H ds : List Nat}
    (hv : ds=values dmax H) (hD : ∀ z∈ds,z≤dmax)
    (hTop : k≤((ds.drop 1).take 3).sum) (hCap : cap k ds=true)
    (hBase : (ds.map (lower k h)).sum≤L-h)
    (hStrong : (ds.map (fun d => stronger k h L d ds)).sum≤L-h) :
    survives k dmax L h H=true := by
  let costs := (List.range (dmax+1)).map fun d => if ds.contains d then stronger k h L d ds else 0
  have he : ds.map (fun d => costs[d]!)=ds.map (fun d => stronger k h L d ds) := by
    apply List.map_congr_left
    intro x hx
    have hi : x<costs.length := by
      have hh := hD x hx
      simp [costs]
      omega
    apply List.getElem!_of_getElem?
    rw [List.getElem?_eq_getElem hi]
    simp [costs,hx]
  unfold survives
  rw [← hv]
  change (if k>((ds.drop 1).take 3).sum then false else
      if (ds.map (lower k h)).sum>L-h then false else
      if !cap k ds then false else decide ((ds.map (fun d => costs[d]!)).sum≤L-h))=true
  rw [ite_eq_right (Nat.not_lt.mpr hTop),ite_eq_right (Nat.not_lt.mpr hBase),hCap]
  change decide ((ds.map (fun d => costs[d]!)).sum≤L-h)=true
  rw [he]
  exact decide_eq_true hStrong

include hb in
theorem g35_surviving_histogram {S : List (Fin 145)} (hn : S.Nodup)
    (hS : S.length=35) (hK : K2 G S) (hBnd : (colorGraph c hs i).Bound S 3)
    {budget : Nat} (h16 : budget≤16) (he : (colorGraph c hs i).edges2 S≤420+budget) :
    ∃ (B : List (Fin 145)) (h : Nat) (H : List Nat),
      B⊆S ∧ Clique G B ∧ isMaximum G S B ∧ h≤budget ∧
      (budget≤12 → B.length=11) ∧
      let k := B.length
      let m := if k=10 then 9 else 8
      (k=10 ∨ k=11) ∧ H.length=m+1 ∧ H.sum=35-k ∧ weight m H=k*(13-k)+h ∧
        survives k m budget h H=true := by
  let L := G
  change L.edges2 S≤420+budget at he
  obtain ⟨B,hBS,hB,hBl,hBh,hSmall,hMax⟩ := g35_max_clique hs hb i hn hS hK hBnd (by change L.edges2 S≤436; omega)
  let k := B.length
  let O₀ := diff S B
  let O := O₀.mergeSort (fun a b => decide (L.deg B b≤L.deg B a))
  let ds := O.map (L.deg B)
  let m := if k=10 then 9 else 8
  let H := encode m ds
  let h := (L.cross B S-12*(k : Int)).toNat
  have hk : k=10 ∨ k=11 := by dsimp [k]; omega
  have hOP : O~O₀ := List.mergeSort_perm _ _
  have hO : O.Nodup := hOP.nodup_iff.mpr (diff_nodup hn)
  have hO' : O⊆diff S B := hOP.subset
  have hp := (hOP.append_right B).trans (diff_perm hn hB.1 hBS)
  have hsort : O.Pairwise (fun a b => L.deg B b≤L.deg B a) := by
    have hh := List.pairwise_mergeSort (le:=fun a b => decide (L.deg B b≤L.deg B a))
      (fun a b c ha hb' => by simp at ha hb' ⊢; omega)
      (fun a b => by simp; omega) O₀
    simpa [O] using hh
  have hSort : ds.Pairwise (fun a b => b≤a) := List.pairwise_map.mpr hsort
  have hmax : isMaximum L S B := hMax
  have hbmax : ∀ z∈ds,z≤m := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hzS,hzB⟩ := mem_diff.mp (hO' hz)
    rcases hk with h10|h11
    · have h' := g35_max_external hs i hB hBS hmax hzS hzB
      change L.deg B z<k at h'
      have hm : m=9 := by simp [m,h10]
      rw [hm]
      omega
    · have h' := g35_k11_external hs i hK hB hBS h11 hzS hzB
      simpa [m,h11] using h'
  have hv : ds=values m H :=
    (List.Perm.eq_of_pairwise (fun a b _ _ h h' => Nat.le_antisymm h' h)
      (values_sorted m H) hSort (encode_values_perm hbmax)).symm
  have hh := g35_profile_accounting hs hb i hn hS hK hBnd hB hBS
  change 0≤L.cross B S-12*(k : Int) ∧ L.cross B S-12*(k : Int)≤L.edges2 S-420 ∧
    L.cross O₀ B=(k : Int)*(13-(k : Int))+(L.cross B S-12*(k : Int)) ∧ _ at hh
  have heq : (h : Int)=L.cross B S-12*(k : Int) := by dsimp [h]; omega
  have hLen := hp.length_eq
  simp only [List.length_append,hS] at hLen
  have hDS : ds.length=35-k := by
    change (O.map (L.deg B)).length=35-k
    rw [List.length_map]
    omega
  have hds := cross_contact_sum L O B
  have hp' := L.cross_perm_left hOP B
  change (ds.sum : Int)=L.cross O B at hds
  rw [hp'] at hds
  have hsum : ds.sum=k*(13-k)+h := by
    rcases hk with h10|h11
    · rw [h10] at hh heq ⊢
      omega
    · rw [h11] at hh heq ⊢
      omega
  obtain ⟨hf,hw⟩ := encode_counts hbmax
  have hbase := g35_numeric_budgets hs hb i hn hS hK hBnd hB hBS hmax (by dsimp [k] at hk; omega)
    hO hp hO' hSort he
  have htop := second_third_fourth hs hb i hn hS hK hBnd hB hBS hBh hO hOP hSort
  have hcp := cap_sound hs hb i hS hB hO hp hO'
  refine ⟨B,h,H,hBS,hB,hmax,by omega,?_,hk,encode_length _ _,hf.trans hDS,hw.trans hsum,?_⟩
  · intro h
    exact hSmall (by change L.edges2 S≤432; omega)
  exact survives_of_filters hv hbmax htop hcp hbase.1 hbase.2

end End
#print axioms g35_surviving_histogram
end EG617R12Rank
