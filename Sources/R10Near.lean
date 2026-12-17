import R10GraphEntry

namespace EG617R10
open List EG617Core EG617Local EG617Small
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

theorem edges2_join (G : Graph V) (A B : List V) :
    G.edges2 (A++B)=G.edges2 A+G.edges2 B+2*G.cross A B := by
  change G.cross (A++B) (A++B)=G.cross A A+G.cross B B+2*G.cross A B
  rw [G.cross_append_left,G.cross_append_right,G.cross_append_right,G.cross_sym B A]
  omega

/-- A 10-set with at most two nonedges has at most three contacts from
one outside vertex and at most five contacts from any two together. -/
theorem near10_contact_caps {G : Graph V} {S B : List V} (tur : Tur10 G S)
    (bs : B⊆S) (bn : B.Nodup) (bl : B.length=10) (be : 86≤G.edges2 B) :
    (∀ x∈S,x∉B→G.deg B x≤3) ∧
    (∀ x∈S,∀ y∈S,x∉B→y∉B→x≠y→G.deg B x+G.deg B y≤5) := by
  have E (A : List V) (an : A.Nodup) (asub : A⊆S) (dis : ∀ a∈A,a∉B) (al : A.length=1 ∨ A.length=2) :
      G.cross A B≤if A.length=1 then 3 else 5 := by
    have Un : (A++B).Nodup := List.nodup_append.mpr ⟨an,bn,
      fun a ha b hb eq=>dis a ha (eq.symm ▸ hb)⟩
    have Us : A++B⊆S := fun _ h=>(List.mem_append.mp h).elim (fun ha=>asub ha) (fun hb=>bs hb)
    have A0 : 0≤G.edges2 A := G.cross_nonneg A A
    have Tu := tur (A++B) Us Un 1
    rw [edges2_join G A B,List.length_append,bl] at Tu
    rcases al with a|a <;> simp only [a] at Tu ⊢ <;> omega
  constructor
  · intro x xs xb
    have H := E [x] (by simp) (by simpa using xs) (by simpa using xb) (by simp)
    rw [G.cross_cons,G.cross_nil_left] at H
    simp at H
    omega
  · intro x xs y ys xb yb xy
    have H := E [x,y] (by simp [xy]) (by simpa using And.intro xs ys)
      (by
        intro z hz
        rcases (by simpa using hz : z=x ∨ z=y) with rfl|rfl <;> assumption) (by simp)
    rw [G.cross_cons,G.cross_cons,G.cross_nil_left] at H
    simp only [List.length_cons,List.length_nil] at H
    omega

/-- GB §3 restricted to the independence-four branch. Uses the actual
contact caps and not just the individual maximum of three contacts. -/
theorem near10_removal {G : Graph V} {S B : List V}
    (h4 : G.Bound S 4) (tur : Tur10 G S)
    (bs : B⊆S) (bn : B.Nodup) (bl : B.length=10) (be : 86≤G.edges2 B) :
    G.Bound (S.filter fun x=> !B.contains x) 3 := by
  let R := S.filter fun x=> !B.contains x
  intro I hI ii
  by_cases small : I.length≤3
  · exact small
  have f (i : V) (hi : i∈I) : i∈S ∧ i∉B := by
    obtain ⟨a,b⟩ := List.mem_filter.mp (hI hi)
    exact ⟨a,by simpa using b⟩
  have L := h4 I (fun i hi=>(f i hi).1) ii
  have IL : I.length=4 := by omega
  obtain ⟨solo,pair⟩ := near10_contact_caps tur bs bn bl be
  have Q : G.cross I B≤9 := by
    by_cases H : ∃ z∈I,3≤G.deg B z
    · obtain ⟨z,zi,dz⟩ := H
      let J := I.erase z
      have jL : J.length=3 := (List.length_erase_of_mem zi).trans (by rw [IL])
      have JP := (List.perm_cons_erase zi).symm
      have join := G.cross_perm_left JP B
      rw [G.cross_cons] at join
      change (G.deg B z : Int)+G.cross J B=G.cross I B at join
      have cap : ∀ y∈J,G.deg B y≤2 := by
        intro y yj
        have Y := List.erase_sublist.subset yj
        have zy : z≠y := by
          intro eq
          subst y
          exact (List.Nodup.not_mem_erase ii.1) yj
        have P := pair z (f z zi).1 y (f y Y).1 (f z zi).2 (f y Y).2 zy
        omega
      have Cap := G.cross_le_of_deg J B 2 cap
      rw [jL] at Cap
      have Z := solo z (f z zi).1 (f z zi).2
      omega
    · have C := G.cross_le_of_deg I B 2 (fun z hz=>by
        have H' : ¬3≤G.deg B z := fun a=>H ⟨z,hz,a⟩
        omega)
      rw [IL] at C
      omega
  obtain ⟨x,xb,not_hit⟩ : ∃ x∈B,∀ i∈I,G.adj x i=false := by
    apply Classical.byContradiction
    intro N
    have minx (x : V) (hx : x∈B) : 1≤G.deg I x := by
      by_cases W : 1≤G.deg I x
      · exact W
      · have d : G.deg I x=0 := by omega
        have R := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp d)
        exact False.elim (N ⟨x,hx,fun i hi=>by simpa using R i hi⟩)
    have C := G.cross_ge_of_deg B I 1 minx
    rw [bl,G.cross_sym B I] at C
    omega
  have xI : x∉I := fun H=>(f x H).2 xb
  have J := G.ind_cons ii xI not_hit
  have W := h4 (x::I) (by
    intro y yy
    rcases List.mem_cons.mp yy with rfl|yy
    · exact bs xb
    · exact (f y yy).1) J
  simp only [List.length_cons,IL] at W
  omega

/-- In a 41-vertex remainder the near-clique alternative already
contradicts the alpha-three terminal, independently of the size-19 gate. -/
theorem noNear41 {G : Graph V} {S : List V} (hn : S.Nodup) (hl : S.length=41)
    (h4 : G.Bound S 4) (tur : Tur10 G S) (nc : NoClique10 G S) :
    ¬Near10 G S := by
  rintro ⟨B,bs,bn,bl,be⟩
  let R := S.filter fun x=> !B.contains x
  obtain ⟨rn,rs,rL,_⟩ := split_subset hn bn bs
  change R.length+B.length=S.length at rL
  have H := bound_three_max30 rn (near10_removal h4 tur bs bn bl be)
    (tur10_mono tur rs) (noClique10_mono nc rs)
  change R.length≤30 at H
  omega

/-- Precisely the remaining finite GB §2 graph implication. The graph
predicates live on the same induced vertex set; no file output is trusted. -/
def GB19Gate : Prop :=
  ∀ (V : Type) [DecidableEq V] (L : Graph V) (S : List V),
    S.Nodup → S.length=19 → TriangleFreeOn L S → L.Bound S 9 →
    162≤L.edges2 S →
    ∃ B : List V, B⊆S ∧ B.Nodup ∧ B.length=10 ∧ L.edges2 B≤4

theorem bound_two_max18 {G : Graph V} {S : List V} (gate : GB19Gate)
    (hn : S.Nodup) (h2 : G.Bound S 2) (tur : Tur10 G S) (nc : NoClique10 G S)
    (noNear : ¬Near10 G S) : S.length≤18 := by
  by_cases R : S.length≤18
  · exact R
  let W := S.take 19
  let L := opposite G
  have sub : W<+S := List.take_sublist ..
  have wl : W.length=19 := by simp [W,List.length_take,Nat.min_eq_left (show 19≤S.length by omega)]
  have wn := sub.nodup hn
  have tri : TriangleFreeOn L W := opposite_tri_of_two (G.bound_mono h2 sub.subset)
  have noI : L.Bound W 9 := opposite_no_clique_bound (noClique10_mono nc sub.subset)
  have cur := tur W sub.subset wn 1
  rw [wl] at cur
  have sum := complement_edges G wn
  rw [wl] at sum
  have low : 162≤L.edges2 W := by change 162≤(opposite G).edges2 W; omega
  obtain ⟨B,bs,bn,bl,be⟩ := gate V L W wn wl tri noI low
  have sum' := complement_edges G bn
  rw [bl] at sum'
  exact False.elim (noNear ⟨B,fun _ x=>sub.subset (bs x),bn,bl,by
    change (opposite G).edges2 B≤4 at be
    omega⟩)

end EG617R10
#print axioms EG617R10.near10_contact_caps
#print axioms EG617R10.near10_removal
#print axioms EG617R10.noNear41
#print axioms EG617R10.bound_two_max18
