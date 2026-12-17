import YO_Redukcja
import Erdos617_R13_R16_Etap31

/-!
The actual-colouring entry and maximum-packing arithmetic for Erdős #617,
specialized to r=11. This file does not establish the full r=11 theorem.
The local proof route here is card II §§1 and 13, with an elementary
cap-two exclusion; the separate public Terpstra route is not imported.
-/
namespace EG617R11
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Pivot EG617R15Sharp
set_option autoImplicit false
set_option maxHeartbeats 1300000

section Pack
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- The residual followed by disjoint 11-cliques enumerates S up to permutation. -/
def Packing11 (S R : List V) (Q : List (List V)) : Prop :=
  (R ++ Q.flatten).Perm S ∧ ∀ A ∈ Q, A.length = 11 ∧ Clique G A

def Maximum11 (S R : List V) (Q : List (List V)) : Prop :=
  Packing11 G S R Q ∧
  ∀ R' Q', Packing11 G S R' Q' → Q'.length ≤ Q.length

def NoK11 (S : List V) : Prop :=
  ∀ A : List V, A ⊆ S → Clique G A → A.length = 11 → False

omit [DecidableEq V] in
theorem pack_length {S R : List V} {Q : List (List V)} (pack : Packing11 G S R Q) :
    R.length + 11 * Q.length = S.length := by
  have blocks := pack.2
  have count : Q.flatten.length = 11 * Q.length := by
    clear pack
    induction Q with
    | nil => simp
    | cons A Q ih =>
      have hA := (blocks A (by simp)).1
      have hQ := ih (fun B hB => blocks B (List.mem_cons_of_mem _ hB))
      simp only [List.flatten_cons,List.length_append,List.length_cons]
      omega
  have h := pack.1.length_eq
  simpa only [List.length_append,count] using h

/-- The factor 110 counts oriented edges of K11, so e(R)≤671−55p. -/
theorem pack_budget {S R : List V} {Q : List (List V)} (pack : Packing11 G S R Q) :
    G.edges2 R + 110 * (Q.length : Int) ≤ G.edges2 S := by
  have blocks := pack.2
  have subtotal : 110*(Q.length : Int) ≤ G.edges2 Q.flatten := by
    clear pack
    induction Q with
    | nil => simp [Graph.edges2,Graph.cross]
    | cons A Q ih =>
      obtain ⟨hl,ha⟩ := blocks A (by simp)
      have hQ := ih (fun B hB => blocks B (List.mem_cons_of_mem _ hB))
      have hc := clique_edge_formula G ha
      rw [hl] at hc
      have h := edges2_partition G (List.Perm.refl (A ++ Q.flatten))
      have hx := G.cross_nonneg A Q.flatten
      change G.edges2 (A::Q).flatten = G.edges2 A + G.edges2 Q.flatten + 2 * G.cross A Q.flatten at h
      simp only [List.length_cons] at *
      omega
  have h := edges2_partition G pack.1
  have hx := G.cross_nonneg R Q.flatten
  omega

omit [DecidableEq V] in
private theorem choose_pack_le {S : List V} {bound : Nat}
    (upper : ∀ R Q, Packing11 G S R Q → Q.length ≤ bound) :
    ∃ R Q, Maximum11 G S R Q := by
  induction bound with
  | zero =>
    exact ⟨S,[],⟨by simp,by simp⟩,fun R Q h => by simpa using upper R Q h⟩
  | succ bound ih =>
    by_cases hm : ∃ R Q, Packing11 G S R Q ∧ Q.length = bound+1
    · obtain ⟨R,Q,hQ,hL⟩ := hm
      exact ⟨R,Q,hQ,fun U T ht => hL ▸ upper U T ht⟩
    · exact ih (fun R Q h => by
        have hL := upper R Q h
        have hn : Q.length ≠ bound+1 := fun e => hm ⟨R,Q,h,e⟩
        omega)

omit [DecidableEq V] in
theorem maximum_exists (S : List V) : ∃ R Q, Maximum11 G S R Q := by
  apply choose_pack_le G (bound:=S.length/11)
  intro R Q h
  have hL := pack_length G h
  omega

theorem remainder_noK11 {S R : List V} {Q : List (List V)} (hn : S.Nodup)
    (maximum : Maximum11 G S R Q) : NoK11 G R := by
  intro A hSub hC hA
  have hRn := (List.nodup_append.mp (maximum.1.1.nodup_iff.mpr hn)).1
  have gone := diff_perm hRn hC.1 hSub
  have extend : Packing11 G S (diff R A) (A::Q) := by
    refine ⟨?_,?_⟩
    · change (diff R A ++ (A ++ Q.flatten)).Perm S
      rw [← List.append_assoc]
      exact (gone.append_right _).trans maximum.1.1
    · intro T ht
      rcases List.mem_cons.mp ht with rfl | hm
      · exact ⟨hA,hC⟩
      · exact maximum.1.2 T hm
  have impossible := maximum.2 _ _ extend
  simp only [List.length_cons] at impossible
  omega

omit [DecidableEq V] in
theorem noK11_mono {R S : List V} (nc : NoK11 G S) (sub : R ⊆ S) : NoK11 G R :=
  fun A hA cl eq => nc A (List.Subset.trans hA sub) cl eq

end Pack

section Coloring
variable {c : Fin 122 → Fin 122 → Fin 11}

local notation "all11" => List.finRange 122

/-- Original legal symmetric edge-colouring gives the actual rare colour,
including hereditary TUR and a maximum clique packing. -/
theorem initial_of_balanced (hs : ∀ x y, c x y = c y x) (bal : EG617.Balanced 11 c) :
    ∃ (i : Fin 11) (R : List (Fin 122)) (Q : List (List (Fin 122))),
      let G := colorGraph c hs i
      Maximum11 G all11 R Q ∧ R.Nodup ∧ NoK11 G R ∧ Tur G 11 R ∧
      G.Bound all11 11 ∧ G.edges2 all11 ≤ 1342 ∧
      R.length + 11 * Q.length = 122 ∧ G.edges2 R + 110 * (Q.length : Int) ≤ 1342 := by
  obtain ⟨i,hi⟩ := rare_color (r:=11) (by decide) c hs
  change (colorGraph c hs i).edges2 all11 ≤ 1342 at hi
  let G := colorGraph c hs i
  obtain ⟨R,Q,p⟩ := maximum_exists G all11
  have hn := List.nodup_finRange 122
  have rnodup := (List.nodup_append.mp (p.1.1.nodup_iff.mpr hn)).1
  have hL := pack_length G p.1
  rw [List.length_finRange] at hL
  have hE := pack_budget G p.1
  exact ⟨i,R,Q,p,rnodup,remainder_noK11 G hn p,tur_of_balanced hs bal i R,
    balanced_bounds hs bal i all11,hi,hL,Int.le_trans hE hi⟩

end Coloring

section CapTwo
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- In an 11-TUR graph with no K11 an independence cap of two rules out
23 vertices. This elementary margin suffices for packing branch s=2; it
is not the sharper order-21 exclusion used deeper in card II. -/
theorem no23_two {S : List V} (hn : S.Nodup) (hL : S.length = 23)
    (hB : G.Bound S 2) (nc : NoK11 G S) (tur : Tur G 11 S) : False := by
  let L := opposite G
  have oppToClique {I : List V} (hi : L.Ind I) : Clique G I := by
    refine ⟨hi.1, ?_⟩
    intro x hx y hy hxy
    have hz := hi.2 x hx y hy
    simpa [L,opposite,hxy] using hz
  have tf : TriangleFreeOn L S := by
    intro x hx y hy z hz hxy hxz hyz
    have fromOpp (p q : V) (h : L.adj p q = true) : p ≠ q ∧ G.adj p q = false := by
      simpa [L,opposite] using h
    obtain ⟨hxyn,hxy0⟩ := fromOpp x y hxy
    obtain ⟨hxzn,hxz0⟩ := fromOpp x z hxz
    obtain ⟨hyzn,hyz0⟩ := fromOpp y z hyz
    have hi := ind_triple G hxyn hxzn hyzn hxy0 hxz0 hyz0
    have ht := hB [x,y,z] (by simpa using And.intro hx (And.intro hy hz)) hi
    simp at ht
  have upper : ∀ v ∈ S, L.deg S v ≤ 10 := by
    intro v hv
    by_cases small : L.deg S v ≤ 10
    · exact small
    · exfalso
      let N := S.filter (L.adj v)
      let I := N.take 11
      have hN : L.Ind N := trianglefree_neighbor_ind L hn tf hv
      have sub : I ⊆ N := (List.take_sublist ..).subset
      have iN := (List.take_sublist (l:=N) 11).nodup hN.1
      have hind : L.Ind I := ⟨iN, fun x hx y hy => hN.2 x (sub hx) y (sub hy)⟩
      have iL : I.length = 11 := by
        change (N.take 11).length = 11
        rw [List.length_take, Nat.min_eq_left]
        change 11 ≤ L.deg S v
        omega
      exact nc I (fun _ hx => (List.mem_filter.mp (sub hx)).1) (oppToClique hind) iL
  have hi := L.cross_le_of_deg S S 10 upper
  have he := complement_edges G hn
  have htur := tur S hn (fun _ h => h) 2
  rw [hL] at hi he htur
  change (opposite G).edges2 S ≤ 10 * (23 : Int) at hi
  change G.edges2 S ≤ 246 at htur
  omega

end CapTwo

end EG617R11

#print axioms EG617R11.initial_of_balanced
#print axioms EG617R11.no23_two
