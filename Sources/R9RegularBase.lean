import R9_Terminal
import YO_Redukcja

/-!
Regular branch for Erdős #617, r=9. Robert Sneiderman's published outer
reduction uses Brooks here. The proof in this folder instead pursues a
clique packing in a regular layer, with the local verified WM4 bound.
-/
namespace EG617R9Regular
open List EG617Core EG617Local EG617Regular EG617Residues
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev V := Fin 82
abbrev F : List V := List.finRange 82

/-- Kernel reuse of the private, already-proved WM4 declaration in the pinned
YO module. This elaborates to an ordinary reference, not a new assumption. -/
theorem wm4 {S : List V} (G : Graph V) (hn : S.Nodup) {k s : Nat}
    (hK : ∀ A : List V,A⊆S → Clique G A → A.length≤k) (hS : G.Bound S s) :
    (3*(k:Int))*S.length-(s:Int)*k*(2*(k:Int)+1)≤G.edges2 S := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let name := ((`_private.YO_Redukcja).num 0).str "EG617Pivot" |>.str "wm4"
    let fact ← Lean.Meta.mkConstWithFreshMVarLevels name
    Lean.Elab.Tactic.replaceMainGoal (← goal.apply fact)
  all_goals assumption

/-- An arithmetic adapter: if the average degree is at most 9, then either
some point has degree at most 8, or the whole layer is 9-regular. -/
theorem low_or_regular9 (G : Graph V) (hE : G.edges2 F ≤ 738) :
    (∃ x : V, G.deg F x ≤ 8) ∨ ∀ x : V, G.deg F x = 9 := by
  by_cases h : ∃ x : V, G.deg F x ≤ 8
  · exact Or.inl h
  · right
    have dMin (x : V) : 9 ≤ G.deg F x := by
      have hh : ¬ G.deg F x ≤ 8 := fun hx => h ⟨x,hx⟩
      omega
    intro x
    let T := F.erase x
    have hlen : T.length = 81 := by simp [T,F,List.length_erase_of_mem (List.mem_finRange x)]
    have hi := G.cross_ge_of_deg T F 9 (fun y _ => dMin y)
    rw [hlen] at hi
    have hp : (x::T).Perm F := (List.perm_cons_erase (List.mem_finRange x)).symm
    have he := G.cross_perm_left hp F
    rw [G.cross_cons] at he
    change (G.deg F x : Int) + G.cross T F = G.edges2 F at he
    have := dMin x
    omega

def Packing (G : Graph V) (R : List V) (Qs : List (List V)) : Prop :=
  (R ++ Qs.flatten).Perm F ∧ ∀ Q∈Qs, Clique G Q ∧ Q.length=9

def NoK9 (G : Graph V) (R : List V) : Prop :=
  ∀ C : List V, C⊆R → Clique G C → C.length=9 → False

/-- Length accounting for lists of 9-cliques. -/
theorem flatten9_length {Qs : List (List V)} (hL : ∀ Q∈Qs,Q.length=9) :
    Qs.flatten.length = 9*Qs.length := by
  induction Qs with
  | nil => simp
  | cons Q Qs ih =>
    have hQ := hL Q (by simp)
    have hR := ih (fun A hA => hL A (List.mem_cons_of_mem _ hA))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem pack_length {G : Graph V} {R : List V} {Qs : List (List V)} (pack : Packing G R Qs) :
    R.length + 9*Qs.length = 82 := by
  have hp := pack.1.length_eq
  simpa only [List.length_append, flatten9_length (fun Q hQ => (pack.2 Q hQ).2),
    F,List.length_finRange] using hp

private theorem max_aux (G : Graph V) {bound : Nat}
    (upper : ∀ R Qs, Packing G R Qs → Qs.length≤bound) :
    ∃ R Qs, Packing G R Qs ∧ ∀ T Ps, Packing G T Ps → Ps.length≤Qs.length := by
  induction bound with
  | zero =>
    exact ⟨F,[],⟨by simp,by simp⟩,fun R Qs p => by simpa using upper R Qs p⟩
  | succ bound ih =>
    by_cases hm : ∃ R Qs, Packing G R Qs ∧ Qs.length=bound+1
    · obtain ⟨R,Qs,h,rfl'⟩ := hm
      exact ⟨R,Qs,h,fun T Ps p => by rw [rfl']; exact upper T Ps p⟩
    · apply ih
      intro R Qs p
      have h := upper R Qs p
      have hN : Qs.length ≠ bound+1 := fun e => hm ⟨R,Qs,p,e⟩
      omega

theorem packing_nodup {G : Graph V} {R : List V} {Qs : List (List V)}
    (pack : Packing G R Qs) : (R++Qs.flatten).Nodup :=
  pack.1.nodup_iff.mpr (List.nodup_finRange _)

theorem maximal_clique_packing (G : Graph V) :
    ∃ R Qs, Packing G R Qs ∧ NoK9 G R := by
  obtain ⟨R,Qs,h,mx⟩ := max_aux G (bound:=9) (fun R Qs h => by have := pack_length h; omega)
  refine ⟨R,Qs,h,?_⟩
  intro C hCR hC hL
  have rn := (List.nodup_append.mp (packing_nodup h)).1
  have hp := diff_perm rn hC.1 hCR
  have ex : Packing G (diff R C) (C::Qs) := by
    refine ⟨?_,?_⟩
    · change (diff R C ++ (C ++ Qs.flatten)).Perm F
      rw [← List.append_assoc]
      exact (hp.append_right _).trans h.1
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | hm
      · exact ⟨hC,hL⟩
      · exact h.2 A hm
  have no := mx _ _ ex
  simp only [List.length_cons] at no
  omega

theorem clique_le8 {G : Graph V} {R S : List V} (h : NoK9 G R) (sub : S⊆R)
    {A : List V} (hAS : A⊆S) (hA : Clique G A) : A.length≤8 := by
  by_cases hL : A.length≤8
  · exact hL
  · let Q := A.take 9
    have qsub : Q <+ A := List.take_sublist ..
    have qlen : Q.length=9 := by
      simp [Q,List.length_take,Nat.min_eq_left (show 9≤A.length by omega)]
    exact False.elim (h Q (fun _ hx => sub (hAS (qsub.subset hx)))
      ⟨qsub.nodup hA.1,fun x hx y hy => hA.2 x (qsub.subset hx) y (qsub.subset hy)⟩ qlen)

theorem exists_independent_of_strict_wm4 {G : Graph V} {R S : List V} {s : Nat}
    (h : NoK9 G R) (sub : S⊆R) (hn : S.Nodup)
    (e : G.edges2 S < 24*(S.length : Int)-136*(s : Int)) :
    ∃ I : List V,I⊆S ∧ G.Ind I ∧ I.length=s+1 := by
  apply Classical.byContradiction
  intro no
  have bound : G.Bound S s := by
    intro I hIS hI
    by_cases hlen : I.length≤s
    · exact hlen
    · let A := I.take (s+1)
      have as : A<+I := List.take_sublist ..
      have al : A.length=s+1 := by
        simp [A,List.length_take,Nat.min_eq_left (show s+1≤I.length by omega)]
      exact False.elim (no ⟨A,fun _ ha => hIS (as.subset ha),
        ⟨as.nodup hI.1,fun x hx y hy => hI.2 x (as.subset hx) y (as.subset hy)⟩,al⟩)
  have impossible := wm4 G hn (k:=8) (fun _ hA hcl => clique_le8 h sub hA hcl) bound
  change 24*(S.length : Int) - (s:Int)*8*17 ≤ G.edges2 S at impossible
  omega

end EG617R9Regular

#print axioms EG617R9Regular.wm4
#print axioms EG617R9Regular.low_or_regular9
#print axioms EG617R9Regular.maximal_clique_packing
#print axioms EG617R9Regular.exists_independent_of_strict_wm4
