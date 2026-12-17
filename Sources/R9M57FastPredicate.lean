import R9M57IncidenceDual

namespace EG617R9Work
open List
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- Every selected dual has lower bound one. It is enough to check
   the sublists of the slice, not all active support sublists. -/
def rejectsFast57 (f : Nat) (q : List Nat) (es : List E9) : Bool :=
  match witness57.find? (fun w=>decide (f=w.f ∧ q=w.q ∧ es=w.es)) with
  | none => false
  | some d =>
    let U := dualSlice d.mask
    let tris := triList9 es
    (powers9 ((posRows9 q).filter (fun a=>U.contains a))).all
      (fun z=>!columnOK9 f tris z) &&
    decide (d.lower=1) && decide (q.sum<16*d.lower+(U.map (weight9 q)).sum)

private theorem powers9_sound {Z X : List (Fin 9)} (m : Z∈powers9 X) : Z<+X := by
  induction X generalizing Z with
  | nil =>
    have e : Z=[] := by simpa [powers9] using m
    subst Z
    exact List.Sublist.slnil
  | cons a t ih =>
    change Z∈powers9 t++(powers9 t).map (List.cons a) at m
    rcases List.mem_append.mp m with h|h
    · exact (ih h).cons a
    · obtain ⟨z,hm,hz⟩ := List.mem_map.mp h
      rw [←hz]
      exact (ih hm).cons_cons a

theorem rejectsFast57_sound (f : Nat) (q : List Nat) (es : List E9)
    (ok : rejectsFast57 f q es=true) : rejectsShell57 f q es=true := by
  unfold rejectsFast57 at ok
  unfold rejectsShell57
  split at ok
  · contradiction
  · rename_i d hd
    rw [hd]
    let U := dualSlice d.mask
    let tris := triList9 es
    have H := Bool.and_eq_true_iff.mp ok
    have L := Bool.and_eq_true_iff.mp H.1
    have one : d.lower=1 := of_decide_eq_true L.2
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,H.2⟩
    intro z zm
    cases good : columnOK9 f tris z
    · rfl
    · have hNonzero : 0<(z.filter (fun a=>decide (a∉U))).length := by
        apply Classical.byContradiction
        intro no
        have nn : (z.filter (fun a=>decide (a∉U)))=[] := List.length_eq_zero_iff.mp (by omega)
        have u : ∀ a∈z,a∈U := by
          intro a az
          have out := List.filter_eq_nil_iff.mp nn a az
          by_cases h : a∈U
          · exact h
          · simp [h] at out
        have sub := (powers9_sound zm).filter (fun a=>U.contains a)
        have ez : z.filter (fun a=>U.contains a)=z := List.filter_eq_self.mpr fun a az =>by
          simp [u a az]
        rw [ez] at sub
        have b := List.all_eq_true.mp L.1 z (powers9_complete sub)
        change (!columnOK9 f tris z)=true at b
        rw [good] at b
        contradiction
      change (!true || decide (d.lower≤(z.filter (fun a=>decide (a∉U))).length))=true
      rw [one,decide_eq_true (by omega : 1≤(z.filter (fun a=>decide (a∉U))).length)]
      rfl

def fastFinalShell57 (f : Nat) : List (List Nat × List E9) :=
  (shellCandidates57 f).filter (fun (q,e)=>!rejectsFast57 f q e)

theorem fastFinalShell57_contains (f : Nat) (q : List Nat) (es : List E9)
    (h : (q,es)∈finalShell57 f) : (q,es)∈fastFinalShell57 f := by
  obtain ⟨hm,notOld⟩ := List.mem_filter.mp h
  refine List.mem_filter.mpr ⟨hm,?_⟩
  change (!rejectsShell57 f q es)=true at notOld
  change (!rejectsFast57 f q es)=true
  cases hs : rejectsFast57 f q es
  · rfl
  · rw [rejectsFast57_sound f q es hs] at notOld
    contradiction

end EG617R9Work
#print axioms EG617R9Work.fastFinalShell57_contains
