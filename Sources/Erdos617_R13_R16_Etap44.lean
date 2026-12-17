import Erdos617_R13_R16_Etap43
namespace EG617R12Triples
open List EG617Core EG617Local EG617Small EG617Regular EG617Residues EG617Higher
set_option maxHeartbeats 0

section Generic
variable {V : Type} (L : Graph V)

theorem c2_degrees {S : List V} (hBnd : L.Bound S 3)
    {p q r a b c : V} (hn : [p,q,r,c,b,a].Nodup)
    (ht : Ind3 L S [p,q,r]) (hc : Ind3 L S [q,r,c])
    (hb : Ind3 L S [p,r,b]) (ha : Ind3 L S [p,q,a])
    (hmeet : ∀ A B : List V, Ind3 L S A → Ind3 L S B → ∃ z∈A,z∈B) :
    let U := [p,q,r,c,b,a]
    L.deg U p=1 ∧ L.deg U q=1 ∧ L.deg U r=1 ∧
    L.deg U c≤3 ∧ L.deg U b≤3 ∧ L.deg U a≤3 ∧ 8≤L.edges2 U := by
  dsimp only
  have hpq := ht.2.1.2 p (by simp) q (by simp)
  have hpr := ht.2.1.2 p (by simp) r (by simp)
  have hqr := ht.2.1.2 q (by simp) r (by simp)
  have hqc := hc.2.1.2 q (by simp) c (by simp)
  have hrc := hc.2.1.2 r (by simp) c (by simp)
  have hpb := hb.2.1.2 p (by simp) b (by simp)
  have hrb := hb.2.1.2 r (by simp) b (by simp)
  have hpa := ha.2.1.2 p (by simp) a (by simp)
  have hqa := ha.2.1.2 q (by simp) a (by simp)
  have hpS := ht.1 (by simp : p∈[p,q,r])
  have hqS := ht.1 (by simp : q∈[p,q,r])
  have hrS := ht.1 (by simp : r∈[p,q,r])
  have hcS := hc.1 (by simp : c∈[q,r,c])
  have hbS := hb.1 (by simp : b∈[p,r,b])
  have haS := ha.1 (by simp : a∈[p,q,a])
  have hn' := hn
  simp at hn'
  have edge {w : V} (hw : w∈S) (hne : p≠q ∧ p≠r ∧ p≠w ∧ q≠r ∧ q≠w ∧ r≠w) :
      L.adj p w=true ∨ L.adj q w=true ∨ L.adj r w=true := by
    cases hp : L.adj p w <;> cases hq : L.adj q w <;> cases hr : L.adj r w <;>
      simp only [Bool.false_eq_true, or_false, or_true] <;> try trivial
    exact False.elim (no_ind4 L hBnd hpS hqS hrS hw hne hpq hpr hp hqr hq hr)
  have hpc : L.adj p c=true := by simpa [hqc,hrc] using edge hcS (by grind)
  have hqb : L.adj q b=true := by simpa [hpb,hrb] using edge hbS (by grind)
  have hra : L.adj r a=true := by simpa [hpa,hqa] using edge haS (by grind)
  have between : L.adj c b=true ∨ L.adj c a=true ∨ L.adj b a=true := by
    cases hcb : L.adj c b <;> cases hca : L.adj c a <;> cases hba : L.adj b a <;>
      simp only [Bool.false_eq_true, or_false, or_true] <;> try trivial
    have hI : Ind3 L S [c,b,a] := ⟨by simpa using And.intro hcS (And.intro hbS haS),
      ind_triple L (by grind) (by grind) (by grind) hcb hca hba,rfl⟩
    obtain ⟨z,hz,hz'⟩ := hmeet _ _ ht hI
    simp at hz hz'
    grind
  have sym {x y : V} (s : Bool) (h : L.adj x y=s) : L.adj y x=s :=
    (L.symm y x).trans h
  have key := L.loopless
  cases hcb : L.adj c b <;> cases hca : L.adj c a <;> cases hba : L.adj b a <;>
    simp [hcb,hca,hba] at between <;>
    simp [Graph.edges2,Graph.cross,Graph.deg,key,hpq,hpr,hqr,hqc,hrc,hpb,hrb,hpa,hqa,
      hpc,hqb,hra,hcb,hca,hba,sym _ hpq,sym _ hpr,sym _ hqr,sym _ hqc,sym _ hrc,
      sym _ hpb,sym _ hrb,sym _ hpa,sym _ hqa,sym _ hpc,sym _ hqb,sym _ hra,
      sym _ hcb,sym _ hca,sym _ hba]

section Contact

/-- Every independent triple sees every exterior vertex in a graph of
independence number at most three. -/
theorem triple_hits {S J : List V} (hBnd : L.Bound S 3) (ht : Ind3 L S J)
    {z : V} (hz : z∈S) (hzJ : z∉J) : ∃ w∈J,L.adj z w=true := by
  apply Classical.byContradiction
  intro h
  have hI := L.ind_cons ht.2.1 hzJ (fun x hx => by
    cases he : L.adj z x
    · rfl
    · exact False.elim (h ⟨x,hx,he⟩))
  have hle := hBnd _ (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hz) (fun h => ht.1 h)) hI
  simp [ht.2.2] at hle

/-- Two (or more) triples with no common point force two contacts per row. -/
theorem two_contacts {S U : List V} (hBnd : L.Bound S 3) (F : List (List V))
    (hf : F≠[])
    (ht : ∀ J∈F, Ind3 L S J ∧ J⊆U)
    (hEmpty : ∀ x∈U,∃ J∈F,x∉J) {z : V} (hz : z∈S) (hzU : z∉U) :
    2≤L.deg U z := by
  obtain ⟨T,hT⟩ := List.length_pos_iff_exists_mem.mp (by
    simp [List.length_pos_iff, hf] : 0<F.length)
  obtain ⟨a,ha,hae⟩ := triple_hits L hBnd (ht T hT).1 hz (fun h => hzU ((ht T hT).2 h))
  have haU := (ht T hT).2 ha
  obtain ⟨R,hR,har⟩ := hEmpty a haU
  obtain ⟨b,hb,hbe⟩ := triple_hits L hBnd (ht R hR).1 hz (fun h => hzU ((ht R hR).2 h))
  have hab : a≠b := fun h => har (h.symm ▸ hb)
  have hsub : [a,b]⊆U.filter (L.adj z) := by
    simp [haU,hae,(ht R hR).2 hb,hbe]
  have hl := (show [a,b].Nodup from by simp [hab]).length_le_of_subset hsub
  exact hl

variable [DecidableEq V]

/-- If a pair and an exterior vertex extend to an independent triple,
the exterior vertex must cover every point of the shore missed by the pair. -/
theorem missing_contacts {S B : List V} (hBnd : L.Bound S 3)
    {x y z : V} (hI : Ind3 L S [x,y,z])
    (hBS : B⊆S) (hBn : B.Nodup) (hdis : ∀ w∈B,w∉[x,y,z]) :
    B.length ≤ (touch L [x,y] B).length + L.deg B z := by
  let T := touch L [x,y] B
  let R := diff B T
  have hTB : T⊆B := (List.filter_sublist ..).subset
  have ht := diff_len hBn ((List.filter_sublist ..).nodup hBn : T.Nodup) hTB
  have hsub : R⊆B.filter (L.adj z) := by
    intro w hw
    obtain ⟨hwB,hwN⟩ := mem_diff.mp hw
    refine List.mem_filter.mpr ⟨hwB,?_⟩
    obtain ⟨j,hj,hje⟩ := triple_hits L hBnd hI (hBS hwB) (hdis w hwB)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact False.elim (hwN (List.mem_filter.mpr
        ⟨hwB,List.any_eq_true.mpr ⟨j,by simp,(L.symm _ _).trans hje⟩⟩))
    · exact False.elim (hwN (List.mem_filter.mpr
        ⟨hwB,List.any_eq_true.mpr ⟨j,by simp,(L.symm _ _).trans hje⟩⟩))
    · exact (L.symm _ _).trans hje
  have hle := (diff_nodup hBn : R.Nodup).length_le_of_subset hsub
  change R.length + T.length = B.length at ht
  change R.length≤L.deg B z at hle
  change B.length ≤ T.length+L.deg B z
  omega

end Contact
end Generic
#print axioms c2_degrees
#print axioms two_contacts
#print axioms missing_contacts
end EG617R12Triples
