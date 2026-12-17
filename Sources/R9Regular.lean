import R9RegularGeometry

namespace EG617R9Regular
open List EG617Core EG617Local EG617Regular EG617Residues
open EG617R7Light (choose_free_from_cross)
set_option autoImplicit false
set_option maxHeartbeats 1300000

section Colour
variable {c : V→V→Fin 9}
  (hs : ∀ x y, c x y=c y x) (bal : EG617.Balanced 9 c) (i : Fin 9)
local notation "G" => (colorGraph c hs i)

include bal in
/-- Extend across all unreserved blocks, and keep the exact integer upper
bound on how many new neighbours of the reserved block can be forbidden. -/
theorem extend_reserved {Q : List V} (clQ : Clique G Q) (qL : Q.length=9)
    (Bs : List (List V)) (I : List V) (hn : Bs.flatten.Nodup)
    (cl : ∀ A∈Bs,Clique G A ∧ A.length=9) (hind : (G).Ind I)
    (dis : ∀ x∈I,x∉Bs.flatten) (isQ : ∀ x∈I,x∉Q)
    (bsQ : ∀ x∈Bs.flatten,x∉Q) (L : I.length+Bs.length≤9) :
    ∃ J : List V, (G).Ind J ∧ J.length=I.length+Bs.length ∧
      (∀ x∈J,x∉Q) ∧ (G).cross J Q≤(G).cross I Q+(Bs.length : Int) := by
  induction Bs generalizing I with
  | nil => exact ⟨I,hind,by simp,isQ,by simp⟩
  | cons A Bs ih =>
    obtain ⟨aN,bN,disAB⟩ := List.nodup_append.mp hn
    obtain ⟨clA,al⟩ := cl A (by simp)
    have disIA (x : V) (hx : x∈I) : x∉A :=
      fun ha => dis x hx (List.mem_flatten.mpr ⟨A,by simp,ha⟩)
    have e := (G).cross_le_of_deg I A 1 (fun x hx =>
      clique_external_degree hs bal i clA al (disIA x hx))
    have ea : (G).cross I A < (A.length : Int) := by rw [al]; simp only [Int.natCast_one,Int.mul_one] at e; simp only [List.length_cons] at L; omega
    obtain ⟨a,ha,hi⟩ := choose_free_from_cross G hind disIA ea
    have aNQ : a∉Q := bsQ a (List.mem_flatten.mpr ⟨A,by simp,ha⟩)
    have apos : ∀ x∈a::I,x∉Q :=
      fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ aNQ) (isQ x)
    have adis : ∀ x∈a::I,x∉Bs.flatten := by
      intro x hx hm
      rcases List.mem_cons.mp hx with rfl | hx
      · exact disAB _ ha _ hm rfl
      · exact dis x hx (List.mem_append_right _ hm)
    have len : (a::I).length+Bs.length≤9 := by simp only [List.length_cons] at L ⊢; omega
    obtain ⟨J,hJ,hJl,hJQ,hcost⟩ := ih (a::I) bN (fun A hA => cl A (by simp [hA]))
      hi adis apos (fun x hx => bsQ x (List.mem_append_right _ hx)) len
    refine ⟨J,hJ,?_,hJQ,?_⟩
    · simp only [List.length_cons] at hJl ⊢; omega
    · rw [Graph.cross_cons] at hcost
      have haQ := clique_external_degree hs bal i clQ qL aNQ
      simp only [List.length_cons] at ⊢
      omega

include bal in
theorem finish_reserved {Q : List V} (clQ : Clique G Q) (qL : Q.length=9)
    (Bs : List (List V)) (I : List V) (hn : Bs.flatten.Nodup)
    (cl : ∀ A∈Bs,Clique G A ∧ A.length=9) (hind : (G).Ind I)
    (dis : ∀ x∈I,x∉Bs.flatten) (isQ : ∀ x∈I,x∉Q)
    (bsQ : ∀ x∈Bs.flatten,x∉Q) (L : I.length+Bs.length=9)
    (cost : (G).cross I Q+(Bs.length : Int)<9) : False := by
  obtain ⟨J,hi,hL,hdis,he⟩ := extend_reserved hs bal i clQ qL Bs I hn cl hind dis isQ bsQ (by omega)
  have he' : (G).cross J Q < (Q.length : Int) := by rw [qL]; omega
  obtain ⟨q,_,h⟩ := choose_free_from_cross G hi hdis he'
  have impossible := balanced_bounds hs bal i F (q::J) (fun u _ => List.mem_finRange u) h
  simp only [List.length_cons] at impossible
  omega

include bal in
theorem finish_packed_reserved {R Q : List V} {Bs : List (List V)} (p : Packing G R (Q::Bs))
    {I : List V} (ir : I⊆R) (hind : (G).Ind I)
    (L : I.length+Bs.length=9) (cost : (G).cross I Q+(Bs.length : Int)<9) : False := by
  obtain ⟨clQ,qL⟩ := p.2 Q (by simp)
  have h : (R++(Q++Bs.flatten)).Nodup := packing_nodup p
  obtain ⟨_,nd,hdis⟩ := List.nodup_append.mp h
  obtain ⟨_,bn,disQB⟩ := List.nodup_append.mp nd
  exact finish_reserved hs bal i clQ qL Bs I bn (fun A ha => p.2 A (by simp [ha]))
    hind (fun x hx hxb => hdis x (ir hx) x (List.mem_append_right _ hxb) rfl)
    (fun x hx hxq => hdis x (ir hx) x (List.mem_append_left _ hxq) rfl)
    (fun x hxb hxq => disQB x hxq x hxb rfl) L cost

include bal in
theorem finish_early {R Q A : List V} {Bs : List (List V)} (p : Packing G R (Q::A::Bs))
    {I : List V} (ir : I⊆R) (hind : (G).Ind I)
    (L : (I.length+1)+Bs.length=9) (cost : (I.length : Int)+(G).cross Q A<9) : False := by
  obtain ⟨clQ,ql⟩ := p.2 Q (by simp)
  obtain ⟨clA,al⟩ := p.2 A (by simp)
  have h : (R++(Q++(A++Bs.flatten))).Nodup := packing_nodup p
  obtain ⟨_,nd,rd⟩ := List.nodup_append.mp h
  obtain ⟨_,nd',qd⟩ := List.nodup_append.mp nd
  obtain ⟨_,bN,ad⟩ := List.nodup_append.mp nd'
  have disIA (x : V) (hx : x∈I) : x∉A :=
    fun ha => rd x (ir hx) x (List.mem_append_right _ (List.mem_append_left _ ha)) rfl
  have shore : ∀ x∈A,x∉I++Q := by
    intro x hx hxI
    rcases List.mem_append.mp hxI with hh | hh
    · exact disIA x hh hx
    · exact qd x hh x (List.mem_append_left _ hx) rfl
  have hsmall := (G).cross_le_of_deg I A 1 (fun x hx =>
    clique_external_degree hs bal i clA al (disIA x hx))
  have hs' : (G).cross (I++Q) A < (A.length : Int) := by
    rw [(G).cross_append_left,al]
    simp only [Int.natCast_one,Int.mul_one] at hsmall
    omega
  have ho := EG617R14F41.outside_shore_lower G shore
  have non : 0 < ((G).outside A (I++Q)).length := by omega
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp non
  obtain ⟨haA,haNot,haEv⟩ := (G).outside_mem.mp ha
  have hi : (G).Ind (a::I) := (G).ind_cons hind (fun haI => haNot (List.mem_append_left _ haI))
    (fun z hz => ((G).symm _ _).trans (haEv z (List.mem_append_left _ hz)))
  have aNo : (G).deg Q a=0 := by
    change (Q.filter ((G).adj a)).length=0
    rw [List.filter_eq_nil_iff.mpr (fun z hz => by
      have hh := ((G).symm a z).trans (haEv z (List.mem_append_right _ hz))
      simp [hh])]
    rfl
  have disB : ∀ x∈a::I,x∉Bs.flatten := by
    intro x hx hm
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ad x haA x hm rfl
    · exact rd x (ir hx) x (List.mem_append_right _ (List.mem_append_right _ hm)) rfl
  have disQ : ∀ x∈a::I,x∉Q := by
    intro x hx hm
    rcases List.mem_cons.mp hx with rfl | hx
    · exact haNot (List.mem_append_right _ hm)
    · exact rd x (ir hx) x (List.mem_append_left _ hm) rfl
  have enough : (G).cross (a::I) Q+(Bs.length : Int)<9 := by
    rw [(G).cross_cons,aNo]
    have h := (G).cross_le_of_deg I Q 1 (fun x hx =>
      clique_external_degree hs bal i clQ ql (disQ x (List.mem_cons_of_mem _ hx)))
    simp only [Int.natCast_one,Int.mul_one] at h
    omega
  exact finish_reserved hs bal i clQ ql Bs (a::I) bN (fun C hm => p.2 C (by simp [hm]))
    hi disB disQ (fun x hx hq => qd x hq x (List.mem_append_right _ hx) rfl)
    (by simpa only [List.length_cons] using L) enough

include bal in
theorem no_regular_rare9 (reg : ∀ x : V,(G).deg F x=9) : False := by
  obtain ⟨R,Qs,p,no⟩ := maximal_clique_packing G
  let s := 9-Qs.length
  obtain ⟨I,ir,hI,iL⟩ := residue_independent reg p no
  change I.length=s+1 at iL
  have nR := (List.nodup_append.mp (packing_nodup p)).1
  have len := residue_length p
  have hPositive : 0 < Qs.length := by
    by_cases h : Qs=[]
    · have hL : I.length=10 := by simp [s,h] at iL; exact iL
      have hh := balanced_bounds hs bal i F I (fun x _ => List.mem_finRange x) hI
      omega
    · exact List.length_pos_iff.mpr h
  by_cases light : ∃ Q∈Qs, (G).cross R Q≤(s:Int)
  · obtain ⟨Q,hQ,hc⟩ := light
    let Bs := Qs.erase Q
    have perm : (Q::Bs).Perm Qs := (List.perm_cons_erase hQ).symm
    have new := pack_perm p perm.symm
    have cost := cross_sub_left G hI.1 nR ir (C:=Q)
    have bl := perm.length_eq
    simp only [List.length_cons] at bl
    exact finish_packed_reserved hs bal i new ir hI (by dsimp [s] at iL; omega)
      (by dsimp [s] at hc iL; omega)
  · have heavy (Q : List V) (hQ : Q∈Qs) : (s:Int)+1≤(G).cross R Q := by
      have hh : ¬ (G).cross R Q≤(s:Int) := fun hc => light ⟨Q,hQ,hc⟩
      omega
    obtain ⟨Q,Rest,rfl⟩ := List.exists_cons_of_length_pos hPositive
    have hQ : Q∈Q::Rest := by simp
    have res := reserve_cross_exact reg p
    have hsHeavy := heavy Q hQ
    have rr : (G).cross Q Rest.flatten≤(Rest.length : Int) := by
      dsimp [s] at hsHeavy
      simp only [List.length_cons] at hsHeavy len
      omega
    have finishSmall (few : (Q::Rest).length≤2) (exactBudget : (G).cross R Q≤(s:Int)+1) : False := by
      obtain ⟨x,hx,hxQ⟩ := crossR_positive_vertex G (R:=R) (Q:=Q) (by omega)
      have heavy' : ((9-(Q::Rest).length : Nat):Int)+1≤(G).cross R Q := hsHeavy
      obtain ⟨J,jr,hJ,jl⟩ := residue_independent_avoiding hs bal i reg p no few heavy' hx
      have rN := (List.erase_sublist (a:=x) (l:=R)).nodup nR
      have ef := (G).cross_perm_left (List.perm_cons_erase hx).symm Q
      rw [(G).cross_cons] at ef
      have upper := cross_sub_left G hJ.1 rN jr (C:=Q)
      exact finish_packed_reserved hs bal i p (List.Subset.trans jr List.erase_sublist.subset) hJ
        (by simp only [List.length_cons] at jl len; omega)
        (by dsimp [s] at exactBudget
            simp only [List.length_cons] at exactBudget len
            omega)
    by_cases small : Rest.length≤1
    · cases Rest with
      | nil =>
        have eq : (G).cross R Q = 9 := by
          change (G).cross R Q+(G).cross Q []=9 at res
          rw [(G).cross_sym Q [], Graph.cross_nil_left, Int.add_zero] at res
          exact res
        exact finishSmall (by simp) (by change (G).cross R Q≤9; omega)
      | cons A Bs =>
        have bn : Bs=[] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at small
          omega
        subst Bs
        by_cases noCross : (G).cross Q A=0
        · exact finish_early hs bal i p ir hI
            (by have h8 : I.length=8 := iL; simp; omega)
            (by have h8 : I.length=8 := iL; omega)
        · have pos : 1≤(G).cross Q A := by have := (G).cross_nonneg Q A; omega
          simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at res
          exact finishSmall (by simp) (by change (G).cross R Q≤8; omega)
    · have choose : ∃ A∈Rest,(G).cross Q A≤1 := by
        apply Classical.byContradiction
        intro bad
        have each : ∀ A∈Rest,(2 : Int)≤(G).cross Q A := by
          intro A hA
          have h : ¬ (G).cross Q A≤1 := fun h => bad ⟨A,hA,h⟩
          omega
        have hh := cross_flatten_ge G Q each
        omega
      obtain ⟨A,hA,edge⟩ := choose
      let Bs := Rest.erase A
      have perm : (A::Bs).Perm Rest := (List.perm_cons_erase hA).symm
      have reorder : (Q::A::Bs).Perm (Q::Rest) := List.Perm.cons _ perm
      have new := pack_perm p reorder.symm
      have bl := perm.length_eq
      simp only [List.length_cons] at bl
      dsimp [s] at iL
      simp only [List.length_cons] at iL len
      exact finish_early hs bal i new ir hI
        (by omega) (by omega)

include bal in
/-- The actual outer reduction can now take a vertex of degree at most eight
from any balanced colour satisfying the rare-colour edge budget. -/
theorem low_degree_of_rare9 (rare : (G).edges2 F ≤ 738) : ∃ x : V,(G).deg F x≤8 := by
  rcases low_or_regular9 G rare with low | reg
  · exact low
  · exact False.elim (no_regular_rare9 hs bal i reg)

end Colour
end EG617R9Regular

#print axioms EG617R9Regular.no_regular_rare9
#print axioms EG617R9Regular.low_degree_of_rare9
