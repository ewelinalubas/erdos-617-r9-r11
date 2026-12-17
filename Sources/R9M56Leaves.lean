import R9M56ProfileTransport

namespace EG617R9Work
open List EG617Core EG617Local EG617R7Light EG617Small
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] {G : Graph V} {N W T : List V}

theorem crossZero (F : Graph V) (A B : List V) (no : ∀ a∈A,∀ b∈B,F.adj a b=false) :
    F.cross A B=0 := by
  induction A with
  | nil => simp [F.cross_nil_left]
  | cons a t ih =>
    rw [F.cross_cons, ih (fun z hz=>no z (List.mem_cons_of_mem _ hz))]
    have h : B.filter (F.adj a)=[] := List.filter_eq_nil_iff.mpr (fun z hz=>by simp [no a (by simp) z hz])
    change (((B.filter (F.adj a)).length:Int)+0)=0
    rw [h]
    rfl

theorem edgesSupported (F : Graph V) (T : List V) (p : V→Bool)
    (support : ∀ a∈T,∀ b∈T,F.adj a b=true → p a=true ∧ p b=true) :
    F.edges2 T=F.edges2 (T.filter p) := by
  let A := T.filter p
  let B := T.filter (fun x=>!(p x))
  have p := List.filter_append_perm p T
  have h := F.edges2_perm p
  change F.edges2 (A++B)=F.edges2 T at h
  rw [cross_split] at h
  have zero (U : List V) (uT : U⊆T) : F.cross U B=0 := by
    apply crossZero
    intro a ha b hb
    cases ab : F.adj a b
    · rfl
    · have R := support a (uT ha) b (List.mem_filter.mp hb).1 ab
      have l := (List.mem_filter.mp hb).2
      rw [R.2] at l
      contradiction
  have z1 := zero A (List.filter_sublist ..).subset
  have z2 := zero B (List.filter_sublist ..).subset
  change F.edges2 B=0 at z2
  change F.edges2 T=F.edges2 A
  omega

theorem mapFilterSize (T : List V) (q : V→Nat) (p : Nat→Bool) :
    (T.filter (fun a=>p (q a))).length=((T.map q).filter p).length := by
  rw [List.filter_map,List.length_map]
  rfl

theorem supportFive (C : TerminalIncidence G N W) (p : T~N)
    (comp : ∀ a∈T,∀ b∈T,(complement G).adj a b=true →
      partnerCompatible (G.deg W a) (G.deg W b)=true)
    (shape : T.map (G.deg W)=[4,4,4,4,4,0,0,0,0] ∨
      T.map (G.deg W)=[4,4,4,4,4,1,0,0,0] ∨ T.map (G.deg W)=[5,4,4,4,4,0,0,0,0])
    (en : 18≤(complement G).edges2 N) : False := by
  let F := complement G
  let q := G.deg W
  let active (a : V) := decide (4≤q a)
  let A := T.filter active
  have a5 : A.length=5 := by
    have H := mapFilterSize T q (fun k=>decide (4≤k))
    change A.length=_ at H
    rcases shape with e|e|e <;> change T.map q=_ at e <;> rw [e] at H <;> exact H
  have q5 (a : V) (ha : a∈T) : q a≤5 ∧ (q a<4 → q a≤1) := by
    have h : q a∈T.map q := List.mem_map.mpr ⟨a,ha,rfl⟩
    rcases shape with e|e|e <;> change T.map q=_ at e <;> rw [e] at h <;> simp at h <;> omega
  have yes : F.edges2 T=F.edges2 A := by
    apply edgesSupported
    intro a ha b hb e
    have H := comp a ha b hb e
    unfold partnerCompatible at H
    have H0 := of_decide_eq_true H
    have A0 := q5 a ha
    have B0 := q5 b hb
    change 0<q a ∧ 0<q b ∧ 8≤q a+q b at H0
    exact ⟨decide_eq_true (by omega : 4≤q a),decide_eq_true (by omega : 4≤q b)⟩
  have An : A.Nodup := (List.filter_sublist ..).nodup (p.nodup_iff.mpr C.shellNodup)
  have AN : A⊆N := fun _ h=>p.subset ((List.filter_sublist ..).subset h)
  have b3 : G.Bound A 3 := G.bound_mono C.shellFour AN
  have lo := score_nonneg G 1 3 A An b3
  unfold EG617Small.score at lo
  rw [a5] at lo
  have tot := compl_edge_sum G An a5
  change G.edges2 A+F.edges2 A=20 at tot
  have E := F.edges2_perm p
  change 18≤F.edges2 N at en
  omega

theorem crossFull (F : Graph V) (A B : List V)
    (eq : F.cross A B=(A.length:Int)*B.length) :
    ∀ a∈A,∀ b∈B,F.adj a b=true := by
  intro a ha b hb
  by_cases e : F.adj a b=true
  · exact e
  · have d : F.deg B a<B.length := by
      exact List.length_filter_lt_length_iff_exists.mpr ⟨b,hb,by simpa using e⟩
    let Q := A.erase a
    have hp : a::Q~A := (List.perm_cons_erase ha).symm
    have sz := hp.length_eq
    change Q.length+1=A.length at sz
    have q := F.cross_perm_left hp B
    rw [F.cross_cons] at q
    change (F.deg B a:Int)+F.cross Q B=F.cross A B at q
    have bU := F.cross_le_of_deg Q B B.length (fun x _=>List.length_filter_le _ _)
    have K : (A.length:Int)*(B.length:Int)=(Q.length:Int)*B.length+B.length := by
      rw [←sz,Int.natCast_add]
      grind only
    omega

end EG617R9Work

#print axioms EG617R9Work.supportFive
