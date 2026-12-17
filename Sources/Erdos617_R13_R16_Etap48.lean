import Erdos617_R13_R16_Etap47
namespace EG617R12MaskCheck
open List EG617R12Profiles EG617Core
set_option maxHeartbeats 0

theorem fold_min_le_start (T : List Nat) (k : Nat) : T.foldl Nat.min k≤k := by
  induction T generalizing k with
  | nil => exact Nat.le_refl _
  | cons a T ih => exact Nat.le_trans (ih (min k a)) (Nat.min_le_left ..)

theorem fold_min_le_of_mem {xs : List Nat} (start : Nat) {x : Nat} (hx : x∈xs) :
    xs.foldl Nat.min start ≤ x := by
  induction xs generalizing start with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Nat.le_trans (fold_min_le_start _ _) (Nat.min_le_right ..)
    · exact ih _ hx

theorem le_fold_min_of_forall {xs : List Nat} {b start : Nat}
    (hs : b≤start) (h : ∀ x∈xs,b≤x) :
    b≤xs.foldl Nat.min start := by
  induction xs generalizing start with
  | nil => exact hs
  | cons x xs ih =>
    exact ih (Nat.le_min.mpr ⟨hs,h x (by simp)⟩) (fun y hy => h y (by simp [hy]))

theorem minimum6_mono {l r : List Nat} (h : l⊆r) : minimum6 r≤minimum6 l := by
  apply le_fold_min_of_forall
  · exact fold_min_le_start _ _
  · intro x hx
    exact fold_min_le_of_mem _ (h hx)

/-- A threshold gives a lower bound on the extra cost of a required number of
selected rows. It avoids sorted-list arguments and holds even with ties. -/
theorem threshold_debit {α : Type} (Z : List α) (has : α → Bool)
    (base pen cost : α → Nat) (t : Nat)
    (hb : ∀ z∈Z,base z≤cost z)
    (hp : ∀ z∈Z,has z=true → base z+pen z≤cost z) :
    (Z.map base).sum+(Z.filter has).length*t ≤
      (Z.map cost).sum+(Z.map (fun z => t-pen z)).sum := by
  induction Z with
  | nil => simp
  | cons z Z ih =>
    have hrest := ih (fun x hx => hb x (by simp [hx])) (fun x hx => hp x (by simp [hx]))
    have hbase := hb z (by simp)
    cases hhas : has z with
    | false =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,hhas,Bool.false_eq_true,ite_false]
      omega
    | true =>
      have hpen := hp z (by simp) hhas
      simp only [List.map_cons,List.sum_cons,List.filter_cons,hhas,ite_true,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

/-- All constraints entering the mask cost are necessary simultaneously. -/
theorem maskNeeds_le {ts : List (List Nat)} {C : List Nat → Int} {u : Nat} {d : Int}
    (hd : 0≤d)
    (h : ∀ T∈ts, (T.filter u.testBit).length=1 → 11-C (T.filter (fun i => !u.testBit i))≤d) :
    maskNeeds ts C u≤d := by
  unfold maskNeeds
  generalize hs : (0 : Int)=s
  have hs' : s≤d := hs ▸ hd
  clear hs hd
  induction ts generalizing s with
  | nil => exact hs'
  | cons T ts ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro T' hT'
      exact h _ (List.mem_cons_of_mem _ hT')
    · split
      · have hh := h T (by simp) (by assumption)
        omega
      · exact hs'

/-- The mask associated with the adjacency row of six ordered vertices. -/
def rowMask (a b c d e f : Bool) : Nat :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat

theorem rowMask_weight (a b c d e f : Bool) :
    weight6 (rowMask a b c d e f) = ([a,b,c,d,e,f].filter id).length := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem graph_rowMask {V : Type} [Inhabited V] (G : Graph V) (z a b c d e f : V) :
    ∃ m∈masks, (∀ i<6, m.testBit i=G.adj z ([a,b,c,d,e,f][i]!)) ∧
        weight6 m=G.deg [a,b,c,d,e,f] z := by
  let m := rowMask (G.adj z a) (G.adj z b) (G.adj z c) (G.adj z d) (G.adj z e) (G.adj z f)
  obtain ⟨hm,h0,h1,h2,h3,h4,h5⟩ :
      m∈masks ∧ m.testBit 0=G.adj z a ∧ m.testBit 1=G.adj z b ∧
        m.testBit 2=G.adj z c ∧ m.testBit 3=G.adj z d ∧ m.testBit 4=G.adj z e ∧
        m.testBit 5=G.adj z f :=
    six_bits_complete ..
  refine ⟨m,hm,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · change weight6 m=([a,b,c,d,e,f].filter (G.adj z)).length
    rw [show weight6 m=([G.adj z a,G.adj z b,G.adj z c,G.adj z d,G.adj z e,G.adj z f].filter id).length from rowMask_weight ..]
    simp only [List.filter_cons, id_eq]
    split <;> split <;> split <;> split <;> split <;> split <;> simp_all

/-- Options for a vertex with d contacts to the clique. -/
def choices (ts : List (List Nat)) (coverage : List Nat → Int) (d : Nat) : List Nat :=
  masks.filter (fun m => ts.all (fun T => T.any m.testBit) && decide (maskNeeds ts coverage m≤(d : Int)))

theorem choices_of_hits {ts : List (List Nat)} {C : List Nat → Int} {d m : Nat}
    (hm : m∈masks) (hh : ∀ T∈ts,∃ i∈T,m.testBit i=true)
    (hc : ∀ T∈ts, (T.filter m.testBit).length=1 → 11-C (T.filter (fun i => !m.testBit i))≤d) :
    m∈choices ts C d := by
  apply List.mem_filter.mpr
  refine ⟨hm,?_⟩
  have he : ts.all (fun T => T.any m.testBit)=true :=
    List.all_eq_true.mpr (fun T hT => List.any_eq_true.mpr (hh T hT))
  have hc' : maskNeeds ts C m≤(d : Int) := maskNeeds_le (by omega) hc
  simp [he,hc']

def menu (ts : List (List Nat)) (coverage : List Nat → Int) : List (Nat × Int) :=
  (masks.filter (fun m => ts.all (fun T => T.any m.testBit))).map
    (fun m => (m,maskNeeds ts coverage m))

def menuChoices (ms : List (Nat × Int)) (d : Nat) : List Nat :=
  (ms.filter (fun row => decide (row.2≤(d : Int)))).map Prod.fst

theorem menuChoices_eq (ts : List (List Nat)) (C : List Nat → Int) (d : Nat) :
    menuChoices (menu ts C) d=choices ts C d := by
  unfold menuChoices menu choices
  generalize masks = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases hhit : ts.all (fun T => T.any m.testBit) <;>
      by_cases hh : maskNeeds ts C m≤(d : Int) <;>
      simp [hhit,hh,ih]

def cheapest (ms : List Nat) : Nat := minimum6 (ms.map weight6)

def debitFor (ms : List Nat) (i : Nat) : Nat :=
  cheapest (ms.filter (fun m => m.testBit i)) - cheapest ms

theorem cheapest_le_weight {ms : List Nat} {m : Nat} (hm : m∈ms) :
    cheapest ms≤weight6 m :=
  fold_min_le_of_mem 6 (List.mem_map_of_mem hm)

theorem debit_sound {ms : List Nat} {i m : Nat} (hm : m∈ms) (hi : m.testBit i=true) :
    cheapest ms+debitFor ms i≤weight6 m := by
  have hh : cheapest ms≤cheapest (ms.filter (fun m => m.testBit i)) :=
    minimum6_mono (fun _ hx => (List.mem_map.mp hx).elim
      (fun a ha => List.mem_map.mpr ⟨a,(List.mem_filter.mp ha.1).1,ha.2⟩))
  have hmf : m∈ms.filter (fun m => m.testBit i) := List.mem_filter.mpr ⟨hm,hi⟩
  have hw := cheapest_le_weight hmf
  unfold debitFor
  omega

/-- All column tests hold for any actual list of eligible masks with the
required number of incidences at the chosen column. -/
theorem weighted_column_sound {α : Type} (Z : List α) (m d : α → Nat)
    (ts : List (List Nat)) (C : List Nat → Int) (i g t : Nat)
    (hm : ∀ z∈Z, m z ∈ choices ts C (d z))
    (hg : g≤(Z.filter (fun z => (m z).testBit i)).length) :
    (Z.map (fun z => cheapest (choices ts C (d z)))).sum+g*t ≤
      (Z.map (fun z => weight6 (m z))).sum+
        (Z.map (fun z => t-debitFor (choices ts C (d z)) i)).sum := by
  have hh := threshold_debit Z (fun z => (m z).testBit i)
    (fun z => cheapest (choices ts C (d z))) (fun z => debitFor (choices ts C (d z)) i)
    (fun z => weight6 (m z)) t
    (fun z hz => cheapest_le_weight (hm z hz)) (fun z hz ht => debit_sound (hm z hz) ht)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _) hh

def validColumn (rows : List (Nat × Int)) (Z : List Nat) (i g : Nat) (E : Int) : Bool :=
  let W := (Z.map (fun d => cheapest (menuChoices rows d))).sum
  decide (g≤Z.length) && (List.range 7).all (fun t =>
    let debit := (Z.map (fun d => t-debitFor (menuChoices rows d) i)).sum
    decide ((W : Int)+(g*t : Nat)≤E+debit))

theorem validColumn_of_rows {α : Type} (Z : List α) (m d : α → Nat)
    (ts : List (List Nat)) (C : List Nat → Int) (i g : Nat) (E : Int)
    (hm : ∀ z∈Z, m z ∈ choices ts C (d z))
    (hg : g≤(Z.filter (fun z => (m z).testBit i)).length)
    (hcost : ((Z.map (fun z => weight6 (m z))).sum : Int)≤E) :
    validColumn (menu ts C) (Z.map d) i g E=true := by
  have hlen : g≤Z.length := Nat.le_trans hg (List.length_filter_le ..)
  unfold validColumn
  simp only [List.length_map, hlen, decide_true, Bool.true_and, List.all_eq_true]
  intro t _
  have hh := weighted_column_sound Z m d ts C i g t hm hg
  simp only [menuChoices_eq,List.map_map]
  apply decide_eq_true
  change ((Z.map (fun z => cheapest (choices ts C (d z)))).sum : Int)+(g*t : Nat)≤
    E+((Z.map (fun z => t-debitFor (choices ts C (d z)) i)).sum : Nat)
  omega

def thresholdFilter (L h : Nat) (ds U Z : List Nat) (shape : Bool) : Bool :=
  let a := fun x => stronger 11 h L x ds
  let minsum := (ds.map a).sum
  let slack := L-h-minsum
  let coverage := fun T =>
    let ct : Nat := (T.map (fun i => U[i]!)).sum
    let f := (T.filter (fun i => decide (2+a U[i]!+slack < U[i]!))).length
    (ct : Int) - ((f-1 : Nat) : Int)*(11-h : Nat)
  let ts := triples shape
  let eU := if shape then 4 else 3
  let E : Int := 72+(U.map a).sum+slack-(U.sum : Int)-2*(eU : Int)
  let rows := menu ts coverage
  decide (U.length=6 ∧ Z.length=18 ∧ 22≤U.sum ∧ Z.sum≤h ∧ minsum≤L-h) &&
    ts.all (fun t => decide (11≤coverage t)) &&
    (List.range 6).all (fun i =>
      let maxdu := if shape && i<3 then 1 else 3
      let g := 12+a U[i]!-(U[i]!+maxdu)
      validColumn rows Z i g E)

def survivingThreshold (L h : Nat) (H : List Nat) : Bool :=
  let ds := values 8 H
  (select 6 ds).any (fun (U,Z) => thresholdFilter L h ds U Z false || thresholdFilter L h ds U Z true)

def countThreshold (L : Nat) : Nat :=
  ((List.range (L+1)).map fun h =>
    (((histories 24 (22+h) 8).filter (survives 11 8 L h)).filter (survivingThreshold L h)).length).sum


section GraphBounds
open EG617R12Triples
variable {V : Type} (G : Graph V)

theorem c1_degrees {S A B : List V} (hBnd : G.Bound S 3)
    (hA : Ind3 G S A) (hB : Ind3 G S B) (hdis : ∀ x∈A,x∉B) :
    (∀ x∈A++B,G.deg (A++B) x≤3) ∧ 6≤G.edges2 (A++B) := by
  have own {J : List V} (hJ : G.Ind J) {x : V} (hx : x∈J) : G.deg J x=0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨hwJ,hwe⟩ := List.mem_filter.mp hw
    simp [hJ.2 x hx w hwJ] at hwe
  constructor
  · intro x hx
    rw [G.deg_append]
    rcases List.mem_append.mp hx with hx|hx
    · rw [own hA.2.1 hx, Nat.zero_add,← hB.2.2]
      exact List.length_filter_le ..
    · rw [own hB.2.1 hx, Nat.add_zero,← hA.2.2]
      exact List.length_filter_le ..
  · have hh := G.cross_ge_of_deg A B 1 (fun x hx => by
      obtain ⟨y,hy,hy'⟩ := triple_hits G hBnd hB (hA.1 hx) (hdis x hx)
      have hh := List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,hy'⟩)
      change 0<G.deg B x at hh
      omega)
    rw [hA.2.2] at hh
    have hAA := G.cross_nonneg A A
    have hBB := G.cross_nonneg B B
    simp only [Graph.edges2,Graph.cross_append_left,Graph.cross_append_right]
    rw [G.cross_sym B A]
    omega

/-- Cut identity for a decomposition into the six marked vertices, other
exterior vertices, and the maximum clique. -/
theorem exterior_cut_balance {S U Z B : List V} (hp : U++Z++B~S) :
    G.cross U Z = G.cross U S-G.cross U B-G.edges2 U := by
  have he := G.cross_perm_left hp U
  rw [G.cross_sym _ U,G.cross_sym S U,Graph.cross_append_right,Graph.cross_append_right] at he
  unfold Graph.edges2
  omega
end GraphBounds
#print axioms c1_degrees
#print axioms exterior_cut_balance
#print axioms choices_of_hits
#print axioms validColumn_of_rows
#print axioms weighted_column_sound
#print axioms minimum6_mono
#print axioms threshold_debit
#print axioms maskNeeds_le
end EG617R12MaskCheck
